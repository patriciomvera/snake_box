import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s32249 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244369) (lf 155655) (lf 155655)) (node (lf 12416589993) (lf 9371765739143089799212) (lf 12416589993) (lf 12416589993)) (node (lf 1026930679425286276) (lf 8855419057754612645974) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811083) (lf 118757994446870) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3391869) (lf 13624254603) (lf 13624254603)) (node (lf 131953275011216) (lf 981886979388424238) (lf 131953275011216) (lf 131953275011216)) (node (lf 8707800064226900869260) (lf 124807321747518) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 140748495519780) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5838675991) (lf 1035926877187244037) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669463) (lf 1135006070466002996) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 140752723886174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056411) (lf 7674728330355460833316) (lf 2056411) (lf 2056411))) (node (node (lf 6375530511) (lf 139647037456462) (lf 6375530511) (lf 6375530511)) (node (lf 12685107373) (lf 1026922976333381690) (lf 12685107373) (lf 12685107373)) (node (lf 843875) (lf 6789194530728616263694) (lf 843875) (lf 843875)) (node (lf 3162395) (lf 8191210156016643063868) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 837764100167843978) (lf 9371864818334892130348) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1035945575395639430) (lf 9371981937213971415130) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 7010609507207108591638) (lf 1941613) (lf 1941613))) (node (node (lf 7527046280383705464964) (lf 126452897726469) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12282388643) (lf 126450682937390) (lf 12282388643) (lf 12282388643)) (node (lf 5436465225) (lf 140752723410980) (lf 5436465225) (lf 5436465225)) (node (lf 679987) (lf 855785095008075832) (lf 679987) (lf 679987))) (node (node (lf 12416393367) (lf 1080963973643681797) (lf 12416393367) (lf 12416393367)) (node (lf 466999) (lf 7527109351664846848054) (lf 466999) (lf 466999)) (node (lf 12765696388194831515674) (lf 936836692819181580) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 115457101795695841518534718) (lf 999917875672891430) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894308389) (lf 1035953267681312868) (lf 55528894308389) (lf 55528894308389)) (node (lf 516143) (lf 9298194943326812946490) (lf 516143) (lf 516143)) (node (lf 9003074085041039229124) (lf 972881982646632462) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522861) (lf 972891881472655422) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (node (lf 6936768500368374268044) (lf 9298140892434703007788) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638077641) (lf 1022413881831981068) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 828750302701617178) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715087) (lf 1144008872278605868) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447603) (lf 1144040757645852718) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728595) (lf 855785090914435128) (lf 1728595) (lf 1728595)) (node (lf 16980549861) (lf 1044939577892864062) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111123) (lf 1144016568389681157) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 1080963973643878454) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16913219788) (lf 1153025967607234572) (lf 16913219788) (lf 16913219788)) (node (lf 17249059068) (lf 8560145030894435418160) (lf 17249059068) (lf 17249059068))) (node (node (lf 1368103) (lf 1135039056419192944) (lf 1368103) (lf 1368103)) (node (lf 139650796044470) (lf 8412697194487219961932) (lf 139650796044470) (lf 139650796044470)) (node (lf 9076870068535266394278) (lf 828750302298963988) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522871) (lf 1153043563685855302) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1384581) (lf 3359091) (lf 1384581) (lf 1384581)) (node (lf 91277957943850287122137102) (lf 1080962874132037678) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388921869) (lf 1044959918052671508) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114734831) (lf 7674692296060883664922) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161191059) (lf 126452897726510) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 8043618184630142189620) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 1022424880303865918) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 140752387833950) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684894357) (lf 1144026464464650316) (lf 12684894357) (lf 12684894357)) (node (lf 9224227823600260169882) (lf 8855473083357955145782) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523604059) (lf 747685508603494414) (lf 8523604059) (lf 8523604059)) (node (lf 3326217) (lf 972880885953560632) (lf 3326217) (lf 3326217))) (node (node (lf 2751782949) (lf 7527082324569524437036) (lf 2751782949) (lf 2751782949)) (node (lf 14161584323) (lf 1135024762163740750) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404873) (lf 8191291198819703324692) (lf 132506789404873) (lf 132506789404873)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 8043618180232095678508) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 8855464093750886432854) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 6789140491931134230550) (lf 1958125) (lf 1958125))) (node (node (lf 11476885643) (lf 3506557) (lf 11476885643) (lf 11476885643)) (node (lf 3691421747) (lf 1144016568389681198) (lf 3691421747) (lf 3691421747)) (node (lf 52232238784527) (lf 124808529707088) (lf 52232238784527) (lf 52232238784527)) (node (lf 141303419117745) (lf 855775199403425830) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 118209782161559) (lf 1135006071070359604) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802505322663) (lf 8412697181293080428596) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 7231790286609372577804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711436586065690684) (lf 999917875538673700) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1288081174635429902) (lf 1135024762768031830) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 139100905971885) (lf 1144016568389845050) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 972874286065123342) (lf 1892579) (lf 1892579)) (node (lf 3359011) (lf 1153029269363392572) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 1035922479140945964) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 9298194966416557129828) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 1153024868766679062) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723237347941498886) (lf 810742499986800684) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 1026938369496236078) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 1022421580158320678) (lf 62127843418129) (lf 62127843418129)) (node (lf 2007267) (lf 140749837697080) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 1135007170581987382) (lf 12416458905) (lf 12416458905)) (node (lf 466985) (lf 8855274924974350483510) (lf 466985) (lf 466985)) (node (lf 14967070875) (lf 140748226920460) (lf 14967070875) (lf 14967070875)) (node (lf 141304358887615) (lf 7010591507102250238000) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88255274414891845003001860) (lf 1135032459483644004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228341815) (lf 963882476215320652) (lf 4228341815) (lf 4228341815)) (node (lf 9003074083391570215076) (lf 8191291195521168441358) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457327) (lf 1153043563148984382) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1368199) (lf 3539303) (lf 1368199) (lf 1368199)) (node (lf 8707709974640019669132) (lf 9298185928430976794668) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302231115) (lf 1022439170599796748) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 999887088542007322) (lf 1957999) (lf 1957999))) (node (node (lf 11879456909) (lf 100064484048942) (lf 11879456909) (lf 11879456909)) (node (lf 134702859493557) (lf 6863008549512073887796) (lf 134702859493557) (lf 134702859493557)) (node (lf 14698602707) (lf 118759604641848) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 999906880153960516) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868947) (lf 112159246368844) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 8412679167994082541622) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523604059) (lf 1153043559793541132) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 8191246178216592326704) (lf 3162371) (lf 3162371))) (node (node (lf 88858040197222780681601030) (lf 1144052852877934716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228358193) (lf 9371927886321861476428) (lf 4228358193) (lf 4228358193)) (node (lf 1908841) (lf 999887088139354132) (lf 1908841) (lf 1908841)) (node (lf 3473723) (lf 140751985573968) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646737) (lf 3539315) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 918834384642424878) (lf 62125695688749) (lf 62125695688749)) (node (lf 12248998395249496195084) (lf 1022424877619511318) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13577312605488510992464) (lf 8191210137324945391642) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013756563) (lf 138547391594542) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161703) (lf 9371783757939645825076) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 1022431477776384068) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 6936768495413189017636) (lf 16577650871) (lf 16577650871))) (node (node (lf 1548449) (lf 119852807864327) (lf 1548449) (lf 1548449)) (node (lf 8389107771) (lf 9372026953419035902006) (lf 8389107771) (lf 8389107771)) (node (lf 14967062742) (lf 855771899660582926) (lf 14967062742) (lf 14967062742)) (node (lf 3260685) (lf 972881985465204792) (lf 3260685) (lf 3260685))) (node (node (lf 3288670245) (lf 8412526040109193527340) (lf 3288670245) (lf 3288670245)) (node (lf 8338874188302428700867) (lf 1080983764853276750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110461608) (lf 720660612841160726) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3359063) (lf 1597573) (lf 1597573)) (node (lf 3020251147) (lf 9371783753541599313964) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 9298239994716249522262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958115) (lf 6789194535126662774806) (lf 1958115) (lf 1958115))) (node (node (lf 9887652990688889487364) (lf 3408255) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 1026932871938015278) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929465414) (lf 17181728928) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9445818464107209818288) (lf 140748629737510) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 963870386017198214) (lf 837769595174993974) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9076653869361651925142) (lf 8486529193584326639668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564376728) (lf 720660612170072076) (lf 14564376728) (lf 14564376728)) (node (lf 17249050869) (lf 7010591501604692099110) (lf 17249050869) (lf 17249050869))) (node (node (lf 11208532131) (lf 1026940570868416602) (lf 11208532131) (lf 11208532131)) (node (lf 1564735) (lf 8412697184591615311930) (lf 1564735) (lf 1564735)) (node (lf 59930430971973) (lf 7674674275065304383502) (lf 59930430971973) (lf 59930430971973)) (node (lf 3309861) (lf 1153035866433257532) (lf 3309861) (lf 3309861)))) (node (node (node (lf 565253) (lf 3490145) (lf 565253) (lf 565253)) (node (lf 97318390292645) (lf 8043744281021662281772) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512069) (lf 9372081021903331885156) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 1153030366324899862) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597698182) (lf 94563234840583) (lf 9597698182) (lf 9597698182)) (node (lf 33538930286629) (lf 1080983764853276718) (lf 33538930286629) (lf 33538930286629)) (node (lf 132505178579145) (lf 1022421580829409328) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 999902482107449404) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 102263507501114) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 8043699250522946633782) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610245066907) (lf 1153011673955860492) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 1153022671488221232) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125906229436579) (lf 1080990363332509798) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523341883) (lf 1135019264605536332) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 140751985033230) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 972891882009526342) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605869320014184452) (lf 3285391) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 9298239971626505338924) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980291) (lf 1022421578547707918) (lf 13758980291) (lf 13758980291)) (node (lf 7584210991) (lf 6936768489915630878746) (lf 7584210991) (lf 7584210991))) (node (node (lf 14027202705) (lf 5234868231) (lf 14027202705) (lf 14027202705)) (node (lf 134702859460773) (lf 8043600170231632674868) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569875) (lf 140752723574840) (lf 14698569875) (lf 14698569875)) (node (lf 974903) (lf 140750777221190) (lf 974903) (lf 974903))) (node (node (lf 10805797005) (lf 981896877879017548) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276715) (lf 8412697182392592056374) (lf 105015911276715) (lf 105015911276715)) (node (lf 778327) (lf 720658413281001486) (lf 778327) (lf 778327)) (node (lf 3514795) (lf 1153035865627951152) (lf 3514795) (lf 3514795))) (node (node (lf 127005875314855) (lf 94563234857004) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441185969646010416) (lf 9298194953222417596492) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 62129454243881) (lf 6789194534027151147028) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277117) (lf 140752388292702) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7379454317793767374980) (lf 3424633) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703085) (lf 1026920777309929518) (lf 7583703085) (lf 7583703085)) (node (lf 114912724082885) (lf 124805711134758) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074449) (lf 140751985131546) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3556941843) (lf 819754097153851444) (lf 3556941843) (lf 3556941843)) (node (lf 93696104730989123407757334) (lf 8412634130898297126964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122610110881943) (lf 118760544165958) (lf 122610110881943) (lf 122610110881943)) (node (lf 25233899576) (lf 1153018272636338212) (lf 25233899576) (lf 25233899576))) (node (node (lf 846764701211852940) (lf 126452897726542) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094074925) (lf 8043699252721969889338) (lf 4094074925) (lf 4094074925)) (node (lf 23623090256) (lf 999887087736700942) (lf 23623090256) (lf 23623090256)) (node (lf 3195157) (lf 1153030368606601272) (lf 3195157) (lf 3195157))) (node (node (lf 7046897705) (lf 9371756731943835041836) (lf 7046897705) (lf 7046897705)) (node (lf 5167980613) (lf 1135032458745249870) (lf 5167980613) (lf 5167980613)) (node (lf 1080992018976014504) (lf 747685509140365334) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3457357)))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 8412634126500250615852) (lf 12550774955) (lf 12550774955)) (node (lf 963880284776317062) (lf 9298185953719744233562) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859755) (lf 6936804516513626652694) (lf 1859755) (lf 1859755))) (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550840499) (lf 1144026463994478638) (lf 12550840499) (lf 12550840499)) (node (lf 100949364644899552838074382) (lf 1022424878559035428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974931) (lf 118759068270640) (lf 974931) (lf 974931))) (node (node (lf 3825410071) (lf 1026920779524898870) (lf 3825410071) (lf 3825410071)) (node (lf 1515577) (lf 9371981916323250487348) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 846764700271607820) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 1153025969352065062) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8338730055520019054755) (lf 1080983766396960858) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341883) (lf 9371927876426256826426) (lf 8523341883) (lf 8523341883)) (node (lf 13134568224772871192612) (lf 972880883134988302) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375405) (lf 1153043563014766652) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1613957) (lf 3391845) (lf 1613957) (lf 1613957)) (node (lf 97318390243469) (lf 9298122878036193493036) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 9372081028500401651824) (lf 14027399365) (lf 14027399365)) (node (lf 16980517101) (lf 140751985098774) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473613) (lf 1035922481355735084) (lf 3288473613) (lf 3288473613)) (node (lf 11363464596172608782372) (lf 1080989262411497518) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1080978823225868432) (lf 140754334122032) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1859795) (lf 891817190561988670) (lf 1859795) (lf 1859795))) (node (node (lf 50031738707987) (lf 981886982408585274) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716906541208) (lf 9371864823832450269238) (lf 101716906541208) (lf 101716906541208)) (node (lf 16980336845) (lf 1153018271025725452) (lf 16980336845) (lf 16980336845)) (node (lf 9445881521099197104318) (lf 8191201142220318539824) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8412490009117514285188) (lf 1135033558995271782) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 8486466156383682871372) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 720658413683654676) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359031) (lf 999917877820375110) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384583) (lf 3457393) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 918833285130780718) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698504331) (lf 1022407285298987028) (lf 14698504331) (lf 14698504331)) (node (lf 8523735119) (lf 6936804518712649908250) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 125353251864622) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 9371765743541136310324) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 186922480205844) (lf 1022431477239513148) (lf 186922480205844) (lf 186922480205844)) (node (lf 7986798679) (lf 140751448309840) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269909) (lf 1080976069815566412) (lf 1269909) (lf 1269909)) (node (lf 9224227824150620029098) (lf 9371927874227233570870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938767) (lf 1153003977508569102) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211529) (lf 1153049059767681072) (lf 3211529) (lf 3211529))) (node (node (lf 8486322021408760414342) (lf 1080958476085477420) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4765294659) (lf 9372081008709192351820) (lf 4765294659) (lf 4765294659)) (node (lf 7047258153) (lf 1153022669609173012) (lf 7047258153) (lf 7047258153)) (lf 3408193))) (node (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (node (lf 132503030833297) (lf 1144014369366392878) (lf 132503030833297) (lf 132503030833297)) (node (lf 14027432133) (lf 138000521756720) (lf 14027432133) (lf 14027432133)) (node (lf 132507191877809) (lf 828752502127525924) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925139) (lf 98965106835508) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 981883680853704756) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 127558584303720) (lf 122609976631447) (lf 122609976631447)) (node (lf 1007707) (lf 8191201135623248773156) (lf 1007707) (lf 1007707))) (node (node (lf 4228079631) (lf 138547525812302) (lf 4228079631) (lf 4228079631)) (node (lf 11658900734477227950124) (lf 9298077849736501100602) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 23623090256) (lf 6789140487533087719438) (lf 23623090256) (lf 23623090256)) (node (lf 3162391) (lf 140751985377336) (lf 3162391) (lf 3162391))) (node (node (lf 15637749927) (lf 8043600165833586163756) (lf 15637749927) (lf 15637749927)) (node (lf 125907840311491) (lf 1144040757645852750) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 855771900197453846) (lf 892971) (lf 892971)) (lf 3457359))))) (node (node (node (node (node (lf 155659) (lf 3260753) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 7527109346167288709164) (lf 15637815465) (lf 15637815465)) (node (lf 1026932878448541828) (lf 9298140915524447191126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811051) (lf 999887088273571862) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 131953274978448) (lf 1026922976333217838) (lf 131953274978448) (lf 131953274978448)) (node (lf 44535523139599) (lf 138001461280830) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419314385) (lf 792724804620124198) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5838659603) (lf 1035926879268028468) (lf 5838659603) (lf 5838659603)) (node (lf 105015642841239) (lf 1144013269854961716) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 140753059471464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056379) (lf 972885282657959972) (lf 2056379) (lf 2056379))) (node (node (lf 6375858199) (lf 981902375571374166) (lf 6375858199) (lf 6375858199)) (node (lf 139100906021037) (lf 1035930175722340410) (lf 139100906021037) (lf 139100906021037)) (node (lf 811075) (lf 6936768483318561112078) (lf 811075) (lf 811075)) (node (lf 3359007) (lf 1153025970828460092) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 963864884029276204) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 9298239996915272777818) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 7674692293861860409366) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301739535) (lf 94566925844524) (lf 5301739535) (lf 5301739535)) (node (lf 12282388627) (lf 131948912164910) (lf 12282388627) (lf 12282388627)) (node (lf 7583965263) (lf 1022418281623388198) (lf 7583965263) (lf 7583965263)) (node (lf 13651140118577370775602) (lf 118759605141560) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14563877015) (lf 1080963975053443126) (lf 14563877015) (lf 14563877015)) (node (lf 3825639449) (lf 7896044233139708969014) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825607806998102042) (lf 118757994364940) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358953183) (lf 140751985229862) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 55528894341157) (lf 1080989263820882020) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 9298239979323086733370) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229092) (lf 8191210130727875624974) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359023) (lf 1153035866567475262) (lf 3359023) (lf 3359023)))) (node (node (node (lf 581639) (lf 3408231) (lf 581639) (lf 581639)) (node (lf 8707709976289488486564) (lf 9371927868729675431980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638143177) (lf 1022418279878557708) (lf 15638143177) (lf 15638143177)) (node (lf 15906676909) (lf 846764701211131930) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456911) (lf 1144008871808172039) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740197) (lf 1135039055815114798) (lf 101716973740197) (lf 101716973740197)) (node (lf 712787) (lf 1022421581366280248) (lf 712787) (lf 712787)) (node (lf 16980549813) (lf 140750240350270) (lf 16980549813) (lf 16980549813))) (node (node (lf 12550627467) (lf 1144016568860000314) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 1135007169977630774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 972885281047347212) (lf 1826911) (lf 1826911)) (node (lf 141304291885296) (lf 1153025970023153712) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 56628003282983) (lf 1144046255673950320) (lf 56628003282983) (lf 56628003282983)) (node (lf 17047216314) (lf 8486484170782192386124) (lf 17047216314) (lf 17047216314)) (node (lf 8781695141208057757862) (lf 846764700808478740) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3359035) (lf 1153049061244076102) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646725) (lf 3391859) (lf 1646725) (lf 1646725)) (node (lf 91277957943849737030778894) (lf 1135006070465789998) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 59928820162629) (lf 140752723279892) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 972880883940294682) (lf 17114718439) (lf 17114718439))) (node (node (lf 10403111059) (lf 131950321729582) (lf 10403111059) (lf 10403111059)) (node (lf 65425170178103) (lf 8412553066105004310580) (lf 65425170178103) (lf 65425170178103)) (node (lf 12618104422856248672326) (lf 936853182742134846) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17114783927) (lf 140753058922600) (lf 17114783927) (lf 17114783927))) (node (node (lf 1319061) (lf 1144026463994478599) (lf 1319061) (lf 1319061)) (node (lf 1548349) (lf 9298194941127789690934) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 792721504877281294) (lf 8523604055) (lf 8523604055)) (node (lf 3178765) (lf 8191201146618365050936) (lf 3178765) (lf 3178765))) (node (node (lf 3288670247) (lf 810742496161595436) (lf 3288670247) (lf 3288670247)) (node (lf 13624729795) (lf 1144031961552699470) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404841) (lf 999917874464931860) (lf 132506789404841) (lf 132506789404841)) (lf 3359043)))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 8412553061706957799468) (lf 3154485291) (lf 3154485291)) (node (lf 56630687883331) (lf 9298185951520720978006) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941731) (lf 7674584207470803320854) (lf 1941731) (lf 1941731))) (node (node (lf 13624369291) (lf 3539325) (lf 13624369291) (lf 13624369291)) (node (lf 3959857203) (lf 112155421147182) (lf 3959857203) (lf 3959857203)) (node (lf 43435743043599) (lf 15235481760) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818464107210014928) (lf 882796797167697958) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 118209782145171) (lf 1135006071204577332) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 8855419039062914973748) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 1153002877862707212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208915598884924) (lf 140751985213476) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 10805772432) (lf 1135024762902249558) (lf 10805772432) (lf 10805772432)) (node (lf 16980091061) (lf 8043744288718243676218) (lf 16980091061) (lf 16980091061)) (node (lf 1859779) (lf 8191147080333092323342) (lf 1859779) (lf 1859779)) (node (lf 3424547) (lf 972886383780216892) (lf 3424547) (lf 3424547)))) (node (node (node (lf 106501) (lf 3408225) (lf 106501) (lf 106501)) (node (lf 33538124849165) (lf 1080958476085739564) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 9371981942711529554020) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 972881983183503382) (lf 8389501029) (lf 8389501029))) (node (node (lf 79174434898054) (lf 819749699107340332) (lf 79174434898054) (lf 79174434898054)) (node (lf 33538930286643) (lf 1080981565829988398) (lf 33538930286643) (lf 33538930286643)) (node (lf 7583965257) (lf 1022424878693253158) (lf 7583965257) (lf 7583965257)) (node (lf 2007251) (lf 855787294031331388) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 1135007170716205110) (lf 14563942553) (lf 14563942553)) (node (lf 466969) (lf 9297996782744185028662) (lf 466969) (lf 466969)) (node (lf 14698569931) (lf 6493992581253686394892) (lf 14698569931) (lf 14698569931)) (node (lf 141304358756543) (lf 7674674293757002055728) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 99517145063587) (lf 1144039658604183652) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216705591) (lf 981896874993238092) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 8560226076996030562318) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 1153035866970128452) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1630343) (lf 3359083) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488437388) (lf 9371972904725949218860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107537483) (lf 1044959917515800588) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 140748227035162) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940557) (lf 102263507337262) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 7527091336166825705524) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 124809066774584) (lf 14430134467) (lf 14430134467)) (node (lf 1040503) (lf 1044942876427747396) (lf 1040503) (lf 1040503))) (node (node (lf 120409073868939) (lf 963882476215304197) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559987) (lf 8486466144289054965814) (lf 105016045559987) (lf 105016045559987)) (node (lf 778331) (lf 720657313769357326) (lf 778331) (lf 778331)) (node (lf 3195139) (lf 1153030368069730352) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 810742494416715820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228325425) (lf 8855464088253328293964) (lf 4228325425) (lf 4228325425)) (node (lf 62129454243941) (lf 140748226986004) (lf 62129454243941) (lf 62129454243941)) (node (lf 3506491) (lf 8560289163674697580624) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1384601) (lf 3252619) (lf 1384601) (lf 1384601)) (node (lf 3288719377) (lf 100060793061422) (lf 3288719377) (lf 3288719377)) (node (lf 12249124497688531386380) (lf 124805308432410) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510992432) (lf 1153025968546758682) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161240211) (lf 138547525812270) (lf 14161240211) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 918833285265195060) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311441748119) (lf 124809066872900) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815033) (lf 972874287541518372) (lf 7986815033) (lf 7986815033))) (node (node (lf 1220749) (lf 119855827861582) (lf 1220749) (lf 1220749)) (node (lf 33539064504365) (lf 9372080996614564446262) (lf 33539064504365) (lf 33539064504365)) (node (lf 139652943790294) (lf 882793497424855054) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293453) (lf 1153025970560024632) (lf 3293453) (lf 3293453))) (node (node (lf 3825541157) (lf 8486313016404165951532) (lf 3825541157) (lf 3825541157)) (node (lf 1613893) (lf 1135026961187029070) (lf 1613893) (lf 1613893)) (node (lf 8855486620552901755048) (lf 972862191973908502) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3408215) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 918828887218683948) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821735768226848774) (lf 9372081014206750490710) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958091) (lf 6936768487716607623190) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 3441023) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840803) (lf 1035940071326973998) (lf 3959840803) (lf 3959840803)) (node (lf 100949364581849158054887438) (lf 1022413883442593828) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9445818464106941382832) (lf 828759099197292592) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 963870385950048390) (lf 100064618463286) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 8855464075059188760628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311374549144) (lf 738678309214519308) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249050813) (lf 7305739406784581795878) (lf 17249050813) (lf 17249050813))) (node (node (lf 11476967587) (lf 1035947767908483077) (lf 11476967587) (lf 11476967587)) (node (lf 4228341815) (lf 8486484160886587736122) (lf 4228341815) (lf 4228341815)) (node (lf 57731139018789) (lf 8191183109130111352846) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162407) (lf 999917877149286460) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155205) (lf 3514795) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 8412679162496524402732) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399367) (lf 9298240003512342544486) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 1153035863883120662) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 1026915281966759980) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 1135026961187029038) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579089) (lf 1022424879364341808) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023603) (lf 1044938478381236284) (lf 2023603) (lf 2023603))) (node (node (lf 6107127827) (lf 102263641718842) (lf 6107127827) (lf 6107127827)) (node (lf 101717040857256) (lf 8412634131997808754742) (lf 101717040857256) (lf 101717040857256)) (node (lf 122610245001371) (lf 972874285930905612) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099734106334) (lf 7010609521500759752752) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517413531813) (lf 1080990363466727526) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309039) (lf 1144026463994495052) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563847118798918) (lf 8560289127390813863950) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 8191291226307494019142) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 9372026947921477763116) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698520779) (lf 1022424877082640398) (lf 14698520779) (lf 14698520779)) (node (lf 8523735143) (lf 7674638252865355120666) (lf 8523735143) (lf 8523735143))) (node (node (lf 7674638256168252850316) (lf 9060335662) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702859460757) (lf 8412535051706494795828) (lf 134702859460757) (lf 134702859460757)) (node (lf 981902380672499858) (lf 140749837393976) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523800679) (lf 118761215754320) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684894363) (lf 981896878013235276) (lf 12684894363) (lf 12684894363)) (node (lf 105015911276699) (lf 8486484158687564480566) (lf 105015911276699) (lf 105015911276699)) (node (lf 8523604047) (lf 6124994650483552600078) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 999917876343980080) (lf 3547567) (lf 3547567))) (node (node (lf 127005875298467) (lf 963864884029014060) (lf 127005875298467) (lf 127005875298467)) (node (lf 175926021685304) (lf 9371981929517390020684) (lf 175926021685304) (lf 175926021685304)) (node (lf 7047274569) (lf 6936768486617095995412) (lf 7047274569) (lf 7047274569)) (node (lf 3309885) (lf 140753059381352) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 1035927976698888238) (lf 7583703057) (lf 7583703057)) (node (lf 14027432139) (lf 96767761473584) (lf 14027432139) (lf 14027432139)) (node (lf 132507192074417) (lf 1153043560733065242) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3556974613) (lf 837768495663366196) (lf 3556974613) (lf 3556974613)) (node (lf 105015777091763) (lf 8855355988668131672116) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804250415303) (lf 140752723689542) (lf 135804250415303) (lf 135804250415303)) (node (lf 25233784888) (lf 6936804524210208047140) (lf 25233784888) (lf 25233784888))) (node (node (lf 1812127759) (lf 131950321729614) (lf 1812127759) (lf 1812127759)) (node (lf 8389107765) (lf 8412634134196832010298) (lf 8389107765) (lf 8389107765)) (node (lf 23623090256) (lf 1044923084010487822) (lf 23623090256) (lf 23623090256)) (node (lf 3227925) (lf 8191291218610912624696) (lf 3227925) (lf 3227925))) (node (node (lf 11342766245) (lf 7527091331768779194412) (lf 11342766245) (lf 11342766245)) (node (lf 6778593349) (lf 1144039658134208590) (lf 6778593349) (lf 6778593349)) (node (lf 909421) (lf 792721505414152214) (lf 909421) (lf 909421)) (lf 3490125)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 8486421102795223040044) (lf 11611234443) (lf 11611234443)) (node (lf 1035937878814244998) (lf 9371972930014716657754) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056363) (lf 7010591492808599076886) (lf 2056363) (lf 2056363))) (node (node (lf 11610988683) (lf 8925855751) (lf 11610988683) (lf 11610988683)) (node (lf 12148170915) (lf 117653516173358) (lf 12148170915) (lf 12148170915)) (node (lf 1712209) (lf 1022431475628900388) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 999895885037682736) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 1035927976698888197) (lf 3825410069) (lf 3825410069)) (node (lf 3825655861) (lf 9298239976024551850036) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844703002698) (lf 855771899526365196) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544902529086) (lf 1153030367398641702) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1351717) (lf 1135026961791287386) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 8855464078357723643962) (lf 4228309039) (lf 4228309039)) (node (lf 134705812644005) (lf 8560136005003482988558) (lf 134705812644005) (lf 134705812644005)) (node (lf 3391789) (lf 1153049060572987452) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 9371909854331165917228) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564270277) (lf 124807724097604) (lf 14564270277) (lf 14564270277)) (node (lf 16175177933) (lf 1153043560464629782) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957261) (lf 1080958477495304236) (lf 5435957261) (lf 5435957261)) (node (lf 11363464596172608782356) (lf 1135032458745249838) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 131955422757008) (lf 846777891659677752) (lf 131955422757008) (lf 131955422757008)) (node (lf 1859763) (lf 936853186835775550) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707979) (lf 1026922978548154426) (lf 50031738707979) (lf 50031738707979)) (node (lf 1531963) (lf 963870381587415094) (lf 1531963) (lf 1531963)) (node (lf 1794253) (lf 972880883000770572) (lf 1794253) (lf 1794253)) (node (lf 9408965512754617893054) (lf 8560136023695180660784) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8412526037914533249156) (lf 1144040757645852677) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140200551866551) (lf 8855401037858544992332) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108608413863) (lf 738678309751390228) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408183) (lf 1044953874094161990) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646727) (lf 3482023) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 98961281417262) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 981896882577490058) (lf 1022418280415428628) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735087) (lf 7010591495007622332442) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 125353386082350) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 7527109350565335220276) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 22817570836) (lf 124809066807356) (lf 22817570836) (lf 22817570836)) (node (lf 7986798647) (lf 122060287508574) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269901) (lf 1135019265209892940) (lf 1269901) (lf 1269901)) (node (lf 9224227824150620029082) (lf 8855464076158700388406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 720660612304289806) (lf 6376087639) (lf 6376087639)) (node (lf 3227913) (lf 7010609525898806263864) (lf 3227913) (lf 3227913))) (node (node (lf 1035927981128999046) (lf 1135001672419229740) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 97322144410151951708749891) (lf 981902372551442510) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7584161865) (lf 1153024868632461332) (lf 7584161865) (lf 7584161865)) (lf 3440961))) (node (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 97318323159184) (lf 918836583665713198) (lf 97318323159184) (lf 97318323159184)) (node (lf 130306155323589) (lf 124806919094328) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347177) (lf 846766900637040676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147957909) (lf 981883683739484212) (lf 12147957909) (lf 12147957909)) (node (lf 135802505339063) (lf 1026919677798498356) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 17181638755) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007675) (lf 1153024869706203172) (lf 1007675) (lf 1007675))) (node (node (lf 6375563279) (lf 139646433083397) (lf 6375563279) (lf 6375563279)) (node (lf 103916399665325) (lf 9371864826031473524794) (lf 103916399665325) (lf 103916399665325)) (node (lf 2883664) (lf 7674584203072756809742) (lf 2883664) (lf 2883664)) (node (lf 3211543) (lf 1153043562746331192) (lf 3211543) (lf 3211543))) (node (node (lf 11879653541) (lf 8412535047308448284716) (lf 11879653541) (lf 11879653541)) (node (lf 125907840344261) (lf 1135039055815114830) (lf 125907840344261) (lf 125907840344261)) (node (lf 909411) (lf 882793497961725974) (lf 909411) (lf 909411)) (lf 3490127))))) (node (node (node (node (node (lf 286739) (lf 3375445) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 837764093925867564) (lf 15637881001) (lf 15637881001)) (node (lf 1026932878649892996) (lf 9371927891819419615318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 614443) (lf 1044923084547358742) (lf 614443) (lf 614443))) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 1080961228892078224) (lf 1080966172666970158) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52232238784583) (lf 124807724400708) (lf 52232238784583) (lf 52232238784583)) (node (lf 141303419314353) (lf 828753601639153702) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5838921751) (lf 1035926879402246196) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 8043744285419708792884) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 720654015100207116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 8191291207615796346916) (lf 2072701) (lf 2072701))) (node (node (lf 6375858191) (lf 1035945571099918422) (lf 6375858191) (lf 6375858191)) (node (lf 16980091067) (lf 1080966172667134010) (lf 16980091067) (lf 16980091067)) (node (lf 811043) (lf 7010555459613533536270) (lf 811043) (lf 811043)) (node (lf 3408159) (lf 972885284268572732) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597603) (lf 3539291) (lf 1597603) (lf 1597603)) (node (lf 33538393350181) (lf 981879282807193644) (lf 33538393350181) (lf 33538393350181)) (node (lf 4899528773) (lf 9372026973210245202010) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 972880883671859222) (lf 8389533805) (lf 8389533805))) (node (node (lf 3154239499) (lf 94567060062252) (lf 3154239499) (lf 3154239499)) (node (lf 12550824099) (lf 138546787237934) (lf 12550824099) (lf 12550824099)) (node (lf 7583965261) (lf 828753599156125734) (lf 7583965261) (lf 7583965261)) (node (lf 2023669) (lf 999900283084193848) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 1080963973643681799) (lf 12416393365) (lf 12416393365)) (node (lf 466997) (lf 8043618185729653817398) (lf 466997) (lf 466997)) (node (lf 14967070931) (lf 999887087602483212) (lf 14967070931) (lf 14967070931)) (node (lf 141304358953151) (lf 1153049059096592422) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88253503491431971867082756) (lf 1080989263955099748) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1040447) (lf 9372026955618059157562) (lf 1040447) (lf 1040447)) (node (lf 8707908163813707907236) (lf 1153025967741452302) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408175) (lf 999917877283504190) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1171591) (lf 3424615) (lf 1171591) (lf 1171591)) (node (lf 8707655931444491223180) (lf 8486529189186280128556) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8560262142083443769540) (lf 1022420478901846028) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484269) (lf 855771900465889306) (lf 16980484269) (lf 16980484269))) (node (node (lf 14026940559) (lf 98964972404782) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740181) (lf 1144046255204073518) (lf 101716973740181) (lf 101716973740181)) (node (lf 745555) (lf 1022424879901212728) (lf 745555) (lf 745555)) (node (lf 16443547829) (lf 936856485370658884) (lf 16443547829) (lf 16443547829))) (node (node (lf 14698111115) (lf 1144016568389681159) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 1144014369366589494) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087639) (lf 999917873928060940) (lf 6376087639) (lf 6376087639)) (node (lf 17249059056) (lf 972885283463266352) (lf 17249059056) (lf 17249059056))) (node (node (lf 56628003266595) (lf 1144046255808168048) (lf 56628003266595) (lf 56628003266595)) (node (lf 17047216310) (lf 8855419052257054507084) (lf 17047216310) (lf 17047216310)) (node (lf 9076843046387410583718) (lf 855771900063236116) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391803) (lf 999917878491463760) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1253521) (lf 3424627) (lf 1253521) (lf 1253521)) (node (lf 1450033) (lf 1144013269854748718) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 124805308399638) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 1153024869035114522) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 131950455947310) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 8855274923874838855732) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104422856248672278) (lf 1044959920871243838) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781975) (lf 7674593222366639472676) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684894349) (lf 1144026464598868044) (lf 12684894349) (lf 12684894349)) (node (lf 4094124085) (lf 9371981917422762115126) (lf 4094124085) (lf 4094124085)) (node (lf 8523604047) (lf 828750301896310798) (lf 8523604047) (lf 8523604047)) (node (lf 3195149) (lf 1153024871048380472) (lf 3195149) (lf 3195149))) (node (node (lf 3825541159) (lf 7896017206044386557996) (lf 3825541159) (lf 3825541159)) (node (lf 14161600707) (lf 1026940568519524430) (lf 14161600707) (lf 14161600707)) (node (lf 132506789388489) (lf 140751985082388) (lf 132506789388489) (lf 132506789388489)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 3020251171) (lf 8855274919476792344620) (lf 3020251171) (lf 3020251171)) (node (lf 56630687948871) (lf 8855473100950141190230) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941707) (lf 6789149499130388987926) (lf 1941707) (lf 1941707))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187619) (lf 963882476215304238) (lf 3557187619) (lf 3557187619)) (node (lf 52232104534031) (lf 124809469231198) (lf 52232104534031) (lf 52232104534031)) (node (lf 9445818464107210014896) (lf 999890387479543846) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 819738705199775878) (lf 1144013270325116980) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7010591510958326464662) (lf 9298140896832749518900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564376776) (lf 720658413146783756) (lf 14564376776) (lf 14564376776)) (node (lf 1711436586065690684) (lf 6789194543922755797030) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2617548835) (lf 1144031962157006934) (lf 2617548835) (lf 2617548835)) (node (lf 16980091053) (lf 9298122885732774887482) (lf 16980091053) (lf 16980091053)) (node (lf 1859747) (lf 1153018271159943182) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 1153030368875036732) (lf 3195173) (lf 3195173)))) (node (node (node (lf 172037) (lf 3440993) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651620) (lf 1135001672419491884) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 9298240002412830916708) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 8191210135125922136086) (lf 7315693645) (lf 7315693645))) (node (node (lf 79174434898054) (lf 819749699241558060) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638579221) (lf 1135024762163740718) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583965201) (lf 140752723427366) (lf 7583965201) (lf 7583965201)) (node (lf 2007219) (lf 891816091050360892) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 1144014369836744758) (lf 14564139161) (lf 14564139161)) (node (lf 101717107974313) (lf 9371783759039157452854) (lf 101717107974313) (lf 101717107974313)) (node (lf 14698569883) (lf 972867688861040652) (lf 14698569883) (lf 14698569883)) (node (lf 140204310388927) (lf 8191183127821809025072) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99517413499043) (lf 1144039658738401380) (lf 99517413499043) (lf 99517413499043)) (node (lf 4228341807) (lf 1035940071326990412) (lf 4228341807) (lf 4228341807)) (node (lf 61029942616135) (lf 1153035863346249742) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522863) (lf 999917877686157380) (lf 3522863) (lf 3522863)))) (node (node (node (lf 598041) (lf 3391851) (lf 598041) (lf 598041)) (node (lf 26941189349415) (lf 9298194935630231552044) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107553867) (lf 140752723214348) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 6789140494130157486106) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587985) (lf 112159112134702) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 819754093462863924) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 1044959920468590648) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 140750643003460) (lf 974951) (lf 974951))) (node (node (lf 981886983751221386) (lf 963882476215304199) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 8855401025763917086774) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376054863) (lf 7674512145478718750734) (lf 6376054863) (lf 6376054863)) (node (lf 3227907) (lf 972891880533131312) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120685952419553286) (lf 837764092583591980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4094107697) (lf 9298185946023162839116) (lf 4094107697) (lf 4094107697)) (node (lf 7047274597) (lf 6493992585651732906004) (lf 7047274597) (lf 7047274597)) (node (lf 3522875) (lf 1153043564356943952) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1646745) (lf 3375481) (lf 1646745) (lf 1646745)) (node (lf 7583703087) (lf 963870381587218478) (lf 7583703087) (lf 7583703087)) (node (lf 12249124496039062568972) (lf 1022424877887946778) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488510795824) (lf 1153035864151556122) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 139646903238702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 7896125296833490157620) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110881991) (lf 1044959921273897028) (lf 122610110881991) (lf 122610110881991)) (node (lf 25233899624) (lf 8191147092427720228900) (lf 25233899624) (lf 25233899624))) (node (node (lf 1548437) (lf 125353251864654) (lf 1548437) (lf 1548437)) (node (lf 68723570860085) (lf 918836583800078394) (lf 68723570860085) (lf 68723570860085)) (node (lf 17047478490) (lf 936836692953399310) (lf 17047478490) (lf 17047478490)) (node (lf 3162383) (lf 7674728341350577111096) (lf 3162383) (lf 3162383))) (node (node (lf 3825606697) (lf 8855247897879028072492) (lf 3825606697) (lf 3825606697)) (node (lf 5167947843) (lf 1144034160575987790) (lf 5167947843) (lf 5167947843)) (node (lf 1049465172316979368) (lf 1153006177068728342) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375437)))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1204359) (lf 1204359)) (node (lf 3154468875) (lf 7896125292435443646508) (lf 3154468875) (lf 3154468875)) (node (lf 127008023060679) (lf 8486529214475047567450) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958059) (lf 7674638250666331865110) (lf 1958059) (lf 1958059))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959840787) (lf 1080976068271767598) (lf 3959840787) (lf 3959840787)) (node (lf 100949364644900102929465358) (lf 1022418281489170468) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818463007429755056) (lf 846773497706807344) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1253401) (lf 981884783251111990) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 9371972909123995729972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311374549144) (lf 747685508469276684) (lf 119311374549144) (lf 119311374549144)) (node (lf 9445872513900345131196) (lf 972878685722312742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12013838499) (lf 1035947770123173978) (lf 12013838499) (lf 12013838499)) (node (lf 4228341807) (lf 8855419042361449857082) (lf 4228341807) (lf 4228341807)) (node (lf 13134568226422340206660) (lf 1153022669206519822) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211559) (lf 140751985410108) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1220741) (lf 3539297) (lf 1220741) (lf 1220741)) (node (lf 95119232770189) (lf 8486466138791496826924) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564270279) (lf 9372026979807314968678) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 999917874599149590) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 1026915282100977708) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 1144034160575987758) (lf 31339638464533) (lf 31339638464533)) (node (lf 131955422757064) (lf 1044959919931719728) (lf 131955422757064) (lf 131955422757064)) (node (lf 2056419) (lf 140750106132540) (lf 2056419) (lf 2056419))) (node (node (lf 6107127819) (lf 963872583764852794) (lf 6107127819) (lf 6107127819)) (node (lf 101717040857240) (lf 8855355989767643299894) (lf 101717040857240) (lf 101717040857240)) (node (lf 120410684874907) (lf 8191147079233580695564) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099734106302) (lf 7231970450385677025328) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125906229502117) (lf 1135033558256893957) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216672815) (lf 8043744298613848326220) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798886) (lf 1153043559927758862) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 8560226107782356140102) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1187975) (lf 3408241) (lf 1187975) (lf 1187975)) (node (lf 61026184060967) (lf 9372080991117006307372) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980235) (lf 936826794463068174) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 972874286870429722) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 119855693643822) (lf 1204243) (lf 1204243)) (node (lf 6936804533563976614036) (lf 8855256909476329340980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 22817685572) (lf 1022421581634715708) (lf 22817685572) (lf 22817685572)) (node (lf 8523800663) (lf 999913477223727184) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319067) (lf 1035940071326973957) (lf 1319067) (lf 1319067)) (node (lf 105015911211163) (lf 8855419040162426601526) (lf 105015911211163) (lf 105015911211163)) (node (lf 778319) (lf 6936651389728249266190) (lf 778319) (lf 778319)) (node (lf 3383707) (lf 140751985311792) (lf 3383707) (lf 3383707))) (node (node (lf 819747502366670982) (lf 981879282806931500) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 175926021685296) (lf 9298239989218691383372) (lf 175926021685296) (lf 175926021685296)) (node (lf 7584161893) (lf 7674638249566820237332) (lf 7584161893) (lf 7584161893)) (node (lf 3350935) (lf 1153049062854688862) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 3473785) (lf 1006739467) (lf 1006739467)) (node (lf 91882494582086001678942224) (lf 1080963973643681838) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912724082829) (lf 124806382223408) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419363537) (lf 747687708834709540) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10182836929063844724740) (lf 918833288956182580) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957911) (lf 9298077846437966217268) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441649815) (lf 1044959922079203408) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024123) (lf 1153022670682914852) (lf 1024123) (lf 1024123))) (node (node (lf 4228079639) (lf 131950455947342) (lf 4228079639) (lf 4228079639)) (node (lf 8389107757) (lf 8486421110491804434490) (lf 8389107757) (lf 8389107757)) (node (lf 2883678) (lf 140748226936846) (lf 2883678) (lf 2883678)) (node (lf 3277077) (lf 1153035866164822072) (lf 3277077) (lf 3277077))) (node (node (lf 11879653543) (lf 819749695416352812) (lf 11879653543) (lf 11879653543)) (node (lf 6778626117) (lf 1080990361923141710) (lf 6778626117) (lf 6778626117)) (node (lf 893027) (lf 828750302433181718) (lf 893027) (lf 893027)) (lf 3359055)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 8855355984270085161004) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 8855473103149164445786) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 8191183113528157863958) (lf 1663147) (lf 1663147))) (node (node (lf 11611021453) (lf 98964972404743) (lf 11611021453) (lf 11611021453)) (node (lf 12148170899) (lf 119852807864366) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 1022439172210409508) (lf 5436465229) (lf 5436465229)) (node (lf 811091) (lf 140749300826160) (lf 811091) (lf 811091))) (node (node (lf 10268893333) (lf 1035927978779656246) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813353) (lf 9372026952319524274228) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696389844703002650) (lf 882793497290637324) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14093884496544902398014) (lf 8191291208715307974694) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 29140078338083) (lf 1035953265466703877) (lf 29140078338083) (lf 29140078338083)) (node (lf 516151) (lf 9298185936127558189114) (lf 516151) (lf 516151)) (node (lf 128108474179749) (lf 1153024868229808142) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440941) (lf 1153029269497610302) (lf 3440941) (lf 3440941)))) (node (node (node (lf 122887) (lf 3457381) (lf 122887) (lf 122887)) (node (lf 103915460010125) (lf 8412697176895033917484) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012101) (lf 124805308317708) (lf 15638012101) (lf 15638012101)) (node (lf 16175177901) (lf 738678310154043418) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436219409) (lf 1135001673023848492) (lf 5436219409) (lf 5436219409)) (node (lf 11363446580124630417428) (lf 1144039658134208558) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 131955422724240) (lf 1022420481854636088) (lf 131955422724240) (lf 131955422724240)) (node (lf 1728691) (lf 118760007794750) (lf 1728691) (lf 1728691))) (node (node (lf 10404369013426299748362) (lf 1080966174076698682) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 34638710399003) (lf 981884780365332534) (lf 34638710399003) (lf 34638710399003)) (node (lf 2072795) (lf 8191201122429109239820) (lf 2072795) (lf 2072795)) (node (lf 141304359002353) (lf 1153024870511509552) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526040113556504708) (lf 1144040758115811430) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819316918) (lf 9298122895628379537484) (lf 12819316918) (lf 12819316918)) (node (lf 131407143297191) (lf 747685509006147604) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424567) (lf 140751985492038) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187973) (lf 3506545) (lf 1187973) (lf 1187973)) (node (lf 91277957880799342247591950) (lf 981883680853491758) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1679437) (lf 1022420479438716948) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 8191183115727181119514) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 126450682675205) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 837768491972378676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1044959920737026108) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 17181638816) (lf 7986667575) (lf 7986667575))) (node (node (lf 1548443) (lf 1135019264605519879) (lf 1548443) (lf 1548443)) (node (lf 9224227824150619963546) (lf 9298185933928534933558) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 972862191437037582) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260681) (lf 7231970454783723536440) (lf 3260681) (lf 3260681))) (node (node (lf 1035927981061849222) (lf 1144008871808188460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13356277955) (lf 1035945568885194830) (lf 13356277955) (lf 13356277955)) (node (lf 7584161833) (lf 1153025968144105492) (lf 7584161833) (lf 7584161833)) (lf 3473729))) (node (node (node (lf 10403029131) (lf 3219847) (lf 10403029131) (lf 10403029131)) (node (lf 131953275011240) (lf 102259816349742) (lf 131953275011240) (lf 131953275011240)) (node (lf 14027432077) (lf 124807187529788) (lf 14027432077) (lf 14027432077)) (node (lf 141303419347153) (lf 855774099891798052) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 810731505810817156) (lf 981883683873701940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107859607) (lf 1035926877187457076) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 17181728984) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072827) (lf 972881984123027492) (lf 2072827) (lf 2072827))) (node (node (lf 6375858203) (lf 139646903238734) (lf 6375858203) (lf 6375858203)) (node (lf 12685107381) (lf 963872580610670650) (lf 12685107381) (lf 12685107381)) (node (lf 1859683) (lf 8191102044336818536462) (lf 1859683) (lf 1859683)) (node (lf 3227927) (lf 1153049060304551992) (lf 3227927) (lf 3227927))) (node (node (lf 12416524453) (lf 8855256905078282829868) (lf 12416524453) (lf 12416524453)) (node (lf 918844288368394372) (lf 1144046255204073550) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909387) (lf 891800697216483350) (lf 909387) (lf 909387)) (lf 3539279))))) (node (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 8560118009301034123428) (lf 7896044227642150830124) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 8486529212276024311894) (lf 1630279) (lf 1630279)) (node (lf 109412288176133264657432618) (lf 140748227002390) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624270987) (lf 3473789) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 1135009369000722478) (lf 1466419) (lf 1466419)) (node (lf 44535523106831) (lf 124807858618438) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789224625) (lf 846768000148668454) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 84023517546404981246148614) (lf 1080962875541815348) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015642742935) (lf 9298122882434240004148) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 720657313635139596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208915598884972) (lf 1153035864822644772) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1288081174635429910) (lf 1080981567373705302) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 12685058221) (lf 1135009369000886330) (lf 12685058221) (lf 12685058221)) (node (lf 1876195) (lf 7674638246268285353998) (lf 1876195) (lf 1876195)) (node (lf 3522847) (lf 8191237177614407335996) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1026915279751987244) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416071) (lf 9372081016405773746266) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 8560136009401529499670) (lf 7584194637) (lf 7584194637))) (node (node (lf 5301985295) (lf 810742499852582956) (lf 5301985295) (lf 5301985295)) (node (lf 12550824083) (lf 139646433083438) (lf 12550824083) (lf 12550824083)) (node (lf 5436448785) (lf 1022420480646676518) (lf 5436448785) (lf 5436448785)) (node (lf 2056437) (lf 1044936279357980728) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 1080963975187660854) (lf 14563877013) (lf 14563877013)) (node (lf 3825639449) (lf 8412553067204515938358) (lf 3825639449) (lf 3825639449)) (node (lf 14967070923) (lf 1044923083876270092) (lf 14967070923) (lf 14967070923)) (node (lf 141304358887647) (lf 6936804530807277813808) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274378863047984037892) (lf 1135032459349426276) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148527) (lf 9372080998813587701818) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003056068993060733092) (lf 1153030365788028942) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440943) (lf 140751985426494) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486540) (lf 8855464070661142249516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 1022424876948422668) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 118757994479642) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 98965106622510) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447589) (lf 1144052852273938478) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 1022431476971077688) (lf 6107619411) (lf 6107619411)) (node (lf 138554908639412) (lf 118760410447940) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14698373275) (lf 112159112151116) (lf 14698373275) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 8043744286519220420662) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6376087631) (lf 140751985016844) (lf 6376087631) (lf 6376087631)) (node (lf 17249042672) (lf 1153029268558086192) (lf 17249042672) (lf 17249042672))) (node (node (lf 56628540203047) (lf 1144052852743716988) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228358201) (lf 9298140910026889052236) (lf 4228358201) (lf 4228358201)) (node (lf 9076870067985174806694) (lf 118757994430484) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440955) (lf 1044953874765250640) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1384593) (lf 3506547) (lf 1384593) (lf 1384593)) (node (lf 3288719405) (lf 837769590141796398) (lf 3288719405) (lf 3288719405)) (node (lf 12249124497688531386436) (lf 1022420479572934678) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129454063665) (lf 972881983451938842) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 138546786975749) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 9297996781644673400884) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110882003) (lf 1022425980218163268) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781943) (lf 6789194542823244169252) (lf 16577781943) (lf 16577781943))) (node (node (lf 1319053) (lf 117656804573262) (lf 1319053) (lf 1319053)) (node (lf 4094124077) (lf 9298239977124063477814) (lf 4094124077) (lf 4094124077)) (node (lf 140202699612375) (lf 846764700405825550) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244301) (lf 7674701319752812838968) (lf 3244301) (lf 3244301))) (node (node (lf 7046766631) (lf 8043591158634331406380) (lf 7046766631) (lf 7046766631)) (node (lf 14161633475) (lf 1035947767908483150) (lf 14161633475) (lf 14161633475)) (node (lf 1080992019110461640) (lf 1153043560330412052) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 9297996777246626889772) (lf 3959791659) (lf 3959791659)) (node (lf 98531217785703672605851654) (lf 9298194958719975735382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941675) (lf 8191102048734865047574) (lf 1941675) (lf 1941675))) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 981896874993221678) (lf 3557187603) (lf 3557187603)) (node (lf 52232104501263) (lf 127558583844968) (lf 52232104501263) (lf 52232104501263)) (node (lf 8892402629997261095088) (lf 1044926383753330726) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 963853893275631750) (lf 1144013270459334708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076653869361651925158) (lf 9371927873127721943092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311374549144) (lf 1153003977374351372) (lf 119311374549144) (lf 119311374549144)) (node (lf 1711436586065690684) (lf 1153018272770555942) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 87650737709102135901454371) (lf 1026940570734198874) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1135011022429913260) (lf 9371909862027747311674) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876069) (lf 7010591488410552565774) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 972891881338437692) (lf 3227941) (lf 3227941)))) (node (node (node (lf 303109) (lf 3473761) (lf 303109) (lf 303109)) (node (lf 90673421238057828838834188) (lf 1144008871808450604) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094345) (lf 9372026978707803340900) (lf 7047094345) (lf 7047094345)) (node (lf 7315693613) (lf 1153025968278323222) (lf 7315693613) (lf 7315693613))) (node (node (lf 9664848006) (lf 837764097616855084) (lf 9664848006) (lf 9664848006)) (node (lf 29140480991253) (lf 1026940568519524398) (lf 29140480991253) (lf 29140480991253)) (node (lf 101553901283135817486237712) (lf 1022420481317765168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 118759873577020) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576596) (lf 1144014369970962486) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107974297) (lf 7896125297933001785398) (lf 101717107974297) (lf 101717107974297)) (node (lf 14698504347) (lf 8191093036038052151308) (lf 14698504347) (lf 14698504347)) (node (lf 140204310257855) (lf 8560118009296671146032) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 125905692565667) (lf 1080990361923141637) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216705583) (lf 1080976068271784012) (lf 69823216705583) (lf 69823216705583)) (node (lf 65427989127207) (lf 999917874062278670) (lf 65427989127207) (lf 65427989127207)) (node (lf 3309873) (lf 140751985475652) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598057) (lf 3457387) (lf 598057) (lf 598057)) (node (lf 34637904994347) (lf 9371981911925203976236) (lf 34637904994347) (lf 34637904994347)) (node (lf 6107521035) (lf 124805308334094) (lf 6107521035) (lf 6107521035)) (node (lf 7584211023) (lf 6789194537325686030362) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071633) (lf 8926117934) (lf 14027071633) (lf 14027071633)) (node (lf 134702591025301) (lf 7896026217641687826484) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569923) (lf 140749837197368) (lf 14698569923) (lf 14698569923)) (node (lf 974935) (lf 999907979665588294) (lf 974935) (lf 974935))) (node (node (lf 10805797013) (lf 963882479503720524) (lf 10805797013) (lf 10805797013)) (node (lf 103916399583387) (lf 9298122883533751631926) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523604055) (lf 8191020979543525720078) (lf 8523604055) (lf 8523604055)) (node (lf 3416479) (lf 8191291214212866113584) (lf 3416479) (lf 3416479))) (node (node (lf 127004935774371) (lf 918828887084220460) (lf 127004935774371) (lf 127004935774371)) (node (lf 1441185969646010416) (lf 9371972922318135263308) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 7584161895) (lf 7231862348601457147924) (lf 7584161895) (lf 7584161895)) (node (lf 3244349) (lf 1153049061915164752) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1646761) (lf 3408249) (lf 1646761) (lf 1646761)) (node (lf 62125695688721) (lf 981884780365135918) (lf 62125695688721) (lf 62125695688721)) (node (lf 12249124497688531337228) (lf 124805576917028) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312604388730732592) (lf 999917874867585050) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 139647037456430) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8043699249423435006004) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653084887) (lf 140752723673156) (lf 135804653084887) (lf 135804653084887)) (node (lf 206716105719864) (lf 8560081973902582349860) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 1548429) (lf 126450682937349) (lf 1548429) (lf 1548429)) (node (lf 68723570860077) (lf 7896125300132025040954) (lf 68723570860077) (lf 68723570860077)) (node (lf 17047478486) (lf 118757994381326) (lf 17047478486) (lf 17047478486)) (node (lf 3178773) (lf 1153029269094957112) (lf 3178773) (lf 3178773))) (node (node (lf 7046832169) (lf 9297969755648862617644) (lf 7046832169) (lf 7046832169)) (node (lf 6778560579) (lf 1080989262411497550) (lf 6778560579) (lf 6778560579)) (node (lf 1080992019110232232) (lf 738678309885607958) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3440973)))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 8043699245025388494892) (lf 11611234467) (lf 11611234467)) (node (lf 127008023044291) (lf 8855464095949909688410) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859787) (lf 1153018271696814102) (lf 1859787) (lf 1859787))) (node (node (lf 9887797121270128132100) (lf 3506559) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282405043) (lf 1135019264605519918) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929432590) (lf 1022420480512458788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974947) (lf 855780696961564720) (lf 974947) (lf 974947))) (node (node (lf 1677910037) (lf 981884783385329718) (lf 1677910037) (lf 1677910037)) (node (lf 9076653868811560468630) (lf 8855473082258443518004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564262040) (lf 792721504743063564) (lf 14564262040) (lf 14564262040)) (node (lf 2089087) (lf 1153022670817132582) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 1080983766262743130) (lf 11476983971) (lf 11476983971)) (node (lf 516155) (lf 9298140900131284402234) (lf 516155) (lf 516155)) (node (lf 13134568226422340206628) (lf 7674692289463813898254) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3227943) (lf 8560289152679581302844) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3375461) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 8855401020266358947884) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012103) (lf 9372081023002843512934) (lf 15638012103) (lf 15638012103)) (node (lf 16175177957) (lf 1044953870872936470) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957263) (lf 1035922479140667397) (lf 5435957263) (lf 5435957263)) (node (lf 33538661720085) (lf 1035953265466703918) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912656949392) (lf 140752723509296) (lf 114912656949392) (lf 114912656949392)) (node (lf 2056403) (lf 882809991307231294) (lf 2056403) (lf 2056403))) (node (node (lf 6107389979) (lf 981886982274367546) (lf 6107389979) (lf 6107389979)) (node (lf 101717040758936) (lf 9298077847537477845046) (lf 101717040758936) (lf 101717040758936)) (node (lf 9224371956382669815962) (lf 8560081960708442816524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099733975230) (lf 972880885416689712) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6641602578041397330052) (lf 1135033558861054054) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341879) (lf 8412679180088710447180) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563297027211302) (lf 1153049057485979662) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522869) (lf 1153035867104346182) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253511) (lf 3441009) (lf 1253511) (lf 1253511)) (node (lf 25841409253391) (lf 837768490630152238) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698504387) (lf 124805308383252) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 1153018271965249562) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 119855827861550) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 9297978767246163886132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 22817685524) (lf 1022424880169648188) (lf 22817685524) (lf 22817685524)) (node (lf 8523800631) (lf 1044949473497514064) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094669) (lf 1080976069681348684) (lf 10403094669) (lf 10403094669)) (node (lf 102816351084699) (lf 9298140897932261146678) (lf 102816351084699) (lf 102816351084699)) (node (lf 1040479) (lf 972859992413749262) (lf 1040479) (lf 1040479)) (node (lf 3178761) (lf 1153043562209460272) (lf 3178761) (lf 3178761))) (node (node (lf 1035920284480454790) (lf 1026915279751725100) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 175926021652528) (lf 9372026965513663807564) (lf 175926021652528) (lf 175926021652528)) (node (lf 7047258185) (lf 1153018271562596372) (lf 7047258185) (lf 7047258185)) (lf 3375425))) (node (node (node (lf 1812045835) (lf 3506553) (lf 1812045835) (lf 1812045835)) (node (lf 132503030833321) (lf 1135007169977434158) (lf 132503030833321) (lf 132503030833321)) (node (lf 13758980293) (lf 96767761670192) (lf 13758980293) (lf 13758980293)) (node (lf 141303419363505) (lf 792723705108496420) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876947) (lf 98964972617780) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 9371864822732938641460) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 122060287008862) (lf 122609976631495) (lf 122609976631495)) (node (lf 1040507) (lf 972880884611383332) (lf 1040507) (lf 1040507))) (node (node (lf 6375563287) (lf 138547391594574) (lf 6375563287) (lf 6375563287)) (node (lf 68723570810925) (lf 8855355991966666555450) (lf 68723570810925) (lf 68723570810925)) (node (lf 23623090256) (lf 6493992582353198022670) (lf 23623090256) (lf 23623090256)) (node (lf 3293461) (lf 999917876880851000) (lf 3293461) (lf 3293461))) (node (node (lf 12416524455) (lf 7896026213243641315372) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 1135033558256894030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 893003) (lf 846764700942696470) (lf 893003) (lf 893003)) (lf 3408207)))) (node (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 9298077842039919706156) (lf 12550758539) (lf 12550758539)) (node (lf 1035945575462789254) (lf 9298194960918998990938) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023323630321834) (lf 1153022669743390742) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758734477) (lf 9060335621) (lf 13758734477) (lf 13758734477)) (node (lf 12550856883) (lf 125351037091886) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434573) (lf 1044959919126413348) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 846777895753318456) (lf 811059) (lf 811059))) (node (node (lf 10805780631) (lf 1035927978913873974) (lf 10805780631) (lf 10805780631)) (node (lf 3825655861) (lf 9372080995515052818484) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844702937114) (lf 891800696545394700) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14093884496544365527102) (lf 1153035864956862502) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 55528894275619) (lf 1035953267547095140) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341879) (lf 9371972912422530613306) (lf 8523341879) (lf 8523341879)) (node (lf 134705543946405) (lf 7674701296663068655630) (lf 134705543946405) (lf 134705543946405)) (node (lf 3457325) (lf 1153030369009254462) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3506533) (lf 188423) (lf 188423)) (node (lf 130303739076749) (lf 8855419034664868462636) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564335817) (lf 1022407284762116108) (lf 14564335817) (lf 14564335817)) (node (lf 16980484325) (lf 792721505682587674) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956877) (lf 1144008871808172037) (lf 9731956877) (lf 9731956877)) (node (lf 11363464594523139899412) (lf 1135033558256893998) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1080978823225868432) (lf 846777893270290488) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9224480056518695862450) (lf 999903581619077182) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12550627475) (lf 1135009369605242938) (lf 12550627475) (lf 12550627475)) (node (lf 33539064487963) (lf 1026920777310126134) (lf 33539064487963) (lf 33539064487963)) (node (lf 2072781) (lf 1153024868095590412) (lf 2072781) (lf 2072781)) (node (lf 141304291885296) (lf 972881984928333872) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 8412526040113757855876) (lf 1144040758250029158) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139650796044470) (lf 9371909871923351961676) (lf 139650796044470) (lf 139650796044470)) (node (lf 9076870068535266394310) (lf 792721505279934484) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473719) (lf 8560289158177139441734) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253509) (lf 3539313) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 1026919677798285358) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388921925) (lf 1022424877485293588) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 1153022670011826202) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 126452763508782) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 7896044232040197341236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 140752723607612) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 1044957170078908510) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805747853) (lf 1144026463994478597) (lf 10805747853) (lf 10805747853)) (node (lf 9224218816401005428890) (lf 9371972910223507357750) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6376087631) (lf 1153006176531857422) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 7674692312553558081592) (lf 3293449) (lf 3293449))) (node (node (lf 1384489) (lf 6862999537914772619308) (lf 1384489) (lf 1384489)) (node (lf 13624713411) (lf 1080981565829988430) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404901) (lf 7674728321559367811092) (lf 132506789404901) (lf 132506789404901)) (lf 3522881))) (node (node (node (lf 11476770955) (lf 3375485) (lf 11476770955) (lf 11476770955)) (node (lf 1080961228892078224) (lf 963872580610506798) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 130306155323533) (lf 138001327063100) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419347121) (lf 118758262964260) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237015) (lf 1026919680013271092) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 1080962874132250676) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 1044959923018727518) (lf 135804653068439) (lf 135804653068439)) (node (lf 2089211) (lf 1153025969217847332) (lf 2089211) (lf 2089211))) (node (node (lf 4228046863) (lf 139646433083399) (lf 4228046863) (lf 4228046863)) (node (lf 139100906021045) (lf 981886979388588090) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 1153012773601722382) (lf 827491) (lf 827491)) (node (lf 3293463) (lf 972881985733640252) (lf 3293463) (lf 3293463))) (node (node (lf 15637749925) (lf 9297978762848117375020) (lf 15637749925) (lf 15637749925)) (node (lf 8412634141899923931268) (lf 1144052852273938510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909355) (lf 936836693490270230) (lf 909355) (lf 909355)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p32249 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c3f0886884c3195c36d81c70f4e09828a2c88f0f45450e0d18c96a24f449c028514180a2449c04c5137843244da89fc05d00c209ea89ec6610e6944ee32f85c0a27340643eb51378702092289ac56d1dc144ce42d883ca2631bfc38183c2a25f194c2d9475b90d61d6c028480190020142896c62b0afe0b6c16c819b06c6165c384912b907621cc442477990f61de2431c88310c61a8a3b8c87d0ee144a60288091224f1d943ac51258a8a151c2a48be2a24730142a68bec97b7153c2a98bda8f7b21cc3de486590e62194351476d90f61db240bc6d909c6205c2d9476590fa1d92890c3c3061d447e09580cd00e144760678070a2370fac26a5119900a135a400c75b10d620023c7c86b0f1d445e4d589ad00e144560b78244a2273f7c1e85111825a01c2854d0a91fc9443e26483e50831443618b830f01c60484087510b819e062c03684bc9fe30e047f85109854e0a9422a47cd8f9a1f8441251078dfe1b7c3318734a02f1bec1d590aa9037405c40d5105819a062a868d0d10e69205643988148ff720cc3fd510381a201c2880c7e10f991efe3df884790b6211a87fc65d014e099c12f488d911a1f0c38dc6f70e361a6c1a050fd905615d287dd01910fd43e644787c310360da480f50698df60e4c834501f8df60e5c09b8fe30686181480f50f7898e151428d50f58df604dc2a5851ea1e7034425f806f05093f8e1cb8fe28eab206c3aa88290aed43c635d861ea1df1c0c38a86ad06b143b6841861ea1d7220c415474f91021d3c874c82b0aed439e43f87f5911e1fd22dbc5810b6d439636986530e31438e20685b2a10b20c484250e1818602b286fc5e921bb080419c50db911e1f5a86cc37504ce0f5286bc49b0b921a2a3c0c87b0f011d763ae8050909b029c6da47f7909a220c3fb50d58b7617b2869c7550f3143463598358a19f193438c484f909e181a866c6610e65432e3708732a1931bd436a871ca1231c0c35e82a5054e424429b50c78e9e2202862c49f0cd941e637c863120f1430e2258fe4a17f191c85f50c184320e0485fc09f048d42f6447881aa10b1be428f851d0bfa421238fc6f70e3d42ee381821f02960d7a85cc6590e3d42de0aa8ee08e73198439c470d8dea18cc1ba82670e1a42d61ea90b39102220c3ec50b18aee42be80b87f4a15b041471650ab8dae1c72418c6f5111a22443aa874f10fe207485547518ea220c2855c51f215317dc383451181c6044a286c50d00da1442140c20304f509f6140806704f9142640d875510a619b2281c5090d62140a853c6f70e0e429683890a38dee1b4c329871aa1431cf439a509f83f207cc2d1509d8b1216340eb484b8eaa212c303509b8c0e21fc447884a90471d4441150998c62425e2ae86f70e0e21fc3aa881b111a403284ac8831039424e22c909188ae009a22ac45508a2009a847c719097712ec40e508d8d7e422e04583e701d6009a844c3830c8a090a843c2710cd5421634c8718a107162c2c68026a103221c3f8c85b0fe141fe335907d9102220c42a507b8c8e40fa83cc88d0eaa21fc38350778dee1c6a83ac5870c8640fa839c09f048941c682c888c8f5b029c6c647538ea61eb23d3c5b50f4e21164398844a0df084c12d506d841609a412d4335866a181a2dbc40d0b6d205e423885b102d41ae04f8248a0d30a441a050678c0a1252832c21305220d22831c1230219418626184e28e331bdc38c505f9036223c3f6505d825a0ce282dc81b20b3223c43f47a990b61ea282bc0b1015e006c032810ea0ab036c07e41d5809207523aec8510eb9414e1ee841a85bf00dc0f9819103750b5616a86ad05bd414602481f503a9037e07080df0d7d413e14c8358a09b0434374810ea0970a5c18850498d661af428044ef89ce13bc35f5047806a049403845bd8b1216f430f5045832206e40db86c505b1410e0c881b8a083012410b81d69daf3ae42148ec09d9740fc30f870102993b167628ecb08563b5a762c42f085a3b1281fc7030432187a81ec04903ee01c281dc4530c3d13de27d84f70d7d40e6025843700e140de77186671db140d676f872b1dc540ce6e5872b1b9140c674d872b1d3940be2c486ff0dbe1afa816c14f02a60b72815c87d0f19409e0f99026a05304a40c55027809206440ec47e790f61f9a3e2c7c511061e12812c7550e1f21fc38750238dea1f0c3e587550ea221fc411851f0bee1c3a810c3ad014e062280fc6a10a41407610c824902b60d7a80dc6fd0c7e1b0438a5019911e1f0a803d0070ae1405e447882889771d3c44844b5896a01a425d4fd99fb214da7fec57f0c5e3ff280ac31b07a5404e14c82dca023206c26283f50eaa201426a45a18b0e1682807c6e90d7d403637b8659089a1c6434c851aa0171d4c3ef5009826e0d22803cfdd1051061e0828186a00b18cc1bb8708a0072244800c8830f893ffe14583409ffb068c2cc4ffb864a0f4a7fcc49d0ae13fde1a285f90e113fd621e85ee9fe71bdc40d881d0eaa1d3c43f88910e0e17cc38c4ff184320d727f7c29f07893fb63038891066b220c4264333866a01ac1994feb8c621c227f4c6cf1fcf0c943784fe58df2131428d4fe38df204dc1a24fe184ce196c1d183d10e363f7e3eb8fdd911e22327edc63306ea1c327ecc4cf09a2009a7ebc6e30e7517a6032806b0509179e2f3806f0bd1) (ReplayFast.packedGroup 6 0x6fa871c2030bd54346226851aa15720843fc916b0a7e2cd2854c4d50fc6207a853c0e30219428653a8b690772145c1e28fa6a0db2d842d085a3204e0fe428b841b203941ae2da824d1eb1249e31890a6924b140c28084cd02191e361fa85948ba7174c5b08a75124e249420f8b410f1a029c0618da6924b24945a6506584260d2282cc2030bdd415e06180aea08b082c413501d9e4616c47de45d3924e174a081c10102061d243a6500d80564502804c6f522593ffe381901c8157011405548178b02205a7fbd16122193f8637a90a89fb31c047ec4fdb806e4112447c6f51fed220e37b8fe084c31604130487d8db2438a43dc6ff21a121ce2ae900c90e31bec804486b88e612da434c6ff20b1219e37d8ffe90c31604897485b8df243da42cc6f51fb52146328906c909f011c82b48418c8e41aa41dc6ff21410e9e1d3906490731bdc85543458df60d122cac57f0b2903d601680f48b6716042d941a7805e069a0d4c02f0351069601781a487ef00c41fb40958056025204bc02b012d02460158090812700ac049409980560262083c03f020d02a601e80a8839701040e541c9808207220e6c0410399103e021840e8823010c20844138086104a38ec6f70e3916d62c085b48f37220c3cd48079106201a419c88310711d86447876087b7223c1ed475f911e1d7a408c88f1081200e44788108f73223c3dc4783911e1e0a3b4c8510ed11fa64288802801321ac00447e590d61f923cbc86b0f2d1df6435877c8ee721ac3b947e190d61fa23e0c7e10f811ede3f087b68f431f843d047878fc21e1a40cc83310312036419880c8fe720cc3f9482790b6213a404c85b10b1063e439818e8fd721cc43847b390e61eca3f1c87310111f56439883a8fa71f543f547af904e1f4a3c9c8270f5d1e4641387908e9721f43a5474990f61d223c5c87b0f251a8e43486a28f13219c351476190c21a8a1edc7e307b5063e3c5818e8ebf1e240c740518ec201423acc75f00a11d5e3ac80508e9b1d5c02840098e9a00223a5c74b001145ce1fa862d08da023c124819b0b3120764488883103a148a85cc6f721710d0637d834086931bec1a443438df60d0a1a3c6fb068d1c1e37a87069fd71bd47f547218dee1c8228fc6f90a3d148e37c85228a371be428d451d8df21472290c6f90a41165e2bf85968b3315fc2cc5171809645d28b3c04522e545962c59166a0c7011c831513d8dfe44f2870c04521c144ee2c4913aa183191c860510f8096443a7f8c7031fe11ce637f8738a19b1bfc86650cb8dfe432a826c0472099427e0f981d4a13b161c84f5055806a4152829c04b20a5422610c90888a23011c288504f8e06413a821c1f32085075e02481d683b301240ec41dd8092077220ec04b0839108602584208837012c20d44198096106220fc04b083d1cde37f87368e6b1bfc39a47338dfe1cca39dc6ff0e753f5e37f8fd683b701240ed41b9806e06e21b0c70306c114de3808536833316340cc43e98b160fa2058c0450161171e2c485c6821f011c0874113808e044a088c047022102be02280ae815b011405640a18066028207ec03501f90436023810c8b47161c2d145a78b0e169a2e2c5890b89170e2c485c28b8316242e045bf8b1216fa0dbc037036d06fe01b81be837700dc0dd41bd806e06f21ffc03907fd0ff601c83fc880700e4201440180721002202c03908090d66381835886b71c0c1ad435d8e060d721afc70306bd401637a90048b4b161c2d245a98b0e16a238ac6fd0e293d2e02291769e4b1bd48b84d31806e45923fbc0492139174e0888b61169a29d43fb841f16821e3420680671e96076c2e98f1a8fef1e340338d310bde3d62303c7f70c0d34c60338f24924b10345a0492184520894698478d94ea2d345b0841f168202bc053840d1b4d1d263a480088ba72d842e68b5b0ba62d340f780b30b62094c0e2918523161e340808e068f1b249449080510eb221f43c69188a317030420f8da6a31324841338325034a27f456a81b51d01461620f8f709e4b076c2f7918514ea3c941298db701823b8a8c2c5ef230902ae0558085010e187a8c3c05101ea1dc43ac518586423df28c1d18304da09c44ed51839586099c5285181883a162c1f286bea2ff1afc076808ca2fb186410f821d0d7e45ee26584cd004d023630c8617011a420a8bcc0230036116a8bbc0c522e545d61f1841aa2e7021c05651718df21bec5cb516f8c5e068c116516d8096140a8b5c449093a12528b4c219070205441235167886a10ec1f4516580b2005c0dd51639d7235a42438ebaa2c3011c0248316a04b1bd481250eb9fba20da869c5810cae1b6c869488d84260ebc4464881a1d62202869c1c70b69223632d86f511191f0e86987c28e1f18ac37a870ea2bf18ac384c6f50e11457610c8244a2b71ed43cfc85b0f3d436e2268fe48f4700d401b8c5d192e0ad465e43cf879e436c3d14fdf9fbe0f4a8acc21320d11c2e37a870a9fff084c7ff51578cbe1a3282cc3bb22792236384905911191fe642d87f8a2ab0e8c1cc88caa2a714a40a65025a04a1f0a8a8c88b20160f42852c6f5214a1c22274c4e90d7d453e14582b88f7f1efc8a35137806600dc89b514d85320df416e483d857220f442d87b4a297083c1b39068a29320ec439879ca28f0a2418d82ec8fbf185434847a78fbe)) (q (ReplayFast.packedGroup 6 0x1b0c38a527186320c42937c2a103ad21c61d6821310e149b62fc8708a4d71b1435f5269826e0d1a933d247026e436c5c25265826e2dda931c1a3057148f61dd829f0dc648f439a526195e6488c57f525f87ea166292ec1b505b943c6878856ca4b706d47ff525986fa413a92bcaf3093a2bfa92ac37d2465494e22a907aa4a30a648be904ea1e30aac8789248a02b0dcc80a50e7a1ce488a927d1750e160dcc57950f1873a15048788aa321b6208c44488590e0e1c2c4ec862b06c60dcc10c8841157206d453050f182621c0c386912d21b63f945158447070208643238ff106be1cc4878524d889a197424c524b86421bc2604c8590e0e28dc3159075181149268969247898a14728d3c6c5234d491638390710e39490e8be835ea4831b142d0523f8c02146a91ec61506c205741ac4261814e098291dc10509c94876148921ca47304740865237836a168a91ac15906bd48ce14c835aa08b19748225231843e0d72917c5c90b8148b6226844b175d48ae1d48291026e0d2430290f4a4531fac378425f814e197412f522782261444072835aa44b01bc0358516a447029c32e916aa443041436e921f8986139290ec28915c9486e30e8246a4331134053865d0929484e14883428d471edc35150ed83ee076a2e9c6a50d5a1cd430a83588557174c155414b829605241aa90eca11b1ca4392908d207d0aae1559213166a478429e8b54a42f04ac28b921580d2062a909c53f0555484613383d0a41f416c28f520d82520cda905c57524131d4443b520780ca12fa902c29905b1480e2b29201874a42e28d0c381234147fe08f810ca3fb155c7fc51fb8ee21d5a8fcc1b50c8616a28fbc0650a2d47d63188db721850aae3a382aaa3e717dc38351f186ce083c1a251ef8daa46668cc871ca3db08641ac51eb85321afa8f4d0390e15200640084aea3cf208c44b871ca3cb22448638706a3c718ac38351e1a25a430a8efc0850161477610c904ea28306b41214819898a3fca155c2ab0ba6206429d9140a3a71b545a0d1d30ae90aae5aa82ab103247645b48b41089a19642e984c50a36208c44b86cb0e31476e1f083fca3b31b7c3318732a39f17242df4ff39fc23fcc28d8891239d475e1928ea0a3ab0e9438e51d3905620a48638fdd0e0e17cc38c51d19fba146c8e7c5fd0e3147361fa862d0986135440588052266200c2ca84e3213b172420385be95ab208c28e45c58b7e1714304909d15aa075240ccb4110322da42a1865923971b2c8cc8718a38b41c4384519b901a222256ac1910b45206640c8567233647145b386c315aa14348e4c333064a3de28e2c8190a862d048df853b1669466e40c856705562d048cd8b670a722cd425a849d0a1a3f228dfd175093a1d3a8cdc6f50ace2d3436785430a1a130c67d8525205e0a1c4329193905a15d28c5d0fb068540e68cb888896c318b426183f509aa119c3f8880a93fb0c940538d94924b198c36f85c70b7e07e42f840d382b6034a426ced91da2121c6ba48198ada464c2b4481783f207521fdc8890e0d0aae2e982ab12490ab61c283c0855721345a682ab16ce0ab45b08b41081a143449183fb1f7a46fc8c54813893a0fd47d542ab909a0ab42a182ab16812046408886c87f701bc03680692072110c7de42ab96c22d3420686550d9a1bd42c084c3238a143427188170c4218c4319918b102620642e48b3513fa0fec2d290c710c621dc0da86f10e160aac56a484d909a2da48cd8b60909b0ab4034884ca38f172437651c58986138c38390c71025470e32083fb0b41470618c82d6a37f10c48cac63f232942a61fa90a8a37b431c43751bb82420432156c2ad0ba624928dcc12d0a2d450659a8b41096a12747e642ad8a860ab48a08b6916c2439444987eb0da646de18c86f0a36b173437751a184320d7a8a0d141234146ce10285eea1fb3f8487e5141855a0c645b086cd0a86450437887eb103d46c61be835ea35f3f8443786f0a35b080419851ab810602c28d4c5cd0f1b18b43c650a9a152430a8d3c1b505ad469682d8708a34718cc38442ad855a46865a68b611682107c206850d1f793f8684a90c71fc1467e1fa919d89861352156cb61055a01944268b692337174c8729199912e465e3a88574a32b1b042d0484d8ba6464c53a80af109a2d028c9c5d3225a45028c8c08321c1463e04180aca31b112c42d518b96c22d6c2f385cd1fa546262ca918589aa45de406883ea2eb18c438342ad8ba60ab2836c63120da36de82d87069aff031405742ad855a29d45b084bd1682019c06280a703b617bc6bf8db71b6a16c46d88da7215713b428a50a18ea215c2836c4c720d7112c28d42ad855a174e2aa8b40855b174c8508925055a2d9c5b08a750cae42aa492ca751682029c6da80af01823b82156c6f516c21b3485085d314ea195c2c082ad16b6179c31585cd1faa159c5a08b55014e11346db8707015e221c061884720d6209a156d0a10ba60ab43708a750e663f3430486131682029c24e8db5166a02bc05f848120a6145c49242ad8dea2d8436690a10ba616042b38b4116aa41b43628ad50a2e131486d8f79103e1f8c43282ad09ad41b62e990a11682159c5aa870516c21b3486d881f0a821fac32086ed0b9241b2855d1411682029c85551418ace2d0486d8b54a25f436c896d0bd221b20a42ba50f783f6) (ReplayFast.packedGroup 6 0x108c02684b71d76109c2158eb91d6e0f741fe404da5ee3adc26e81231bf2049c6e280d7025a3a84026804f084602fc75d8427085e3ae476083dd20a610042dd858f0b3a3a2473e82e5031a0ad408381a90f221dfa05fd2f71d6e04b4091806500d6108c238847b097a4bd476b84f307ba414c20080bf0cbe170497c819700ae017c03586ad0b4607541518297004e086c0db52f9832e0c440ea52f780ca108c216842b1d823aec25e92f58d063b0a054c075015119c60c08df8817f108c6408c83097a12dc31d861f0ce2197c20d8ed680f701ec05f80ac8e373f7480c871aa5e71aec3578312a5e31bec97888270f92225438d52f18d2e1a7c801d07720060d02977c21923420e0414c82a5048e0924976c1fb037541fe83f8706a5d70b74974c1fd03714b9e144831b05714b960669028a5c31c0c3e287030dfa4b84971cae706ce27ba970c7030dfa4b7e1b88365141d4b762648504a5b71354403886ea5b31b3c2a284e293b30da44ec52d786ea281a96ac5f320ed4b4e36886cf169d4b4637892cf8ec221b23cdc79b07a14b368958594a5971a6c1a04dcf805a00c40178dcea593078c0e652c7824a0b72898c0c3226202aa962c2f902214b0e033806506714b0617c8121066d4afe8bd8504a57b01b419b52bb8fd6224a95cc18d03494a8e11c81b89803030c13d49d986ce28e23e2c37506d20dcc4ef4573875a084c81087c506890bae600853d05d614ec294857313b22f545fd924f8cb2127490fc3a52403401c38f49d9a4022244863924e8ae70a648d09201112a22443fc90c7243e21644ec42eb980214ec29e857305d630e45eb92a30ea215dc95bc49d17f949c610c927125494a9e381829f201d49e610c835c93b328ac95389d8a4e31ab41af428d89861d820cec28d033a0afa900c3b924022a8a933c39d1d85487e95b8bfaa1ff047c0884f67818202ba600c56d0ae715cc29e8c00981305cc6b44c018ae61c0c1758997133214fc1c28bc518121c44391872b0aea20b440a87eb24e230049578be9096a0a7c14c849d05560ccc1ce83211ecd302617585730a7e2f141c2901b1562305c31683f517d21274224922324f2119a3cdc79b0fb115ce3a3857297970e745e54787874243fa2b9c7870a76159c2938529247a0aac6048bfb18222f5408286dd093a487c9338572981348f4155839d181249940b48ec298131cc460490e7820a1b749294c0997be2eec60490e715554ade5ea922315854ad624e8bbaa4e31b3c261923b24e21392959c29f062149c615586f101fe0a7c93852798fea1fb23c3c2eb18461e1c93c872b25663004155839d020a4ad47f89255147e2c2c42c90b320294ad60aa85111bf149e6600923d05560e740829279256e4ad451f52b784320e041af8299054e2c2c08983731c5149e60aa85111c0d494e93c921e8f0f0bac6118be90f0e1cac92982ab25670a7c94d8ab1254228fa929c2eb0dc22fa43c3872b0e4e4adc42c8a3f24a63fc494d883502aa1ab435e900b25654ade1ce82eb17d21e1c395872711121d4492992b58e1a2ac23c3d23d05562ac41ce80a70e1a28fc95a878717894ad61c08219218221040fd8283019a030c6ba52b38e060e7480a8c8123d62c2a958d2ad0e2643c2951c8892546309429d917517ad494e1758567132e266451f8be90aee3fc494d849d027e1aec152925317894ab614f83bb251e4a42932c35b06ba1acc30a8734a1e30a7c1dd835a85d743c4175853f225a4992955c62d24bd4aa63b48774a53f0a2c1b28342a4c30194141522d889611b2175c2eb0a3215b2858c6cb0e392f2e08286dd253d0bae87882eb053e0eec1c2835b02624922175d0f105d614fc9168fe48f0f488c24e90b085d70aac8788821103e1fe43de8787026214fc1c28bcb0e560d7492a835b1fe2087c199828704fa0e7405892ad24c20c6c7948d8f04a605cc1754bcb870a406c40f87b310420aac37c922d17961c5435686c323420d7c10f80b1070a20843fc92a9255a3674930837114564a9e9118a1c9797183c310864506be0a1c14c92ab0ff2498418d8bcb17de4a9c5154bcb8ff2488c5e58a1d0afe41123c3d0f10a7e1e1c15552afa2fa0d623c3c8250f0e0e740c492ad014e47845d752a9870a406c40f87b310421fe495487150d5a1b0c8d092ad014e49845f78a2b06360a2495352ada3c22a52954c81f0f6620843fc860f0c8a0d7c14382992556029c9308bef255228aa955cab913b22984954c31b254f0dc493152a58c8a0e0c38a52a3874a4a6293dc0e3021d43c6878912d24f549e62ba9267900620a2878d0f1225a499a878d2a321e20e941d08ac4a1e344b487892a3248e04c414f91a124f218cc3869289158949e693c8a52a54743c414f83bb249204c41b086150e8e4a42950c3a10e1943c628c90f0a53f0c6c14482eea53b0e84105825ea53708641c08358a533225c444871f0be61c1a94bc137072e223a94ac2131fc54a4e5c2849d16ed4a4637183bb0e694a3e30a8360911f0da4447528d8c8a1c52945c29f0d7d4a263659244a4eb20944119101112e49d2932c4c52186499428e52878d86404a942c4430be14a0e0d18596a5030edc41c527f8c0a0d2293ec137248d49ee86d8bfaa4eb0ec438f871d0bfe1a6c1a443b9877249d293cc4c50d963fca93bc36d10cd49d632d871ea4e7))) (q (q (ReplayFast.packedGroup 6 0x4efe1659396a74b199c9d253bd825a10d428b53bb80da01bc19c53b9808e038c84153b79626173458b53b58b0e162410285ed00da0ce29cbc5870b1a4e5a663d0190f61310e6638cc508ca310a9d9c59319094ec609086af0d7216242c5841b0a0d4ebe22185eca75b1cac3a253ab864a2bc29d4c5870b1a07fc0dd51898c5a0fd48c453a78b0e162c20053a584a609d29d1c31907a11efe36d839b21a6071c3df53a184ee08143464c61993e318415a8ccca73f0e5c640539d819612da9cdc1d706254e663c5874ca72f07f40dd539598f631bc15a8c56a72707d40eb4343904a44041a153918e7a43329c7c4410d0e4e3606884bca71705140a08026a27344e41ea53898c9a4e1e3659076a46f1b1491b50d5886e43529c2c6430b4143560fc90d4a7070f742005381824613d421a8512a09b4bec0864305a09a0c140865055823a41529bfc191036d4b6626392d88b8b1acc35685a107ba1712152c2a5043a0d6240bc5c7102e16fa9bec5a903fe16829bdc4a509462a2a9bcc64107f216a29bbc647049134f669e8ef9044e3ce29bac0c901a212029b9c0c1231d1a0634086790c3d424635e9090a6e3187410e821f1fb120e61cf883906424dbe9148892a6db0eec7eb536b840a04a419c53698dae41da97fd2ff10d94d9e39e932ca6cb00840dd53118c56173498853638c724d861bf9272a6bf21b437846958daa131c7f946938d2a1824349487d8b0221f29aec31f1ef14d6e08f810ea6b31c1c82d90d0a6af1d54868535590b241f484353538d9e4d4638391bda37a1bb23a7c4a30c4a1d3c383534f8ace1cea9a6c1051c054d2e0908110a693221c4048668a12314dc22c9090a68f132428053458c86091a9a1c5d50dd94a2e381928aa683224c3f586eca67f1cf438a530d8c5e0c940d1930ca67b07ec13d533b90661bb299cc6ed102216ca99bc54b0ae94cd637793338fd6215a8a7c325229d4cc614f8358a10f18a4843532f8bbe197c345532d8cc2432a995d2bb20ed1a8e97382890d454ca689988208fe71fcc41f532783fe06fa992c43d08094c8e1448760a6434694868531f86420e4c8a5931da2720f4298dc6ff0dc64c6614b86bea62f083c1a053158dce1afa989c205066d4c4644a889322661fac2cb86ef2383066c8e05301a6022252987c5d5261b165c41986eea61717542ca4833906621ba984c0cf03154c1e7ee9076a60b0a7407c82d8a607092c12381ad0436009a980c8090cd54bfe7ee8718a5fb0db438452378c8648da928c70324a14bee07380e50d7d4bd6304861309014986152821d06bd485632185a2a0e70b2c07e4a298c6e17b23c9c6c50b511d66331873a84eb1d643c9827483970e8c1ca839b165902565148ee10aaa072c136809520e5407603792bc839728a433281cb08ba129480e8ed9095a3a7280ec06900de0a0c74e44ad81a212fa0e5ca29012a199425681ca9d0340747e944ad9d3a032476e828300de01ac28741cb945219940e584ad1d3a4be476c41cb945202543329215039635d40bd81811c96381c071810f0f1f01ac93041cb945234a40618665050608040fa81fb0406077c13e8223145202643b38ee31d023a44754878f0f2e06340e5521594523a72839c55115353b46095818a945328a405f91d90cca3b440348067019a17bc7aa8fd30cce3f22768ca29017e47642558665031640a40b4806b0bde0a0c7e98f550cce3e441e68f749453025428642738256485413948b1886e107a255c06d031509ce0958514817f19948854095812a02fc138826d04ca432c30a860904e64bd44e8427382d2059c12341a7a0321f5c1e94095817e432c30a8609012a069c138826d04ca3b6481b84a3094a07fc4e890731515069e04a80bf23b2199481b8edd088617ba04ac0bf04e209cc1368665096a117477081a7097a03140658d751a5201d404a87630eda155405441a7887e3b7205fc665017e4be497d40bf8cca02fc0d380b3095a0a0c2558ed8834f02fc97a8665034e12942e88ed8834f02fc8ec90cb0c2a182437081a70e6d17460668283095701ac0c541a78cca09f40d380cd02d2059c14181fb0491069e332827d04463b8476c84ab1dba174414181df0402080c0fd81f51d523b8c7408e91031a01040d3811b1b9605b4324c16b0491069e01782230eae40348158d29034e027c2e58bac8ba3137406480c31a5235d40158099007a1d9c3b187e10eda02a40bd81811c96381c0ac80e309ea372c8318ed105f20c1c2098ea91d22070c08d875a8397069c0d285cb0636072a05fd1d92196192430a86090dc21cdc7a88e9d094612b425284ab1eaa059c69c816902c605541238dd7017e045c08d8e171e620be41de906301ca0d7a05fc5d102d2058c0aa8f3d1bae395c1b880d900ee02fc07a45d1945222c4509900d0a7e1744516907f8c4a41fa97dd10b1d394be606884bd25ef01bc14152f58cca15542518ee122163f32829d01521663b5e3128eb986e61c2275bc2e1020a43fc71c447f90121f7223ac60d0c3a090a18ac47508fe187a186c3150d660c32074c0e90d7d1e4606280ac8ce319c475f477f832a06ea2cdc59b03751dde07a800301210bd618082f50d7d0c1618286be809b3af402684230a2d11ee23c83fc809b013475e44718f221dda05fd2a901250136026850c809f019425b404d80ca) (ReplayFast.packedGroup 6 0x513a921c70324854abe38192ae82971c0c0a54fed8dee3fb28f2c62523c90206092808090731b2c41c523b8a8e4c828f7c54f23dd1b7636e923aa2fb1c0c8be518180964602a16c36528ad49ce1c39272a8231894a1853e18c4a50b238dc3670e3509660f38258a62b1fdc98a474f8aaa1d3a7edc1f31fb54e863319462a23b011c88e52b982364f82935c58724d5488e0f092b8a36b18f49d042eb8a860baa2c2c6cd2369160e2aa922287b7160c1ed418f8b0a063a3afc5850ebd4fee0ff94108b3707fc2cd53ef83fa4fba9f5c11d27f54e0e21e93eaa617188c9854afd8c162bf2839c12520e521f632a887ca65f18dc9975271870649c2054c0b501514a8e0fd92a2a58b048496248618da6218241dc66110750e9e37d83a690d31b8c434443188624e0aa33c43b274d1d6636f8758a3f31b148fc5465886645c284fc191213d410e01b9042a8c71b7c40b54618bbe1d127f6c5811fda428aa2fc36504da515aa2ec37304da454476b536987764cc28f2d1e526d1510614e9440a2131154884813f06bd1f2e3e588230a41516e19086eea8b31cf480d5457872a4c749f252198abe48629bcd10111161c2a8e1d019068117962f291c2a4e71b140da884126f2086c10b8027053a03e416e4389871249caa2ad4090b7d514e2f985f92005514637385c68933098c3028498a223080488847bb90c61eec176544fa34209eaa08c43d282149060db924103715136037806904f5512e062918ea89308043c78336a88f18f434754458c12185412154438116022430f54418536009aa1fc02503710f761ee847aa87b18ec30f41498292009a88ec11f223950ee370913ca3d71c0c8f5531f86ce4c7aa1cd1a1207e50de0a1813f210550d62248466a8671bc434c84d4a86309c442c942fa0fa19b2a16c26d0cd550ae44391330b3150a625180a71b59509e6d78fc5090e3ee2a12c65f0b7d508e27e810ea843048417c810ca83b008c20c40e981d603a2a0bc0752839096612c9416a83f01ac033818aa83b02d4049541b846a187aa0cc6650969505e2d881cca82b13c428650ab886a04ac855512780ee02ec8939404849704ac28b42418482183c12554138886145a98ac02103aa075c1519314a82316742f6540f825a0cdaa06c0c101594e160db93850375502e21b8418a4d70a5c935540987ba10c41fe54078876143aa02c0bb08ca024aa01c0770125500609580c103154ffe0c08d82a7fb4bec087430b86060c2c35f53fb81b6043a179c2fb05e61afa9fcc6e30e6d4fde1028338a7eb003400a8070a7e7002c009807085870b3416186be8eef1d943bb53f180ca01a428b53ef858606ea167c2050bd9020607e82c5059e1afa03fc07f0102187a9f4c4f127d14fb621f812309e2143a9f5c59d07fd4dfe0f9937ea7d3048c93d53e7887e12fa9f2c365072a219a38dc399041e1c6a9f1c3e108054f8606c82b501e94f76032806d097a18ec25b53db824613c408753c580d2019c200802503754e7e27c80e7021d418e0719062a70308140fe85a288f710e423d4c898d861b040dd40838106420a57ec61915f9321e023804925e5316e262935698af316464a8cbd056e316a57ec2492792091a3f3c76f0fce103a003c6450d520e3438a86190b0e162c111853f0806001c9cf8c8515fa05ac6434afd871a4e7c63e80070c8a1aa429f871518ae322457e82a9056e0acc637939718f532262c3858b0806321430c822302b6321e1238c3d190e322434484ad087e322a643c4650176026257ed39f0b0e1914354838d0e2a18642c48afd191e4f3c12181ff0bda110c6454afda73e0e340b8809b0c8a18649e686b90d76322c57e80ed210631c602d80570a2d2bf628686bb0b121634354804702464e0427890830a2e321c646810b00de10fc19b81d919120b6463884850b622bf29dcc1fd25814e7e32286a9071a186435d816702c6092412393c9019a40a416c40078c8a1aa41c6853f0c324f3438a85870b12088c38287670ed61dcc3d793c527ba092412381fb279e4f24003815527b5001e15493dd0b0e162c20186bb0d5231f46428c3d18d6323c1bc8159085a315c16c93b90106313c05a939f000e322c232812d0a2e10fc644539f822e3194960939ea7734f8407a8117277231929f0c0d501ae420c0238c64a7bb056c0b38c6aa78b1d9c3b98645071a1c149ee8167013605ac63e8c5701b24f1463d93df8566046c07a53c5826218649e693df272e4f1412153df98ae036463e876b0f5e1d9c3b986bb0d52088c15482dd03660de407a833d022e32049608c64a7bb4f740988645071a18641238c3d27b74b949ed53dd826219141c68619011e092412393c927b60b2c9728170a7b7191430c838d048e09249e486a90e2a07ec35d91a1279a0b64982816301f631ec63e83c719020fdc04680c305061f9639e83c287ef016c28b8c8a800f02643b387730fca03d40008007201a17641fb53d9887e12b29ebc12d27ab10fc28b53d3901220829e8c5870b122c442e78b12a78b1ae435d82010672015c09080ed210533d69e28ced085633d295cc2b725714f3e34285e6a79b00dc0198248a79701dc04853c98b0e163497653c7824e145a62cd3c718ba0ac462c53c785660ad464b52c786664b1c19b53c5885e10b467453c38eb61d5c3b387778ee21dda9e0c0c30505)) (q (ReplayFast.packedGroup 6 0xcdc034805501a24814ada82ab04324f349b483df0e564df4a75832515950f7e10c93cd26d20a941ac83df004e06ec2dc903f29621c9ca7583c7064a458c566537d82621bfc395835329d6423419281af15a6533c56843df84324f341528359004e06ec2dc83df26f956d63a3838d04324da4322815b0492091c0fd878f066e04fc086919102aa0c84ad9d4eb073a1cac75055b18986135aad7c297234d56b63068536ab57042c26680ecab5354d4abfd57f09a9569e2e68bd2ab0f0fd426a5211956a561c90855a587364842ad1c5df246d55f643f90bd2af95686374917cab3f0f1494d559d82424372acdc29f2a0b18f410c83812a0a4682a72d4e51765566691b86852701565ea0485a0ab2b28841338a98ab2729845d9559184ce2ad2ac7d05b23c55636849958b8c2e1afa849c29b2125469e1c391a6ab13510435f47638e921d8aac3c3a1156956161ce8b58a3630a648d85583885e1d6aac0c5c90f1955fe2e483eb0b4155f65308b88aaf704c4a725579878a539aabbd0fb10b155d6224882688e311c407a5573932e26645859523182d55c632e8826aadf04c48f8556d8092012c2e3556baaa22362ab4c26d07a9538632594e0aacf0cec1de5563aac622143854a618abe436a4f6ca6104ce27b2ab2ca3f04ce2ac2ab1c6d1245155860a3947aaabf0e8412f555d83220c4aaadc19103ad55665c8913326154d1e3709346aaaf0eeca734937926e2b849398b90aaab0e844ea55538c4a1c1aaa8c6430b49553e06c80f4aa9b00b401884d8aa97173c36686eeaa9319042d2528f853e0eec947936caa8f0eeca53554596424c2c5935269a03249a23e6c7cd253d550e24f9434aa8303bc26b553f872a084c1a245e58d8a1792909c39324251fce3f9922c8f1313544068788aa7b132435f553b82620e5c1a25539a17a406480f5381870e1b148fc9237036a40ec8d39381087a090404e9046aa6f0a8c013514f841e0d94116915b229d48be327922ea6170fd498555358d9e1bb2a99c6290346175498785970d3620f2a98c3f5261645dc26c522f893e19a27fac29723f248dca8b91a727021b9c7fa48518ca21ea44048851245e421aa97c64b0b9e5282a96c7a91012096c335922f838248baa95c21304da4c741a055298b021b34a4f547d853651f2a93c6630dbe1702a92c6fb103e209443291010c060d22a91d2732a2d548676f8d7303023812a3ec21728f9547e306861d049153562c3864323f25354a8a531f84e24c7aa8ec03700660902a8dc3f5290a20cc985551983821702a89c7932a26168aa8bd1f9246e49ac1f09512aa2b47e491b9513887a0ff2a88c0230299543e0ac82d8aa1b0d9c520525d872e0e84543503b8d8a4972660c63b20751e9e66087a6aa1704849fb55098dca44ea7f7cff11fde4682a83c0a70abe364aa82c15b048d540e035806504f55406224846ca9ff032405054fd82ae0922a7dce9b1c7e05dc6f954f9840209eaa7bc1ad049135ae6b581811bf553d670081811add53ce6b38df703023ac2a78c0e3284153be1ef845aa9db05c47208ea5013a026c0bd80ad1ac953ae7528df5030235926a5cdb91b9206046a554e99a4a34140c08d0ca9cf0dec8ee54e5898a157c2268522a18b193c86245b58642071c2da54e380ce019419b54e18b9e19aaa4ec3212939537e9b8909106bd53761b883251e4d536e61685cd18651eee2c086db038e1eea290c4c50a4145ce89987f122e54c3e311930e8a43112c29054d98f7221b2a6bd421021a03ec16c54d587be187aa69c201066d534621d84008d4732ec0cd86a2a99f188c2ea84c507ea112c2ca93290a415336328866aa95306c40135497a92e52a41fe54cb87be0ff2a64c3c506b5531e36786f0a97317240cd85a2a95b52e4a568a52a98b012c20b8026a98707dc0eb54c1881a3ee2a5fc5cb186d52f6091810ea977080c14254b984e2099c56254b79d460f2c74c54b58b9e30aaa59c32506422b622e2c4c50a4116e635e86b30b8a1674a5985b907c641d2a59c8170c260fa2a58d4090b4210dc9be54af87ce134aa56c26d13b94df69be85ef0b4152ae2898123025a0c32a54d49700de10f40db85a2a94f4cc430a8fd6a9470e74a5145b58d9a192c2e785b5294b204437754a3874229daa50d0872666516aa4fc6f9098a218aa4ec32515ad526e19b82daa9334dc48488360a92f16a49be81b6a1930e942b190c8a92b0e942b0871ca927212c4295141842e4502a48c5c90cd54c061369300a91f46ac058808506bd4b169628111023a0b62a46c5d527c1522e229863b029552261328692a90f18ac2cb54858baa516a849c6bd053a424c29b53e18ca24f82a2dc6d128b541ee229907aa90700dc030803500be0cdc16a54818896483c8f1547fa58e0b5aa3ec1ad033151ee14c91a0a8f318f4a3bc219048551d693091a1037151ce31c883b0d4a1c52a38c2050be14c06326862327121754980546f86e2099c105916ea8db4a4430a9368a8d70da4109915f21f641a2869c5cd21a551a61b4870910fe40641cc86d720d217fc8e251c390fe17fc8e1546384324cc2a2bc70920e24a02a27c29f06bd4bb6323937725da091a99ad3350cd543be322821921dd1e861bb820b04d240148b787a1111547168e29076a62f0a2c1b59316a8630c7c36886ee820700fc0815321853e) (q (ReplayFast.packedGroup 6 0x19141c684a522621a8c65d90870d823fd49688a5d06ca0c9459452d1894a189c7edcfdb1ebd421e2529087250f20bc2bd50878c4e20245578f5f84da3d7a65dd30b0baa32ec899869910ea1bb2351d1310e8e421c8d986a323bb0c941908ad0a10f12942bd882f105a44cc3f5930b24962d427c7c32528bd19be09b8520855f1d1c157866f1f1e2ddc5b88a03098a4cdc417882d10121f8c26a83eb23ba421c3278b6ca3bb17242ea919516e53e3e157866f1f1e44c45ca4ff7893a151c7a04f8f855e19bc31384a5226228241388f8f1fb721743a8857a9f1f19b43288a809e831d54861466f8e8e0e1433786e326d243c41dd827d0c1e186410e821f0262529c2a18f8f1fb63d041754fdb853e458409f83851fb53d069248a1717822a3c13885d507423cfc7a08e970256504a7c7c543053e458409f8131070a3e3c7edc6c125162cd49578159004e3fdc1f085a91fb60c64a8a4f8f8a860bac31384a50ae220bc4159133101242549858521155e28f41338f5f8ca219b259ac039006e16a2337c7470cde3d7c360863f23ba2cd47c78bc4a3bb18fc36091dd142e2cc4138832122361f6c90ec39d07ad47761c2863f0d8213147c7917706320c94565829905b203bc26b87e32b9545de31f86c12b793e3e19095bc9ebf3d7c59a8bc5197f1b441908cbe9ebf3d7c50b8b3117821754a508651151d3d7e1c284c51ebe0c641928321159627cc59986c30532481431485d505ae03bc0cd84d722ee165a7afc4c5070a3d7c4f98b330c521754379887510de44cc40385972506135c0cd8acb01de4a1a7afc6d1197f1bc443b89178ea24cda48ac3712a650f7e2c383de8f4f52a4a89466f8e8e19bc360863f22621e9c5aa832122361f6c1ce956507ad1e9e3a383850cde1b0489886a306320c941908ad113f2245448b8299240a09c40ac816323624954392827d22fa143474c46a38e8e18fc360911b2b8119be1c291310cde2d5451f8c170da20c8431a83f50de221d44379133100e497c26d819b034603bc9438b0a8cdf129433783210d4519be31389f916a209c498585d50faa215c33746a3894a189c368951b0de228f443a8271101219b43288aae87bf47ac14c84cb2486544c0a181b122f50abe3a386ff0c8a0e341ef87a7055e1b8c3518b7716e2131499b882d197e2dcc360951722360c9456d4cbf8baa188cae346a3855e1b8c3a383df0f4e0e3432286ff0d46545c65f832522622b8265fc7470d82446c41693a116532ca47af46a3855e1d1c1ef87a7071a001cadd8cbf06320c943518b9115c21b0c14b931b05b213040779530997f0abc3a383df0f4e0e3400384a51ebe2ca4361931b09821a8c5c88cbb87ea46149854b29a5864eecada84bf1f1d1a8eaac9336855f1d1c1ef87a7071a19145948b7716e22c8437c84c50da20c84378886f100e135c26a83eb055e2dcc36091b30b520ccc3518ada855f03bc2bf930f293e066c14382af2b7d2ca63a383df0f4e0e34aa291b3066656dc65f8cbb1ebe12945ca8b29243a131436892d08f4f1d1c1c6864504324da438891dd27b24bbc3d3911b06661f6ca248ff107220f4aa24c1551d3d4f6618c832506424f6456552ef84324da4a24947b25de0ccc0b38e9ea89308649b4815502b60564123944906663a7a8eec747071a08649b491dd0556533e36883210de24f9e43c900b23ef0e741e951dd8e8e1c441c6821926d2191425291dd0f4e0ccc7af8325064253b27afcf611ebe4f9c21f91f6a3bb129410c9369299e477418c832506422b449ecd47b02b248128eec21926d2477410c936902b60564123944906663d849ec8f5ea89308649b494492409533e10c936929aa0c641928321299e51ecadc8ad2a99f04c40ac94cf240a2b4aa6ac4a504324da4ad9813123bb51ec9778333013a3d849f38f5e95cb030405547a784321bfc8ee872929a90f7e3a3838d0c8a1c1437f83df0f4e1b8cae286c12a2e2b945b895cd15b52b9611195c9172a2b94ae6c3252b79572e4169336ab931294ae087e322360c941958ae106f215ec26287cf1056135c3b9909501ea036429055c5ab8a2ddc5b88b73098a175431193372b8f20bc41691330fc61fac2cb84d70de6066c15a80ef06320b5456d55c5ab7612942bd9559905e5564262882b212a570e2a5906aab831294416857aab7f2b6c36182dc8f4f0f7c3d38746ab7b152ca8ad11b23251e9eade86c10c8a0ef48d983332b6e54545bb8b7114f62c8456d86f9098a0e8413686d105121e9c1eb5515ab6e446c416857b274315d4252854b1729446e3f187eb0de61bc42e48699223616828d9c38d23f248dc0da9515281210f401293a120b246cc120816b05a956f6aa28b7716e22c845b9854b24165212aa2d5452b772e6c5ca95b98a9642a2aa2c4a50af620bc41691330fd65514925c6d1249542a626290a8ab6f0c941908ac8ab6b4eec8dc55b38a4244b62a5912ca6fb022c8bc814c8b730554750450984da194428443df87be46841538ff10e521cac3a3838d04324da4a3d8333000e19149be85b9064a2b2ca76cad12263152c8f045b98b7244c43c7810d220a53aa9bec7290e561d1c1c680070c8a0c842dc91310f1e043488295b28b73091c0b5816729d90f7e3a3838d043219140ad8249048e07ec0ac8155028604fc3889369000e1e3c8c88283021a) (ReplayFast.packedGroup 6 0x593429e8b0b012a150c2b884a315f20e245124b0b961628fab26d0172456533c29e836506ce0abcb25c7450a7a592a8c5c36923161c2ab25ca4307122c3a9f3d3e7249548ae925922b10dd2c2e1c48b0aa02f592c2ab9016ac97224cb24c7eb249548ae80090952455591e10b81d4a4ff400484a927eac8b3dac7619643a9c640a2b20c49b0d1d58fe34e906aac7b128c336563b89462f529d0c65f27414b56437886d218e3f7496a527fa4fe148aabac6312ae958e62bf862d0df6196c1098826ac3b58743e35637856e136ab1ac4a515d558ce32c8553239558c60828a38ab2f197cacb562f820a300a1c4c645071158b62a4906aac57173c43e56298cb2157439056278cb6589aa34c291075651a2b13c6591549170e32f85c28bc31784372865f082a16fa3c4c57f07ea1e229a2c21926895756aea90caac4b086413d56238c6e1e9e36287a6a38b514c8e245f5898a17d2299c0ef05a9052e299814aac4346ac2948db4ac2f0054b0b561f81ca044ab06c63d0d1957e68128340a60f197cafc45f5ac1a17d42fd93070e0d0e9e09883a6aa33198c36f9518ac3b1ecc15c561b8cbe4272b0cd4c50b8d585e02b80fcab2f18dc2ef9596ac2b145c2835597ab2e170ab09c6390d825152b08d2fb022557e631b95f8abc7110425b51e58c9a47929a3c2132bed43ee2b3934686df083c1b795e321f60d02b07c37f209e183c9b0560d8dea218c4328891110a4b522d9c5cf0b65582e36590cea47f1be438c8893247e2242b04c5890bce340a8a4d14922dd56a626195a8998f0a2c10781a3068e331c15f548989365222b03c65f0dce427288cc6cf2231581639e8868a0070ebc32d82132005580e26492a6a233130c3b09118ac03196c84755ff90ca207c28d55fda03220daafdc6c307161c52afcc5df0d1957de32e8449109555c62269570abeb185412355f38c6e1682af8c6bd2a6e115c29b52d5a5aa1c1aaf7c3f907d10c9e19386f0abdb051422c8536abd719642b28718abd318f412351f3a12a431c8f985c4a77b14149de850aa13b1b3c26188150fd6138c84e9534abcf0eb4af2c0a71b41578e1b791a2a9db0db4a7655e1a0b6491aaefc747220d57760a391a0aa6f0a84a9b55dba64a101421c868ea4bf18b492f55d98c3a115c22c93cd004d575e36085a2abab184cae355d38dc2159c9c855d18dc21afaae7c3bd2891220e19286cb11054bc631a92f08f4f2cd43d355cda9c6407425b55c98e8e1ccaae0c15d0a6d1cde39b95c10e75571e26485670a6d571636595bea64700dc01a82dca5e3196422492f0a16742cc991534f8dc24d3aae0c6610e8d497e18c83f50faa1f8c92f819b05aa03bc26d55bf874655127f6c6531fd956f6359873aa53b099c94e54558cbe5152addc64521121a142d1508f8ac2423c86150eba71243ac98554558bbe51542d055b7826e158493a851cab6704dc72f55a5a64a101421c868aab03208c86155738e7a0abaaacc299028e532291fc865212a48faa34d45328d1551632d9076aa671b9c89d553183e6075aa91c1731b614c1e983887eaa37431c385488386e2220a3cdc37128de099c3cd55158d965452a8bd0a32a522242a8ac32524520d9419283990fb60f4aa76d37910cd53563198375238920662b08818a99b141428184cb083552a60fa827aa94f051c92a54a184da41faa24c6e10ace1cda97bc06925ed4ffe85983d2a197159c86553d98dc61cd29d0c5df0d1d4c8e1ba95a4a5b74b6c92551c181fe470298fc38705320864a1c8841035a4422987c43908094bbe85e866ea4d70e0ca3151c18632412a8d9c547225d205ea628816a2370c6488d4c5b870647b2157c7470a7e0aba50dc0e9288605322c7c58f2495254e25189518a8e316a48ac3251229217e1c286a384324da2314d3330d45163e43686d126450abe157858f0c52421c5e248358df60a4436892cf249518a61578747210e470497788350dc618fc360895112a61bfca91926b0982285c31483670dc6286c42f8a8e906b2cc498f83212496285c43c91b3201620d457751c1855e1d1c8438bc1261e2cc48e092ef95de0c94a2f8a8ea3832f0431185d50d860e2c14b91c110ae4bba8e0c7d50fd6165c8e086f2a61f188c2ea924b10ea2024977c6a3151d4b46132921c95270a5c07d832f05b1286e2e485cf0b42168c1f5940903361354405879f24fa2a4c50d821304da0d9c314822ca4fb198c2df50878a963ce699b882b212a49f242fc85f0d4709b4a66458f8d46163a5aac43b080920d61b291f68b1f0abc89887470dfe2ac41ca8b550dc6421c2c785870d8218fc41a8b0b2ae60e2c14b926b04fa28fcab283671e6e3ccc28684ef27e21ca42758f3901564ffc70950879562305c7fa8b0b0716421c2c48007183a179c13e95650b9a32d2843c3f50c5a1b8c7fa8b0b0d860a5c98d84c109aa202c3f19133105a1e3492f85750b9217340cd8543183a0b5c3ac866305ee17027fac39506ca0c940d393e496ab2ac41ca8b5505221b44190924b10ea21bc436913320021ee48a593e505da28fc58581c1038e46cc60e8c170cc61b7cac085c0906b0c949f2911b0f8d1a8e35188349fb720244174b298982550241ac2af22622ca41b38271055e12941cb857b07aa402c41a4b29894a189c7ed89d490bf0e5442f900b2ad11a8e15787470dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x1b14548888511121fac3a886f106423062616d64b0e6d30662ba8555167d2a465ce8bf10d8a45d438388590e1618841b1948306d22ae446d8a9113ae2a0c330931e97e31b3431285cf26a12e768e086c50d86466461886a5173a2aec7e995bb18322fc40538c2d219642be2868db11ece3b72616c6610e6202546164fd3a20e44f46148c2d0bce2fc413685cf09463f4c7e78f59087e4e325cec6c50d86466461887470cc2470455d90af1492568c1c895e507762e74a679138abcb59345ae55bba4924cdc09b882d173a1fac1dd924b16b9568e36286c3233230c455d8a4904ce0e84ad1850d269e2fc48d98c18ab473af479f91cbaa064412857c6c30d8a2aec8cc8c310e8e19848e086a523961ceca738b9d072a42bc09892491832159c5f891ab0a1a5792857c395215e49247338c1923e3159c28650af826e306429d8567179a2fc46058583215e4a928e5c6c30d8a2aec8e0919918621cac8e591f1299e51ec5ce54cf826e306429d8bcd0aea2fc4994d5a3105d47c672492171cdd472e36186c5157647045f891ab014e35c490b8daea3831b14361855517e144e68f8836704ce44e28ccc6c50d862aec32d85572395401e35288150fd613948e086f08e3319642ae87189f5b0fd47d64b61893a11245b04ba1874a46625c9d60b094a401a5c1d0c326524aaa5bacb7517422e0c29e8b92970746cc5c14b418d962d025bad4cf16ea14ec5c995298a9643f2a67d17511121d447fc8b82a97315442ba4ff98aaa3fe294cc26d218941e683c92990e3a208c34c962ca8c303341425085a0fa3d7a1fdc831210a1c7c41185f307f54b9e2b290b8a5b7121c71952a5893a15342b848638512218a8a3c5490e3e3f844484ff79fba56fa7aed0c70e11334e22995c6999f1a3c34986390e81065e0fa819703a92d563d987eb25ce52e4a184807ac9222122c7c58f06c6533a2c7c2e106660c840a088070e82334c7b28ccf24962d542c7887706e613143a88ba7138e2724613853b028e2f64a6f8bff0a863fe25aac807163e492c4379095218e45d457b853b2c8a2c3a403c8070a7a32fc5874807aca6050429e880717323fdc5c4480785c20cccb2992a50e8a1b441908289249621bc43a913310ee1d4440394cf06e221b43dc845d16aa13147fb952925b60fac8ca946117f12d5629e86c1148656ec1708ab5213e0e6cacb9147038e3082403c80708ba595c1fa96371eba2d547b056578a7a595699b8c1aac6f0fd4b1b92aaa54b492c43782890642050436882e11eca333c1b8949f0a7a290c5cc92a50d5a567ab29d24b10de425429f853d2b262f22b28c49b0af159165308b028ab3131c2ac90d0ac63521c89591e28ff715343fd561390121f22abbc39306420da493687d907a549b61b4926ca29755dc8a5526da002431c9369068ac13161cb044cc18e023302980c3a326011a562a48694a74318dc9d052838c5e4a0aa39c73d28e543be1c190eea7df06549f7508d8e064232aecc5c90b9a16fc61b55a980ce17c241ec62f2506068c41e48338c761a322c2c62f0b9a4a0c4198584ab471fe42c1557f8c5a4132ab3c6e52c2550d650b838915dd4cee3529390a66710fc25b527d8dbe49f2589c5cf0b9a2c4a36ec5510db9216e84a885aa4571f8c3f595a8a1af435c8f151bd8c7e2cd2826c3f5209946d62ef85a4a353173499d91a8a1af17348de504d893a50d2824c555237d3da631185d526864ccc67dc64f094619a267bc88511121fac3a887fb8dda435c2b846078892181a3d5c7fb0f5533c68a28828999320443764835813e0902301c6ff0dc21afc2859049024641321d3c63f0d821f8c3f5828c86930fac2e49194851b55fc37641418642533cb28828d2c8a198417083a70a1a050467d8f79106a130c4ec91b5241a3b720a0c3a706921bec14886d1051a5944915924b10de533c1b2836906ce559c2868321072621b43dc82ed03820bbc1b196450cc20b8430181410e563da4a7190291d79180e1d382910da2594492594cf06d20d9c1c9832110da1ee4b1882ee828318f40a043498a1a533c1b483652ca20c841708333160e3324261883482831beca3e81410986218c2bf8cf70a9a1384678853b281247e45f8414181fe40044c5898906921304af68603026214bc0a04603abb214da1a4d0010df6218c3018cf702ee0d22ab3cc03161a290426195a310c50e9eb22828d05c20e9c3309567269d0e9eb2286e106420e4c14886d1249621b43dc82ef01fe21dc3a8886f200221d489994cf06ce0da41b28363245659441468b0d1482568c41a84c12c964ef42858505086a145c09580fb05aa066c0da8c1925562f1c04f8ab3074e05c2ad1c57f0b023064ad18c1eaca3533c14696450e7a18e41b187150d4a4e442a1964da416492ab22c39306420cec170964d2c89576684995d901f203b2b22c741078259120a0c1410692420c1048ecaac9b14f492588770ea248ac80b853f179215ec24e8becac97150c2ba428d86421b4414882e12c9659343a3924b2456533c436887706d21d44b28828d0ace14347bc94e320523b72146c6fb067602548ec8c332b9e16041468c10aca30da43a38beb1846128c04a85430ae1593e1098340ac9b592c80b924b299e21dc1b4875118722ffc251857aa18b189c862564ba02e48ac92594cf10ee0d941b387512c96) (ReplayFast.packedGroup 6 0x2a641e182131f060e1c510878717652eae9c380ff0c564ce436186ab23c6222c805953f0a86152c2aa91d90e8e2eac38ec5430eb20e442aa8b6d15160da4950898f2bda0f54509817b0162099431e83870e3a359aa9fd38727334b5407f5387a6721b0c5bc9387152e421c5e393992a7e1cac2b3850d1762568e76e957b814e3d9c6d8553f952e2ec40539525a88e53969f89217299f02bc6b854479db63d9c6d753998aaa2ec29c3c6c326722de43ac8543270e3ce45e353878d864ce45bc8663269e2ec4286839721f22a5a99cc6c326722e845ec9399178e511c3ac8543270e4922a23c3bb197e2cda9cccba10d864ce45ec86632732432c94891d9177a2cdc2a190e6a7331b0c99c8ba117de2f6299ccba126724e64a3d8a2125422a629ccd33917424e64098933901fe563c5d094e4a733051c5e45339a67203fc9c6d1e3122f245c444533981fe4ce41dd938d2732511c33180ff0d4a52268f188850aa24272a23ca8d165e0c845f9956114294e6607f933907760b249c6cb31100f201c8f15339a67203fa9c3c13124a94ce63ac930b8a864b5681c91e290c3173443052cb8ac22a721dbc3b729a94aee59e901716fd466e1fa91752336467294bc5cd2671493698591e5a25645d21dac3b523c92e862ab8ba0a3a308bc05c822ca39f17640f5948696c72d8cb0d8b4e8e3342f48e844bb94c212ec38c50458c5e41122cbc63d28f61a9c354865f28860dec07f86a528f245040cd94c5239e165a905c6cb2c164aec9a151d5a73207325d0c6cb1741470636591d48bff0e642ff471f8cb64e1a38ec15502ce486c29b45ff8e3e1c742ff92ca9833111c306862b07ea306423385c92c8145a61099570a273549429150f9abce3d9c75e47f38a964922255c0690955136626283f509b112a61fa87f3255509be13784a90cd93f562f38fd4a0b7188c1fa905b22e9436644094b8a16755eca3d5085898a4d62840d08522e9416e8409542a04b57843834c198f1a44ac3844c158dea15fcab8888723c5301e2518f5e97e742cc42c4b9da0160f524c7c369204a54fa07fcb9d01fe11c62ab8b4085a310dc0ff85f08527222494b41a986d21c2a07fc6c5173a0a4c16880ff0352150c55441a98a862e0489c8b9081ff0b441498b9d0d8a11c407f8b810aaa44e207fc6c5173a06a407f87590722476433186c306d21d1c385888510fe222444587eb20321d44805898e953f15542ba498f86d215d42bd83d50aaa126c1328a9f04264a841a08a27111f1a6c8e3944688e32e445f282d38aaa2aa2168d52917390a4e14985430a9606a407f86c323b21d1c19d89910d8a263c5574293973a06a4362829321fa15d4416882b0fd6431c925885916a2555c51e42c98ace2642149cb9d0d8a15d441590c722ea216460341a98d8a06a41c88b9d05261f643eb90c722ea21645e78a4b059204c4a3d853b173e43e460d42c9a18e21648ba9001111e2e7c60391f318350a4e36281a90d861d041c88b9d0d5a2af41e1829306ea292caee947b183604c41648bcf218246445f980a70abe15b46da42c98a42416c8ba429386fa0f5486c8eb504ca09b45258c2f28f618f48b441a98d8a2e743618741182a06a45cf94e706fa292c1ba8f8283531b1460a86c30e822e7415483691f060b2416882d3070e3dac77f8ddd14960ca4195836f05260a5423881a8982b0e8455e434590421fe492640ff868a2e743628c1901fe45d45e7853b183646cc5f940ff868a30643628b9d01fe1b0c3a08c1517e230bc8e08b9f11121d44b2a85750a8626428e0c6cd072a0da438588851112222c3f5875120161bb42e4857b29120f5260cc0ff0d8a2e741a28c150cae1b348e090770d9a20645c883a3124e30628e0c6c5173a03fc1a28c150d9a2064adf8891218e45d442c8c072c662f92603c6ad180d30563568c2b0d96196c1d1881920ee535460a8b752bba291226dc02d0062136a603d5dd156f14ec50c4345973a54a455b8b9d0d861d1c33080ff0d8a1aac603839504260da4385888510fe222444587eb20321d448058341068a1a6c09886ed0b921c342ba857b07aa150c24d8265288e1a3cad68a3c980f2adc361874701fe263c5f78c06a27346fc60cc53b16e5301e5ce86c50a762dcc8ba88870ff2160c5c04befa94e1cac4c8c6ad0d560df40a3835f0c3a14da4c7cb9d0d8a2e444c789910cc20e843868a3d0c7a555c5a8924b10de431c8ba931f17812ade5ce80ff0d8a1a9455b8c192272301c5f791c1172221a4b268b50a3832e743628575105a20ac3f590c70a76492c8ba8b7310d22cca603c62517e202543838c150ace222460391998ea252e25f7d1391736305c5f783a1014e1c34b10947b148d44e62a190cd012a15545f74c19956e2e7436286ab0d4a0e5410983690e1621fc444888b20321d448058345026215d41ea854304da1ccc86686130a6e305a55bcb9d0d8a2adc60c85430a8e02545f74c19a1fa2e7255bc6a5183243322e9c5d305923daa07fc6c501fe2adc55e86cd152141de1cc836920ee3f4e838870a9573492c1cf92d49523155c5d040ff8d8a2adc5ce86c50d861a943668bf115222ae433080ff0e6e3f4c2aa8a9e81ff150c7e980ff0632482c3784fd387762a0c554c36923d103fe2a186ad0d4a0c4407f8c19155e4d3c9298aa89833150c87e4a918d9a)) (q (ReplayFast.packedGroup 6 0x433433080ff0d86432c47391e3111e21fc36890bd0a4629ba473c6c3154a46cc559488f8cc2432c2a191e319ee18ec2a045958b2a028c07f86c314ea201c561487190e2028c447825d01fe478c44387f1182a18ac4738a7314d6413429d8baa91cf201c07f488f911e21c2468c1411501223e07f91e311121d442ba85550a962a72438c0a30d8629dc0a08a87249621dc3a88871266e2aca438cbef04b9204e4098b4e8e3b2d9c0a08ba28b2b165407f80a30d861c72409c14117191c7653b86d11ed22a922cac6c30cca1d1c07f825d23c602544448543232d148e5308a6a89b71bec29140a38d86428405184db0a1a16544098aad07422f8475e80a71ece1c72409c25d0d4a198439d85432731165685080a309b6097407f86c310263054aef8594902703fc3618c1110262f822cac0ff181a204c5ee44db90e2165412e80ff0d86223c26d87472891136e5f58c1f09b6308a447c8710b2a097407f86c30d521a9c330934f15662fac60f83a1014e1b3438e91a923be02c45e38087287921c62ca825d0d86198c9a78ab317d6029c1d0871d015e03049f88ebc8e3b368490b8d688b2b03fc8f188890ea2097436186a51859136e3668f68814709741dd90a1014621c444780ff23c622243a885750a8630541c8825d0d861a9454f87290e8e136c53e870d140a165429d8b6c8b2b0e1c47344db81fe30548f18887226622143f1888b201622243a88bf50cca18ac2ca857b09b60da41ea83d304ca02f48e7832b0e3a234440082752b0e1a841b7459587e6175c2ca471d86d203fc8f188890ea215d42a1888b2016221c3f8862b04ba1aac4c781310a6e114c60c871c97eb03fc3158b7515420da410995f90d4214ecac38bac953f43348ec809517e9223e07f91e311121d442ba854304ba1a9444790cd012a2fa2447c0ff23c622243a8857b0936222c80588850fd618ac1c8825d0d861ca43a38a9d16fe1c341b48213144a0f54afc8265111d239e8f188850fd61f8c1fa925f286521c607f80a30c0f478c4448751153d028e12e83bb214235ac30386c30e8e0974395855501fe1b14a9280a7155a2a1c55980a3242e14ec87d8a9708623eb2051c6c3014e239c051803d0cca09743958555072203fc76d93f110e2126c3418689087e15e481a90310a2e12dc41585d70bb2045466990012ade09d2438c555014e1b0c76a849d0a762a5a303c25d0d8a1b0c30388710a1a568c55646078aaa097407f86c30d4a3c945598b97042619740538607178e3b243988813184618ec8598d7f20ae1a42859cdb1242e35d2409c55510253b268668095184521c62aa90cb0ace19843318870902717544094871812a536c4384d6b84ba428436186a51ad62f845f58567219a02545fd4d6ba14235ac3618beb0a762ec26b5c6c304ba1cac39480ff0d8a1aac35283f517f217242e68bf717c249f42e08431060e14149f89217015e35ac76450a18a96097436190a121fa0eec8d99087170d42868d990fd0d864924098813724aa2e1a41ac387106941963958e389fab1754a504871a3b23f52291c55f026e11348b487c91042148c438504584da194499a4f45875a15547a2502189ba1434a2346078afe18b4303916a8a471a842914f45826e11348108785212a400429186a120c93c0e367840d0caa4a5a6a1c35526e10d160538a610abe0d12609c57f2089217637d93469027188c299ccfb0946428442e425d84ba03fc609881301fe304c2998ba10f0e2f4c60ac6cd21ad304e3618ba101fe09742998bd917f31e3489988750dda1a648c445338a762e843618bf9184e097407f8533184e0d8c8af88890ea24ce25fccba101fe1b0c5fc8363098a0df4609862b2476421c5c44c13a10e2e9a5fcd1b304ba2e8407f86c30a662ffa379c3c3062114ce3158707110e221489987e30fd6521c37686f303361a6418c853309ad2b060b78480902747943c6425d81fe17545d08ac104ba204c5eb938717f92b0607f85cd17422b045fc825d01fe17345d0881315824e1c5e94ac18d8a1a9432f85c90b7e10c4409878701fe097431583f50e0e22143f187eb2866497c60981691d99204e07f825d0c5617342e48ba10d8614ec4098ac11842197c38388890ea21d046a14ac1902603fc12e85cd17423c0c32f8bf9158218ac8f18c1510fe082c10990bd149e42cc5ba4f038b92204c12e80ff23c622243a88c131a8718ec345849b0af5304e3618740902703fc2ea8ba10a7630945fe8a6101fe563c12e47fb9e8e164c778425d8d861d0412e44e3974e05045b5425d97421b0c07f85d51872173461b865f0b9209746138bff0a8e298485490bd0f0e20a431d8497aca21a2a12ecba10d8609745ff44158aa2473212ecba10d861b1435280ff2a7e10c420385d5187217242e68c372276197c271841504ba1a2c31d881317b109765d086c301fe1b1435484970aaa097224bc68d0c7a18ec9ee8a5520862f649ce851707ea350c7a282271e05097624d81c104ca034425b8cc104122b1c32e80a7092e1eac12e44e3880e1a9432f8ba10d8603fc60986cf0986153427195ad102a200c3c3882d10da18ec3fd55ad8d9e4732a9fc5cd0baa30e461b865f2bb14e1e07f862b23c6221c3f8904ca6734cdc2ba8bb38aaa2fb23c3cba117564ce45bd80ff0d862f643158741072e0da438488870f52) (q (ReplayFast.packedGroup 6 0x33245d28c330e860aa42c38c2f0b1a001c52981bd06e2068c1c28c969867161c2c48c329993161c2c48cc91867179c6194cc999a61d0c1548cc90b0e30bc2c6800714a606f40d18d6b8e26325a669cb1d19a635ac619838b0e8530ce2c38c2f0b1230cc61a4d6b8b0e16242f34cf78e7e5822669ccc90b0e30bc2c48c350b9a179c66e4cc986ce0da452980071871020e0718082986717346814c2da7e210fc25e4c1f88821e9a60ccb150b9a2c6260ac60f0c2a1a325fbc0a3264649425fac625212d2fce01281d308352fbe133827111c52f767fb886c975b1b2c2a4871926bd2eaea9b900e96c718c42e7934922e92d366d6848f1f6d2d2e7e68fc1090e36d259dcfb31e3a16c42f78fca96471b842648ac495ff198c36f956c938b3b7c2d88ece831309b40c48f5e8d871b0c4e285570a7a30e255fc6cd2351271655f86c313892b16023804b0a152a8e4ba8973004d27162ab81470a86270c4e294990722537c9b891b107022c745299005110e1ea456294ad0416097c5fe46c3957e2c8c2aa83bb0556150c551897512e6350c0a3853d29be46c45fd838115fe1b0c5154b23957e2c8c0a38990964715542a88bde957f15545c24a9f81b648e253ac10d2c2929ce0a38ff09323571c309934e9313048493d47c3a7ca1f0ca3748e7815a463c918488f8bbe575a36cc5c910f916de36c85b690eb028c380861708b25622438c7012b1614da412c0a30e0213242b386e12b1a571a409c49f21010b4626784d10c1a0b423fdc269218911be2bf862b2136457a234c46f0bee11a23f3c36520051e9e2c485870bd91e3631287088f0f18e4afd45ff9046225c41291010bfd1e0e2e385c107c6502a38ec28b24ee0db4b0e46dd83fe06e2361c31b17e51a9e16b862983ee4b1a303c0a305ba0b640fe920c8ba7089c61e45b78caa16da2dec39d2029165e1cd945c80fb01f4013451fa3ce147a2cac7012a79148e1b38340893319943a2448da8a647148e1870888ff028c01b803505b51056051930501f24ba480943b3a24a448a18ac0a300c200dc01a805f29350b4622c84530f4d09762e382d10b81062623f83d4829718dc91540ff8c864e02051c2a901fe028c0a581890a8a130c3679337105a492492987e3102a1fac099810109aa135c96c86ed07de0fcc07a85cd0fcd06262a2912e8297052c0c4853b01461b3c07f86c304ba0c548cd8c1517590c565fb91a91761097605186cf04ba03fc3528663082a2eaa0c4c14b0d862fac352825d0312028c07f86632911062605180ff0d86062460f82c9a1b2478a0c4c14b01fe1b0c60a8bea8297028c07f814b0a9a4b520a5c0a30d86052c16480a30a9a03fc78186c30d4a06248c984c309ba205436e8b62859b35bc0bf8e0083130624051854d09ba143426186cf04ba0b3476e872b200e464a166c18904ba028c2a684dd0a1a198407f8f0309861b3c36186a5059a20b484e90070e5655ec55f42cd814615342ba41898146153407f8f030d861a9481080a7157e586c0c442c98a9a13742b48ab3014e40820a5c0ff01463c0c367825d0d861a942a68f691846052c331909d031320b4952853b0d861e1c5e8414b98663c0c5fd40a381fe052c40380ff0296478c444875101464cdc16440a384ba028c07f814b0d4a4c2c361899103110b2607f814b0146181c59e4189877a4c2c39b414b8312050419d814b0146097436186a5077a0b320c4c0a303121b0c12e814b16560b2418a899116ad0c5636180a3031246cc5a142cd8e6e0b265a1856723662d5a0c4c0ff0a460b240a580a304ba1b0c18a81890e3a0b341a291b3172d0d1633083bd269d0b2636885cd1992434a0c4c25d01fe1b0c0c4848d12ee25e45fb86210c5a18bc3318bb1263e28b20c4c14b0a460974361849905921b4405385550312436c1a2881f080e1fac8e3927c83130ecc925832110da21e43c1900b03124874098826728f6290224cc0a70aaa54948d98567183d12360a585230d8625dc5fb8bfb24960c8443a88792266402c90e826504ce28b4a3d813f0b2d0c56368852301fe188c2ea862926850b363618b8684c70c842ca41978cba029c2aa84988297052c07f8807029603fc051819723c622243a8852325424cdc4fb9561168d065e07f814b0d4a15fc12e80a30a4618ac0cb91e310fe406444287eb0fc6221c3d488071646084c60a8b4b0a1a1bd41b4839506821a8434d84d50dda164c2e4913b0382427c59d8f0b1dfa1974395882704c612347844197832e03fc0a585230ca23f520cbc14b014603fc4038b4c82971b0c0a587470d86028c4098b4f0a461434925832110f2402c0cb921d23ee099c1b18a3928f2086431e947b048e0b340a88ea2832f1b0c0518b4f249621e4805832125a1052e36180a310264b4c5a789891316148c12e80ff0d8a1a94190839b0b2a174c60886610f1a17242e68c0f24fa44ec218909f10e21fec0fa819720a2009400e814b2a0609eca6980cd1d51052e352913b04ba49f486686610d521a9c31e947b06f6092434585bd02960c5422d487184ca099c346863d14711e36361825d0146204c5a783210a461a9407f92d30b2a304486686610d52516c43a88792266402c3c68bbd10e2099c51c907b0ad121c6190921c8b2b188c2ea90448a47028c07f86c310e216542918aad100e29b2291c25d0d4a) (ReplayFast.packedGroup 6 0x1aa400381b90e264b1a529c92f137e071c47742c78b1a161c52981fd0372001c2be82c70e7e340a163c58d0b0e294c0fe81b9000e4e5c16380370b1230d43a18c4b19be0da47e685cb137e1e9c5ba4c4b8b0e162476f4c358b0e162461a85cd185d294e3a28a529887340c677859319412f4e7848c8e94a715f42c38d0319de32842c98ec9185d1e9e30c86bb1ed115f62c4815f040a161c95e85ec87ff4a0cafe931682bf057c30586a907fe1c540b48c908807110ca09806b0f4d0ffe1ff84030afa161c0af80070b1a1b7430c86bb0e2614fc529816302b231f41af8c5917f228841b38b7a94a71aec2c386a905ba4ed462b8b1517f22bda2bec6110c16294c3478cf9087e145c0958c8e88070ffc0af800714a6161c66d84030d0a15f45258bf90a7e28822becc9f17a6161c2be8b15064a33e4ada8ccc8afb068c2be4bd3993e1aec354838b19ba0b74115816b189515f65fc853f15ed100e1ff815f0a7e057c29e858b0b0e100c305815f0d521c5400395fb070a33bc2c4857d07ea28845e98af70d9a4c322bec57d0b0e16246158c1b173e2c5436686f9098a0a2c96786ec9833081460f43ff82be33441ff8167000e336c30c86bb0b0e1624354815b02de05ac1af82dd183231f462c837119e50ffe0af800719a2336c1ff8a530c161aa462186890e2a05b4a7c85c919ed310e0af85870b16310c29f84029887185c2c3860b0b12120462195a7179d310e0af800719a20ffc621827a98b3292c1b38b9e9887294c2e4860b0c221a2c0af800719a2336c1008f2518861aec2c385890d521c4c16b8c1920aa316266dc5870b1a2c72668c15f14a6172430586110d1a334466d87131ad716240038cf30b0e162c29f95a708060fd46598c470452335a66dc60b0c221724529868f19a2161c2c4858b08fa569c0b3840307ea3212668c15f14a6172430586110d1a001c30c86bb0b0e1aa45258d6b19a21c4c0ad835f173e059c0b5836719920b74ada8cda9ad7161c0af83ff000e16340dc81bd00d607f40c5838b19913346308860b0b92294c0af868d1937001c2c38a4b1936324c61f82291ad5326e00385871496326c62082250e26311264dc22704561c4c65743ff82be001c52986110b0e182c2c4858d00d2019c0dc85ed19a2326c34780cb0966033c1ff85d314950ffe2c3858b00d20ffc2c6800700ce06e47844c9b80d216242c380670bda16340af80070372294c30886170c160324068868b213633cc9d393752b4e1c4c64d8593188e08ac66b4c9b993630fc2328c98a137294c03485890b0e019c2f6860b0c22034434580c9019a16340af80070372292c6378c3d04561c4c63e5015864a50b2668c0690b12161c03385ed02be001c52990151496426c308860b0d1e334465a501580d216242c380670bda405484dc0cd191d405603485890b0e019c2f6815f000e294c308860b0d1e32d42598cd117f22882668c5870b1a019c06581b919a130c6863915e82bf1d040af8c311a05057e0af8a530b0e162410285ed088640549e78cfca02b081460f9014a0f70d945d3504d86e60da457450158c22182c80a50458e82340a818c6110c2e1aec3058ae9121e50e44f84cd9988a335c2328cd8a02b1d043484c87818240a20afcc87202a33240b7815f190e405481086190c16091481885d38ba631d2818c6bb0d520b6c9ca89f0a04305b466445d38ba631ba80acc871862294c6478685192132b60fa87f6990f16242c68cad272632b4066815f190e30c452986af0c22185c30c86bb0c160c3c80a9021078609ec9e69438a04303340a99321078540561c886190d76018413b8203078650dc1af91b102c231844f88b1f0e1a2992807c1f903ad3f561b0838e995b1d0452986af0c221aec3058691019e32b41898cd3823e062a656c6110b0e182c2c486910d1a11040fc85ec82bf294c0af93c927523f520afc037190e1abc30886170d76161c305858d02be07ec0dc87f719a60c3a0afc6bb0d5232b416c8c310c32161c305858d201e057c36e500f999a32d41e68cdc995b294c30885870c16163461983870dba32b2803cc930b2632ca27ac5890b1613d420e4ff78a5215b2618cc311fee3c943a09007023e3242803d10519213fde52985c91fab182c3088cac9f830ddc8a14cf38b9a293a618c5c90c16294c3088c31195b1d043464c3198621d0465685891f82294c2e4860b0c221a2c06882011faa33cc66f4fd5986632842c98cef08724e9a679ca530b92182c308868b0d76161c2c486a906c60dcc60c832f264601c421f8cfc995b294c2e4860b0c221d0434582010b0e16242c68c2b1faa33cc2d881d719593f562c389ad1356034410086af0d761ad42c486a90866445c88893b123013f362c389ad1356184430b86bb0c160da4a1c8b9e9f8317344df4fada2a2457a7b4d43706bd30c62c385891862173461b4f258b1216349c992f29e134ecc6374edfa97e30c2668cc9f044e312a529c7450b0e16242f38edf14a532de6508cb7044e3132631cca119a20ad46314efd8b0e162403480670bd53b7e68185d51d93161c2c494b499ef1aec35482db0b0e16246818ca119a2318c15a8c1899a750e41e1415f848e057c664cc7d18f60f3463a4c338b0e163411b8b1d83f606e2529ca53163a33245d28587185e162461a860b0b9a33dc3a2936094a7)))) (q (q (ReplayFast.packedGroup 6 0xb412c8ce9050a0594662811b0eba010c61a8ce6850b108c21384f519d5096664280cf031604ac67541c980ee02e40484165990a0a14659816504b207243b2815302a2335c623822901720b1a142c165050a311c0a88c84850b09640e4876508121ddc6298075050a02423bbc777081309640688165016a463c62943bf99ae054c64242c7812201d4a258c52850b088c1424165990a07243b28c6d02ca311c16392e519650b1e05c840927950a1610080d1050a1a24677416598da32141638cb302ca0efc06c81c90ee203d415482b7272e32620b2c12904b2032c01981c92056045c6758c69087e40f488e8cab03fa32640b28cd7044a488a163c259006603640e4877104020b1c07a811719d631a421f911c858f16342c392a319320adc1df4259990a096465981c90f2a1d9416384092796055463644098b0e1634111822725d2326212cc1c92056096465587950eca293c6298409188e01d464280910446336c4ee8c98949f1e543bbc777149e32123bbc045040207243b285870b1a00dc9cb81b925460aa41118c470eee4f2c08b8c6d010631a2527c1c9205609646558c9902ce311c4eec16919ae08ac911479599d21dee05d8c470813059c64241c9839209660fb87f683930724b218c84839332ac3ca86af0c22161c2c682e108120be412c873b19de1dec67681e713ba07240c68c9903fa312c0dc49dd99c21abc308873b0746057a3bdc5870b120b3c2218cea84b30be467082e10f2a161c2c48c8519d642ac9ed8ce7003609646768443059d096612c940d18a510261708cab00821e543bd802d0d5e1aec35a85890d5231a408b80d7020e13745278cb303c629945298069016627748c0875718a6339c1298409259129960968cea93bb1abc35d86b50b121aa403480b3018a46044ee875694a7062c6424a4fa5ca3212500c04103ce1d5a4eecce9084e339a27ac4f519cd26f635d86a918660b649e4492f81ae461a1dfc16519ad0b1e0b38c46855b0e7c53341618cd641f43c6415f82c20e740af8a79074205860b082ad192205a466f42ad82c2057c156892d125e182c35483630e2a27745b5416182be16241568b650b0e2d7c1df85c9137a0d8c5298b6b0c56457c443880902c209943428b1916d1058630c860b02be161c1568b5f14a62dac1df85c9137a0d8c8af88872266521c0cd911502be161c1568b5f14a62dac1df85c9137a0d8c8af88872266521c0cd82c70d761aa45008a4f25062b6416d81612041294e1df8007055a057c50089bd0b9216245b2858716be1b349868abc949f1a1452749bd877e057c156892f0b0e2d7c16386bb0b1a1aa44de8b6b000e280436e82d715b230ac8a149bd8b92057c2c48b650b0e2d7cb18819b137a09943428b690c9641fa1dfc15f0b120ab45b2858716be17340af82ad0b0e2d7c6728a5316d6001c5008a65077e327c0d18abd87162b621dfc0070b0e16340de837f077d29961638ccd02be0ab449786bb0d52337461583cd19ee0b5a529c15f055a161c5af8a5306c6457c4439133290e066c0b6815f0b0e2d7c16386bb0d5231848048ad894a7057c156892d125e33744eec3690f4e2cb24dec15f0b0e2d7c16386190d76182c354824305ae28047e08ad8921f04ac88247a398ca05cc62742ad937a1e8c156890f06fa27742c38abd058e16340de8b1514c9243e15683810f450ab64de82ad158e057c3d182c7077e2a24661831b14ca452c1c389dc855b1e8c1c582c7121e330c3d1815f0559293e77e94ba921f057ca5941d98b1216340fc81d88f47243c66a82c7197a294c6188a4f0f461e9a527c15f058e293c65e8a53121a1e9a527c6bb197a16243548a4e9863057c1e04a53808e0124633490f858e161c5298c31002a015c698890f01fa315a618ca53185730ac0038c31121a27c41b387a715d130c61b8836511821e9c5084c2b9856271c58f83650f4e2e9a615c37318b12c66325866a94a71aec4de861914a60d7c58c836915112c6616386bb0d520b6416b8b19000e336c0b18cc8963326f45634a538d520b1c35d950e949f0b5c16c9027153e319a4dec15f0b1216340ee89bd077e32a40e38cf314a633541b48367186e001c5274a538b1216340af81dd137a0efc65481c7058e330c18d8b1914a60e2c61b4a538b12057c2c681dd137a0efc6548587038e30aca358cf2937b186435d8c51137a0d7c6198a53038e16242c38c2b0d7618641af82c706fa468458c8a4f162b0c6c0d18c9494a71aec30c89bd06be0d8c62882650b1216340af81dd058e161c651831b070a0df48d089f116322c5458f820b0cae096c61887a4937b16242c6815f03ba326c0af858914a6071c4de943698a3057c6538cf9078a3204658937304a6314267cc15f0c321aec1e28360994f16242c6815f03ba326a633cc6705ca329a67bccdb196933ce5ba81c715110b1e163815f203a4e9a64dc3c5195115f6315942b23c50b1e163857d0e8130d62c4858b083515f6389857c858f0b1c67e457d8afa30d467e4c59921a0dd41b49030986b057c35d85870b1a1aa41998741000e4bac61a874102be0ccc09282cb02d6534c6b58c9a8afb04b40af8c58858f04b4163857d02be184430594d30d1933460968c59866e01bc28b4c35986a15f40339029191d312e0038740986b15f4822857d1a06057c35d85870b1a) (ReplayFast.packedGroup 6 0x1b2cadf8267173a22621dac38b13b909fe12d88830421096e108865b041a09fc364863913ba1d8c3f3951d279a099410482190cce23cc1da86cb0b9217341d183252b7e2dd444a88930f521fac12d81c12a12531c49a47e784fe08444ee88a70d9656fc44987eb1fcd1d8e13f821113ba1d8c453828b0d961f9a3b1c20d042209fc36486392a3a00cc01b951f13ba0efc01c876311fe1b2cadf889510ce1a2424088f52c72112447b486784fe54741328211075e196c10686c913ba1d8c36595bf112a1ea483781c1202e23c402f90dd067618e438b87150d4a1ab4890476384ca405410846c9917a547431e8265279a277410c8909202a24fa13fc20d04fe22f431e83630422083401980370d9619ac49f821906f6091448483a32b7e099419291128cd71b2c1b18211041a400c1458387121109fe1c6827e876b084447986cb064a2f74377427f84220e8c1c588a706c61b2cadf88912002219c1c288ae842308444ee820d11d20e2c108c20d11d2231410888e30c7209fc1da837111450ed61b193cd04320d9446543ab87ea3eba13fc27f118a017c03080630672145c1928f6084ff0834474838518c1084633288c5041a23a41df88d900ba00dc03082830422228c0d1837104e23bc43898ee884230174030866505060834474838d2a39083648c86650c9a314c1d58c5f186a19ac46288a3200a221c404879f22660ddc44d805d0cca018413f8625006a00cc014803704e24d54a0883b50b92084410683b711b2068c7fe8d2b1b9a0fbca0280f10ec519ae3328c5f1146028c2d488d90baa4d521dbc037007255221d5cc5907550ed601b80390cd645bc2e4954911b10eae1da8c53076e232c46482910dae0eac2fa853b11a90ede1da888d12310ed662989190cca317c1db86c9076a22aa364c919076e09a41058c530c4a19340198039076a0e8c42c837528225354852888709361b2448e92f52a590ed61da8918876f24643328c5318be193446488a30dae0eda62fc05d006600dc030864704320a0c1224c5398a630d61d18919186a4e22629c919119a45d443f8fdd074a4e22446c88d076a2442446c9190c4a0da4446405380a6003400580112c45312e1c389dc957318dc62549199572314c46483a30d96551444988910fd6431c8f1891898a7314c62cd1550d963194142836318be316445194d50cb2233a632cc6118b20dcc1b488f298c3232ca8a88c498bf0d8c62c88cb2a2a0e1c4624c598d9645547e9954498a7314c14283630e1621fc7ee86cb2b7e480c4674c5398a60e8c62c887f1fba1c7a62cc033006e45d442c870b06c60dcc47a88a704324dda629c8c506e6233c7e9920298a318f489b4ab98dae2ae2625c037007246d2623c28910c930ee8678c35a0e2554a320c8bd077e22ca2d4c037007219042d44c318dae0da4a3445ff8a9217fcb164c2ba00a44ac7fe45a58c6e169248cc0370072246449186370b4a1e4c2e489290ddd30261be89dc963323fc2ea8906962f068cb18499f8b9e267a58ac6370b5121962bf8864957b08a47764a658c623d72529c17b02e6380a527cd7102ee35424eec285290524b673c82b71d3d24a6190832511e11fde1ce90528f4739146048df88a3b15449a64343868614723cac05f00c6145c7bc477b8c4a40923bcc54d29811dde37092dc8ebb10347de46879252050449f466792760efc49f44f592320efc494446f8c5618cc4594315925a0c540a0829912851186941836b2291102637480a3052e16521dfc6c123790b1e1c5828581460a5c9914275874a0e5c54442598a86025212ac7a318d5069622081a4800b161c2c48004849b1a243a3423d8e261d1a0b2c58927a217342ea8b16800305940009467191507ae102904683b30e1c0dc41a58b0e162434390e282cb000425593a681b71cac2b640d5808e012c2834083887e4f1a03ec0db27b5001634185e68003000462f8163190900060008165198a03bc0f681eb196626f464c400184b20594662811b000231a406b807d188e020c07a87950009020e0b28cc50b0e163415482b50566326466b823d037901f60008c6901ae00fc12c8ce902ca331408d80ef005a30ec30885870c16163405d800501ea0aa415a82b3193226f416f93a9037a32cc65592f319da33d43478223000e0b94333900d16b609d45b3846104aa0934237400581ae00fc6748165198a046c01685890b161dbc3ba87790eba108c67a842719ce107426e810705c20b940ec8caa800309646748165198a046c0168047050a0b1c3ba877b0002314c01e87572056020c64c82b5257203d463680d5000a069403e8c4704560efa03ec58d0b1600cc03e408384b233a43bd828502ca331408d800118a60b1c3ba80ef0d761aa404182a905b203d406c815d18d9020e0b280ef137a32cc01e8cc5023600b42c3858d05be4ea40de8cab19da088c9d2400184b233a43bd82c70eea0a140238165198a046c01685870b1a10246598001193200dc0418c6d01b203d415482b305be4ea40de8cd7195633b4111823d1402311c3b281c880030b1c3ba840919660964674877b050a011c0b28cc5023600b415a92b901ea31b4000800501061d5c019902b188e089c0d2440982ca331407789bd19324ae48c88c6c858f09643ca825919d20a140b28cc5023600b43ae804119560b1c03787f6858f)) (q (ReplayFast.packedGroup 6 0x1efe01b80390b92164cab54795832e093c471849f03820174031845d0972017c01a803700c2378478282b506723dca3b1c197049e238c24f864f11be00a45b188e8849f12740cb80290ec6270431881c10dea197402e806308ba12e4320800b015a017c01a80610f2a029c6a68c55056a45d46c8888710fe55d442e8283066224f46c383bb049e367a3cac19700ba018c22e84b9001602b401b87948ec70174031819708ba12e400580ad006e127c3b18795814e35ea3b1c1970ec6017401a8061050609b46ea47638382065c02e8061056a19ac141826d1e5519ae02f80610671199e30e84808c8308340cb89c312fa00a44e3862511da190440989608c8308340e088ed0052271c0cb89c31dae21fc80c93e51286221c40493e10b921e7c02f805d00c2018c1db8c5f222e51bc46045819b1e094c78843bf82fe37ca1dac3250e8e3cc20e0c197120e2314136805d00c20a0c106890d001602b40e088f7014e363439585551b15070646283a1001601740568197120e09b403082831b0a029c47b4197876a00a448481c111e60da43858029076a24240cb88850fd623140e088f3072a0da443f90192c9e1a6c37641c1876a07040cb820d121a23141df8887110a1ea43f5945b11e221a4342867b0b02229c10582670ec50efe1da80291212216462888a6838308341da890d0cc200a44848033006e0efc47f81c110de431c8af885906c60da44538afd2a3e23cc31e903e838300a41da8909077e23fc3158197041a2434462805f00ba002ca2d88f1015a062c1d08ec11ae60eec81a88f302f6263a0cbc029076a24242e483bf11fe083448688c5001e01842e689032a4e49f40e081d5080e0e84320915f110e1ea43fc819711ed19061da802912120834486836306ea0da445386a311e51696a8d886e8b0300cc01b915c877f00dc01c85a4876b018402f833900ba018c192818b0a2e3a8a0afc20d11da17242e6952711bd00a60148061076a277402f83390b021902014c6fd00ba018433382830c720ed40af913f000e19842c080ab00be018c28b89dd0672088c1df8035006600a401c88ff113a1e547d78de51a8e36c4194832b07e602d49e146678cce19ac5f78581076a00cc01b86c99e7a34e41158ef08cd70ed40198037048216040af86fd00be017401a800b001e018403186390cc21a441d79473183e21ac30f822106aa062c0b84667876a00cc01b82410b02017c03089dd0672229c320c3250d923d922c0c3b502be0efc382805f00ba00cc01b806100c61cf44ee85f105060ce412085810c82228c45388bb064a09b42ea8f2e8b030ed4030815f00c60efc39e85f100ba0a0c4ee8bef0b02017c19c94dd1631160601980371dde34dc1158f3a876b0e2c1da441997de09b445143b5870a0ed438985810a7a10622c0c063077e01842f6805f06721c1433388f316ea0c9433544198a7e1c4c03183bf00c20ed42f68363071a44fc02f805d0316018419c83bf00c612dc34983970f7d0ed6389815f0cc60e14030805f06720d8c1df805d00c6441c1c8818b0b02106486583b50be21efe3df88d9118a238c2ea83251ef910660af83bf0022018c1da84191249160602f805d0316018419c858111e50ed60af91070722198c1c2806100be0ce41b1800d00160ed4865814d1076231446588d5064a56ca41dc00b00ba02b441d88f313fa24c241dc05f00ba062c3dfc7bf252a3d1480c88f70fae3fea3dfc8fb0b030c9475443b58c7201740af83b523b2198c371801100c615a420c85390b8e12dc348838d29510ed61c2815f077e003c030806303aa0ed436f95270be20ef441d43b5870a018402f833906c6057c1df870500c617b41da86390e7a198434682651252219c2c0866711e624445ba85cd0f7d16064948581285a23c2433c063077e01842f688d911be19ae2e68f7c8b030e4c98e9158876b0e14030805f06721c4c2c089290769160649e814112450ed603183bf00c217b47be83b5133d0c5614f8316858f084c10788a282bf08341df89ab02be23042c0831503460b1a2c0c20d02be23041df89ab11da0e2c1c2890d0f86250a18ac20d11da057c4608267227e00dc7748371058f2774486415f841a0b1c476815f00ba00cc01b80610c8a0e34a8e951f04ca0a0c33b903f13ba250c80a890c858f08341df89ab00be00dc03082c7121a0ce419286c91dea3d940d1838d11810b1e10682c7062913d6abf905f14c10ed62ea85cd13610ebe31c86610d19096e2ea8f58842315fc2c089a7157226da106c66b041a08441da83ae8423083402e806104b60a0c3358211006e422445d888310ce241a106c05d00c2096c141866b077e08441068037260213d433390891166220c43388fe89eb0844980866b077e083480b8f8f09ea0b1c47f486786fe27721d7c6cb0cd60efc12d8211134624f4483857f075e0a2caa28891293e14f44cb466b841a096c4e0821104da219c106889b0cd622f4365820d04b62704108865b2602220cadf89a7121222540518809111919ae106805f00c25474335893f06f6242419c83251e61226e12d805d00c20a0a446c03700722cd42d386212921219e12d87170e7d1f9e05190128d9300d401b8ef5056e376213fc28b2005096e10886cb2b7e22543d4827f04b6099c10586c906c627743b1d55f11ed1b2610883a304b6) (q (ReplayFast.packedGroup 6 0x2ca9b4909801657c2483c00b2b410f7e00583de9207002c98f48ff8016531247dc00b212523de005948a91eb002c88448f3801649ca478c00b288123b6005938a91d3002c98148e38016424246fc00b2485236600592be91ab002c95748cf801645ea466c00b2119232e005917c9193002c8bf408d80160232462c00b2115115600584549183002c84148bd80163f6245dc00b2079009e005802680e3002c03848b3801618f498148af951a099c50a48ab9a7e089c77d48a78cc20f12045c08b08b5228e00587a70f291f0637f95d085e31f04178489d8d721ac435b86ab2c21226e6448714911b002c21f910290d735d40bf8e0690cf18c484042c782520b1a42ec29917ed10560108414907b152483c4149811205223c1c6130f0512a631684a890770dac66348138a9e474a3dfc0a32059124608b84908f7b03649ef4033814600ca3bbc5670eed0ebe39e83ae85470a8cad547ad81462a4a3d0c0a324091e5605191ea8f27028c98d42d781460b5a16ec0a305b90b6605182d88d8f028c36347638ace2c8a2cdc0a30b351d661d695688d8b028c98846878146535a335c939126d19061be95588be318dcacc45c581464b122d4c4dd1d6d169e31b94548a031b14a8944ff8a923fca25fc6272a8512e600584430406447a248c0d701e911fe17e91ba88df3b0c77081851ae91186863900105164bf42fc8340883304dc93a90f487ff1b94ab643b782fe37fa1dac6a50d56141a176c05700aa062a0a4c00b043a052216dc0a305b50b1e961818a850b028c82a425b82424e7c17a810d022213fc97d424f8bc6455a0e4c229039108460fe82cb26ca41ca106c02b016a1d320e0c6e90ada14020cbc40d25b1057e186926f0621018e016802b1a0d0186367934280bf1fac3de86d1063e50c417685c92a310176252918d0a8a1d52029c36b041e118441e83cb07fd00e61b39317064a069a01bc289063e498a01ac0a3053a0b72019c37f202500a63228241048e064c0dd40119aca3a141298e92801f4e4c189400da34a1712005c0330016004446c400b801600cc00688c900c2003c0ea80291196057c936886f28b50036029800b005200cc4658369001a0a5c23f8319002223649ff915e8023002c02980290066232c1b4800d006e00e43c991f90c4218dc00882c70069014e0148033072e232a019c053005200340198c4b115d014e0068c4b00a6002c0068037007218843c9846e80a7002c1ca836904260034384887f111640648058341050e11fc18c83d280670e84019826700160dd4014800d00a624ec7d6831908fe0a5c190891080a7082c133800b06ea18cc01ac709001a21fc445901920160d041e88287063211fa019c035072a00ca01ac0370072003405187930c6e099c00583750c6600a449e8651111a3d7442a4033806e00e400687930c6e099c00583750c6600cc8a587091246222c14b900b274611fa019c0370072003405185a70b92002c328935480533024006401197de106445d400b801a028c01a8037229a00a449f8687005223a40068297050a11fc1b183950632002c1e88267070e22f2005c029001a002c474801100a6269c4ad862d04221f5c42e8976802300a40e0800b12b623a402e8063138212fc3a384a504da3d42005c00d13ba065c0068037106a00a400680a30b52269c10689c70022270431d805f0066096c330868f13ba1bfc005800f117a093c30f837d0441096e01b8039200e32d2127c029001a028c2d489a70c5e23a4105849b12ee15fc229899b0df2151cab8882f0ae100ce014800d014616a400889c1049e18ec4748033007225dc4d380370d061204223861d08a609144cd88bd0df2304c4108a60849f00a402f89770016017405688e90f5a070600689dd032f0e1c89f405f8052003401b826511d2099c41a88bc802300a4474826d0052269c332805d00c2018c2f882830e8e096a006c02900ba002c01b8061032e0704056824f0506017c2e4800d11d227044bb895b076e12e413689a7076a22f2006c197049e070400688cd12ae251c76b8625110e2024603400d80be17240cb83b70972003445d85d51165003602f85c9076e065c00688e30baa2362006c05f0b920edc0e0800d0ca250443d084a312d9003602f85c9076e017403081970506002c05681c1001a003c00880371546268c5f783b58346029c6bb405f80ba01840cb8283049e0704014805f0922255c25c88bb17de0ed2248c49100ba01840cb8283038200a402f826d076b0ce41da44b980ba01840cb8283006600dc01c80630c8e091430e84bd090112460cb81c1005223a447188cf0c4a3b5c443880919f5093e12788cf032e25cc328802912ee18c40e08ed704da221c40484a50cd9093e127819711c6193c01488e9093e1244a0888a28923065c12788e3093e193c01488e90c62112402e806308ba12e432081c1001e00dc03087590a8619ac40988870ff220242488669080e17243df927d03ae237c2d88ee48cd700e40e080371e0200d46ef82b50cd63db23acc197049e238c24f805d00c6117425c81c100be00d401b803900c21d647808ddf056a0ce47b647598f2a19043b18759032e093c471849f0c9e00a4474863100ba018c22e84b9001602b40e0800f006e01844098887101219a42e487bf2a4e35ec0ea83070302382a409c6311d71) (ReplayFast.packedGroup 6 0x10bc2138fc295272a5454943b7876e35b254ac0bb016e3412549cd21016a35b2545ce4b1aea05cc7034a539bfe060476a43b7876e3aea527cd631be6060474d41618c4a0582525c27104da2752524d2cd22bd291e138826d13a1291613689ce947b387c72f81731b2928ce75a8a2b879a3aa22f7c5ef15fe01c2513c4271f752866114809893fb01244fe4a0b844e1a52083c0d7020d27f6478802703220b724fdc1171c0127a6091851493bb04aca0349d78a962eca1c9cb9907262d624e3c42b224d270e39587409383182c30b848093773a9474d83cd1d61167e2cf8404936f010401e8d60936b079c0f88e8493633a3c0f28ea6935f07c4ac14907853e241a4d5c4c51759228626288a0934f1b9428349a38f4605e40ba8d50933f267c5298a4e933f356c6f481811c9124860c08e8c91572bac5458b6d28be2eba244cd8d1cae05cc70b4485969612242428da68d931b2449088aa904f12742a38571245220b22acc5470eaa1562334c6fb04261944a498f5e8bf717ec91f465d8c66082c37a844d0cba19a4413888710b119a634e93588833152c22584188693189c40487f108ce0d24334499d81461624373931893371be4252844b0cda215484a963f0669265e39e838893270dcc385498f8a82134ca57816b07c212024bec02d278525de2ce943f270524de97d935a8f9b0e5c87a81370f9907e684f81f9126d25ce24e8a2a92df011c024830c92db404429049618ca2193c3258aa0916b34f4424c849044a08ac69a4849957a34ba3acc22b0d2b164c0c44601a52616de25284a316d912a61138d3a87f7060c6f643b9855a2a221d9c5550aa22f8a178d12517b60eca0c4c18914960bc41c883b9147a225c50c84c50a921d64411851b0bfa451c42443b9956e1a540c48a4b22ea21fc7ee83b887630ec42ab813707f50bc62db8a490312292c17886cb0952282c83b865b13ad12a60c484a9149517d614d81b885e318045248189149627ec17889e91862282c1b98289073e1b5c45a85f5147922d60c48a4b116a22dc2a1853b28ae18c450c460193f60bc44f4818914960e7c29e860114790bc60c48a4b0dae0bc4a539255147a04c44eb9495112258048f98a19109314fc52441898b6e29240c495291479062629d818884c313243e041899432292413081891416529c4f48373144e14e6a8d882b1ff109860c48a0b077627ec368832122ea48a4442418983120e544eb41898312421c51e4189831228cc2a88848831322d44eb821312c20624524870b29da21fc4f490192a7620920c4c9d704c21cf429c8a47031228624b0c3690d2921262ba882b218e06a434ac53d1491069e0d3929e85e30504505426193ae09844fd8321144e029c1788d95015e030475442f184c2538c05790291ae909864eb826114160eec4349107148e09f42f382f1148909861308a490b6f1a5429e8a3c84c30da4130854323d109861308a0b12c2476452286e3219a275c52385e704fa0bc62e7826d1eb1098613089fb07764fe2130ca2713ae0e6c19091d9148a071c3668261148e4cb451985b7020a0bc442442618b9e09821a0c28b06ca0d0243ac45710e922062bb88810e1125860a089fa8313189c25281888d2b13142a5912d21a2289a27fc1551d3912a61dc8891218e22d43658961147a1a5427f870b1466130437484a906e627a24b0d175156d0ee62ab83b913ad014e145805292b748242b8495783360c6416b431f863e1b443784955898a251e1fa91852555250e0369206927f07fc10282da90cb0a2c432493d87c2100249dc20103fa090249cc6390cc21cf4345493790c60b5c14d81d4926b035c9ef4931816a4f2a48dc0bb280524061cf8fdf250123762a9924e88c30db423045fb8bfa17ecaff48b7828e248a451c27104ce2a52450c7590a922b5244bc7590a925602431c29705ad1c860fd82d68c031b5c3ac88230a921bdc262851b0bfa1804390886311211d662a488972161178e077831905b107ce0f9955a80ff01fc05041d183a2178ca9941b586f651ec10c82992076190c0da94fc8bff222c805875889530df44514469872a54aa130c39d04da098215ec2bd1326237429e89b4857b23744da893f005600c4225893908d2240415e8b7511ba26d4313862d0c6a26bc4ce88b7071a51644dd84c506ca17fa234c2bd16ea23744da88a1005600c429f838b126e255422584a9133a24c4234846d094a18d44d788b70be2516414b89bb202e246a254c8dd136a14fc4aa802b005e12a215ec8dd136a0e1449e8645057a14fc49d8955126a18b44ce42bd91ba26d448082bd127f14fc4aa42bd91ba26d449e84c52a9a203c3db8805217a08641c2802f005a1484098835f050e0c9415e493d916e23744da853f12aa18d449dc8dd136a00ac018853f12aa112c49cc46d12631fbc3f18930926f23744da853f12aa00ac017901b0952267249ac29924b524c6262954c92530afc8ad822e91bb24a445b8375125222dc319802b005e468c443879f045e082c46e4929914200bc018802d125225542be899d11e624041b9870b110a1f8c3d9954d0d420afa494c96f0c6224a43f888870e0d24a601580312a011e9e1b9836915b5002e00587a6904b002c4124875801621d2492c00b1755248e0059498923b002c6a148178016205a48cc00b2c31244600594de921b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1274b1d4c3b8d9630ea6f1c427100137862708e249bbf2ad461081c716b110861f284209bb30c5c18893bb117537564518a1c9ba7099c51b4c2f97ae25b46174ab193aa2ac452e8915155d1076012841c9ba30e8c1cf8a6e9b9b0c845904dc782822cf2408c8112a95080eb098f5e83eb07d41019526975b2eb4a6d4ae9a46e2ba2156c3a30559370e1cf8b249b770f8c045446985220c84234405f8512017a2cbc31b0b2d36e6a6183169b5b457c38486330311369e0af81d720ba0a5c18b4d5388e62c8a054c38324f100f601e80a89a87350c75f41839aa639140c18de89b4b27ec6e34da3805a47ec3de40b5816a35d26d0c1930b35270600083eb1381367e1d08397073a299a2fac94326110b0e2fa82c3037d365e0fe81b698d71aec66d82dc989f31ac0bc8c4e9af7391c75e81751c0131063d08b9d1881355e6bd8d571c5605cc6d04d5782ea05e46ab4d6d927609043c0c2cb067107260e48e708edf09d46b6413d81b201dc3de876f0eea1e043b4813d06ce4f2a6c8c193163929262eb83f3149134466888d6486a33af472381791add03b69308351043e03b40134d499a9239ca6a2cd451cdd35ee6ae8e6702fe37aa6a4cd491ead07267aa8f951ef2351c0e48de49a9335246f38f9903923dea6a2cf531a8a378c7c98f7703931ef495481c89aef1834309868e9ae7033c8144d6d9b4639a40b98e2c9ad73e9471a81751cdd358614b82d89abf52dc75e4d598c1e18543474d5382ee05f46fc4d519c9635d40bc8ec29a2339040bc8ea08607039418181128797344475583cb1d3d01fe064823300fd353647d82d894f3037401344a994f23bdc2548f369a8739240ba8e029a4f34546a18d269a6701a4ad4442988523ec2696c0a3263129e653c8d3304563baa53cc229044a34b21dcca790771350e2d88d1e9a7b10e421983e8998f18cc6634d3b8d964bfc37748658df6219269bc2271cf534d61e68e989a5f09d475f4d2b896612c4038404f80da013a684c6751a1134861e18c289a27085c0134d119a220f241e38e929a233a841e68e969a1319f4683c0cb00fd34168708c92903b113440e962899f70dc452a4cf9970e12745bc4b238cea2c8a67bc60d0c261a4267acb5902822e62679cb71202e2cc2677d2b717ad0ad615a822713c100e61cb80388bf7152426285fa862b0a7c18a831099db04b486e4315825a0ccc96193bb11760c52591c67d0c3d2b565918b9d01c62b5221fc443087e1a3a675c443087e1a4a2dec39708c21f642de4ce9875a53b2673c321064a2b32672c27704f201c25f4c54b0aaa2fa2670c631093a220266bc4730d2133561ca964e90e71c2c43f90bd1fba21ca480c31b120133361d28896998f18ac0c44cc5a0ae2a2a11ec23d0cca1e3c97b851699871324ae04cb582f635a2560cac10a8108f60b4823c985b30b465a817502f2356265acd5f02fe37b2616cda51c5e05cc735423d82ba08f4616941302462a2c9f880ae868704dc1a14c2d985a08f40b48c54847b199411e4909abda2422659c90d062130b63328c2c993743b464d41f583ea0a0a524c62b14910ece2ab83b2882b0df420a4107822e041a5d9c6e31765223e31c888e92ef07fc4bb4cb188a257ba655c11f220920963b18824967716ac59d43df86fa0f7a466c35311991b1636686c4902f1b9440b49198dca2462481c647120523d630e88f4877f3a5c1df8d629953155c4eb4275874209d2653ce3b1ce605cc6da4ca3a89e0f124e9c26d04e2274a64fc2250452344a64dd09f03ba0a6c16b45f58bea06fa64ccd111a1a05dc6924b4d9c96381c0bb8ee096972e1c1b28b00890b12145a68b4a992b0f347be4c939c0e3b840c08d74868713141a14c35986a3c6a644c625285e1e324bec2b312f92f6e332828285630ac45ed4c3585ca38c2229c4530ad10ac661a8dd105623732642c6a90d761ae44644c6d8c8e091a634d647213e0912633c2392aa131966d68e6d02e638ca630ce231b2e05cc7304a3394663a7262fc72f18b3392c70381751d85315681b8e9c98a73a5c0ba8e3e8ccf183c3334c518a521502625d1670a6d0f2e1e58e948beb0b642fa82d491831aec35c88c0988323c416c4c3597b60adc1598ee6887710eca654c31808600fc6fe4c2980f61e8a60fc60b0c32092211dc2df062508ce119823b0c3d304e3058619048d3026961879329c5301e306921a97ef1824afa4bef810e02c25f1c19303792f769fa93f302992f6e7748f27056a374a5d9c3bb25652ebe138826d139508fe11f941a962709b49bd4b118cca2c4c2ea8b108cdb3f6c336492d925a36ec6e082b11b852eb62e785d518512c8e00e8b22806300b4018802b1a111db69c2877f0ed926d64da8db9023237025d5c4a32c692e7600f951096c70d4c35f45d397a6174c0c44b35800209046208caf196a1d6464944ed89da171a591c0210299294e5298d6c918303b446049a382ea390a020c03f00811e8e3d189a31ab605fc6f44b19813a01c256ad443004d1db62c686be841b050c01340a9841a1db40544041808200f46a9492d925a0acc15a8e7a957b03046694ab9894a128c4a4486b90d63b0a55bcd61124237c2551c0bb016a36b24dac11b022e37d24d8c9b5136128065008f0e954302cc549804500e128062178a0094f30ea453c4a95952a3f3c2148fb6952b) (ReplayFast.packedGroup 6 0x9160ec8cc903b21ccc04686af0d72186435d86a902b621c412288c10379091630581d90c221ccc122868f0d760b749dd847c848b32440ec86bb05ba056c04686af0c221d14199873b05f201ec12a41d9848a1ccc60f81d8848b09140b787330ba509160b786b90c161ccc00083eb0d5e186435a85870d520e1c122876d183f489464547338e66310a460c0071dc91cce6488005011a185c35c95c11581100e30c860b048a184435787331a02318c65b89f0811b100c04688c102c605a40b3871325ca26f460f81a518992306201808d19221c4e344824d000e14fc87943c7849a3242046c08d02d2059c0b1840302aa4b944de8c1f0d5e1ad4655941f118103e629e856c811b03e4389808d0c161aa438a853d01b60f1a046c0f9000e100c1008c3302d60564092808d21b930ce389860b0d5203e438a8403000e14f463590df0e7a15b207cc0f90e2632444e183c695fb00041f586bb0b0e0b5c60f87c519ba33649d58cbc81f3100c3898afd02d6056407c4afd8b0e163457e92a31dce05c257ecc911386080435786bb0d524b1c16e959d195a0c5a389c71308062bf40b68c3302ba306435d82db188a33fc3a389c304f205746278c80988b1aec16d86110c16317260cc5870b124f3c6484afd82ba05bc201816d0d5e1aec1008cad15fa0e1c64b8c8b281e505418b4afd995a080435786110d761ad430593b506665674642831713861a2c9e048c198023212201c40302d605b40b188c113d327a466448c1880605b446086a90a7a161c2c485e71dae15b2460c40302c62302464c443278d23064608cc9080623040b5800b119227a69df8c3c91931864305816b048e1aec2c3858d0dba232460c82d71dd9232630585870b12179c30886911386320463a83c918f923060b68403993a485c2018007193a1aec2c3858d118248940dc82dd2b6a3322460c4030e271c4c6484403993a1abc35c86bb0d6a1aa44608403001605540b38afd13d250044644c138236368a57ec6190c16059c12386bb0b0e16242f381bd05ba3ba2460cc9d080633f446089e915fa06f4609809b1a0506f635d85870b1a31140de4afd993a2304305861119fa1a3c21f84030016186435d858705ba090c23e8ee891831d1c2018cc919fa100c0058c9d15fa31bc609809b02b650544604afd8c161aec16e861915f933f62018c43993a161c2c48443059e3322201cc9d080633f42018c9d18863bac0b7815d1c593bae64e86110c1604b43a3843f0a2d310e0b78c4319fb48940ec44038806327630c86bb0b0e182c2c68eeb19fa002c6458167048e327465782d9037a12ac59a8a0b079a332a255c5870b12507c25585ec995f1aec77b82c718de0b7264ec6190c16091c35d85870b1a327416c81bd1dd2163430c860b048e161c35d82d9037a00146574c9d8c22182c3a38c9d1ae61a3a77bc0071939313e0578c4e9c5b186435d860b048a38b2775c169191538b616d8cff8c321aec4e18fd481f34efc092820121ba307c046c0f9180202322e9c00107d6161c2e94caf8f8a0ad264ec6bb0b0e163436e82dd2769325e10086af0d721aec35a86a9258230044644c5d8d1638b2622cc6f05b12bf61218eea856b1aec16c8afd138200041f58caf18ba325c6228cd9056a32f2624c0010b0e33fc624875919393bbe4e0854099bb000464b859319b931ee4de86bb05b6186400588411dd90f1e6408c7b078e31f2776c7c518f9340e0ad88c099bf002c3e24ca1983e3136000858719be340c626875919413bae3e28cde9dd32cd43e28a0a987f08941148c3e8b1716342c5854111da05c20ecc00107d61abc35c86b50b0e163435481d90ed9310e30c860b048a00041f58587188530f660f80010b0e30f2505c0010b0e311464b8a0b19b93b9e628815b13812b0600083eb0c2e182c5604ee5a17e1502637c00107d6182c2c681fd24811f163e292df25c52b063898ac0987b31bc63e8c3d0eb2323a76fc23926793b5e31c933e9da7412c431830d0dce54c2621cc43196e06224f4c6110c1627a2764c6110c161a3460c86909d8f19845144de3890e378a75bc6610c76477c5f74cd78dfe198431d8cd70c3d27a627889e89d4f49e4395927097df2fbc30f4c5398a637ca4f4c43f13d13a6e7208d6502e637d26dccdb9062119fe38196250cfe187a4d1ceab134637da23ec47d273928a63498a290d213a4e98a8304944f10bc5134e858ad250ec2b64e798cc215b2736c6e9062539a6365932b0de1399e1298d689cc3406c0144b658da22d92721d1dd0a8e339a659c6e9196538b6b048c6302c902d605a8d288fbf4fc476e41dd83ba0752127c60f0fbd077612781dc916b16ec80744f389e63e4a34acf971df23e1c45a869496cb1b345b2415f8dd2057a11fd3a9047d2366281804b11b113ce71691dc89d313cc2744e2d99ce1574a594e259da610ac7634e2387f24bd24f8c9f10a92279a69bcd191a6e3a52603c007180d0ab61cc82ac975f085c46749ed975e27b270bc50d1db9301e10c864517ee301c30f4e0b86422b3a700cbab24ad37fe25a8bdf1db137f60d1862f045d37b602c8057067225ba336c4a50cda15da6f5c71922192f7e6f58ba9094a2f7a6f5c4a325692b46570814115a12d4e0a08b5290b754d49a9886f0bee216a43ec6cf294a21f2203c5c9080e37a693e8b749bcf)) (q (ReplayFast.packedGroup 6 0x17e5dd826d04d610f41d08c3d07762cbc19085b5035248745dc8aed00be1f6a21ec26b177619441368363070a2ef45ef8c8884d72eec5b78c49072a03fc13683d50fae14f4a9c8bb4835306a45b78c4908d106a62da8bb90cc61b7c190839b04da0f5c3ee87db10a21fac50a9485036a2eda0b0c73d1c2d03fe5b78a8d177a03fc5db862b06d20e544a6894b0e12221c442887f1112222c40487eb20321d44805948d19aa1a6c37686f114920f542ba857b0bb20cac1358555100103fe5de81a9151a2dbc37780ff202a2bb207fcbbd16de0e5407f870d142903fe5b78bbd06d248dc2e480ff1772177c5dd865102c103fe91b91f9087a172414b8bbd16de0da44a7865702c22eec8d380ff065e3392377cbbd16de06a4546826504da22bc5dd871d0b92177c5dc86cd0dde0c6419295af15d91bbe1b48395129e1bbc437900108c23354576828701fd1c761ca923715da0c949f2871d0f8e066c90a95510d4a502491494250d9a2ee20d4cb6f151a2cbc1b4821320d2440444581a898930d946268aec987b30f46248c4d16de539ca538a1506ea2ef4b079473055d31361b38369142a2ef41c4853d132e0aba624cc3f0a1a3dfa622c3d31887546c3ec4c3d987a30fe1d08a8c987b2bb41928c3d1d563a841b88365066628543518b6e987b2bb461e837106ca28545b781551fe130f65768325058e3d6a4c7d1df131d255e445900b110e1e7c116895707a130ce2d48edc855b0e645e441cb83960ab260fc6770c312c66672863d04320e04a3c824703fe2c6260cd4e313750ee61ba885904e242d2156c2ad0771302610d8d1297df463ca7949c7938e2d32187c6ad061d2f4e0ad95e896cb2d5c0a08b9696c7028ca3f4b358c7a192a58ed503163a534c16b4b2386e60dd44f34afd8bda1a2a572c37514112b8e1cc8dc295ab05648d84ac1810205c2468c8d114dd292eaa3815d251d29161be87a0801b04dc145836d0e12003443f860524d1286e52595649147228c505ca451ba927c636086e70b4d27ae7c58de11f2527a6559826d1845271e8c78c929383589434040018002335a4dec0011d25266e0008eb6931f00045f7496f80022b9249bc0011aa519fe000867e89d30004274407f800201fa161c00105850c2e000830a8467000411949258002341a487c001164524260008d2c919b000468448c980022b52460c00127f920460008c088f83000449b42618002098212dc00104b50bd600082f48f2b00043e04409800210223c9c0011249165600085948edb000450d46038002180a399c0012c051c4e00094428dbb000466046bf80021e52074c00101d10bce00082f281030004040468180021a0235dc00125f50c1600083048d73000494546b580021e4a357c001254d1aa600088cc8157000405540df8002037a27bc00109ed13be00084ee8c97000481f461f80023b2a30cc0010c3d185e00086be8c2318cc3188a208c17157c84245e986a2213c6bd45d387b210422e2c63716a916ce30786150d151636089811100360194056458b80021bfc3928b62803f007c01284571179162609282cb21b9161e13683d689e70b8408285111c0512ae40886cd0955061e1ce81868957192c2d94403a9ea3b6a0c1c1831a850f7e5c4849f16f506161ef83f702fa06146ad43f787be39240bc8d7087bf3afc65a8e44878f10dc8874383864a382a0eed05103b90c0e4b78cb283eb019c0fa42b58d7a242212ac3030b8909161c18ea683b3154491041bd8d962d920d2c2311b2105be05183de82cb1b8c9cd40e18c4e266a046c0e1131d002e01689c6800f047c98440058b262682000c00505da0002002c00100ae0fda000c5870c1616243548001001605ac0b68163000a001c38a8cdb279e30f2002c00102c6002c1e3800102d60012005c00102c60004046816b0015023600088c91915002e0b689e8800b1aec35486b9011a1abc000815910e23bba000c08d0002001400581670a7a05a40038cdb25ca182c35487150b12161c9e78c6b0d5e4414487811f0bd2332c79293911c863124279400b800a00040ec816502d2002c97289bd02de093412a416583b20014000808d0d5e1ae435d86a9034a27040aa88710a81001600086bb0b0e16240b28005000e059c12281bd166a0b745058c3f031214fc15a8c5713d62afc4f042b5800e32ba122c4ab000100160b286190d76161c30581d9048e00140de8b3505ba337c505400582ca186430581d9048e000435d85870b1a1b7416e8245000a4dac66f82b4848b059435d86190c160764123858d0b0e1b7416e85890bce000404686af0d721aa4764815510e2100a0ecc167000105960b4800183b2000460c8165048a001c66d8c3c84ab270457e424583b200040b28c91049a27042c5416f937a32820b2c617011a1ae4ae081d919221c4c560400183b2161c2c692a302de095462b808d02b609140b286bb0d521ae435788710016306416e800107d6174c9c88c8d18fa2f4c4f8836715c5174e04681d902de056c12a86bb0d521ae4357887118f6150212ac1d902de161c2c692a30d760b7486e812d191505962c3858d2546306435d82dd04aa315c0b28c8e84ab161c2c692a30d760b7486f42458d761aa435c808d0d5e056c43881d90b0e1634951816f0c32001c420854083b31864305873303b2091412381bd1879) (ReplayFast.packedGroup 6 0x4342417cd8b090e3d3a3dec27d295a018a3c9c5df2a4d1df66e98aaa8ee3032c05041f583ea0a0a364c0a311e2185a33cc6470c32086c5d7466d8a8a41b2101c627094a080c9f242db85b60b5a30fc72b1f9117ae2e98b4b049a0d9429d8af50b3e298a2c1c557240109362e98ae7170e155430f824d09da196490f424d8ba6187c5c3855515ce0d8c2f585830992159c29d95ed0cda013c25a9309219a09344dd8811277612da336c567170e3b54a068da9014e2a1a2c1c5d3171a14ec5bc8b87254a20bc3fc8583150d187e29d8cf88bd71b843718b8d16563fa4a6c8bca8ba70da41b98add0a7641243d345bb9056431c8ba459fa6523fe227fd17511121d448fe44eda09a41ea244d04d163d11de313865104da19b2149c1370a96408c80f88230525114e75e910b1f4110ae72c81771c3110766129515172900e652180391731106e1928ae086ff0a641bf94c8863b2dc40a08b3081ab1ba406a8792853b3aec3958ed8818f031c0c542859cb6386c0b98d8e849747fc87f86e10d75038e07191fe841b0a7416c41e7a306018a0f2cd7500b6092c6d841af8506018a08ac28502e1018e74e806309fe1224a008f5481b3031c76840b3886e22d42dd841c80c7018c0aa8e5680c7047c55e811519a601a49848f5102c6375c65c941f25823cc408d8d8d018e34e403a80b3005a03640bd8f57273e018c3b3891b280a24c422e8f47044605a479e86c927be25dc2cf87711eb226f4500406382c6375c08a941f25823cc408d877300c605a479e4195a84613f4a0e4115957a36347a1815502f2395a083cdd12b09018eaa787bd056e3cc49dc8ef08063083400e8219070249843ee86470cf2187c43782a52182018c23b847321c221040c88025218232ac04f83810a7e1f74a10845d0446041c65589b700622a4c3a0942104461a8c086851100da04543c784dd0d0a106a083c9b71b9634a47668e911db23aa421581e5023620c2031c3810a76083410c884103220a949308647003a430487086790fba187c239809f02aa2a4c23b804108ba088c03181150f1e041c06d868529d23b140f34107870208349308647003a1c0c33c8219108206bc3ee861f0a7e05540318065032a271c2298edd0d8e13ba031c3810a7608340128219108206bc0c882a524c2191c00e90c121c219e43ee861f10de11cc04f81551526018c23b853f008207ec22e822311ea339445789b5020e036ca7494eb29e6352c52980990ece1dcc4d789352a42380c94294f4820f26d4549806300821174649856d08a61cbc26e841b0bd613b47128d23013240343b387730efa0c740838dc103ca36f218ecdf503ca37c2083c491020e0c74751441b93623b14a938051201a106c3e98d1d1a4e174c68f48af8702083415290c10a7646b41dd856d0e8622ba47ac3810a76083410c8841035e064415292610c8e007486090e10cf21f7430f886f08e6027c0aa8a930082065422e8223084623d48d683bb0ada4bdca7488af1a961a1467689fb03cf548480681e7156d23d6211809f21820554549853f0082117411189b511ea036ca74900d25ee1a144d848f5936a108c549804108ba088c38186c71dba504c28689b109de4034a7448afa182083400e8d0490df0e040ac926090632a8c80646798702083493090c1043221040d7802503f6027c33c92f502aa4f14a68883090a319841414831850619dc76e4679a1820e0410c884103f6034433c8282841b08343eec2a7027e4682106c09f0702086497688f520ea210486081fb0c8e1f747f891a1053e229c10647dd813e0e0410c92ed11ea41d442090c103f6191c3ee48018b1e2b623eec13f0286083401386791c45083647a878f050603f4066937502e20fe410647d7a6763b5a07fc39101fd1f1e31c873d2bf51366861881f0fc62e0c15b84d88ce70e5c5cc42338ce608ca064c0c91dbd1c761d095688bff138471b44eda3b2198c276448d86d217fc3c6427f8a7e1b2c1cc871d06ca09fc145848d15651c763658b0d20ee196c52e45a381be41cc2d1470d808e45b2377c6bb02251b56330936c86a71c0c10c861906a63ffc84f8dbb0b8d1926a3e81910c9227f2273c4e70a190b6e0b682da8bb3189c91745b5a0364a340c440618cca14f45d0805f00c2150c2a28bc9055e0252030c05f0a1a199429e8ba121ce01845e48b31055e48f45478b711f1e09b45778f55071209f2030c6cf0986421c99b9249105a04c43f583a700c22ccc5e792b116e511a63a2901a887b328c1ae426b8a7a15aa0b0c6d5152103fe09888a080bf017c5d08bbe80bf017c21e8bbc80bf017c38280fe80bf09ac61f8a8d02c2017c5de86610e1a2854ab081b528f618f45da8bb70262192c2a591e3088e483a135c26b177a11a45df85b515da0dcc2ec8b2f0caf0c6cab145d987760a7c94d8a1525422a322dacaed177a0dcc5b7839708c21f647fd446995da09ac5de837308d22dbc14583990d961232234caed04d62ef41b98469070208642ab8901165e0a7c1af95dd151a04c45da88312b8911a61358bbd15da2854802887f1fba0e949738ba884d72bb41358bbf087b0584546426b864a14f44d58bb4835313142a48dea82c3017c39e863902c22dbc7fa95fb15d9058602f81610c721cf433086ff10d24d8c1c1833312de43fc6ca853d1c3e2ed40c081732491))) (q (q (ReplayFast.packedGroup 6 0x1b8c1dd80a4800b004c002834f002a00bc01d913d0dc601e44899577126501e689e86b300b22bfc02d866114524a6c15e403b93020e8c469402f80260014017943b00ae016c28a8fa6805f0d3c4c0834f000a1994009804b00320114023805b03ca38bc7d18f9f084e00bc6ee807908ba035c1fe8f9c805f00bc154800500263e8c0258f9f084e01140f280b7008e38bc00a834f0cca060424887750fd212bc3189288805f00140098fa300963e7c213804503ca02dc0248f19008e38bc00a834f0cca00ec00b8059005e4cbcb0b8ddd005a045c08c84af1bc61ffc0f181e10eca018c77f9417036e08e46a04119808e38bc02281e503023ea40b98e6b107a14a4493899480f302dc25787ff0eca05cca0b8e6b02ae3502017c01900b634c477f802f08023e72017c0491e320784017804b1f3e01140f280471c5e00ec1ec80792c2e377206bc46502d6350203cc427016e045c0288de30fa6249c2074015869e0014332801300ae012c024803b002a0064022804700b607944bc86392bf6046412b80fd1a6210046e783571c5e3e8c78c8f9f1bba3bfc7ce80b7084e035c08b818d03c20f6402887571bc61d2c3e9845f07ea118c03c840f1fda26b21abc97902320e941d088ee869f0014009804b008a011c0f2834f02fe4b6c718434f9f46121c7cf42bd80aa016413d41198c72095c02c805b15fe17b449c40058026001402580450a8612142a180570096011c02d85170a0638e47de84e112cd0016009805900b6046415e834f15fe00144bc86391272095c2f64005857a004c02281e5000a029c475434f939200144c042bd82320af44c08013066b01140f280a711dd0af600982bd0ec6016402d8aff1d8e015c88285151db90af602c801300b62bfc7638057220a0af4172c0450096213215ed0fd12d507164b580a711ad04661c88119000a42c444890950a7e14f44a490c312d5001600986392bf6095c02d8057008a07940258005090e145c7de4005838a001212bd5fb002e006480d86c1071a14fca4b40058032016c2008d311f56001478341c580ae016c32f83ff0a263f22002c04b1f6e01140f2804900b2016c2f68fcf0816001208cc013008a07941c88049008e016402d81c5217222544498891108e1fac1a78357023226a412b84871c663c7c172892b116a17b41eb89b884af012c0248047186a218449588b51371046636591330026123c8e386590dee01140f2804b00922a542e182bd134215fc31591cf02323edc78f848b066a095c4704119808a079402580490076011c05b8487090638c478d8c35066a046412b91d4891f211c009804503ca016402d85ab0bda0f5c009804503ca029c46d440b890e16c478f43d78b9a21842438fce86af0e4485c8899201619641c88d3b0b921a4c13283d6869f0e4485c8895108e004c1a7840b00264cbc4dc8049008e0c6419083251256242c14b91a71cda0d5c36c898a869f004c997839121722244863834f08160c641908859064a247c45c95af1209102e32c804503ca015c02a804b1a76102c2e4869321ba48dca7c434f872242e444987eb069e004c36991c706af015402c827b0d250d3e1c890b911261fac009804503ca015c025805906ae172491b833908160d3c19288c688173dd42438f7086af1b4c376434f808a029c0f241c5872242c444890c712f245d44a4853b020725ac7f089788027040c38280130e81029614f916080270294009805700aa062c022872b008e14a43d14013814a1cac391856900ae01540c58049002a004c022804700b21e8c0a681c52c4a0d3c1ab8317066e0f2a0e2c013002a015c02a818b008a011c3d1814d24b237b4025805b02ba0d6435e8a7483870054009915282070294081874100ae0154395818b009601144bc9163074223aa081c0a502061cf407c4103814a14fc3a281c30e562ae408141c380ae015402c805b0e8a2bfc2f789b30a7e256400c805b07fa2afc8ca89a48207015c02a8045008e062c1db40a5891e2bfc0228049008e143c4b882ed133e0294499814712d6152c525891311a6071c6be89211c1d02960238045133e0054009833b029a1d8c4b38551008a012c57f8971113e012402388d31daa380c7468ecf1ae207140e18427081602dc05281028a1f15542a3448f891e173c02b805b0a9e143c2a9854d1319143e02d80570a1e012c02294268b9f25e44c085cf1026259a2e7c05700b6153e28b870c891f0114024854f091e1cf44c085550b9e1a1441788f11e3a36a412988ee8b9f012c4c085550092170c4df85cf0bfe3ecc478c49d107314fc4b245ff809201142d88d7d090e3c722e7c04b008a3efc6d984871f95123e025805700aa011c02c805b091e26044ba8aff0bde25c42e7883918e2140c4b385ff1f7520e6025897515fe25c402c805b00922cec29f8ab8891f1d14247854780ae016c02580450a2e509a247c05700aa016402d85ef0a9a151c41c848f130e1d8c4cc448f8946173c247483995fe26143b18994891f012c0228fb5091e36aa2a7c71711e21d1402b804b0092011c02d85170a061b2c4b3854f1e423ee441c8913116a25c487285b1268123c6025805700b6145c0228553284d20be0258045105e3d2245ac04b0092197ca2848af808a011c3d18a8b1386267a0d7c66500aa016413681ae90df193cb1e48318a8e) (ReplayFast.packedGroup 6 0x55e4018841d16b22d7cadc8b38883b1064abc94b306660e741e285b91fdd106667a9337210e20b4b248b2c882b163c5ac440f8d82223c84f95968817163c0de8b39104e2d12201c32d0366218a02dc1d10bc21eb415581eb002e1334265809d00b510061c686450dfa0aac266864900950ffe37e8909165235821ecc6cb26de42c20d4c6cb03510aae374890881ff14fc29e838d055603fc1118bc5055e0e2480d8b0b182e0c941fa8bf9157e172460e927d28123dbc1638ecc855703fc111853d184a155c3a28b0b07b2107207fc38d0a9603fc155853f1e7214645bb854b21522e6c1fcc2af20350aae29f80ff098a0aac1fc8ccd17490fe62a584190cde42f44148cef0ae10aae5eb95b716ed03fe28c80ff02620aac93840ff87f203fc93843f98a320aae157874481ff03fc1c683890a7e406c8778155185e0eec155833306423aa207fc7170e8a43bc07f927087b349c417590b687af128c7a643b9872e0ee21d1c3a10f350e6e71590651c690d5e1cb83d308c21f621a7d20d0f410cd6312962b081a210c42284ab218e215c3c683cd29c10cc62aa888085db09f403142e58c2a183c062c0c50155077609181dc85a309b403142cfa13a20b2002c0050d910af600286788063001401842b5800a302212bc0051631007e002801e84ab00146a64253800a310211cc0051a5507e600288c883d7001467241e5800a0ad20f0c005116d0526002814883bb001444641cf800a22ca0e2c0050971070e00281ea8363001443a41af800a0b420c6c005124505be002891c823300144884103800a2432076c005120d039e00285f081bb00140b740d7800a240a05bc00511f5029600288f280f300144764071800a217202dc00511d1016600288e280af001446f4055800a2352025c005119d012600286a8808f00144654045800a231201ec00508a900ee00288bc804f00140134017800a01c2000c001002e1cac39186bf0a4a00be2b48019800a0df442e40178daa005c00c802f203a00ec66894cd000a1b5401780170d7e00ec14c86ff01461334330863b1196186422a94e3015640a400c803d0b8e13a4201403d8532028c84f81cf007900ee33080170e761bfc36a802f003200ea01ec37d258d00ee31d94e3205202ac01e86bf014600ec07491b0807b0d544cf402f8032005c330873b0dfe00bc35f80a30c76263c52280df00760d540b1899e807718ec36e94af0c3100be00b80050532028c4658ad51489006600b86610e761afc36a8a9f01ce5084522401780021c9492c8001002e1c94002821d043e539ca53925506fa056409f8c4102b61f9c013866703fa0fe40dc401780021c94a7386df0dc21ac437f84b1083e001434180a308f211cc49b83e92be6087c10e8415004d00061be80050532000400b943b0cc21b8405188df0dfe240ca81932d09ee4a4400c94d30b8e07e493e4001800a0a64051802f0dc2232c000402f800a198431d868d0d2211040178739227a441c932887b0d6222c401d82cf19620524742402f800a198431d868d0d22110425982992522028c12a802f205e22c401d81eb059e32c4000835501d900ee002829905b20b5c0ff80fb1a5500be35890cd0a4a15a200bc00505321984948863b002e4984a3d835f03ba540c58e861d29a61e4c16b81fb04f634ac9ba93fb0d15005e00280170532028c31d86610dfe0d5447b861908a2006436f902f01d2134a00cc0050dfe198431d83550c32114438982992522240c002863b2a06534c16c82d701ba07ec013827b1a5606c40348afc802f0a643309291227a539c883926510f60a943588089000a2c74a8185e529a6107c16c8cb114f1005625188808027198430c401182e639ba002c011074a00442ab8011000a126c2b888291fba42c2008c0110026001400a89bf0e8a012c02486830b8500560088013000a1d043a286830032016c00a89ad232a14fc1fe40158b9a2fe441c401180260044017805700aa062c002873d00b2016c4578bdd0a7612da008c013000a015c00b8059002a004414c837d005e19f43448683066e2d8c522803b24820864a3d81572bd100ee002801908f5004600a8aff000a015c0258049008a011c02c802f0d121cf41988011137224ac485803b11d652741448f0d1c1a3c4c1cd8ca50f76160426084df0e561c94562898a802300bc002868900aa016c00890c1096d004602b80550022150c638818b00790046002802f002a016402b83310e7a1a2424d80b700f200441b980a5115902de02b8055028e062c45740118092011403c8373014a229419082ed00210296319888080f323f447c88c70cba22a201ec045008e100a009c01300aa001402d84b7097a11e429f853b08fa2bfc24d80570a2e01e49c78063014a02dc002804503ca126c0258049008e38e47918fbd12a23ebc6a3825303c610944b38101007902de025899513061d744b540a580ae016c28b804503ca012c02386e1265a141c2a184c1038a4d5c08190e880f3015402d84b7097a198437f847315fe126c02b8045008e016441980a5265a44144e08078814b02944ca89850ab225c2052c05700b6145c02580491d0100be002805500b612f2009c335130100160098005014a06bc4698013005d02964ba804503ca029c472403b807623aa03cc1c3151500ee4dc81c7125500be17682e4802b)) (q (ReplayFast.packedGroup 6 0x198401180298ade059c0ad8fef07860612011c38d17ee026c04e94450cc2191437e8109031614f40ad8ca90ada3fbc011914100960aaa011c3c3071a008c0fe83ca8047042419c89ba801f03fc0d48023001e00a403f810b071a191437e80df00b645040dd82aa80b75834388810927aa0ebc29e853f000e042c1c686450dfa415402d809b01ea012c17a83052a6603e411a820701d503e637e861928ca070207ac0250465016e1c686452bd2085c02d40eb8482090c23a809d0136085c15a8017009634f206fc00f01fe06a4011802900fe001c13b868903ba3b7203fc64512721a3c34580f90212441482b86450a7a32a4388853d0dfa3b6c27586af061607e41fb4029801e008c07f864500521a3c65589390a1a0532014c00f27d606a407f838d0c8a1bf401487d70a7a0bc4003853f009e05ac93d810f02e245e49ce807f277626ea040c04f261100a629e8568801f008c0d480ff071a19140078389251a14fc34581bd0102013c0144081871a4a3429e81bd0c8a1a2c29f80810fae4ccc25b856908660ed2040d60d04ee19141c6928d0d5a14f429f83c31fde2cd47ff889b004a022a007c02301fe1cf429f800f00de019c13b84b7199d00a635286ad1bb1003e07f873d001e056c7f787e502b6059c614400f81fe06a4011873d071a14f40148041001e1ba417d856b05e2518c697400f81fe008c39e81a9005201041c687110a7a14fc00786450dfa02040b8876d166a1ae41f3808a80070de43e787d10ee61da4048800300ea03d46a740818b4604941088d6d01be02040f582490d124f8c15a83e5088901069728d73199d00a639e838d0e2214f429f86450dfa01041e1830d01ee1b9c4f881d30eda03ac1c683c30052415c2b68ca90edd03de82081f30491010639e838d0e2214f4007864504461bf4935829f1fde2cd46038fff02aa056413c868920ae04bc00b842301aa1ba4184856b05e23abc75180411526369469289b112fa372206ac29f0d720c4c0c88044801f14fc37e864501aa145c912850d0bc21ba439e800f2b6a14f415584cb099a0ad430c8401011600748d883c31b4d003e32280d50a2e10fc912850d0bc21ba439e838d02be0f0c14f8313001e06447ff40d58a1a1ba439e838d0c8a04b406a8025003a0a84181831303223ffc1e140d5824e04b4036921727e2143439e838d0c8a016c04f84b70a1a026c025809f0dd2489432286fd0d1e01fc06a83c302be0c0c20b942481ab14f47f78dbb0435016e37486fd02e214f438887130eda012c3574023835203fc1c686450dfa03dc39e868500b6143490b94130246049c37487ad025a03540118c0703fe05c206ac2170542557412140238136027c28686e9244a1bf402580d50046073c356853d0436502447f83e3275e08fc58a421b8ada142a0e7c38d0c8a1bf430b83130d82166c86a95db08ea0fa206ac303004e1f741e1405b81fe03dc34281a9071a191437e80d50f5a450402d816b0556042c0ddc4cb0096026c0e7416b852e028c9f588c106020b6202dc6850c8a0a5ca82838d22821eb429e80a30e7a1bf4075816b03760f0c02d876d02aa1ba411d405b87860a5c073840302e240a464380690bda016c2b582f10edd06eea82815b02ce34820b5c16b1ad903ae1e18ed281ab03fc0d480f70e7a1a1410d80d501d606ec0ffc6850e7a0e3432286fd0a7a1c440ad876d2bd2090437383c303fe410418640eb871a3fbc075814d283e059caf48029078614fc10b89f1201e0c320a6c53d0ad60532075cfef0dd203ac21b85070d7a1bca075c53d0ada1ba428185050a7e1af418980eb21a90356342873d071a191437e82c727764b0c0e1853d01aa05c429f809b0ada053437485030a0a23641f28233842e116c30c414d85e23b6a075c9f10dd2533206ac38d17a6191437e8713058e14f410c8b9d029a0f0c07582330d82035411dc2f10ad634ba119c205071a056c014421baa1614f482a80ff01ee1a1439e838d0c8a1bf40dd81f90436047c0c5809d0ada32a46a2421b81ee03fc342838d1d5e34d475141bb81fe1a14acd81a881ef06a407f81bd01ee01b4221818b1db903de1c480f7058e56d476e40f7837a06ec07b41bd87120e340338279013a39820ddc38d251a1ab4352901b07121914b028fff1fde095c16f8155062604560918edc81ef191437e80f70c320e3429e853f20364a341c491672bc61a4413b81eb0bda04541c6853f0a7a4df494686a50375045635686a50492045411d41bb8136059c22d83e30b8e2a2c1838d5081ef0e3494686ad0d561a9429e86450a7e406cad2838904461bf430e82190436085c6d081bb04ee08cc0f585ed022a0c4c18890d507860fa43eb80270a8615a407b89a70546485c0989249125a2be452e859f2869045608f81f9022906ee1c6928d1b42102c12041a98a7e06f40dd8717078a03fc1c686450dfa06a429e82192af2567c7f782a50d5a050c0ad8c07049209e4342867704ee19fca779384835314f40dd81a9063a23442cf92ba835306a40dd41bd83761c5c1e2838921de14f419982751ed606a48ee41bb8a7a03fc1c68645037a51cc33089971dae51643eb853f0d5a06ec1de440b82ce28ca0ddc245166a3ffca82814304ee06ec012845a837b106429f840f037a10740da94b30816105220eccf5098a0e9cae544198832) (q (ReplayFast.packedGroup 6 0x6f405d85930273131426a40bb801a02440af8837255602ec078c00317b102ee1b6870e801b057c04892ef00062f64315800c812306f40af857f0df2024426280bb12c6257c5108b7b0c5e068c145836b041e175c09d916f23a208bc0f780f1029a024c0798767057e20ec3cb87b50f6204e489990190ec2166498b83ef00121d7c1748251037504ee1b5828b034613143ce87b310ca1bac15c40f1841e0dac14581a30c5e13143ad874d0ece1e2c0cf80f1034208bc3ce87990faa1ecc432901905720d1c98b813b05c61f0c0dd8599031e0fbc3a441bb8b5e07320d0c14d0125067e107836b0516068c317883b125204ec049414d86d601dc227814c8177057c0e084f5145d0246048815f14420c941d18a988123057c4b680910a961362048c1cf02be06f44aa83f5098a18b4225809108da1fbc3f184d4812322fc46181d314aa0e141fa862d0896024423387ed217a152c861409180ee06840cf813107ea1314316844b0afe1be421780bb01221d9c3f0875b064603cc0dd8805101e42f43db90c305760a1c147835f001208241ed855b0abe212c2d6841283a718b41b98709110a1f8c0dd41cf82be07060d18954837b06f42a5815f038243f45ec41c1800628849419197107d06f6262918883771314ac341a9a3c62c7a0afcaf709ea2c0a0a6c4c5041e0a2c3e58346825f129457b4127878a413a085d41f02c60d3a07ec7450f7903e610f814306b903d62a5855516fd03ae896918c815302a454480f708e214f454340a981ee00a453f855101fa2a1c054824d23d102a607e8a8701d62a1433080f501ee028c07c84cf09a20ad405486dd14f503e60148a7f0aa21b3c07c86b50de2299c6cf886d020a1ee440182ef0d42139207ec00301eb00a453f8551139a03d433080fd04ca042c093812f150e18e439e853f01021a42097c02914fe15441ba91e8824f3b7476d872b1abe3af42f491ab13120b32085c0290a1903f6014850d005229fc2a880fd2a06441476e8edb0e56415c75e85e924f60b3207ec0f5139a00a453f855100c63d4c74c873d0e563d9c5438f3f1b120dd40bc8f3702a6395207ac9cd00522a1413e82710a1a3a6453e910b07ad02a60148a7f22ea466c442814b150500a607a8a8901522a1c01489cd01fa2a1404e80ff8a7a0aba07ec0f5151202a454395d301ef2a048d98a7c81eb29f436580f509762a0207ad20311261fac36586f124960c94533840914ad02a60548a8501d71d3c53e40a981522a049c680ea815302a4544870501ea03da07cc3250642295c35a8a6681ef45d429d8a7a81eb19849a7839109921bfc442888b0fd6402c9258a670556295c2f58ffa81d72a0c48b917510b229ec4e680a51326295a054c6cb0152206454040a98d9602a444988910fd6431c38291e30dda1c2c42c8a830b92273491b85ea8153480c53e409d8cca09c4176409b878609d4761400f842e53da001c0030c8a003c33280290e8a57ea014c00f0006191429e95fb0cca0aba011c2f710c5000e32280230052000c331838d10be00c43ee853d013609140a1809d054a205c2b4409d8cc61b7c1a9409b8c8a008c01480030cc6192c36f885f0fba14f40078665071a1bf439d809d180e422404d815b213e498448c8782813b198c36f80310fba07d43c7809d019a03f41a981708007008c014838d10be08643ee800f0cca191400194770492059c0ad82450f1e01ec086899e8007008c014838d10be0ccc01882190fba14f419d800f0cca088c38286fd0152316c1af815502b60564603919103f64bdc3c784ad20b2043428b8aa11b4a03ac7578ea323ba152c6928d4b0566000a075c6650a864eb480d90331d523ad41598b111dc502a635686b30d7a03ac0548023071a1bf40ad8c0702aa191438a80290b16003c33280312962217c3ee92f70f1e4644256810d14ea018425283b6815319141c68029001e1994011803129621c5442f82450152180c394806120ea1294223896106924a1a075c0290046217c1c687dd0dfa1dfc033806b03f6507c0868c070136056c12280ad133d016e52794eb079a53ca014c0231fde0e3437e802904ca056c603402980463fbc00786650e8a018c0aa92f70f1e145c76e4023801e19941c680230a7a0fe402d8023001e14f429f802917222f045848203155d00a629f853d0cca0abc04a85430c4632ec2ea8aef16e214cc7c78a9c8047016c011853d01d600a460d40eb801e14f429f8cbb1791037e252854b0aee206c337407f94c24f4c437405b80b6037c00786650a7e03ac03f8a5881d73e3c4a98aea81bf016c007853f0cca2b6c03fc32512a622aa02dc023001e421c02d807f1511016e00785190cca0abc02d407f8a9611da02dc0950a8612947a040238a7a003c38b802900b60e34011800e80b7016c9808a8107325454875827f15dd016e5c89515161100a60078665071a11a2011c6cb0c9a1c5c33287451356423c2a4853f2036482c9d5400f81fe06a400780230cc219dc29e8ca90ada00a46558ee0805319841c686770a7a15b494686ad0d4a09dc32f86450052143476e816725ca03dc18940298d561a9432f805b0a0a142c0eb843517e5008e32f8661071a2fdca22807b03e6008c01486e90a7a056c2b68fef07860c5c18686bd2779016e37486ab0d5a39b49de853d1cf1008e1c68bf700f6) (ReplayFast.packedGroup 6 0x1be1e48eae804b01ac3a0853f2b9a01ac02787410a7a010414c86892a0a1c0c29f88cd02e2262416e81fd0cfa1a0ca25802500d2064c92091db03a6032c1df402583fa19f434182990e06009401f821d08724902020c6830cea01ac14c816300820b62035c08b00de0344392814700d50346a53806e819753cc1e486711ad101ae04586e301960a6433080010e0651ec1af860f00d6305449284411466538c0e181708197022c37182990c0e03ec984408b8e06028c14c861700de149426790cd0232052433e8535002501be00080a300dd013e14c80a3009e0004130806f9dae1502036c29901460b5c314811c808b0a640518b35008a06b4353947c809f0344037863d053201b41af804f0e061a244879479228257a40d980450196055c00b82ab203a0b62037c29900da0d7c827804f0106028c381806f09660354487852f0ada36ec045850309960c2c85340d580da01bc2599363053208341af406f80de03460689363053201b41af804f01461c0c15587330046049c0d580d4824f08e42a040238e060aac14c835f209e008c08ec19901ab050c02540d180da049a037c70300da0a641af80258cea19f4389890f0d0624dc29784b7011653bc0378159004a490416e406d80d6028c07683c52466087c10e804b0c3a013c14c813f004e34f406880cf00da005a068c21f043a48cc09f8027028e028c076804b0c3a034429f8ca90ada1d0477040d19a7a15b46548c19096d01b60a787bf03fa0b62035c29901a20604b12404f8532028c03680470dca087c10e804b01da086430e804f00ca01ac06a9233035204a496394f9182a4fec0e0813f004e0fa427d8ca91dc1035603680a301da0f12036c04f00ca01b414c80a30e06413c1af811d03220f1401f86e900461e8406a81f302ae1a04af493072085064614c806d00ca04740c88126823b0a641af904f29e204743d0404f80ca01b414c86830cfa06a4092803f05ba049c0358219043a490423c804e835303ec3d04193804a00740c9845b121d020e14c808327ae0b620c8c03f1cd906061008720829b0b6416e81fd281d00fe196832f002d00b601f802d125d010e0b38181043257a40d480430d660d7c103873f02aa28ca021c2070302090410c95e903522fdc9a2821b029a064416f825d0bce1cfc1178042832351ec0ac821a829b0864af48bf7268a090438185c9046609742df82df0322028ca3d86bf01d20f940a6423384360864af49345046a08cc11dc15928f508d60c081a9043257a49a282111759086e10c95e9268a09045fb82070f420b7c12e85e7030206a410d873f045e002a10dc241268a2fdc10c95e9040e1e8416f825d030206a45d6823304230dcc39f800a840f4d1410c8c6d04824fbc1af81a90419060610c95e903522fdc9a286a3040e084435986e10e4a1b7c1af85110436060449d920c83034dcc0a787a10bce06045d6800b06e608ce58893b6830308bc7cb8d9b0302389a117cc9500c5086e10c821117ee081c35186b306be1b8428887250436538c4e3421b84222fdc1038725146508465fb82192bd206a4ae4420d828e1502104c42b1ec5081eade91ec84070b5416e8297281d07fe6fb8d0d1bf638143ac8dee80271bfc00941fb85e60f120fcc2a10c2d07d6374805683cf09f40f341f1a7d649ec0b841eb871e1f1400541dd8a4a00ea0ead325261e1a4a0e9c0a305e635820e7c36506ad07364e9877c838b0e942c140618a7e01820e0c4090c8106f635b82bc83771bfc12541a98e06301a0d0c61b05c9035e06b8030833f090434a419d824a35b20c7c6f90bf505360a180268277038c1ad82a723fd04ce352830e82372a7c10691fe821f38bc73581771f5103960868111099a03943ca40d98e821cdc370810e80fb31440b8400b829a002c75a40439d6a053c005ce65001638a40b980428017002c75a40439ece3672005cf9502aa39940058f9902f650046ce400b9d6a04ec7b2814d1cca3e54278807d1bb6046c8558f8d00864fb47c881330016036469f41339eca07b40f88f3d02663e6a005c00b13ba3e2209dceb5031e04ec7c1418fa83e4b020afc2fd03ee11fc01081d4827704ec6ce814d02f239920a6c1551d6904ee55e8eb4827301ec0b8413584460272099c1c51f2903c6332894281770c2c1de4087810e14da049c399041e0d9c9784091875a11342af813709b61a7434b869f22710036053826d0c9e128c437855510a645143fa90672abd0026262800d08ba146465480bb01e20244581897f12f62ffc09b8135026618ac5c48031145e0ddc80281a3162e30ac443888510fe0fcc1f7879f0f6642f428d86051bfa45bc8e8809303de1d9c3ad800901e60672048c0f10a3232a4006809121b503c629f800c8177003429f85191952491c048c8210f3e208c44481a90122457c5ff844d0f9a2e9c0188a5528de2b1a048c08f00620dcc67d408f89da1222006c0bb098a0fd40de8091001a13541c0821900060fd4316844b098a17242bf86f9101620143f191330fe245cc85e8885255648b4304863d0a42066c04781310482468493082870d660a7c3b090510b8203c42e586db16d103c68ba8c36801b02ec0af8091000600340e98ba6817702440de80bb0b22000c5ec8db72b2502ee048815f02721f8c44280bb00063ae45ec40bb8c5603c2006c00d100a))))) (q (q (q (ReplayFast.packedGroup 6 0xdfa030c1310fe5017614c80a302c605540fa80ce80a70a64051838500061b8476b879500e2015c023827d11460eec069814302b201b402587a10356503c74c4033801214fc0b0805300ba0184075838b09ba1434367816100a6131c2a2853d01164cdc843856b249220b45bd8edb02620e9c14c8163283e51d4019408b8716028c001853d1dae55cc50e8fd100160d9c1758b7680c313740b0853f0a1a017402984c70a7a018457b8af32ae61984ae586390d9e000c3f187eb074e46743768af10116164c785406182c203ac029405d80a6137402e806080a714fc0f8853d00a606a40f881cd03a3020c3a241cd8a7a1cf45e48c1b161e0e2c36781d517321bec0e841a983e21374001853d039a07cc3c381a916122bbc28683aa83e7000c29e81a4839b07c40e640538552014a0f8c4dd03e2406c0b48e1683e314f4ab986cf09ba130c1d3882d0a7a0bc42ba41dd801218fc29e8b9915c255ccafd41d18986467c3c48947101a0a1c0e841d587160a64261919f128e20340e8c19b10ee46dc16b41cd855214f4029406f80de3a620e1cc1f048d01ae0358a13094628720dfd22504f500ee01d82b4834f1d04370873683472b8c1c94059abba051c29380588093028ca73804928f5064643591ab18b1063e332874681ff129407f41458742161a07fc54b0eaa41aa064c98f019217a43e08d568193051429881f9044100e66fa8d6502fe3a82004c009055200e416382a92b6a020c76e4039801200e4041c73d01fd00e61928ea9242e3de2004c0090192000c29e832505520dc404191771485002600482a9070a00e490b8325058e3d8201cc2a9064a00e2004c003001100e60c78e9e80130324004853d0071063eada8eae80130c941548009030e45dc5cf418786ca04dc1cb81a681930c942ab83a507b1014e02980c91722061c5cc83250386000c31c873d0cc2282404581a31dea56d478541878006064450440c9974203240c38c1b064a063c0018a4306e2068c2c28c2103a206fc1c28ef3058e39ea0c7cc25122a000c52141878dc60eecb02885f053e0e14958946d26d2551c1528143027e286c13e872717c6009c0c393bb28e2063c6dc85bf082e15a20c7c6fd0e22096a0c3cbb320aa0ac2064c33323ba032420a8003070a061c39587310a7e069431c95a500163dbc1b8818907ea285a0c3c333070a000ca39818704fa0f2a0c3c385000651cca0f946123ba0ccc5588a1b07423ca2064c187082a47741998003070a3d8c3eb8371156228fc0c480c913f1061e2aa800323ba0ccc5128371030e507c1c281bf1de6068c5f2418786e20e1474f4053831e061c02985c90f86068c3178223229e54541328ab5075e2ac20c3c33b030e2c220e1cae117222e5448a8003141106a6202944d03a9069613e8a1b00c503de07b819984fa0b420c9ca5f15f64a645784191910603da0c7c0031fea27520c3cb91072e061c98b87c90f522abc94e8be4830f000c0c440e9ab7e2a7201dc021003603a401d4181a9f646ac527415785220e74263855b026e49fc3c28186818303049b98c4a8293190c6994127839a018a08ec6e90b29045e14d947d035a0b5c0fb8b6281f7194413740e1864a2c3206ac321168d034e1be814f019d03467208d6502f63a92067c2990c0d032e72e8d9302e63872064c6d104c5031605182c10c2d02363658549031e13144d582870e320c6416c88052a81022e99390f70d19020e0c48009148501ae2528972808301ac5ad804116ba020c5a480030312022c5af95d316a22cfc53088210f524a74538408b80822d7429f8b33074a14f444b8b5080830234020806b16b6020c5a49529068a2d42020c0412a522d42020c0c501062d24264804116be1b8435f808a818b1c140418b4900d62d6c385887f1fba03145af95c514e1031626486610dc2159c9a790cb0d8e16542c58058811b01045af408b86e62b4a041c55101062d7487e91e916a20da41ba8373164e0624ab08ad2810701ac5ad816116be1cf431c84dd2bf614348e48ad280d701ac0418b5c80d729c4136865100060624105853d16a2152c070806a81071d3c59f406b8a7e2cca022c745001501060208b27167e01145a89099212e21cc5fa8b33198e0d8c5ad82190062035c453904e808b2cfc27f853b166501060228041166501161d8853b16a1010627f8b3e807f00fc76e402d822e00b201fc04119d60a64012824f06be1a4c0ac82d9127e503c01f91ab01a501060209363008a00042a08159009f0a6485d80a30e060d6c1af9261023218740ee872f0c2d01160128041053206049b180a30e0601142c48b6302b20d6c1af926103f6183c30e821f01da07740464045808208ec0208299246a00949b1829905ae013c02283550b66069406495030b3a199c2a081c103e22a2a027c04102b248ca022c29903023002020c29905b2060401280a300821984434804f066e4074a8181b50c7a0114345902f0bd9013e14c82d9030251eca81833680830a6416e8041019205c2020c29905ba0b640c0802501460104a73904f2a0609ec0d28069265e0cdc0f980ed29563b72020cff705320b64a78919119250096020802501063b72020c0cf261240a40d4402580d6013c012826b0e8100960208689009e00943d093eb1afe016a012c0410cfa19d4027802527d61c0c0ac80c5133d) (ReplayFast.packedGroup 6 0x19843318b7716ea0cd45b6431186220c5e5b8854b21fa07ca188c1f306222ddc3a78b6c86231b84330934f0722132437f81f305b62c844848adb060e0c9462242dba49621dc3a885750aaa2db20cbc4c71062207c40a885b25b2065c203422d8aca30ea0d1c2bf05da2e641168b590522068c121836906222c3c005838706de290a116c24305da2e641b48311161e002c1c38a432b220bb45cc820f048618cc1888b0f052e0da48d1888711161e7c805822d03360b6c18c83d1072a2ad2176c311161e0df415f82ec86230c4452183170702090c1b980f2862f2e6418b821315690c5e5cc824306e619cc9bc83408623090c1b9832510b2222c805921085db002c18b824306220da41ba837302b22e645218b0f0fce06d4176819b183630942ea9630862f090c0b4815500160c461b4837506e62e64521947b161d0bb6005803f06d22e6210ac24d06ea0da4510947b16f503ee14f835a81e70afc005407585820bb2028c07517320144054407584c255f4aa9405184c2189429d8b7b22ea49344438b9f0fe220245c483df089217643fd846b0b9228445748b7b04c245d444388090bb2177486287fb110a1f8c43f86250dea25044a280510d321a5c26a84d72bee0fc40798215024d0146130862516f645d4443880901f622143f587f90fe22fc43288941128a4d442ed85dd064e2e241ef805108921fec86284bf08d61f4c1f68127082201d4249430f882e269a186c443025a005a184c36915c9069e16692d70535000e00181a681c3000c07042118006084206cc00301b101f6001807c811f000c0474307800617aa182c00316c90c0e00189e885fb000c6f342fb8006138a179c0030f890bbe0018c5085d3000c4e142e5800658ba171c0032c4d0b7e001873685bb000ca4e42d98006528a168c00324b90b3600189d88583000c8c142bf80061d0215ec0030e850aee001895c8573000c59542b580062d5a159c003169d0ac60018ab2855f000c53142ad80062ab2153c003170d0a8e0018be08543000c580429b80062e32147c003172d0a360018c02850f000c58d427f800629da13cc003168509de0018b6a84df000c552426b80062b1a131c003181d09860018ba684bb000c608425980062d9a12bc00317f509460018ac2849b000c5ec424b800630e2124c00314a9091e0018ba2848b000c5f542438006309a11fc003184508ee001838e8473000c56b423580062c7a119c003160d08be0018b0c8443000c4f7421d8006150210dc003176108360018bd4840f000c54b420180062f1a0fcc003166d07d60018af483e7000c5bc41f180062f420f5c003143d079e00189da83bb000c52041d5800628e20e8c003145907360018a0e837f000c52641ab800629420d4c0031575063e0018bcc82c3000c605413980061b1a093c0b9225103fe217842881d7000c075874101ef3b0c770817d1c9503ae0c2818301d62a7c09c40eba7f23f5c33080e980061d1a043c84f0162132404340dd80065432067c367028201fa049c00301262b9c56480cf0a962b4412685a52495033e049964d1591024e001814115ae2aa42aa8acc811b0df44ab40839ece363a03fc07f0a7627e4001952913fd01fe00189ff13e645d444487511ff227d2036c003031d01ae00181ea80c316ec2bb405382864682019c6bb29790026001874303cd000e29f806d00c2014c0018033143a002439e878713c100ce030803300a601ac9b387c70a86000c29e800923c2279a035c06d00a6000c29e8a3f00d62fa47a0406d801201b402980030a7a279c262853f01fe2782036c66503a2028c029853f071657ec2da86211976199402980030a7a285c505807f142500ce03080530066000c29e8a31010628dc29f806d00bd020e02980030066018439e878700122792030cba100a614f40018a430a96131429f8a21225a41aa029c53f00a501568e58d7480a7014c019853d019e0e2c02a808317160d9c005957300c1020e074808317420772041c0e90716406c04187452ace14f437e8141011a2f241568b3117861b2c85182ab112613041d3408d81d20e2c80d80830e8a559c29e808d0126308432a8bec812714f4049865317cd023610780e90716406c04187452ace18fc051853d011a33d45718b530d961c6c851880510da224414690010d42148a046c63506ce083c1c5863f01461bf437482ab099614040cd80dd045a1e743f1808c81bb099c29e80dd156903a61c580030a7a03a43e380eb172a55cc07b40eb8a7a0d9cab9800a81d314f40748b71173223745bf40e98a7a03a467a8cf30126371a074c6fd05564f8c29e80e917422f22074c3670716000c29e80dd18362ad41fa82671f0a3cd49f881be81bb1ba41c586cb11ba037444987e30fd646dc1ff40dd8a7a03a202ac03300a6033c29e80dd00aa01865d08c0480ab0e2c06e805d0a7a2e8455a83a1071614f402a86e50dd2326c1e28ddf1d11015629e8bc905320e2c05186bf00c2015402384c118360f14011819b128d0376001853d0f8e55cc0d240cf8a7a00245778af90b3e2972046d11b07fd022e13e812680a744c40294071ac92207a036c4a50a7a3d04ab9825880c318fc06e405380a60024030838b011a0e2c051908716f63b5c5bb895316d901868438ada80a7002402991b315d5014e019805f00a6028c03091b101da)) (q (ReplayFast.packedGroup 6 0xa6402e82190c8e1f7406b884100a642fc30981b3035a009c04f803710a21afc1f09374813f086442081b301ae184c85f94e70c8e06d4a3d8703057e55e43d69105007e4bdc1419375127a05640e9405d807a0184028837500ba00040cb80e9034a01fc36883210a9646ba02ec061057e014401e8363013e00fc02e921705e215ac7e8409f80a200f41ba952905da07cc51f406180a200f41b98375006254a44f340438ba2010a028c03d06c6051c08c853b06e60144238809f00c229cc8d0829f01ce2bdc56585670e5630cc02f40e7807a051c03091a1053e027c2388373100245d44438809007a0184539809f06c6051c08c85270a760dcc3988b3520ea0bac700819310ce416c52d406180c2027e238803d06c6051c29d8375014651ec02781c1042a03f404f8a3a814b051c7f74051807a0d8c0a381190e060144051829909de1432028c05100c300f41b181470232150c29d837306ea27848df89e280a300f41b181470232149c29d837314e64684a3d829f00a2029403082eb114e2cd2030c54323e204bc03040a5828e51ec8f88af680a300f40a391a1053e14ec1b980510dae2a42028d47b159613fc566403d80a200f405289d70aae02965a0803d00a243f40d1405180a200f413a4051807a11c4028814b01ce0da41b180a5173e478c44287e30fd6201c5968297081207845c740a5a46e02942e485df01922dd431886cd26a1014601e836900a22e9436190b11122431c8ba853b019101463128369007a039c1b18707110a21fc3f187eb1fba4e24925805104ba2cb20a5c03d06d20dd4508814b140613fc502414b8a7606ba04fd175233622140a58188807b0dd41b4803d0336280c8ba809f11124664503419b86d20dd401e8a050aaa43f429d8a08813f00f40cd80e7013e06bea948308807b00f40cd80e7035e087404fc409068900f6073819b035e0da41b1863d0cc2029404f800f007a1ad41a280f521fa2e444038b24835f0da40de81af0191097614b81e0837b54a41b483730a7619ac1648b8a8337066c1b48375141a039c0de825d172a098c0528b9b0c56182c5c242638a9647d4064425d8a7618020dec1bd172a1b0c29d8061019106f62a585771fc220aa01ec4cd007a06f20cdc19b04ba0dd41b484a31409066e1b482630192039c12e849b06c6128caa9887f217a14ec04f8647014a2e045bf80f503363f9413284470bfa120483f84310b92172c6f4426384ba039c1b480a9093e1944136907f0b9248dc9268b8084bb18941b480a91ebe2154863955281cf0da41b9952901cd08cea8183ca845b051c10e4127844e049a01dc63d0dfe00ec00941f38aae30ea0f0d5b10bc6531a0edc1311049071e670853b00bd066e04f90bf106a199c0cd83eb0af903fe51380ff1f8d065e074923c82c332c409c41539c7e3a5c0bc8d62828b093c14085b2821705a41af40d59ed636540bf8e1e806f035401b86e30dc21acc2a8810b06c605147e8872f1f4e0d6c9138e3902fe3b749b98db0828b1acc37186e10e461c947d2835b244e38d40bf8edb26e636ba085c0370aa2042c1be86e30666154408581451ef247a416e41458dc61b8439187251db643fc0a98d6a8217002c3918f9281ab1b84286408b86fa00fa020d1df23560d8201bc6e30dbe1b8402086e306661b8406a823305660c8436f82630d660e740a2941f006e0dc40ea82ad03b64a6c0e387251e2d00de37080d50dc60acc19086df04c61a948fb808b0fb607543d9952f006e09742e2816081ab042c37080d50dc60e0c352819703c247dc3ed87d9218e1c248d18dad0c422d544f241e186ea0dcc4f2419781aa1b840458031032e017a0a2cea90e4a3a82085c6e10dc6035456783730216022e3598381011647b2085c6e10dc601fc9508a6c81ab1b8c36f86e10081022e392800a80830a6404582b314da4a844fb947b036a5774085813100822d1c02f854b2901022e1be8c9b073a022c13182ad0642071c0f9941f04e6483478a408b81aa017c00080e90116042ea73872d01ad03561ce837d02163fac005888b0e461c948058f8103c247dc2a580d482170e741be8c9b06ea45d419088851112222c3f587512016516c7fc921d0b92099454d8145021607ca0a2c145038e303451a8661166a00946bb41f39d121c9474841af86d202a42cf917511121d442ba855116f9065e1b9836906c645d444288890fd61d440cb80e70cda2b7a0cbcff9032e15d499b85511609065e0a390f124962b32073c5d315c103260f980c916f60c5c16d8b21035e102402f90c91122431c4498563052e039c5bb819716e6457c1b186c52c0e2dd20cbc1f301922dec18b82db164206bc204805f2192224486388591406158c0738b77032e48da0d7c0c916f6155c8e081f30f4e3f4a0cbc5c90bbe2dd40648b7b21ca224c3f5953481cf2db40f980c9045a2dea064c31100be154406486e321ce2c82064cb6d0622017c18e80c90aa20b3ca5c40c983e60c4402f819716e20c7437f8b75066a3c0c5bb8b730c6e0c641918dcd064a2b6c0518909052e06bc21080e70a1a004c3bc872b01910c8e188805f081a154436786f110da200c83043198622017c0f9833516ee3c0c5b98637063a154436783190de221f443b85c90ea2125a18cc1f3063237341928adb01520a5c95091a714050c76188805f03e6) (q (ReplayFast.packedGroup 6 0x143405c8edc80af010c03880470a1a09f4031826913da48f4199935d00fd010e03881990532011caab837b28f61444ab08569291e010c649404b807a0de2023c047028e5752023d23d00e200dc08e80a30d7e0a641be84cd008e0d64a4780570d0e04c40a180d30096324c08b8543034a1dec03a411da47a0ccc038811d1ece442c2e880632852339c5238f7500622c4a08ed23d066601c40cc83811d52002c01e82dc820b00f414940fd8aba2072043d1ab010d008e1bd802281df01740e040ed89960c3a075c2050619036637f899a819f00f4079407180e200f406780e90015033e0748169019e03640758be902ba14ecaea8dfe81d703642aa855717f9036604f8070819f01c4061c551013d030606191ab0182324a061cb4d01830be47544071818208fc0388247026e03649244071818604c4060823f00e2092c1d288a080e3030c09880d9018208fc0cb825900e2491a061c0cf01d61b84061828701460df414c8056818703ac0cb825906360aa406182510722095c076803103560b041b883cf253903b612b82510b3e0832061c0c301d70af407540c3a4aa0a1c7f881ab06e2030411f819704b2095c18d91f701861f62075cfef00e9030606080d98aaa095a060c53b0182092c12b865905fa0712060c257018214ec10640c1819e159c264845d093a12d476a80c11b52029c12840cf81d2094412b80a7215d030e84a8a6081730e04021400385ae000c64f8d36815707a409340979d86485c7d340899d0e39d47478e8b0eb2345203bc03d0e1501be0a280c3049d013e25284a30435013673981751c7500d605c8a18805b03b49984025a20a1a4a007c0e900c5000e0ac8d171d2a0b2c73b822b04820aa471f80770006087422e80970ed61ebc01e81dd026e0de2001ce950596090468b8e77045638fc16280a3000600f41c8800f039a0cfc01282cd023a033a012c0ef18ee31cc88c400f809e070412491ef03a9000e001800f0796009480e94e3006a04940ce802d117601bc6fb8d37009a3a1a037c3c91a2e37cc73b8e8304560136173807e806b01341e580250666003c14c814d00dd0096001800f07960094032832f024a0134152933128c6365c3078615006a00f41e48d171b7e39dc11582b7044100d63818df702fe02ac6b34025801e0f2c01280fb011205c40168d37079200d468b40898006003c1e58171033a268c01e83c9039a0cf471f4025804a013600783a1072e02a2012c003001e4cc404480251bee05fc8ef8d66804b000c00783cb0792018c074802506720e8401e94a7074a09ac000821c804b019c05683be8007003c1e58121000600f41e480631a2e31e4012833903fa24ec73b822b0742079a012c0e90796048405182d1004a413c6ac931301da05aa01ac22b1ced00b60fe878080070f2c74a800b005a03ac0018988805b002c0748d1918fe048412d815f0d4a028c74393f727760ce47598195284a07f449d8ead1cf616c41138061037d003e7558e971a3608a401e83cb01fa3714007802d05e6088415282b71b2e39f2016c3cb001e24ec82e8ebc801f028c15480fd1b8a3a5c76180e91a3602e40268c83079605c401a863d1276003c5fb94e701b20cdc096802d1bf20bd41808104825b028c64181ef03c63b04744900f05fe2674082c52d0ed903661548e971a3602e4026832f024231a46fc8e8903c600b201ac1711a3602e4114803d025e00d40968ebc806b04c476180e90cc200d419b86b51fae14c42a1924903b900d61548dc5009a077c0fe802d006a37e475e93e901b103f674b8ec301d2346c114803d079604940ce8105025e198407e412f857e3b0a082c33905e64b0c0fb88e71d12399c0f340fd9906028c1628ebd19a214342778fd681cf00f4005406b8e563f12030c03d0e1622243a8847100a200a429d8a211ff228ba028c0512a5211c40d14051aa520144014c06b00c200f407384090a7604140148a0307423fac445900b01fa0f4a082c397020a11844158ce9139e3fe44e84105939627842cf89e281fb0c944ef40e7813e15442aa8a22813f00f48f4406b80c200f403f806b013e0e7407e80e70aa213cc28e8eb11d7e3b84b0f889d04761c94051887081fb027c035807f00c200f407e882502ba04c43858eb110fe155480c9213140903f603f839d013e018401e823b077a3aaa04fc061077a01fc1ce806b00c2027c87f80e70aa242b204fc155132101ae03f8061007a159c07e823b00d61cac04f839d21fe38840828a070b7a279207ec12f014603f40dd807f007a0e740a5810502d238820a5c56700c2039a097c0fd0ace01fc030872b04e6039c2d4807e81fb028c2b3807f0dfe03f439786ef0e56159c2a1803d1c0e04140e38a2281fb01fc07e872324cd03f605185670dfe1bbc2b3807f00c20e746fc810501cf55dc503409f873a3aaa030c03d00ba01844f1855519c214ec4f04061828e01841dd90f1132205a428685e880c300f432b807e80bb051c1be804e80a3014407481a480a301445048aa90aaa2892028c05100ba000436a8a170a8640e48ba405d807a279c192805d2aaa0f4a02ec03d1885014603f805113ce014e18d803d27cd014603f805102822822028c03d06fa002c01e832101d247dc00087d914ca285a011c2190e060aac01181ad009500f601e8051043900f601e836300c2) (ReplayFast.packedGroup 6 0x14183940d1cc63e4c0bd8d9880b71acc37187250c0e070a01ac0170026047439d8fd7031a1acc0b181690c0e0ccc18381b31ec1005e08e80171fae1cec01b81550026367c75e401782aa004c0a3852d0dfe05641de815d03a60c1c7574013811614349f8801301d6110ca0981230256159c00b95c722ce267a00bc56709921b842858121023a4d3c37f8713002e570422b9171024e01dc03c4017824a159c8c7805a802700d429786ff0a1a1b8408e934f0ace005c0a580350132485c264922527e2004c0a3815901d2044c09c82c3040641741838e9f03660c2c5f740998a1a330c9f8834d0a1a132422c8457036210ec999823b032208dc03b955100f304e430b4035a42e047400b814b0a1a13242b3934f244a4fc437f88252b8e4ccc8b3843b0322267c82a803500f2008c13d4079847608dc05d9551027100d6af6811902e2028463381390175005e28685670c3a485c661860f023a14342b384c90c3a14dc0ac934f02de1b8491293f1006a05ac07280172372048c28583dd0992159c37086ff1afe0714051840905aa16840af82c2806b14342b384c90c3a14dc0ac811d269e05bc91293f104f608c48c88217040641741838e9f00f206cc8b280350389022e08e90cb0a1901de1a581030779013661d81a480970afc087804d02fa012a02cc6e30259012e1fd8e6a80930afc5a6403f9e96062201ac109002d00c66ca8f6b01aa05e472f80e31d51008e018947b07020864011804326d2044c06981170092022a011c03128f6056c10c83810062413c3ee803f28420aa4111833b004601b4005804b0fa21da43e7877300b251ec49d8035232201dc0668bda806b002c0ce8063006a342c2488d0e80ef02d404c8d28807f00c4a3d95610702050c0ac8252804700c4a3d81432ac20e040118253029e0afc0454023870200c410c811328f6050cab0904f01461f7438183c503f6008ca57815b035e055401f40598062558422e821c806301dc10c81ad0226004c02c8031043901de0d680a503aa00c4365807701c208042628107053e03f2083c031040213140fa86cb0dee07e4144839f2a2e07c4103959f2a8a1ab43598893029a311c0c740e180ee075407081b305c60b6473440e180ee075436580a50702086414f933123420e4409880e10896158428f40e187020864998839101c20ac432d8e6880ef075436580a500ee45d443f8fdd020e0734af595bf2595041e8ba887f1fba18c436581c11032041a0e0c6cb248a1c7c0e04077814a00c40ea86cb10322a3cadf8891218e01da0eac1d50062163c13b829f045a46820eac381019d06b61c0804303aa06b40ea8031043a010c1c095dd028e29cc08c829f0722150c0ef824d04ee12944ad831e83bf4e2444987eb17260c7c0fc41d5808600c41c081df03ea08d40ea81470232150c5c941d583be00c40ea81f483bf0e0403680e683ab010c11a86cb0c9a423c11740fda53646841c8813101fa086a0e6c29f25360e4485841c7828e0f0a0e2c30729e5070e183800a8383155c02b41bf8a96090a0decfa902f236d20dac69b052a1bb4378842d0656461a0d5c06d0269057e08e81ab02bd06ce67382dd007a15548f440438cca010a038c6650ba10026332800880df01bc0384025804a01c2007c665001d00ee01d80708117022c03840758cca01d20d7c1c300e1004e0098070807f00fc03840458cca01120d6c665042106ae59a80708353199422941a58cca1ef2000c00100e1066e332830283333b1c03840d981b201c20cbc24f00e106563328bde832719942fa41919aee01c20c4ccf700e105fe487807082eb2c54038416b887e01c20afc34500e1054e9d08070829b169c038414b8dba01c20a4c86900e1051633292f8826f1994160412da19a01c2093c5df00e104963428070824319ec038411d8cc201c2089c63d00e1043631d807081d318dc03840e58d1e01c206bc68b00e1015e2aa8aa68087015c97b878f04fa039406b804300e203a41c883bb0ba212b41c087dd021a415c08980e7007a1caca7941138562081c2a584a5053a3b52074c057022609f2072c05701ae010c074827c80af035c02180e5028e03a4090805700e212d49bd8e531e9e05dc0bd8e15010e361a02bc04301ae0394074812100c61cac02b40e9828e0e04539805902321cac39895c720ea039c0d4820704de2d8415640e581ae087202bc19701ca05740b48056802b189400a40d781d2065c08e83810062035c3ee90c101ca415c14c86870e621744649411d80e209f403a811d001d015e629805702a5044e1c080e580860394a7386a3022601c409282af14ba296c312803d002b152c00a412580e2049453787f705610496038812512a609ba092c74f00a629aa089ca7301cb065c13e8113024203947998e9502764dcc709817f1b050396021803d03ce0dc407282ae8227010c878927904fa48cc0908113007a079c1b882ae824301c4160811d84e20182089c35d0c2a183c3818e511e663a540ba8179027625bc6aa40e5806e413c30a80e90e6902e67948e1102fe3602032cb23045d015e02080af0d5a0194072404381d2010a023c4a30aaa1252021c0570086011c05c8569028e01c405c8703255a044c08e8f67221617440188c651626018a08ec07103222a2c6628731015e35fc4c7814918a9044e3ee81128173)))) (q (q (ReplayFast.packedGroup 6 0xafc21e81a100de00240f981a4800b002c0029373000e00640d94007800e009c01e81e6804f002c1798043058e000c01e822103ba152c0e880a700763652003c00b05e6010c002800300320b1c8e580e3007a0dc403282af0a96099c05c806305d23cb2002c00b05e6010c08e800325c2498487883330366507c8e581b700020e7401e80270056001400381bb023e1ab4063835f032e0ba4014837110921554150402983ce0774a8381d0800b00f400281dd0a9600a2015c96f021a0872002c02b044a0012015c05b1af205cc7044029947a0ba4065402781f204eca06828480170bcc021800b21e20ccc0d98027153e05c403d80d11a220ba4754402780063a6c06c821c80170bcc0a1813f00520a9401380370086047439d8003005600b40d9800b0ad100b601582f3028604fc01482a5004e00dc021811d0e76000c2b491ab00160ccc01c8233214d002e26582a5006e010c08e873b00060a7c016800b09fa058410e402b85e6050c09f80290086047401b873b27b60c5419981b3016200e2014c2f307760ccc0d98ea907760ba4751906327e202bca754013a42e004a00fc2bf01ad004ea0a93f10a5202bc0098a8a802f14ec00b401985c2000200bc003094a128c10d8001007a000c25284a3043618943848885102a010c2db829107520764029918b032a076c5d5400b8dd203b46dc400180020e5c0058019014600a40158245056a155435a801702620ac4053801f09ce539200fc0a7288e15a427c801f01b643e200bc6e3002e047437f824506760ac4053857301ba044c4c7876d1ab6485c6ae402ba10e0002014c01900160004082802905a62cf2014c105007a0aa41cb86b509821c2c442887f1112222c3f187eb20321d44805954d07a60f540f68aa90af6135c26a8555017a2a744b481b52c9d0066000800b0032041401082d315f1008619281ce803300641178ff50561006600c82af1e8a0a8200cc325030d002e00080190006004c19d8307001608f40098edd017e0b1c7e48f79064a00aa00cc003002600041cb809523e2006476e80bf1f920084252853b0435006600180e707720e1c01440018002003e0018043002602a4136800f028a01c429d85b71db1000600c803d005e00046218035072200f41e99529083500d61c8803d00460eec02881b327fe2162000c02f003200f401a804100460eec0008051254229ac29c8a688083011c00c402f80320104017804781ea027a017c037005e0b7a020c019006a01040288859254222240548751006e592c16f4041823a1bfc01181130152263c1d0804115c22dfc19280a7008e0b1c6b4404181ea43f200cc035023a016401b804104f20eec9b685690046074413783a104ce01548e58019058e0a841928f2880ab008c0e8826f04ce3a5ca818019054243748eb4041804601040a4807f04fe099c053806320ae0152020c555004600dc02e8041056a01fc01d929d04721e9400086bf212a07e426095c28083029c1d0802307760a7c0208d692396361413391b303b901768d982b080b739341638e3c80b30a3c8d982a68077029c1d082a9064a00ec02382c7258602bc6b4404781063a8201dc0a701b600eca838f671d4900ee16392c3299d00d60218035054e003405440358086189401e87071116402c38e80a8805714ec5d540258c4a128c1984021894615540d4806b1f91003600685f70be617e413680a72abe1eac023401d851e0a9c05484a304da003490c85f90ffa1d4c12f401b83360ac480a822e802f421c00b82450aaa128c1cb82b1033615e41098cf104bd005e3a7848d1539004e15f806d000500167278e1102e63602001c0030a520012008d5dd2396065c08540058006159c00980110e5617a47b38003283e004439587230ace001400986ff1aae1f0487f8cab000e4d6c09c81330042054c0eb40118a76000c2a1809f000a004c28c8f791ce20044040816902c6059c00b8fc9001607246f28d4704360aec82b8aa309420ca46094017810205a40b181671f92002c6f28d47094e04f2002c017023a006c9ec82f70dc6000c0128005003a02ba012c11d025235cc9729029283e0094034881103320f1c2e3401f9dba38e47388f672a45006e001801b000a40a400ec5251021006e001872b0ace004c64385e8802f000c2b3934b0dfe0ccca719029000a02b403d801b0a4a005c3918c5e802f0314560400580060014395801180263b72002c01306a1000e00b80050006004c6b78e4702f63b6a001c013002e00d401d807b03ca016408e80050a76007c37f8011015e415c04380b1131e01a40338181003a01ccaf680e90226048488783fd037249f40b281d72586391c61880ff193200ac6d2816d03fe0224001810102ee271451a402b805602ac73f403b810e1dda01ac017000a004c01a805d03660ccc7514035823a0ef49a78fd7030616340c240119e961e44042817e800b005c0028169023100160b48017003e004c00286ab0d621324295803b006a069c2a886cf24a60044a2340358d6213440b184c926b6005c00f852b0d5600ec35e8013006a09540948c872612062c0348c610a76443c4f5805f093a288c54d92a1054500d600b80130a76059c163820903660c4c8e5937f006a27ac2a89409016605d40cf4035864a12a44f24005806a005c00f80130dfe14dc22c816300b6) (ReplayFast.packedGroup 5 0xafc0039057007e002402485370d561ac426483b300663f42004c7df231d000e0048001195215b400581550005002e0008ca90ada3d9c000941f057e002c0b4815502c6329c9608cab1a91002e00082bf018e054408f8ca68013000415f80268007000415f804b01ee004473940018012008c00580070006000465f82e106090026000800b000e000c65f81dd0642492c43c900b243a099c158400780120e94003806d00461c5c1e18096800f0064003400980da0024000839d05c2010c1de809680130034004803d008a0e1c03084990139003624c800d04d6026c136807100c5003601181a480130034000839d002e0024829800105c2024a004c00d0002003c17080170012024c000831b030e14ec00d400f801a005c00a82a712a6003c1474015800200f400a802515b900562cb80a8801b005c047800d046a09840048397051614ec0d181bf0685003600e800d0a76005c04781a3052600545c4401d8c4a005c04787091116402c25288810e3a015a00bc023002e00660d58060802f010c24c8023026a0922008cabd037900260088009001a129424c8fc903263b72004c01105f60044286823d008a002404740118032506400e8011002e14340368fc8803b004400e828f056a0b941d4802101e2044414685510a1a0e6a010c2b507520a342a8800d094a14347e2861f1f410076008801d0536037c006401d800200740ab80a8803b003431384a50a124632008c0192832013c0068627002200a41de8021073a0074671866901be0ac2014c44908960912010c2b504f20ae4048827e802301b4ae7400d80222e841268001001a0324103802306421b440f58267243a48a43ed400d8022081c0088ba1049a086c0068f4500060802008c0110192002c01e8ba115320e840118a210c2256548d1820b1116402c1e88321064a2ce457b829f011900460058ba10022008457b401180162e840088a21070e033a008c00b1742050459c803d041e468c43f90191fc62f2420480c300bd002e01e870b110a1fac92580008013102410e400780da01d2002c2f3000a001c15f800b001200a423782ef1aa100260058005057e0bcc0168007078a00ac14f8147087a04642a1802f00620204008804d001100c6545905500f900be3b894ff00c6065c0268136805b050c10f843c8057002c10e4029858e055407d802c8017001415f80070a7600a401582c72396002c016c1b3006100ae2b6846e80530afc1e2802900170afc0318ca90ada0f3400582c71ef500a68e58027995244d2005c56d018211ba003c00505e6001c9b9940d010a10f2003c005057e0bcc0039191231e018c9618a2a800f)) (q (ReplayFast.packedGroup 2 0x12003c0010006001c0aa800902d2002c0798119060d002e0b18169016e102430340098002001c90b82bf07663f42003c00100060afc004846f038e000415f8009192604540008003057e1f7c29d80091926001c00585370c1a184c76e800128264ccc00f400b8e021aac35884c91181002600080030e02) (q (ReplayFast.packedGroup 1 0x24a0f920d1ece05a4294811b1859002600080070ade000c00280ef0812072c1e0812e800b000c003801300020afc76e800302d2000407983070046) (ReplayFast.packedGroup 0 0x20afc00180070ade001407784090782)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32249 : (runProg 6 (evenMask 217) (s32249,get4 s32249 0) p32249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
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
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h48 h60 h64 h78 h87 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u16 := (R u48 (R u32 (R u15 Z768 15) 32) 48)
  have u44 := (R u60 (R u48 (R u42 Z2254 42) 48) 60)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have good : Claims4 f s32249 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3691,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1013 68),Z5101,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1762 u106 106),Z5792,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2731 53),(R (R Z7197 u16 16) u44 44),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3874,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5227 u87 87),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z1973,(R Z6314 u16 16),Z1973,Z1973⟩,⟨Z2901,(R (R Z7410 u16 16) u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u15 Z500 15),Z4293,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1377,(R Z5371 u103 103),Z1377,Z1377⟩,⟨Z2236,(R Z6706 u64 64),Z2236,Z2236⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7540,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z4552 u103 103),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u78 Z1534 78),(R Z5536 u103 103),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6971,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3441,Z7738,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u87 87),Z5137,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1817 u103 103),Z5831,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2753,Z7248,Z2753,Z2753⟩⟩,⟨⟨Z277,Z3954,Z277,Z277⟩,⟨(R u121 Z1276 121),(R (R Z5263 u87 87) u103 103),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u48 Z2035 48),(R Z6398 u64 64),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z2928 57),(R Z7435 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4353,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5419,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R Z2320 u46 46),(R Z6787 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3237,(R Z7624 u44 44),Z3237,Z3237⟩⟩,⟨⟨Z879,Z4676,Z879,Z879⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5579,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨Z2607,(R Z7004 u44 44),Z2607,Z2607⟩,⟨Z3534,(R Z7782 u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3784,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,Z5170,Z1123,Z1123⟩,⟨(R u68 Z1863 68),Z5982,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2785 117),(R Z7296 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4186,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1315,(R Z5306 u87 87),Z1315,Z1315⟩,⟨Z2083,Z6497,Z2083,Z2083⟩,⟨(R u121 Z2977 121),(R Z7459 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4417,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1469,(R Z5460 u103 103),Z1469,Z1469⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),(R Z6855 u64 64),(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),Z7658,(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z917,Z4714,Z917,Z917⟩,⟨(R (R Z1602 u79 79) u96 96),Z5681,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2661,(R Z7071 u16 16),Z2661,Z2661⟩,⟨Z3579,(R Z7831 u64 64),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3833,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1154,(R Z5204 u87 87),Z1154,Z1154⟩,⟨Z1928,Z6162,Z1928,Z1928⟩,⟨(R u117 Z2834 117),Z7356,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4236 u87 87),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,Z5332,Z1341,Z1341⟩,⟨Z2207,Z6570,Z2207,Z2207⟩,⟨(R u121 Z3037 121),(R (R Z7487 u16 16) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4510,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1499,Z5499,Z1499,Z1499⟩,⟨(R u15 Z2417 15),(R Z6933 u16 16),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3359,(R Z7692 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z973 4),Z5076,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1694 65),(R Z5723 u103 103),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2698,Z7160,Z2698,Z2698⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5107,Z1023,Z1023⟩,⟨Z1773,Z5803,Z1773,Z1773⟩,⟨(R u117 Z2737 117),Z7204,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3878,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1239 57),(R Z5234 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1986,(R Z6326 u16 16),Z1986,Z1986⟩,⟨Z2905,(R Z7414 u16 16),Z2905,Z2905⟩⟩,⟨⟨Z529,Z4306,Z529,Z529⟩,⟨Z1385,Z5391,Z1385,Z1385⟩,⟨Z2240,Z6740,Z2240,Z2240⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z7558 u44 44),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R (R u15 Z729 15) u16 16),Z4614,(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨Z1544,(R Z5541 u103 103),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6977 u44 44),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3477,(R Z7747 u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨Z1090,(R Z5143 u103 103),Z1090,Z1090⟩,⟨(R u4 Z1828 4),Z5855,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),(R Z7256 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z304,Z4128,Z304,Z304⟩,⟨Z1288,(R Z5279 u87 87),Z1288,Z1288⟩,⟨Z2046,Z6414,Z2046,Z2046⟩,⟨(R u121 Z2932 121),(R (R Z7443 u16 16) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4362,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5427,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u110 Z2325 110),(R (R Z6792 u16 16) u64 64),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3246,Z7634,Z3246,Z3246⟩⟩,⟨⟨Z888,Z4688,Z888,Z888⟩,⟨(R u15 Z1565 15),(R Z5654 u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2611,Z7024,Z2611,Z2611⟩,⟨Z3540,(R Z7795 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3792,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,Z5181,Z1127,Z1127⟩,⟨(R u53 Z1874 53),Z6018,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2806,(R Z7304 u16 16),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z372 68),(R Z4194 u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1327,Z5313,Z1327,Z1327⟩,⟨(R u121 Z2121 121),(R Z6513 u44 44),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2999,(R Z7465 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z644,(R Z4472 u103 103),Z644,Z644⟩,⟨Z1473,Z5475,Z1473,Z1473⟩,⟨(R u48 Z2404 48),(R Z6882 u64 64),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3317,Z7670,Z3317,Z3317⟩⟩,⟨⟨Z938,Z4732,Z938,Z938⟩,⟨(R u32 Z1608 32),Z5686,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2666,(R Z7079 u16 16),Z2666,Z2666⟩,⟨Z3594,(R (R Z7836 u44 44) u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3841,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,(R Z5210 u87 87),Z1186,Z1186⟩,⟨(R Z1946 u46 46),Z6202,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2880 u64 64),Z7367,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4246 u87 87),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1359,Z5339,Z1359,Z1359⟩,⟨Z2217,Z6606,Z2217,Z2217⟩,⟨(R u121 Z3041 121),Z7502,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4523 u103 103),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u32 Z1504 32),Z5505,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6937 u16 16),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3376,(R Z7700 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z982 4),Z5082,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1706,(R Z5728 u103 103),Z1706,Z1706⟩,⟨(R Z2714 u124 124),(R Z7173 u16 16),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1033 53),Z5114,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1789,Z5812,Z1789,Z1789⟩,⟨(R u117 Z2742 117),Z7227,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3882,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5252 u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1998,(R (R Z6346 u16 16) u64 64),Z1998,Z1998⟩,⟨Z2909,(R (R Z7422 u16 16) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R Z544 u79 79),Z4314,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1390,Z5403,Z1390,Z1390⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6764 u16 16),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R u110 Z3196 110),Z7579,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u65 Z840 65),Z4628,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1553,Z5560,Z1553,Z1553⟩,⟨Z2572,Z6986,Z2572,Z2572⟩,⟨Z3495,(R Z7758 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3762,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1103,Z5157,Z1103,Z1103⟩,⟨(R u68 Z1848 68),Z5862,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),(R Z7277 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4147 u103 103),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1299,(R Z5288 u87 87),Z1299,Z1299⟩,⟨Z2068,Z6458,Z2068,Z2068⟩,⟨(R u121 Z2937 121),(R Z7450 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R Z4378 u103 103),Z599,Z599⟩,⟨(R Z1441 u96 96),Z5446,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2334,(R Z6805 u64 64),Z2334,Z2334⟩,⟨Z3257,(R Z7642 u64 64),Z3257,Z3257⟩⟩,⟨⟨Z899,Z4694,Z899,Z899⟩,⟨(R u15 Z1569 15),(R Z5661 u103 103),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2623,(R (R Z7030 u44 44) u64 64),Z2623,Z2623⟩,⟨Z3563,(R Z7818 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3823,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,Z5188,Z1134,Z1134⟩,⟨(R u117 Z1903 117),Z6066,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2810 53),Z7333,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4211 u87 87) u103 103),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1332,Z5319,Z1332,Z1332⟩,⟨(R u121 Z2128 121),(R Z6530 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R (R Z7473 u16 16) u64 64),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u78 Z680 78),Z4482,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1484,Z5482,Z1484,Z1484⟩,⟨(R u48 (R u15 Z2408 15) 48),(R Z6902 u16 16),(R u48 (R u15 Z2408 15) 48),(R u48 (R u15 Z2408 15) 48)⟩,⟨Z3337,(R Z7677 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z952,(R (R Z5062 u87 87) u103 103),Z952,Z952⟩,⟨(R (R u32 Z1628 32) u64 64),Z5700,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2673,Z7107,Z2673,Z2673⟩,⟨Z3602,(R (R Z7847 u44 44) u64 64),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3860,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1197 32),(R Z5216 u87 87),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1951,(R Z6298 u16 16),Z1951,Z1951⟩,⟨Z2891,(R (R Z7391 u44 44) u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u42 Z450 42),Z4254,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1366,Z5357,Z1366,Z1366⟩,⟨Z2222,(R Z6633 u44 44),Z2222,Z2222⟩,⟨(R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64),(R Z7511 u64 64),(R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64),(R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4536 u103 103),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1511 32),Z5524,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z6943 u16 16),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3413,(R Z7717 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z990 4),Z5087,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u42 Z1723 42),(R Z5741 u103 103),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R Z2718 u124 124),(R Z7189 u16 16),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),Z5132,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1813 u103 103),Z5826,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2748 117),Z7238,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3886,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1268 121),(R Z5257 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2003,Z6370,Z2003,Z2003⟩,⟨(R u57 Z2921 57),(R (R Z7429 u16 16) u44 44),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4346,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1394,Z5411,Z1394,Z1394⟩,⟨Z2295,(R Z6783 u16 16),Z2295,Z2295⟩,⟨(R Z3232 u64 64),(R Z7604 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z859,Z4636,Z859,Z859⟩,⟨(R u32 Z1557 32),Z5565,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2585 u58 58),(R Z6996 u44 44),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3527,(R Z7767 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3776,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1114,Z5163,Z1114,Z1114⟩,⟨(R u68 Z1857 68),Z5871,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2781 117),(R (R Z7286 u44 44) u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4172,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1310 u58 58),(R Z5299 u87 87),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R Z2079 u103 103),(R Z6492 u64 64),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u121 Z2942 121),(R Z7454 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z618,Z4392,Z618,Z618⟩,⟨(R (R Z1446 u96 96) u124 124),Z5453,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u110 Z2382 110),(R Z6828 u64 64),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3261,Z7649,Z3261,Z3261⟩⟩,⟨⟨Z913,Z4704,Z913,Z913⟩,⟨(R u15 Z1573 15),Z5675,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2645,(R Z7038 u16 16),Z2645,Z2645⟩,⟨Z3572,(R Z7824 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3829,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,(R Z5196 u87 87),Z1146,Z1146⟩,⟨(R u117 Z1917 117),Z6114,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2820 53),Z7343,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4230 u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1337,Z5326,Z1337,Z1337⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z6546,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u57 Z3013 57),(R (R Z7478 u16 16) u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4500,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1495,Z5487,Z1495,Z1495⟩,⟨Z2412,(R Z6916 u64 64),Z2412,Z2412⟩,⟨Z3352,(R Z7687 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z967,(R Z5069 u87 87),Z967,Z967⟩,⟨(R u1 Z1663 1),Z5707,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u60 Z2681 60),(R Z7127 u64 64),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3864,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1224,(R Z5221 u87 87),Z1224,Z1224⟩,⟨(R u110 Z1961 110),(R Z6304 u16 16),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2895,(R Z7400 u16 16),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z472 78),(R Z4272 u103 103),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1373,(R Z5365 u103 103),Z1373,Z1373⟩,⟨Z2228,(R Z6682 u44 44),Z2228,Z2228⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7528,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4548 u103 103),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z1525 u14 14),Z5530,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R (R u48 (R (R Z2479 u16 16) u44 44) 48) u64 64),Z6948,(R (R u48 (R (R Z2479 u16 16) u44 44) 48) u64 64),(R (R u48 (R (R Z2479 u16 16) u44 44) 48) u64 64)⟩,⟨Z3422,(R (R Z7726 u44 44) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1006 68),Z5094,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1744,(R Z5746 u103 103),Z1744,Z1744⟩,⟨(R u53 Z2725 53),(R Z7193 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1015 68),Z5103,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1763 u106 106),Z5794,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2732 53),(R Z7199 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3875,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5229 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z1981,(R Z6316 u16 16),Z1981,Z1981⟩,⟨Z2902,(R Z7411 u16 16),Z2902,Z2902⟩⟩,⟨⟨(R u15 Z506 15),Z4294,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1379,(R Z5372 u103 103),Z1379,Z1379⟩,⟨Z2237,(R Z6710 u64 64),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7541 u44 44),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z724 15),Z4592,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1535,(R Z5537 u103 103),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6972,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3460,(R Z7740 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R Z5139 u103 103),Z1076,Z1076⟩,⟨Z1818,Z5833,Z1818,Z1818⟩,⟨(R u53 Z2754 53),Z7251,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4122 u87 87),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u121 Z1277 121),(R (R Z5264 u87 87) u103 103),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2038 48),Z6406,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R u57 Z2929 57) u58 58),(R (R Z7439 u16 16) u44 44),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u68 Z581 68),Z4354,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1406 32),Z5422,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2321,(R (R Z6788 u16 16) u44 44),Z2321,Z2321⟩,⟨Z3243,(R (R Z7626 u44 44) u64 64),Z3243,Z3243⟩⟩,⟨⟨Z882,Z4678,Z882,Z882⟩,⟨(R u32 Z1562 32),Z5582,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2608,Z7006,Z2608,Z2608⟩,⟨Z3536,(R Z7786 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3786,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,Z5171,Z1124,Z1124⟩,⟨(R u68 Z1864 68),Z5986,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2786 117),(R Z7297 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4187,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1316,(R Z5308 u87 87),Z1316,Z1316⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6498,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2979 121),(R (R Z7460 u16 16) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4418,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1470,(R Z5462 u103 103),Z1470,Z1470⟩,⟨Z2401,(R Z6858 u44 44),Z2401,Z2401⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7659 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z924,Z4718,Z924,Z924⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5682,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2662,(R Z7072 u16 16),Z2662,Z2662⟩,⟨Z3589,(R Z7832 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3835,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1155,(R Z5206 u87 87),Z1155,Z1155⟩,⟨Z1936,(R Z6166 u64 64),Z1936,Z1936⟩,⟨(R u117 Z2843 117),(R Z7357 u44 44),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4238 u87 87),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1348,Z5334,Z1348,Z1348⟩,⟨(R Z2210 u44 44),Z6577,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3038 121),(R (R Z7488 u16 16) u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4511,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1500,Z5501,Z1500,Z1500⟩,⟨(R u15 Z2420 15),(R Z6934 u16 16),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3372,Z7694,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z976 4),(R Z5077 u103 103),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1698 65),(R Z5724 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2699,(R Z7164 u44 44),Z2699,Z2699⟩,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),Z5109,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1779,Z5805,Z1779,Z1779⟩,⟨(R u117 Z2738 117),Z7209,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3879,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1242 57),(R (R Z5247 u87 87) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1990,(R (R Z6330 u16 16) u44 44),Z1990,Z1990⟩,⟨Z2906,(R Z7415 u16 16),Z2906,Z2906⟩⟩,⟨⟨Z535,Z4308,Z535,Z535⟩,⟨Z1386,Z5393,Z1386,Z1386⟩,⟨Z2241,(R Z6747 u64 64),Z2241,Z2241⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R Z7560 u44 44) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4616,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u78 Z1545 78),Z5551,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6979,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3481,(R Z7749 u44 44),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3759,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R Z5144 u103 103),Z1093,Z1093⟩,⟨(R u4 Z1831 4),Z5856,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),(R Z7260 u44 44),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4130,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1289,(R Z5281 u87 87),Z1289,Z1289⟩,⟨(R u48 Z2047 48),Z6418,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2933 121),(R Z7444 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4364,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5429,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u110 Z2326 110),Z6794,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3247,Z7637,Z3247,Z3247⟩⟩,⟨⟨Z892,Z4690,Z892,Z892⟩,⟨Z1566,(R Z5655 u103 103),Z1566,Z1566⟩,⟨Z2613,Z7025,Z2613,Z2613⟩,⟨Z3542,(R Z7807 u64 64),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3801,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,Z5182,Z1128,Z1128⟩,⟨(R u53 Z1879 53),Z6022,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),(R (R Z7306 u16 16) u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4198 u87 87),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,Z5315,Z1328,Z1328⟩,⟨(R u121 Z2123 121),(R Z6514 u44 44),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z7466 u16 16),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z645,Z4477,Z645,Z645⟩,⟨Z1474,Z5476,Z1474,Z1474⟩,⟨(R u48 (R u15 Z2405 15) 48),(R Z6886 u16 16),(R u48 (R u15 Z2405 15) 48),(R u48 (R u15 Z2405 15) 48)⟩,⟨Z3319,(R Z7672 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z941,(R Z5057 u87 87),Z941,Z941⟩,⟨(R u32 Z1611 32),Z5694,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2667,(R (R Z7081 u16 16) u64 64),Z2667,Z2667⟩,⟨Z3595,Z7840,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3854,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1190 32),(R (R Z5211 u87 87) u103 103),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z1948 u46 46),(R Z6234 u16 16),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2881 u64 64),(R Z7369 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4248 u87 87),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1362,(R Z5352 u103 103),Z1362,Z1362⟩,⟨Z2219,(R Z6610 u44 44),Z2219,Z2219⟩,⟨(R u60 Z3061 60),(R Z7507 u44 44),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4524 u103 103),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1505,Z5508,Z1505,Z1505⟩,⟨(R (R Z2450 u79 79) u112 112),(R Z6938 u16 16),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3378,(R Z7704 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u4 Z984 4),Z5083,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1712,(R Z5730 u103 103),Z1712,Z1712⟩,⟨Z2715,(R Z7183 u44 44),Z2715,Z2715⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3718,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z5127 u103 103),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1790,Z5816,Z1790,Z1790⟩,⟨(R u117 Z2744 117),Z7228,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3883,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1253 57),(R Z5253 u87 87),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2000,Z6354,Z2000,Z2000⟩,⟨Z2910,(R Z7423 u16 16),Z2910,Z2910⟩⟩,⟨⟨(R Z545 u79 79),(R Z4328 u103 103),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1391,Z5404,Z1391,Z1391⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6779 u16 16),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u110 Z3200 110),Z7581,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u65 Z843 65),Z4629,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1554 32),Z5561,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2576,Z6989,Z2576,Z2576⟩,⟨Z3498,(R Z7760 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,Z5159,Z1105,Z1105⟩,⟨(R u68 Z1851 68),Z5864,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),(R Z7282 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z334,Z4166,Z334,Z334⟩,⟨Z1300,(R Z5290 u87 87),Z1300,Z1300⟩,⟨Z2072,Z6462,Z2072,Z2072⟩,⟨(R u121 Z2938 121),(R Z7451 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u15 Z612 15),(R Z4380 u103 103),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5448,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2336,(R Z6824 u44 44),Z2336,Z2336⟩,⟨Z3258,Z7643,Z3258,Z3258⟩⟩,⟨⟨Z901,Z4696,Z901,Z901⟩,⟨(R u15 Z1570 15),(R Z5662 u103 103),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2634,Z7034,Z2634,Z2634⟩,⟨Z3566,Z7820,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3826,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1135,Z5189,Z1135,Z1135⟩,⟨(R u117 Z1905 117),Z6070,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2817 53),Z7337,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z384,(R (R Z4212 u87 87) u103 103),Z384,Z384⟩,⟨Z1333,Z5321,Z1333,Z1333⟩,⟨(R Z2131 u106 106),(R Z6531 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3010 57),(R (R Z7474 u16 16) u44 44),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4484,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1485,Z5483,Z1485,Z1485⟩,⟨(R u48 Z2409 48),Z6904,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3339,(R Z7679 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z958,(R Z5064 u87 87),Z958,Z958⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5701,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u60 Z2674 60),Z7108,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3603,(R (R Z7848 u44 44) u64 64),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z175,Z3861,Z175,Z175⟩,⟨(R u32 Z1202 32),(R Z5217 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u110 Z1952 110),(R Z6301 u16 16),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2892,(R Z7396 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R u42 Z456 42),Z4258,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1368,Z5359,Z1368,Z1368⟩,⟨Z2223,(R Z6650 u64 64),Z2223,Z2223⟩,⟨(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64),Z7512,(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64),(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4538 u103 103),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 Z1513 32),Z5526,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u48 (R (R (R Z2476 u16 16) u44 44) u46 46) 48),(R Z6944 u16 16),(R u48 (R (R (R Z2476 u16 16) u44 44) u46 46) 48),(R u48 (R (R (R Z2476 u16 16) u44 44) u46 46) 48)⟩,⟨Z3415,Z7720,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z999 68),Z5090,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u42 Z1726 42),(R Z5742 u103 103),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2721 53),(R Z7190 u16 16),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),Z5133,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1814 u103 103),Z5827,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2750 117),Z7239,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z262 78),(R Z3907 u87 87),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1270 121),(R (R Z5259 u87 87) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2030,Z6378,Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R Z7431 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4349,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1395 32),Z5413,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2316 u46 46),(R Z6784 u16 16),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3233 u64 64),(R Z7617 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z864,Z4642,Z864,Z864⟩,⟨(R u32 Z1558 32),Z5573,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2601,Z6999,Z2601,Z2601⟩,⟨Z3528,(R Z7768 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,⟨Z1118,Z5164,Z1118,Z1118⟩,⟨(R u68 Z1859 68),Z5923,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2782 117),(R Z7291 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4174,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1311 u58 58),(R Z5301 u87 87),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6493,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2943 121),(R Z7455 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z619,Z4398,Z619,Z619⟩,⟨Z1447,(R Z5455 u103 103),Z1447,Z1447⟩,⟨(R u110 (R u78 Z2383 78) 110),(R Z6843 u44 44),(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3263,Z7650,Z3263,Z3263⟩⟩,⟨⟨Z914,Z4705,Z914,Z914⟩,⟨Z1592,Z5676,Z1592,Z1592⟩,⟨Z2649,(R Z7068 u16 16),Z2649,Z2649⟩,⟨Z3574,(R Z7825 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3830,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,(R (R Z5197 u87 87) u103 103),Z1151,Z1151⟩,⟨(R Z1919 u103 103),Z6126,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2821 53),Z7344,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4232 u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,Z5328,Z1338,Z1338⟩,⟨(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R Z6550 u44 44),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3014 57),(R (R Z7480 u16 16) u44 44),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4506,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1496,Z5495,Z1496,Z1496⟩,⟨(R u15 Z2414 15),(R Z6917 u16 16),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3353,Z7688,Z3353,Z3353⟩⟩,⟨⟨(R Z968 u87 87),(R Z5071 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1680,(R Z5717 u103 103),Z1680,Z1680⟩,⟨(R u60 Z2683 60),(R Z7136 u64 64),(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3866,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5223 u87 87),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1962,(R Z6306 u16 16),Z1962,Z1962⟩,⟨Z2896,(R Z7401 u16 16),Z2896,Z2896⟩⟩,⟨⟨(R u78 Z478 78),Z4282,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1374,(R Z5367 u103 103),Z1374,Z1374⟩,⟨Z2232,(R (R Z6685 u44 44) u64 64),Z2232,Z2232⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7530 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z4549 u103 103),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1531,Z5531,Z1531,Z1531⟩,⟨(R (R u48 (R (R (R Z2480 u16 16) u44 44) u46 46) 48) u64 64),Z6953,(R (R u48 (R (R (R Z2480 u16 16) u44 44) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2480 u16 16) u44 44) u46 46) 48) u64 64)⟩,⟨Z3424,(R Z7731 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1008 68),Z5096,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1750,(R Z5748 u103 103),Z1750,Z1750⟩,⟨(R u53 Z2726 53),(R Z7194 u16 16),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R Z5104 u103 103),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1764 u106 106),Z5795,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2735 53),(R Z7200 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3876,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1234 u96 96),(R Z5231 u87 87),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1982,(R Z6318 u16 16),Z1982,Z1982⟩,⟨Z2903,(R Z7412 u16 16),Z2903,Z2903⟩⟩,⟨⟨(R u15 Z512 15),Z4296,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1381,Z5382,Z1381,Z1381⟩,⟨Z2238,(R Z6716 u16 16),Z2238,Z2238⟩,⟨Z3158,Z7554,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z725 15),Z4604,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u78 Z1536 78),(R Z5538 u103 103),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6973,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3462,(R Z7743 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1087,(R Z5140 u103 103),Z1087,Z1087⟩,⟨(R u4 Z1822 4),Z5834,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),(R Z7252 u44 44),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u15 Z295 15),(R Z4124 u87 87),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u121 Z1279 121),(R (R Z5266 u87 87) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2044 48),Z6407,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2930 121),(R Z7441 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4355,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5423,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u110 Z2322 110),(R Z6790 u16 16),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3244,(R Z7632 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z885,Z4680,Z885,Z885⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5583,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2609,(R Z7008 u64 64),Z2609,Z2609⟩,⟨Z3538,(R Z7788 u44 44),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3787,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,Z5178,Z1125,Z1125⟩,⟨Z1865,Z5990,Z1865,Z1865⟩,⟨(R u117 Z2788 117),(R Z7298 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4190 u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1317,(R Z5309 u87 87),Z1317,Z1317⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6502,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2981 121),(R Z7462 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4419,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1471,(R Z5463 u103 103),Z1471,Z1471⟩,⟨(R u48 Z2402 48),(R Z6875 u44 44),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7662 u44 44),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z930,Z4720,Z930,Z930⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5683,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2663,(R Z7073 u16 16),Z2663,Z2663⟩,⟨Z3591,(R Z7834 u44 44),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3837,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1182,(R Z5207 u87 87),Z1182,Z1182⟩,⟨Z1937,(R Z6174 u16 16),Z1937,Z1937⟩,⟨Z2859,(R Z7361 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z427 65),(R Z4240 u87 87),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1349,Z5336,Z1349,Z1349⟩,⟨(R Z2212 u44 44),Z6594,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3039 121),Z7495,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4512,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1501 32),Z5502,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u15 Z2421 15),(R Z6935 u16 16),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3373,(R Z7696 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z978 4),Z5079,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1700 65),(R Z5726 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2704,(R (R Z7166 u44 44) u64 64),Z2704,Z2704⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1030 53),Z5111,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1782,Z5807,Z1782,Z1782⟩,⟨(R u117 Z2740 117),Z7216,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z225,Z3880,Z225,Z225⟩,⟨(R u57 Z1244 57),(R Z5249 u87 87),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1992,(R Z6338 u16 16),Z1992,Z1992⟩,⟨Z2907,(R Z7420 u16 16),Z2907,Z2907⟩⟩,⟨⟨(R Z540 u79 79),Z4310,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1388,Z5395,Z1388,Z1388⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),(R Z6749 u16 16),(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7567,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4620,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1546 78),Z5557,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,(R Z7753 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3760,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R Z5146 u103 103),Z1098,Z1098⟩,⟨(R u4 Z1834 4),Z5858,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),Z7262,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4132,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1291,(R Z5283 u87 87),Z1291,Z1291⟩,⟨(R u48 Z2050 48),(R Z6446 u64 64),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2934 121),(R Z7446 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4366,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1422,Z5430,Z1422,Z1422⟩,⟨(R u110 Z2328 110),(R Z6801 u44 44),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3255,Z7640,Z3255,Z3255⟩⟩,⟨⟨Z895,Z4692,Z895,Z895⟩,⟨(R u15 Z1567 15),(R Z5658 u103 103),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2619,(R Z7026 u64 64),Z2619,Z2619⟩,⟨Z3543,(R Z7809 u44 44),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3803,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1130,Z5185,Z1130,Z1130⟩,⟨(R u53 Z1885 53),(R Z6026 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),Z7309,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4206 u87 87),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,(R Z5316 u103 103),Z1329,Z1329⟩,⟨(R u121 Z2125 121),Z6526,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7467 u16 16) u64 64),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R Z651 u79 79),Z4479,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1476,Z5477,Z1476,Z1476⟩,⟨(R u48 Z2406 48),Z6895,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3321,(R Z7673 u44 44),Z3321,Z3321⟩⟩,⟨⟨Z942,(R Z5059 u87 87),Z942,Z942⟩,⟨(R u32 Z1617 32),Z5696,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u60 Z2668 60),Z7083,(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3596,(R Z7841 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3858,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1191 32),(R Z5213 u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z1949 u46 46),Z6262,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2883 u64 64),(R Z7387 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z436,(R Z4250 u87 87),Z436,Z436⟩,⟨Z1363,Z5354,Z1363,Z1363⟩,⟨Z2220,Z6622,Z2220,Z2220⟩,⟨(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64),Z7509,(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64),(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4530 u103 103),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1507,(R Z5521 u103 103),Z1507,Z1507⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z6940 u16 16),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3382,Z7706,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z987 4),Z5084,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u42 Z1717 42),(R Z5731 u103 103),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R Z2716 u124 124),(R Z7187 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1039 53),Z5129,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1799,Z5823,Z1799,Z1799⟩,⟨(R u117 Z2745 117),Z7232,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z251,Z3884,Z251,Z251⟩,⟨(R u57 Z1254 57),(R Z5254 u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2001,Z6358,Z2001,Z2001⟩,⟨Z2911,(R Z7424 u16 16),Z2911,Z2911⟩⟩,⟨⟨Z546,Z4338,Z546,Z546⟩,⟨Z1392,Z5407,Z1392,Z1392⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6780 u16 16),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3206,(R Z7583 u44 44),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z845 65),Z4632,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1555 32),Z5562,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2581 u58 58),(R Z6991 u64 64),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3500,(R (R Z7762 u44 44) u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3764,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,Z5160,Z1108,Z1108⟩,⟨(R u68 Z1853 68),Z5865,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R Z7284 u44 44),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4168,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,(R Z5291 u87 87),Z1302,Z1302⟩,⟨(R (R Z2077 u103 103) u112 112),Z6486,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2939 121),(R (R Z7452 u16 16) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4386,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5450,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2339,Z6826,Z2339,Z2339⟩,⟨Z3259,Z7644,Z3259,Z3259⟩⟩,⟨⟨Z908,Z4701,Z908,Z908⟩,⟨Z1571,Z5672,Z1571,Z1571⟩,⟨Z2635,(R Z7035 u64 64),Z2635,Z2635⟩,⟨Z3568,Z7821,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3827,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1136,Z5192,Z1136,Z1136⟩,⟨(R u117 Z1907 117),Z6077,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),(R Z7338 u44 44),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R Z4222 u87 87),Z387,Z387⟩,⟨Z1335,Z5323,Z1335,Z1335⟩,⟨(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),Z6534,(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3011 57),(R Z7476 u16 16),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4493,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1487,Z5484,Z1487,Z1487⟩,⟨(R u48 (R u15 Z2410 15) 48),Z6907,(R u48 (R u15 Z2410 15) 48),(R u48 (R u15 Z2410 15) 48)⟩,⟨Z3341,(R (R Z7681 u44 44) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R Z964 u87 87),(R Z5065 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5703,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u60 Z2677 60),Z7112,(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3613,(R Z7852 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3862,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1205,(R Z5218 u87 87),Z1205,Z1205⟩,⟨Z1954,(R Z6302 u16 16),Z1954,Z1954⟩,⟨Z2893,(R Z7398 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R Z461 u14 14),Z4266,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1370,Z5361,Z1370,Z1370⟩,⟨Z2224,Z6666,Z2224,Z2224⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7521 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4540 u103 103),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1515 32),Z5527,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R u48 (R (R (R Z2477 u16 16) u44 44) u46 46) 48) u64 64),(R (R Z6945 u16 16) u64 64),(R (R u48 (R (R (R Z2477 u16 16) u44 44) u46 46) 48) u64 64),(R (R u48 (R (R (R Z2477 u16 16) u44 44) u46 46) 48) u64 64)⟩,⟨Z3417,(R Z7722 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5091 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u42 Z1729 42),(R Z5743 u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2722 53),(R Z7191 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),Z5134,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z5828,Z1815,Z1815⟩,⟨(R u117 Z2751 117),Z7245,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3911,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 Z1271 121),(R (R Z5260 u87 87) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2032 48),Z6390,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2926 57),(R (R Z7433 u16 16) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4350,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1396,Z5414,Z1396,Z1396⟩,⟨(R Z2318 u46 46),(R Z6785 u16 16),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3234 u64 64),Z7620,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z869,Z4673,Z869,Z869⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5575,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨Z2602,(R Z7000 u64 64),Z2602,Z2602⟩,⟨Z3530,(R Z7775 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3780,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1119,Z5166,Z1119,Z1119⟩,⟨(R u68 Z1860 68),(R Z5970 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2783 117),(R Z7293 u16 16),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4182,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1312 u58 58),(R Z5302 u87 87),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6494,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2944 121),(R (R Z7456 u16 16) u44 44),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z624 u14 14),Z4406,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1450,(R Z5456 u103 103),Z1450,Z1450⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6845,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3292,(R Z7651 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z915,Z4706,Z915,Z915⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5678,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2658,(R Z7069 u16 16),Z2658,Z2658⟩,⟨Z3575,(R (R Z7826 u44 44) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3831,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1152,(R Z5200 u87 87),Z1152,Z1152⟩,⟨Z1924,Z6130,Z1924,Z1924⟩,⟨(R u53 Z2822 53),Z7350,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4233 u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R Z5329 u103 103),Z1339,Z1339⟩,⟨Z2189,Z6562,Z2189,Z2189⟩,⟨(R u57 Z3015 57),(R (R (R Z7482 u16 16) u44 44) u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4507,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1497,Z5497,Z1497,Z1497⟩,⟨Z2415,(R Z6927 u44 44),Z2415,Z2415⟩,⟨Z3355,Z7689,Z3355,Z3355⟩⟩,⟨⟨(R Z969 u87 87),(R Z5072 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u65 Z1689 65),(R Z5720 u103 103),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u60 Z2684 60),(R Z7144 u64 64),(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3868,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R (R Z5224 u87 87) u103 103),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u110 Z1965 110),(R Z6310 u16 16),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2899,(R Z7402 u16 16),Z2899,Z2899⟩⟩,⟨⟨(R Z490 u106 106),Z4284,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1375,(R Z5368 u103 103),Z1375,Z1375⟩,⟨Z2233,(R (R Z6686 u44 44) u64 64),Z2233,Z2233⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7534 u44 44),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z721 15),(R Z4550 u103 103),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u78 Z1532 78),(R Z5533 u103 103),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2507,Z6968,Z2507,Z2507⟩,⟨Z3425,(R Z7732 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z1010 68),Z5098,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1760 u106 106),(R Z5749 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2728 53),(R Z7195 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1018,Z5106,Z1018,Z1018⟩,⟨Z1765,Z5802,Z1765,Z1765⟩,⟨(R u53 Z2736 53),(R (R Z7201 u16 16) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3877,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1235,(R Z5233 u87 87),Z1235,Z1235⟩,⟨Z1984,(R Z6322 u16 16),Z1984,Z1984⟩,⟨Z2904,(R Z7413 u16 16),Z2904,Z2904⟩⟩,⟨⟨Z517,Z4298,Z517,Z517⟩,⟨Z1384,Z5388,Z1384,Z1384⟩,⟨Z2239,(R Z6733 u16 16),Z2239,Z2239⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z7556 u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u16 16),Z4608,(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨(R u78 Z1543 78),(R Z5540 u103 103),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6976,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3467,Z7745,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R Z5142 u103 103),Z1088,Z1088⟩,⟨(R u4 Z1825 4),Z5837,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),Z7255,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4126,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1280 121),(R (R Z5267 u87 87) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2045 48),Z6410,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u121 Z2931 121),(R Z7442 u16 16),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4356,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u60 Z1410 60),Z5425,(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨(R u110 Z2323 110),(R Z6791 u16 16),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3245,Z7633,Z3245,Z3245⟩⟩,⟨⟨Z887,Z4686,Z887,Z887⟩,⟨Z1564,Z5586,Z1564,Z1564⟩,⟨Z2610,(R Z7021 u64 64),Z2610,Z2610⟩,⟨Z3539,(R (R Z7790 u44 44) u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3789,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,Z5179,Z1126,Z1126⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u117 Z2789 117),(R (R Z7302 u16 16) u44 44),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4192 u87 87),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1325,(R Z5312 u87 87),Z1325,Z1325⟩,⟨(R u57 Z2095 57),Z6510,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7463 u16 16) u44 44),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4470 u103 103),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1472,Z5473,Z1472,Z1472⟩,⟨(R u48 Z2403 48),(R (R Z6877 u44 44) u64 64),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7666 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z935,Z4730,Z935,Z935⟩,⟨(R u32 Z1607 32),Z5685,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2665,(R (R Z7077 u16 16) u44 44),Z2665,Z2665⟩,⟨Z3593,(R Z7835 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3840,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1184 32),(R Z5208 u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z1945 u46 46),Z6194,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2878,(R Z7365 u44 44),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),(R Z4245 u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5338,Z1358,Z1358⟩,⟨Z2216,Z6602,Z2216,Z2216⟩,⟨(R u121 Z3040 121),Z7501,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4520 u103 103),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u32 Z1502 32),Z5504,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2439,(R Z6936 u16 16),Z2439,Z2439⟩,⟨Z3375,Z7699,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z980 4),Z5080,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1703 65),(R Z5727 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2713 u124 124),(R Z7171 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),Z5113,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1788,Z5809,Z1788,Z1788⟩,⟨(R u117 Z2741 117),Z7224,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z228,Z3881,Z228,Z228⟩,⟨(R u57 Z1245 57),(R Z5250 u87 87),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1995,(R Z6342 u16 16),Z1995,Z1995⟩,⟨Z2908,(R Z7421 u16 16),Z2908,Z2908⟩⟩,⟨⟨(R Z541 u79 79),Z4312,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1389,Z5396,Z1389,Z1389⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6763 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R (R Z3183 u46 46) u58 58),(R Z7577 u64 64),(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨Z833,Z4626,Z833,Z833⟩,⟨(R Z1548 u96 96),Z5558,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2560,Z6983,Z2560,Z2560⟩,⟨Z3491,(R Z7754 u44 44),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3761,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1101,(R Z5147 u103 103),Z1101,Z1101⟩,⟨(R u4 Z1837 4),Z5859,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2760 53),(R Z7264 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4134,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1296,(R Z5286 u87 87),Z1296,Z1296⟩,⟨Z2053,Z6454,Z2053,Z2053⟩,⟨(R u121 Z2936 121),(R (R Z7448 u16 16) u44 44),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z595,Z4368,Z595,Z595⟩,⟨Z1423,Z5445,Z1423,Z1423⟩,⟨(R u110 Z2330 110),Z6803,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3256,Z7641,Z3256,Z3256⟩⟩,⟨⟨Z897,Z4693,Z897,Z897⟩,⟨Z1568,(R Z5659 u103 103),Z1568,Z1568⟩,⟨Z2622,(R Z7028 u44 44),Z2622,Z2622⟩,⟨Z3550,(R (R Z7811 u44 44) u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3806,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1131,Z5186,Z1131,Z1131⟩,⟨(R u53 Z1891 53),(R Z6042 u16 16),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2809 53),Z7332,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4210 u87 87) u103 103),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1330,Z5318,Z1330,Z1330⟩,⟨(R u121 Z2126 121),(R Z6529 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7471 u16 16),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u78 Z679 78),Z4480,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1481,Z5479,Z1481,Z1481⟩,⟨(R u48 Z2407 48),Z6898,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3331,Z7675,Z3331,Z3331⟩⟩,⟨⟨Z947,(R Z5061 u87 87),Z947,Z947⟩,⟨(R u32 (R Z1627 u16 16) 32),Z5697,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨(R u60 Z2671 60),Z7087,(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3601,(R Z7842 u64 64),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3859,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1192,(R Z5214 u87 87),Z1192,Z1192⟩,⟨(R Z1950 u46 46),(R Z6294 u16 16),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2885 u64 64),(R Z7389 u44 44),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z440,(R Z4252 u87 87),Z440,Z440⟩,⟨Z1364,Z5355,Z1364,Z1364⟩,⟨Z2221,(R Z6626 u64 64),Z2221,Z2221⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),Z7510,(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4533 u103 103),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1509,Z5523,Z1509,Z1509⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R Z6941 u16 16) u44 44),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3412,(R Z7711 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z989 4),Z5086,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u42 Z1720 42),(R Z5739 u103 103),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2717 u124 124),(R Z7188 u16 16),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),Z5130,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1805,Z5824,Z1805,Z1805⟩,⟨(R u117 Z2747 117),(R Z7237 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3885,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u121 Z1265 121),(R Z5256 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2002,Z6362,Z2002,Z2002⟩,⟨(R u57 Z2920 57),(R Z7425 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4340,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1393,Z5408,Z1393,Z1393⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6781 u16 16),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3211,(R Z7587 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),Z4634,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5564,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R Z2582 u58 58),Z6995,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3501,Z7766,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3775,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1113,Z5161,Z1113,Z1113⟩,⟨(R u68 Z1854 68),Z5868,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2780 117),(R Z7285 u44 44),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4169,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1305,(R Z5298 u87 87),Z1305,Z1305⟩,⟨(R (R Z2078 u103 103) u112 112),(R Z6490 u64 64),(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2940 121),(R Z7453 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4390,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5452,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2347,Z6827,Z2347,Z2347⟩,⟨Z3260,(R Z7647 u44 44),Z3260,Z3260⟩⟩,⟨⟨Z911,Z4702,Z911,Z911⟩,⟨(R u15 Z1572 15),Z5674,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2639,(R Z7036 u64 64),Z2639,Z2639⟩,⟨Z3570,(R Z7822 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3828,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1141,(R Z5194 u87 87),Z1141,Z1141⟩,⟨(R u117 Z1914 117),(R Z6110 u16 16),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),(R Z7342 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4224 u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1336,Z5325,Z1336,Z1336⟩,⟨(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),Z6538,(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58)⟩,⟨(R u57 Z3012 57),(R Z7477 u16 16),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4498,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1490,Z5486,Z1490,Z1490⟩,⟨(R u48 (R u15 Z2411 15) 48),(R Z6912 u44 44),(R u48 (R u15 Z2411 15) 48),(R u48 (R u15 Z2411 15) 48)⟩,⟨Z3351,(R Z7686 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z966 u87 87),(R Z5067 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5704,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨(R u60 Z2680 60),(R Z7117 u64 64),(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3863,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1221,(R Z5220 u87 87),Z1221,Z1221⟩,⟨(R u110 Z1955 110),(R Z6303 u16 16),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2894,(R Z7399 u16 16),Z2894,Z2894⟩⟩,⟨⟨(R u78 Z467 78),(R Z4270 u103 103),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1372,Z5362,Z1372,Z1372⟩,⟨Z2226,(R Z6677 u44 44),Z2226,Z2226⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7526 u44 44),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z718 15),(R Z4546 u103 103),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1518,Z5528,Z1518,Z1518⟩,⟨(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),Z6947,(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u46 46) 48) u64 64)⟩,⟨Z3418,(R Z7724 u44 44),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z1004 68),Z5093,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1735,(R Z5745 u103 103),Z1735,Z1735⟩,⟨(R u53 Z2724 53),(R Z7192 u16 16),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z5136,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1816 u103 103),Z5830,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2752 117),(R Z7247 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z3930 u103 103),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1274 121),(R (R Z5262 u87 87) u103 103),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2033,Z6394,Z2033,Z2033⟩,⟨(R u57 Z2927 57),(R Z7434 u16 16),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4352,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u60 Z1398 60),Z5417,(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R Z2319 u46 46),(R Z6786 u16 16),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3235 u64 64),(R Z7622 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z873,Z4674,Z873,Z873⟩,⟨(R u32 Z1560 32),Z5576,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2606,Z7003,Z2606,Z2606⟩,⟨Z3531,(R Z7781 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3782,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1121,Z5168,Z1121,Z1121⟩,⟨(R u68 Z1862 68),Z5974,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2784 117),(R Z7295 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4185,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1313 u58 58),(R Z5305 u87 87),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R Z2082 u112 112),Z6495,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2945 121),(R Z7458 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4414,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1453,(R Z5458 u103 103),Z1453,Z1453⟩,⟨(R u110 (R u78 Z2394 78) 110),(R Z6847 u64 64),(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7655 u44 44),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z916,Z4708,Z916,Z916⟩,⟨(R (R Z1601 u87 87) u96 96),Z5679,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2660,(R Z7070 u16 16),Z2660,Z2660⟩,⟨Z3577,Z7830,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3832,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R Z5202 u87 87),Z1153,Z1153⟩,⟨Z1925,Z6138,Z1925,Z1925⟩,⟨(R u117 Z2833 117),(R Z7352 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4234 u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1340,Z5331,Z1340,Z1340⟩,⟨Z2204,(R Z6566 u64 64),Z2204,Z2204⟩,⟨(R u121 Z3036 121),(R Z7486 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4509,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1498,Z5498,Z1498,Z1498⟩,⟨(R u15 Z2416 15),(R Z6931 u64 64),(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3357,Z7691,Z3357,Z3357⟩⟩,⟨⟨Z970,Z5074,Z970,Z970⟩,⟨(R u65 Z1692 65),(R Z5721 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2693,Z7146,Z2693,Z2693⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3873,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1231 u87 87),(R Z5226 u87 87),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z1966,(R Z6312 u16 16),Z1966,Z1966⟩,⟨Z2900,(R (R Z7406 u16 16) u44 44),Z2900,Z2900⟩⟩,⟨⟨Z493,Z4290,Z493,Z493⟩,⟨Z1376,(R Z5369 u103 103),Z1376,Z1376⟩,⟨Z2234,Z6702,Z2234,Z2234⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7538 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4551 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1533,(R Z5534 u103 103),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3428,(R Z7736 u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z1012 68),Z5100,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1761,(R Z5752 u103 103),Z1761,Z1761⟩,⟨(R u53 Z2729 53),(R Z7196 u16 16),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32249 ok32249)
