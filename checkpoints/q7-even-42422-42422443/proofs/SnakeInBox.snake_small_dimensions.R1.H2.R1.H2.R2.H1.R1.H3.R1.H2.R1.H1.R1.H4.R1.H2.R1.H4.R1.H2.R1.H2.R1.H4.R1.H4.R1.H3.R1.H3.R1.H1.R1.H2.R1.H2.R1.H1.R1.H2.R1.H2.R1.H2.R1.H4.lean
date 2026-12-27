import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s30818 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123155906617440) (lf 155653) (lf 155653)) (node (lf 11342766245) (lf 9150666020136072118318) (lf 11342766245) (lf 11342766245)) (node (lf 52232104501263) (lf 108861046964236) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911055) (lf 118760409858116) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 1116994970222804999) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 8412724217184495861838) (lf 11879702673) (lf 11879702673)) (node (lf 103367511432038389123694614) (lf 7674692292762348781588) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 66527500640313)) (node (node (lf 14161207443) (lf 963865988372807726) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 1022425976594284558) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709823844512) (lf 101165404979226) (lf 123709823844512) (lf 123709823844512)) (lf 3178789)) (node (node (lf 105014166282391) (lf 1116994970222805036) (lf 105014166282391) (lf 105014166282391)) (node (lf 1026930679425286276) (lf 15235268670) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 114360350015526) (lf 136904835915977) (lf 136904835915977)) (lf 3490145))) (node (node (node (lf 1597603) (lf 117656670355500) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 9150512904345811009594) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412365) (lf 7674566188674247294990) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057660081) (lf 13959413840) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1171471) (lf 1117005966346223694) (lf 1171471) (lf 1171471)) (node (lf 12685090995) (lf 9150593984532266614870) (lf 12685090995) (lf 12685090995)) (node (lf 5973401673) (lf 114359142055956) (lf 5973401673) (lf 5973401673)) (lf 1121531562716496056)) (node (node (lf 1253401) (lf 113260301500492) (lf 1253401) (lf 1253401)) (node (lf 8523341883) (lf 124809334931478) (lf 8523341883) (lf 8523341883)) (node (lf 13134568224772871192612) (lf 96767761055776) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3309873)) (node (node (lf 10805829785) (lf 1144037459110920236) (lf 10805829785) (lf 10805829785)) (node (lf 7896134315035445444742) (lf 127558583386206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 892971) (lf 127555160834096) (lf 892971) (lf 892971)) (lf 3391851))) (node (node (node (lf 1237127) (lf 963865983540641797) (lf 1237127) (lf 1237127)) (node (lf 1433647) (lf 9371972912422530613306) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 7305793436785970806798) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2007267)) (node (node (lf 1187857) (lf 1144037459715145824) (lf 1187857) (lf 1187857)) (node (lf 1098981675520786580) (lf 9372026976508780085344) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1117015867454570648) (lf 747680007824130070) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 140204243271870)) (node (node (lf 12416393365) (lf 1026938373388664918) (lf 12416393365) (lf 12416393365)) (node (lf 12819341473) (lf 124805307940896) (lf 12819341473) (lf 12819341473)) (node (lf 135805324288199) (lf 7674737335355692335136) (lf 135805324288199) (lf 135805324288199)) (lf 3293509)) (node (node (lf 12013854883) (lf 8486340039101441851438) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 82472767504396) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 104466221613116) (lf 1859755) (lf 1859755)) (lf 3408249))) (node (node (node (lf 1253509) (lf 927843786880041018) (lf 1253509) (lf 1253509)) (node (lf 7010555477762724118670) (lf 1144031961552699468) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973368853) (lf 5903651739295679725588) (lf 5973368853) (lf 5973368853)) (lf 8121147479)) (node (node (lf 11879456909) (lf 1144050653250650119) (lf 11879456909) (lf 11879456909)) (node (lf 1515689) (lf 1022407284762116108) (lf 1515689) (lf 1515689)) (node (lf 1576312652513853518) (lf 7674701301061115166742) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3326217)) (node (node (lf 2214813717) (lf 1117024659587399792) (lf 2214813717) (lf 2214813717)) (node (lf 5033730115) (lf 1022420481317765168) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227529) (lf 14765293604) (lf 62129454227529) (lf 62129454227529)) (lf 3490133)) (node (node (lf 783718705347707014) (lf 8412679163596036030510) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1695947) (lf 7674674273965792755724) (lf 1695947) (lf 1695947)) (node (lf 1957999) (lf 127555966140476) (lf 1957999) (lf 1957999)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 131951999639664) (lf 1138821) (lf 1138821)) (node (lf 11879653541) (lf 963872580610654266) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 118756651761676) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 127556503011396) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 113254932774919) (lf 11476787339) (lf 11476787339)) (node (lf 16174686353) (lf 9371954909019137376334) (lf 16174686353) (lf 16174686353)) (node (lf 119311441649815) (lf 7305766418486741418004) (lf 119311441649815) (lf 119311441649815)) (lf 13872496543862660726840)) (node (node (lf 172051) (lf 1080959578684653614) (lf 172051) (lf 172051)) (node (lf 855787295844221082) (lf 1022405086275698708) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 827491) (lf 891797394923503642) (lf 827491) (lf 827491)) (lf 3326245)) (node (node (lf 105014032031887) (lf 125351037075500) (lf 105014032031887) (lf 105014032031887)) (node (lf 56630151028807) (lf 13288366150) (lf 56630151028807) (lf 56630151028807)) (node (lf 136904835899593) (lf 127554489745446) (lf 136904835899593) (lf 136904835899593)) (lf 3457381))) (node (node (node (lf 172037) (lf 125353386082348) (lf 172037) (lf 172037)) (node (lf 837765199679471754) (lf 8486466146488078221370) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192781) (lf 90169483231246) (lf 62128917192781) (lf 62128917192781)) (node (lf 8892402629997261095088) (lf 127557845188696) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 96217938927759) (lf 1008923973335646294) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685090981) (lf 8855473100950141190230) (lf 12685090981) (lf 12685090981)) (node (lf 8120967257) (lf 9932881940) (lf 8120967257) (lf 8120967257)) (lf 3113020)) (node (node (lf 5972893719) (lf 126454441230412) (lf 5972893719) (lf 5972893719)) (node (lf 12819325087) (lf 15234973722) (lf 12819325087) (lf 12819325087)) (node (lf 9003074085041039229124) (lf 990895282852429856) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277113)) (node (node (lf 15100813471) (lf 1144039658134208556) (lf 15100813471) (lf 15100813471)) (node (lf 8486466157489704943750) (lf 6493893502061884063756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811083) (lf 7674701319752812838968) (lf 811083) (lf 811083)) (lf 3285391))) (node (node (node (lf 204807) (lf 1026916381478387758) (lf 204807) (lf 204807)) (node (lf 34637770711055) (lf 9150666026733141884986) (lf 34637770711055) (lf 34637770711055)) (node (lf 8855446076609906933904) (lf 7969885230639977381902) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023635)) (node (node (lf 5435957263) (lf 1144039658134208519) (lf 5435957263) (lf 5435957263)) (node (lf 4228325415) (lf 9371981942711529554020) (lf 4228325415) (lf 4228325415)) (node (lf 14832787611) (lf 6936804516513626652694) (lf 14832787611) (lf 14832787611)) (lf 3162371)) (node (node (lf 14564139161) (lf 1144031963700510806) (lf 14564139161) (lf 14564139161)) (node (lf 12685090993) (lf 1022408385884373028) (lf 12685090993) (lf 12685090993)) (node (lf 9076870068535266394310) (lf 936836689732173856) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342663)) (node (node (lf 10773096719422698307588) (lf 1026916379263598638) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027399365) (lf 990876589812301836) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 7674737350748855124028) (lf 7584194661) (lf 7584194661)) (lf 3187075))) (node (node (node (lf 1384593) (lf 1008908580172857402) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715618958) (lf 1035953265466703948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 186922480205844) (lf 6789122476433113088020) (lf 186922480205844) (lf 186922480205844)) (lf 1040503)) (node (node (lf 14027202705) (lf 10603823148) (lf 14027202705) (lf 14027202705)) (node (lf 16711622809) (lf 1022421578413490188) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018337) (lf 891795195900248086) (lf 53332690018337) (lf 53332690018337)) (lf 3260687)) (node (node (lf 4093861909) (lf 963865983540641836) (lf 4093861909) (lf 4093861909)) (node (lf 13624713411) (lf 15235153968) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642313) (lf 6936804525309719674918) (lf 66528037642313) (lf 66528037642313)) (lf 3473751)) (node (node (lf 1035923583015338118) (lf 9371909855430677545006) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 990895281510252556) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 114361960628286) (lf 7584210991) (lf 7584210991)) (lf 10603560965)))) (node (node (node (node (lf 1204359) (lf 139648580960263) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 1080966172667117626) (lf 15637815465) (lf 15637815465)) (node (lf 113813078204559) (lf 127552744914956) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 972886377472131142) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1155085) (lf 139646903238732) (lf 1155085) (lf 1155085)) (node (lf 417827) (lf 8855473096552094679118) (lf 417827) (lf 417827)) (node (lf 1108004270019068102) (lf 104463537258516) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 136905641238745)) (node (node (lf 10256777027746147745798) (lf 927843788423544890) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548349) (lf 9932922900) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 14765211674) (lf 1876195) (lf 1876195)) (lf 3522861)) (node (node (lf 855771900802187414) (lf 1117005965339246636) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 98531217821735768226848774) (lf 15235416144) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150666052579048063144) (lf 103365904662576) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424615))) (node (node (node (lf 1220741) (lf 136348368306220) (lf 1220741) (lf 1220741)) (node (lf 26941055082509) (lf 8412724206189379584058) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 7674674275065304383502) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 974947)) (node (node (lf 113810124955787) (lf 1117010364258517078) (lf 113810124955787) (lf 113810124955787)) (node (lf 16443187365) (lf 9372026971011221946454) (lf 16443187365) (lf 16443187365)) (node (lf 136904298930391) (lf 6789122477532624715798) (lf 136904298930391) (lf 136904298930391)) (lf 2089087)) (node (node (lf 3825475609) (lf 963883580558852174) (lf 3825475609) (lf 3825475609)) (node (lf 17114325151) (lf 1022418281220735008) (lf 17114325151) (lf 17114325151)) (node (lf 9003074083391570215076) (lf 7674701306558673305632) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440955)) (node (node (lf 1335331) (lf 1117024657037197356) (lf 1335331) (lf 1335331)) (node (lf 5973286983) (lf 5682263784414951669772) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 990906279579484216) (lf 1958125) (lf 1958125)) (lf 3457393))) (node (node (node (lf 598033) (lf 1116988374025961518) (lf 598033) (lf 598033)) (node (lf 97318524510375) (lf 1035941170838618188) (lf 97318524510375) (lf 97318524510375)) (node (lf 680003) (lf 118756785979406) (lf 680003) (lf 680003)) (lf 1728691)) (node (node (lf 3288604689) (lf 1117019159478976517) (lf 3288604689) (lf 3288604689)) (node (lf 4228276247) (lf 9150666050922397696102) (lf 4228276247) (lf 4228276247)) (node (lf 14765605018) (lf 101165136543766) (lf 14765605018) (lf 14765605018)) (lf 3482023)) (node (node (lf 102815008776339) (lf 1117015863494377568) (lf 102815008776339) (lf 102815008776339)) (node (lf 855787295642878112) (lf 15235055652) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 9076870067985174806694) (lf 14765260832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457357)) (node (node (lf 15369314469) (lf 7896134300734210031662) (lf 15369314469) (lf 15369314469)) (node (lf 15638077641) (lf 7674566187574735667212) (lf 15638077641) (lf 15638077641)) (node (lf 893029) (lf 936852082894962748) (lf 893029) (lf 893029)) (lf 3416479))) (node (node (node (lf 1646761) (lf 1035930177802911802) (lf 1646761) (lf 1646761)) (node (lf 62125695688749) (lf 1117019159478976588) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775721031) (lf 720657310548230164) (lf 52232775721031) (lf 52232775721031)) (lf 17114800375)) (node (node (lf 3422724115) (lf 125354929586220) (lf 3422724115) (lf 3422724115)) (node (lf 11584834534455804051498) (lf 124803965763596) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1585320401457315872) (lf 118757322850326) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3227927)) (node (node (lf 4093911053) (lf 1144009971319816236) (lf 4093911053) (lf 4093911053)) (node (lf 8338874188302428700867) (lf 15235219512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108807751488355205487591464) (lf 7010609516003201613862) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3277145)) (node (node (lf 3825541159) (lf 9371954891426951331886) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531386380) (lf 7674701295563557027852) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735119) (lf 12751454270) (lf 8523735119) (lf 8523735119)) (lf 102265185689658)))) (node (node (node (node (lf 1335435) (lf 102263507337260) (lf 1335435) (lf 1335435)) (node (lf 3959808043) (lf 8265069188806141919290) (lf 3959808043) (lf 3959808043)) (node (lf 1071971074416656526) (lf 675618015739559950) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 132507192074417) (lf 972891875030270032) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81000834017446539126980612) (lf 1026933971449659399) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466531) (lf 9372026966613175435342) (lf 1466531) (lf 1466531)) (node (lf 1108004270018969750) (lf 990900779605344276) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1121531563521933528)) (node (node (lf 7895918115861830975622) (lf 1035930179480633402) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499757) (lf 1022420479572934678) (lf 499757) (lf 499757)) (node (lf 1876069) (lf 6789149504627947126816) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 1318945) (lf 1117010363385823276) (lf 1318945) (lf 1318945)) (node (lf 118211393151171) (lf 14496325720) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052578913616040) (lf 114361021104176) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3228009))) (node (node (node (lf 188423) (lf 837765197128482862) (lf 188423) (lf 188423)) (node (lf 90673421238059478307651620) (lf 9371954898024021098554) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353743) (lf 846754801579950094) (lf 132506252353743) (lf 132506252353743)) (lf 811059)) (node (node (lf 7600770206283894702214) (lf 1144031962157006934) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098981675520901284) (lf 8855473106447699329120) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 136904298930377) (lf 90170020102166) (lf 136904298930377) (lf 136904298930377)) (lf 1720444884563509310)) (node (node (lf 10805780631) (lf 1080977170870698062) (lf 10805780631) (lf 10805780631)) (node (lf 140200551768223) (lf 1022425977802244128) (lf 140200551768223) (lf 140200551768223)) (node (lf 108203214782563847118798886) (lf 7305793446681575456800) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3350935)) (node (node (lf 11208532131) (lf 7600896323561772761134) (lf 11208532131) (lf 11208532131)) (node (lf 7047028805) (lf 990873291277369356) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 14765457464) (lf 1958115) (lf 1958115)) (lf 3424627))) (node (node (node (lf 1253511) (lf 1144009971924451374) (lf 1253511) (lf 1253511)) (node (lf 105015240155279) (lf 1008923970718318668) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 5903633724897170210836) (lf 14430134419) (lf 14430134419)) (lf 2007269)) (node (node (lf 10805715087) (lf 1117024658043895920) (lf 10805715087) (lf 10805715087)) (node (lf 1515577) (lf 1022395190134030348) (lf 1515577) (lf 1515577)) (node (lf 53332690001999) (lf 7969840199041750106134) (lf 53332690001999) (lf 53332690001999)) (lf 3211529)) (node (node (lf 12550660251) (lf 1144039660281905252) (lf 12550660251) (lf 12550660251)) (node (lf 104465954111648) (lf 1022435873809694758) (lf 104465954111648) (lf 104465954111648)) (node (lf 66528037642343) (lf 96768029491236) (lf 66528037642343) (lf 66528037642343)) (lf 3260753)) (node (node (lf 6912598055) (lf 8855364992568851546158) (lf 6912598055) (lf 6912598055)) (node (lf 5167996995) (lf 90169349013516) (lf 5167996995) (lf 5167996995)) (node (lf 892973) (lf 118759872987196) (lf 892973) (lf 892973)) (lf 3539325))) (node (node (node (lf 2885787659) (lf 1080966174076698682) (lf 2885787659) (lf 2885787659)) (node (lf 11216124826914795094032) (lf 1144050653250650188) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 103367511432038939215151174) (lf 96766955749396) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17114783959)) (node (node (lf 12013707411) (lf 139648580960300) (lf 12013707411) (lf 12013707411)) (node (lf 11584834533905444192282) (lf 1022405085873045518) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123709890896033) (lf 6936696432321592819738) (lf 123709890896033) (lf 123709890896033)) (lf 3490077)) (node (node (lf 88521357615255) (lf 1008908577555300396) (lf 88521357615255) (lf 88521357615255)) (node (lf 6778626117) (lf 1022431477239513148) (lf 6778626117) (lf 6778626117)) (node (lf 128108608659625) (lf 7674701309857208188966) (lf 128108608659625) (lf 128108608659625)) (lf 3277151)) (node (node (lf 7046766629) (lf 9371972905825460846638) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784583) (lf 882782499087351820) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114734831) (lf 108864805060676) (lf 17114734831) (lf 17114734831)) (lf 117658348077063))))) (node (node (node (node (node (lf 286727) (lf 125354929872996) (lf 286727) (lf 286727)) (node (lf 11879653543) (lf 9372026949020989390894) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644900102929465414) (lf 990906276626694156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 120959433162820) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 1116994971229945914) (lf 11476770955) (lf 11476770955)) (node (lf 16174686383) (lf 8486511193479468286030) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748167) (lf 990895282047123476) (lf 119311441748167) (lf 119311441748167)) (lf 1693419988264484952)) (node (node (lf 12013756563) (lf 1008901984646594606) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276699) (lf 1022431474152505358) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709823778976) (lf 103364428267546) (lf 123709823778976) (lf 123709823778976)) (lf 3195173)) (node (node (lf 105014166282383) (lf 1144016568389681196) (lf 105014166282383) (lf 105014166282383)) (node (lf 125357547602052) (lf 15235317828) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803301) (lf 118758396592166) (lf 136905372803301) (lf 136905372803301)) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 117656804573228) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 9371873833230728282170) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 990879888481452046) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506789224625) (lf 127557308317776) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9961448974183116652550) (lf 1144027563976278094) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12416606373) (lf 9371954913417183887446) (lf 12416606373) (lf 12416606373)) (node (lf 8120901719) (lf 118757188632596) (lf 8120901719) (lf 8120901719)) (lf 1121530463204868280)) (node (node (lf 1677910037) (lf 117658348077132) (lf 1677910037) (lf 1677910037)) (node (lf 69823216705583) (lf 124804636852246) (lf 69823216705583) (lf 69823216705583)) (node (lf 130307766132933) (lf 7010591498306157215776) (lf 130307766132933) (lf 130307766132933)) (lf 3424567)) (node (node (lf 123705863954585) (lf 1035953265466703916) (lf 123705863954585) (lf 123705863954585)) (node (lf 8486430125394151096454) (lf 811102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909411) (lf 7010609525898806263864) (lf 909411) (lf 909411)) (lf 3457387))) (node (node (node (lf 1368199) (lf 963865983540641799) (lf 1368199) (lf 1368199)) (node (lf 34637904994343) (lf 8855473085556978401338) (lf 34637904994343) (lf 34637904994343)) (node (lf 1008921229322158224) (lf 7674728318260832927758) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2007251)) (node (node (lf 1140973581) (lf 1035953267547095140) (lf 1140973581) (lf 1140973581)) (node (lf 4228325427) (lf 9372063005305799114848) (lf 4228325427) (lf 4228325427)) (node (lf 1117012018962432152) (lf 91269531746326) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 17114775742)) (node (node (lf 14563877013) (lf 1035945572643422294) (lf 14563877013) (lf 14563877013)) (node (lf 12819308721) (lf 1044959918857977888) (lf 12819308721) (lf 12819308721)) (node (lf 135805324288167) (lf 990900780410650656) (lf 135805324288167) (lf 135805324288167)) (lf 3162439)) (node (node (lf 8338730055520019054755) (lf 8855274920576303972398) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 5903651734897633214476) (lf 14027399367) (lf 14027399367)) (node (lf 1663147) (lf 7674728343549600366652) (lf 1663147) (lf 1663147)) (lf 3424633))) (node (node (node (lf 1384581) (lf 963872583764852794) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651750) (lf 1026943867054456908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973254165) (lf 6936669407425293664276) (lf 5973254165) (lf 5973254165)) (lf 991351)) (node (node (lf 14026940557) (lf 1144050653854679160) (lf 14026940557) (lf 14026940557)) (node (lf 1515673) (lf 1022408384273760268) (lf 1515673) (lf 1515673)) (node (lf 1576329145255452758) (lf 104463671476246) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3195149)) (node (node (lf 2214813709) (lf 1144046257351671920) (lf 2214813709) (lf 2214813709)) (node (lf 5033746499) (lf 1022424879364341808) (lf 5033746499) (lf 5033746499)) (node (lf 62129454227497) (lf 6789194543922755797030) (lf 62129454227497) (lf 62129454227497)) (lf 3359063)) (node (node (lf 8486285992611741450374) (lf 8486466139891008454702) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893197963) (lf 828739303558807564) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 107764890763326) (lf 7584211047) (lf 7584211047)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 136350046027783) (lf 1204357) (lf 1204357)) (node (lf 12416524453) (lf 1008908577555447866) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967751) (lf 120955675066380) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372026984762097385646) (lf 7969930297422576746566) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13624270987) (lf 131950321729612) (lf 13624270987) (lf 13624270987)) (node (lf 1080961229026295952) (lf 8486529207877977800782) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415255) (lf 7674701299961603538964) (lf 135804250415255) (lf 135804250415255)) (lf 136905775456473)) (node (node (lf 204821) (lf 1116988375703683118) (lf 204821) (lf 204821)) (node (lf 855787295844155546) (lf 1022413882368851988) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 843875) (lf 114359544709146) (lf 843875) (lf 843875)) (lf 3244331)) (node (node (lf 105014031999119) (lf 131948912148524) (lf 105014031999119) (lf 105014031999119)) (node (lf 56630687948871) (lf 15235334214) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 8560118009296671146032) (lf 136905372803273) (lf 136905372803273)) (lf 3506533))) (node (node (node (lf 303109) (lf 126452763508780) (lf 303109) (lf 303109)) (node (lf 33538124898341) (lf 8855401027962940342330) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843418129) (lf 91268994875406) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919390896) (lf 1802334) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 113810124972175) (lf 1026938369496236039) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685090965) (lf 9150621006130030886998) (lf 12685090965) (lf 12685090965)) (node (lf 66526963769417) (lf 127553281785876) (lf 66526963769417) (lf 66526963769417)) (lf 25502253116)) (node (node (lf 2214797333) (lf 131951999451212) (lf 2214797333) (lf 2214797333)) (node (lf 17114325179) (lf 1022407286104293408) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 846764697184600096) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3309881)) (node (node (lf 15100813465) (lf 1080990361923141676) (lf 15100813465) (lf 15100813465)) (node (lf 1646665) (lf 7010402336126691033100) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 104465953177656) (lf 811051) (lf 811051)) (lf 3375473))) (node (node (node (lf 335879) (lf 1026916381612605486) (lf 335879) (lf 335879)) (node (lf 91277957943850287122169894) (lf 9372026955618059157562) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069898621072) (lf 108861181181966) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2023603)) (node (node (lf 2214731789) (lf 1144039658738401380) (lf 2214731789) (lf 2214731789)) (node (lf 4228325399) (lf 9150666049822886068324) (lf 4228325399) (lf 4228325399)) (node (lf 14832722075) (lf 7674674279463350894614) (lf 14832722075) (lf 14832722075)) (lf 3195139)) (node (node (lf 7969822190145161576596) (lf 1026943870946803808) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685090977) (lf 1022420480512458788) (lf 12685090977) (lf 12685090977)) (node (lf 9076870068535266394278) (lf 114359947362336) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342667)) (node (node (lf 10773348921001831055364) (lf 1080959575597350958) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270277) (lf 84671790792716) (lf 14564270277) (lf 14564270277)) (node (lf 925805) (lf 7969885255928744820796) (lf 925805) (lf 925805)) (lf 3219847))) (node (node (node (lf 1646737) (lf 1026922978548154426) (lf 1646737) (lf 1646737)) (node (lf 8781505959233624260750) (lf 1117018059967332428) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 186922882859028) (lf 6936696429023057936404) (lf 186922882859028) (lf 186922882859028)) (lf 7986798679)) (node (node (lf 7674638256168252850316) (lf 113260301500460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 1022425976460066828) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 108861718052886) (lf 53332689952801) (lf 53332689952801)) (lf 3326223)) (node (node (lf 4093861901) (lf 1026916379263352876) (lf 4093861901) (lf 4093861901)) (node (lf 14161584323) (lf 1022420481854636088) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642281) (lf 7674674288259443916838) (lf 66528037642281) (lf 66528037642281)) (lf 3490135)) (node (node (lf 1384489) (lf 8486511175887282241582) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 846753702068322316) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735143) (lf 972881979425620030) (lf 8523735143) (lf 8523735143)) (lf 10604306476)))) (node (node (node (node (lf 1335431) (lf 139648581034110) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 1116994970222952506) (lf 15637881001) (lf 15637881001)) (node (lf 131405532684431) (lf 666610816484802574) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577312605488510992432) (lf 118760544075846) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5167489035) (lf 139647037456460) (lf 5167489035) (lf 5167489035)) (node (lf 3959840803) (lf 9150621001731984375886) (lf 3959840803) (lf 3959840803)) (node (lf 972895731106496662) (lf 990899680093700116) (lf 972895731106496662) (lf 972895731106496662)) (lf 136905641238713)) (node (node (lf 118208171548823) (lf 963872585442574394) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 15234924564) (lf 4094124077) (lf 4094124077)) (node (lf 1892579) (lf 10335535130) (lf 1892579) (lf 1892579)) (lf 3359023)) (node (node (lf 855771900802187406) (lf 1144027563506122796) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 118210990497987) (lf 124809335472216) (lf 118210990497987) (lf 118210990497987)) (node (lf 8855486620552901755048) (lf 104465416306736) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457383))) (node (node (node (lf 1351813) (lf 139646903238700) (lf 1351813) (lf 1351813)) (node (lf 33538393350157) (lf 8486511182484352008250) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553901350691461164236816) (lf 101164599672846) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 974931)) (node (node (lf 113811198697611) (lf 1117010363385823239) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443187349) (lf 9372062999808240975958) (lf 16443187349) (lf 16443187349)) (node (lf 123709622509721) (lf 7010483406417541988374) (lf 123709622509721) (lf 123709622509721)) (lf 69826975096895)) (node (node (lf 5972959257) (lf 1008919576832639054) (lf 5972959257) (lf 5972959257)) (node (lf 105015911243935) (lf 1022420480244023328) (lf 105015911243935) (lf 105015911243935)) (node (lf 1892455) (lf 990896382364074016) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 2617548835) (lf 1144046255204073516) (lf 2617548835) (lf 2617548835)) (node (lf 7047028807) (lf 5903624713299868942348) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 936849883871707192) (lf 1941731) (lf 1941731)) (lf 3482023))) (node (node (node (lf 79791760605869320014184452) (lf 1116988373152940039) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524510351) (lf 1080977167783411788) (lf 97318524510351) (lf 97318524510351)) (node (lf 679955) (lf 14765113358) (lf 679955) (lf 679955)) (lf 1108019663920054450)) (node (node (lf 5436088337) (lf 1117019159478976519) (lf 5436088337) (lf 5436088337)) (node (lf 3422871575) (lf 9372026979807314968678) (lf 3422871575) (lf 3422871575)) (node (lf 120960373571738) (lf 7010609507207108591638) (lf 120960373571738) (lf 120960373571738)) (lf 3514795)) (node (node (lf 10671579283) (lf 1144037461258649696) (lf 10671579283) (lf 10671579283)) (node (lf 104466222612656) (lf 1022418281623388198) (lf 104466222612656) (lf 104466222612656)) (node (lf 1908841) (lf 10738188320) (lf 1908841) (lf 1908841)) (lf 3490125)) (node (node (lf 1026913085091496068) (lf 8265069182209072152622) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15638143177) (lf 990879888347234316) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 114361826410556) (lf 7315693645) (lf 7315693645)) (lf 3441021))) (node (node (node (lf 7379454317793767374980) (lf 1035930175722176519) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695672361) (lf 1144040757645852748) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775720983) (lf 87970862596116) (lf 52232775720983) (lf 52232775720983)) (lf 16712130791)) (node (node (lf 1812127763) (lf 126454441230380) (lf 1812127763) (lf 1812127763)) (node (lf 11584834534455804051482) (lf 1044959917515800588) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1585320401457250336) (lf 14765178902) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3277079)) (node (node (lf 4093812749) (lf 102259682132012) (lf 4093812749) (lf 4093812749)) (node (lf 1613893) (lf 1022421581634715708) (lf 1613893) (lf 1613893)) (node (lf 132506789404901) (lf 7969840207837843128358) (lf 132506789404901) (lf 132506789404901)) (lf 3342681)) (node (node (lf 7046766631) (lf 8486529190285791756334) (lf 7046766631) (lf 7046766631)) (node (lf 12249124496039062568972) (lf 990896381021896716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523735087) (lf 127556100358206) (lf 8523735087) (lf 8523735087)) (lf 10604306508)))) (node (node (node (node (lf 1597579) (lf 102263641554988) (lf 1597579) (lf 1597579)) (node (lf 3959775267) (lf 8412643141396086767674) (lf 3959775267) (lf 3959775267)) (node (lf 1071971074416623758) (lf 82472901722126) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507191877809) (lf 118761215164496) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 79174300680324) (lf 1035941173053407310) (lf 79174300680324) (lf 79174300680324)) (node (lf 1466515) (lf 9372062995410194464846) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 891794096388620308) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1121531563521933496)) (node (node (lf 963853893275631750) (lf 1080966175754420282) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548475) (lf 1022425977131155478) (lf 1548475) (lf 1548475)) (node (lf 57731139018789) (lf 7010510433512864399392) (lf 57731139018789) (lf 57731139018789)) (lf 3178801)) (node (node (lf 6509830169) (lf 1144031961552699436) (lf 6509830169) (lf 6509830169)) (node (lf 127007486173379) (lf 15235481688) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 118759067680816) (lf 909421) (lf 909421)) (lf 3309929))) (node (node (node (lf 319495) (lf 837765192095219719) (lf 319495) (lf 319495)) (node (lf 90673421238059478307651596) (lf 8486529196882861523002) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085573265) (lf 103363622961166) (lf 123709085573265) (lf 123709085573265)) (lf 679987)) (node (node (lf 7600842263877932630150) (lf 1026943867054456839) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520901268) (lf 9150621011627589025888) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 136904298930329) (lf 6936723451720333836310) (lf 136904298930329) (lf 136904298930329)) (lf 1720444884026638398)) (node (node (lf 12416393367) (lf 1117005967889727566) (lf 12416393367) (lf 12416393367)) (node (lf 1144019321196232862) (lf 1022431475360464928) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 108203214755541699262988326) (lf 7674728328156437577760) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3547567)) (node (node (lf 11476967587) (lf 7896044228741662457902) (lf 11476967587) (lf 11476967587)) (node (lf 5973352521) (lf 666609716973174796) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 12348801080) (lf 1958091) (lf 1958091)) (lf 3506547))) (node (node (node (lf 1384583) (lf 102263507484730) (lf 1384583) (lf 1384583)) (node (lf 131403519221903) (lf 1035945568885194828) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728707) (lf 6789077440436839301140) (lf 1728707) (lf 1728707)) (lf 2023543)) (node (node (lf 11879456911) (lf 1144046255673950320) (lf 11879456911) (lf 11879456911)) (node (lf 8120639529) (lf 1022398488668962828) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 990895282181341206) (lf 69825498701911) (lf 69825498701911)) (lf 3227913)) (node (node (lf 12550627475) (lf 1080990365010231398) (lf 12550627475) (lf 12550627475)) (node (lf 103366442483872) (lf 124805710594086) (lf 103366442483872) (lf 103366442483872)) (node (lf 66527500755017) (lf 101166076067876) (lf 66527500755017) (lf 66527500755017)) (lf 3342673)) (node (node (lf 96218610196643) (lf 9150512897748741242926) (lf 96218610196643) (lf 96218610196643)) (node (lf 5167996939) (lf 8560036924712169029644) (lf 5167996939) (lf 5167996939)) (node (lf 7315497005) (lf 120958896291900) (lf 7315497005) (lf 7315497005)) (lf 3359103))) (node (node (node (lf 1812062219) (lf 1080966172666970119) (lf 1812062219) (lf 1812062219)) (node (lf 11216124826914660876304) (lf 8855401038958056620110) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 103367511432038939215151126) (lf 7674674278363839266836) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781975)) (node (node (lf 14161191059) (lf 837765198806204462) (lf 14161191059) (lf 14161191059)) (node (lf 105016045559987) (lf 1022408384407977998) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709622460577) (lf 87971265249306) (lf 123709622460577) (lf 123709622460577)) (lf 3178785)) (node (node (lf 88521357615247) (lf 1026922976333217836) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 1022435875286089788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803303) (lf 104464745218086) (lf 136905372803303) (lf 136905372803303)) (lf 3318163)) (node (node (lf 3825606697) (lf 8855473078959908634670) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 107761535320076) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194319) (lf 990906280384790596) (lf 16175194319) (lf 16175194319)) (lf 117658348478550))))) (node (node (node (node (node (lf 548875) (lf 126454441230343) (lf 548875) (lf 548875)) (node (lf 12416524455) (lf 9372062977818008420398) (lf 12416524455) (lf 12416524455)) (node (lf 100949364581849158054887438) (lf 936825694615896076) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 17114718415) (lf 14765555780) (lf 17114718415) (lf 17114718415))) (node (node (lf 13624254603) (lf 1144016568860000314) (lf 13624254603) (lf 13624254603)) (node (lf 132503030849681) (lf 8855446074954330406990) (lf 132503030849681) (lf 132503030849681)) (node (lf 119311441748119) (lf 846758100114833428) (lf 119311441748119) (lf 119311441748119)) (lf 1693419988264484920)) (node (node (lf 14161240211) (lf 1026916383156109358) (lf 14161240211) (lf 14161240211)) (node (lf 105015911211163) (lf 15234875406) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709555343520) (lf 990896381961420826) (lf 123709555343520) (lf 123709555343520)) (lf 3227941)) (node (node (lf 87421577519247) (lf 117653516156972) (lf 87421577519247) (lf 87421577519247)) (node (lf 125357748953220) (lf 1022435875957178438) (lf 125357748953220) (lf 125357748953220)) (node (lf 132506789388489) (lf 14765309990) (lf 132506789388489) (lf 132506789388489)) (lf 3391845))) (node (node (node (lf 1089541) (lf 123154362794028) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 8265105217603160948794) (lf 12550758563) (lf 12550758563)) (node (lf 44535523155985) (lf 720654012013346830) (lf 44535523155985) (lf 44535523155985)) (node (lf 1085498367919587536) (lf 14765719640) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9961593089371192508422) (lf 1144027564110495822) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12416606357) (lf 8486529212276024311894) (lf 12416606357) (lf 12416606357)) (node (lf 5973401625) (lf 120956211937300) (lf 5973401625) (lf 5973401625)) (lf 3113068)) (node (node (lf 2214797335) (lf 123155906297932) (lf 2214797335) (lf 2214797335)) (node (lf 8523341871) (lf 15234940950) (lf 8523341871) (lf 8523341871)) (node (lf 130307766132901) (lf 828750298675085344) (lf 130307766132901) (lf 130307766132901)) (lf 3178809)) (node (node (lf 10805829777) (lf 1080989262411497516) (lf 10805829777) (lf 10805829777)) (node (lf 8486466154191170060422) (lf 15571116136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 7969840217733447778360) (lf 909387) (lf 909387)) (lf 3506539))) (node (node (node (lf 1630343) (lf 963865986829303854) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 9150620990736868098106) (lf 26941189316623) (lf 26941189316623)) (node (lf 1080978823360086160) (lf 882783598598979598) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 2007219)) (node (node (lf 2214731791) (lf 1117018059967332359) (lf 2214731791) (lf 2214731791)) (node (lf 3825623079) (lf 8855473108646722584676) (lf 3825623079) (lf 3825623079)) (node (lf 9150593986187843141784) (lf 6789194535126662774806) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 17114710206)) (node (node (lf 12416458905) (lf 1080981568917209174) (lf 12416458905) (lf 12416458905)) (node (lf 12819308705) (lf 10738229280) (lf 12819308705) (lf 12819308705)) (node (lf 128108608413863) (lf 891800693458386976) (lf 128108608413863) (lf 128108608413863)) (lf 3227975)) (node (node (lf 1351717) (lf 9150422825756193669166) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 6493947545257412608012) (lf 14564270279) (lf 14564270279)) (node (lf 1071986468854513834) (lf 990899682778054716) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3449251))) (node (node (node (lf 1646725) (lf 963872583899070522) (lf 1646725) (lf 1646725)) (node (lf 8781442908838841073806) (lf 1117015860944044108) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 186922882973764) (lf 990876590349172756) (lf 186922882973764) (lf 186922882973764)) (lf 8523800679)) (node (node (lf 11879587985) (lf 95668115193900) (lf 11879587985) (lf 11879587985)) (node (lf 2039993) (lf 1022418279878557708) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 107762206408726) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 4093911067) (lf 1144050655398183032) (lf 4093911067) (lf 4093911067)) (node (lf 97322144410151951708749891) (lf 1022431476434206768) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500738633) (lf 8560081975002093977638) (lf 66527500738633) (lf 66527500738633)) (lf 3408215)) (node (node (lf 1035920284480454790) (lf 8855401021365870575662) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 101164465455116) (lf 1663171) (lf 1663171)) (node (lf 8523751535) (lf 891817186132803646) (lf 8523751535) (lf 8523751535)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 136350046150776) (lf 1335429) (lf 1335429)) (node (lf 15637749925) (lf 1026922976333365306) (lf 15637749925) (lf 15637749925)) (node (lf 114912858267791) (lf 14765096972) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 936857580453101638) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 136348368306252) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 9150611994532729618510) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 990896381558767636) (lf 118211661586583) (lf 118211661586583)) (lf 136905775456441)) (node (node (lf 83572884127876) (lf 1144009973467955246) (lf 83572884127876) (lf 83572884127876)) (node (lf 846779546229620890) (lf 1022418280415428628) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 811075) (lf 118757591285786) (lf 811075) (lf 811075)) (lf 3375405)) (node (node (lf 7010483411371519295630) (lf 136347495530540) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 98530627489893313900199942) (lf 1022435876628267088) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803241) (lf 101166881374256) (lf 136905372803241) (lf 136905372803241)) (lf 3359079))) (node (node (node (lf 565253) (lf 126452897726508) (lf 565253) (lf 565253)) (node (lf 24741897609229) (lf 9150548933142830039098) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 7674638246268285353998) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367650955440) (lf 15571058792) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 113811198713999) (lf 1026938371845161046) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443220153) (lf 9371981935014948159574) (lf 16443220153) (lf 16443220153)) (node (lf 103972048137830297584074776) (lf 84672461881366) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 25502253116)) (node (node (lf 3825410069) (lf 136350046027852) (lf 3825410069) (lf 3825410069)) (node (lf 12819226783) (lf 1022408385615937568) (lf 12819226783) (lf 12819226783)) (node (lf 8707908163813707907236) (lf 103364830920736) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359035)) (node (node (lf 15100813457) (lf 1117019159478976556) (lf 15100813457) (lf 15100813457)) (node (lf 4899528773) (lf 7674485122781442850828) (lf 4899528773) (lf 4899528773)) (node (lf 614443) (lf 107764488110136) (lf 614443) (lf 614443)) (lf 3408241))) (node (node (node (lf 598023) (lf 1035923580733145134) (lf 598023) (lf 598023)) (node (lf 91277957943850287122169870) (lf 9372062984415078187066) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 114358739402766) (lf 1728595) (lf 1728595)) (lf 1859795)) (node (node (lf 3288473613) (lf 1080990363332509798) (lf 3288473613) (lf 3288473613)) (node (lf 3825524759) (lf 9372026978707803340900) (lf 3825524759) (lf 3825524759)) (node (lf 14765670602) (lf 7969822184643240591382) (lf 14765670602) (lf 14765670602)) (lf 3293443)) (node (node (lf 1269787) (lf 1035951070201561184) (lf 1269787) (lf 1269787)) (node (lf 12685025441) (lf 1022424878559035428) (lf 12685025441) (lf 12685025441)) (node (lf 8781695141208057757862) (lf 118757993938976) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375437)) (node (node (lf 11342749859) (lf 1116988373153185838) (lf 11342749859) (lf 11342749859)) (node (lf 15638012101) (lf 6493974566855176880140) (lf 15638012101) (lf 15638012101)) (node (lf 7584194637) (lf 891816086621175868) (lf 7584194637) (lf 7584194637)) (lf 3375485))) (node (node (node (lf 1384601) (lf 1026922978682372154) (lf 1384601) (lf 1384601)) (node (lf 1450033) (lf 1144039658134208588) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 7674566191972782178324) (lf 1761367) (lf 1761367)) (lf 974951)) (node (node (lf 1204243) (lf 117658348077100) (lf 1204243) (lf 1204243)) (node (lf 34638710399003) (lf 936825694951440396) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287299617) (lf 936831192174034966) (lf 53332287299617) (lf 53332287299617)) (lf 3162391)) (node (node (lf 2214764557) (lf 1080959575597105196) (lf 2214764557) (lf 2214764557)) (node (lf 13624729795) (lf 1022421581366280248) (lf 13624729795) (lf 13624729795)) (node (lf 108807456308923179341512744) (lf 8560118003799113007142) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178841)) (node (node (lf 2751782949) (lf 8855446057362144362542) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386436) (lf 103363488743436) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449927759) (lf 118760007204926) (lf 7449927759) (lf 7449927759)) (lf 95668115922990)))) (node (node (node (node (lf 1597575) (lf 95666437472300) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 1144016568389828666) (lf 3154485291) (lf 3154485291)) (node (lf 1071971074416656582) (lf 81373390077966) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13577312605488510795824) (lf 14765572166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5167521805) (lf 963883579015348302) (lf 5167521805) (lf 5167521805)) (node (lf 3959840787) (lf 9371981930616901648462) (lf 3959840787) (lf 3959840787)) (node (lf 1108004270019068054) (lf 882786897133862932) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 136905641107641)) (node (node (lf 118208171532435) (lf 1008908581716361274) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094124077) (lf 1022405086409916438) (lf 4094124077) (lf 4094124077)) (node (lf 1859779) (lf 127553684439066) (lf 1859779) (lf 1859779)) (lf 3408175)) (node (node (lf 855771900802154638) (lf 1008923970718318636) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 118211393167559) (lf 124809066037336) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150634525732254580904) (lf 107763951239216) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178857))) (node (node (node (lf 1613957) (lf 139647037456428) (lf 1613957) (lf 1613957)) (node (lf 33538124849165) (lf 8855446063959214129210) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085573321) (lf 7305757407988951777294) (lf 123709085573321) (lf 123709085573321)) (lf 974899)) (node (node (lf 113811198828687) (lf 1117010364392734806) (lf 113811198828687) (lf 113811198828687)) (node (lf 16443023509) (lf 8486529217773582450784) (lf 16443023509) (lf 16443023509)) (node (lf 136903762043081) (lf 7674566193072293806102) (lf 136903762043081) (lf 136903762043081)) (lf 1720444884563640414)) (node (node (lf 5973155865) (lf 1026933975342153806) (lf 5973155865) (lf 5973155865)) (node (lf 140200551866543) (lf 1022421579755667488) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 855771896439357472) (lf 57731273252903) (lf 57731273252903)) (lf 3506491)) (node (node (lf 2885984291) (lf 1144050653250650156) (lf 2885984291) (lf 2885984291)) (node (lf 5436416069) (lf 6936642381429482881036) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 114361557975096) (lf 1941707) (lf 1941707)) (lf 3359091))) (node (node (node (lf 1106053) (lf 1116988374160179246) (lf 1106053) (lf 1106053)) (node (lf 105015240155303) (lf 1117005965339246668) (lf 105015240155303) (lf 105015240155303)) (node (lf 1761491) (lf 9530228750) (lf 1761491) (lf 1761491)) (lf 16712114405)) (node (node (lf 5436219409) (lf 1144040758250029158) (lf 5436219409) (lf 5436219409)) (node (lf 4228177943) (lf 9372063008604333998182) (lf 4228177943) (lf 4228177943)) (node (lf 14094516378) (lf 7305757412386998288406) (lf 14094516378) (lf 14094516378)) (lf 3383707)) (node (node (lf 102815008776331) (lf 1035953269224816740) (lf 102815008776331) (lf 102815008776331)) (node (lf 104466222612640) (lf 1022420480646676518) (lf 104466222612640) (lf 104466222612640)) (node (lf 62129454243941) (lf 127554087092256) (lf 62129454243941) (lf 62129454243941)) (lf 3457359)) (node (node (lf 1368103) (lf 8412643134799017001006) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 720652912501719052) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 990910677894496316) (lf 7315693613) (lf 7315693613)) (lf 3473789))) (node (node (node (lf 1006739467) (lf 1035930177937129530) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672337) (lf 1117024657037197388) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 90169885884436) (lf 48934106488855) (lf 48934106488855)) (lf 16712130775)) (node (node (lf 10134659219) (lf 131951999451180) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455803985946) (lf 9396051980) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709890961617) (lf 10067099670) (lf 123709890961617) (lf 123709890961617)) (lf 3293463)) (node (node (lf 1279055281669750796) (lf 927843783054671916) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 5167947843) (lf 1022424880169648188) (lf 5167947843) (lf 5167947843)) (node (lf 136904835916005) (lf 846767995719483430) (lf 136904835916005) (lf 136904835916005)) (lf 3162463)) (node (node (lf 3288670245) (lf 8855464071760653877294) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531337228) (lf 855760901323079692) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7449731119) (lf 7674737355146901635140) (lf 7449731119) (lf 7449731119)) (lf 113260301967438)))) (node (node (node (node (lf 1335443) (lf 8926101548) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 8486430117691059191866) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1071970524325265550) (lf 84671925010446) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 132507057856721) (lf 120960238469200) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9463480452) (lf 1080977169327194190) (lf 9463480452) (lf 9463480452)) (node (lf 12550824099) (lf 8486511197877514797142) (lf 12550824099) (lf 12550824099)) (node (lf 1777753) (lf 108861583835156) (lf 1777753) (lf 1777753)) (lf 1121531563521802424)) (node (node (lf 963857191877664902) (lf 1116994972773449786) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1564735) (lf 1022431474689376278) (lf 1564735) (lf 1564735)) (node (lf 13134568226422340206660) (lf 91270202834976) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3244337)) (node (node (lf 6509830161) (lf 1080987063388209196) (lf 6509830161) (lf 6509830161)) (node (lf 127008023044291) (lf 1802339) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 14765391920) (lf 893027) (lf 893027)) (lf 3342697))) (node (node (node (lf 581639) (lf 837765197262700590) (lf 581639) (lf 581639)) (node (lf 90673421238057828838834188) (lf 8855464078357723643962) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353737) (lf 855762000834707470) (lf 132506252353737) (lf 132506252353737)) (lf 1666396739890462770)) (node (node (lf 7600842271574581174406) (lf 1035951068658057312) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1098979476094877844) (lf 9371981940512506298464) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1117015867454570696) (lf 7305658333195195957270) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 14093884494345342271550)) (node (node (lf 14563877015) (lf 1144027565653999694) (lf 14563877015) (lf 14563877015)) (node (lf 12819341497) (lf 1022435873407041568) (lf 12819341497) (lf 12819341497)) (node (lf 108203214782563297027211302) (lf 882793494203629600) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359043)) (node (node (lf 12013838499) (lf 8264979110216524578862) (lf 12013838499) (lf 12013838499)) (node (lf 7047094345) (lf 81373255860236) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 127555697705016) (lf 1958059) (lf 1958059)) (lf 3252619))) (node (node (node (lf 1646727) (lf 102263641702458) (lf 1646727) (lf 1646727)) (node (lf 105015105904783) (lf 1080981565829988428) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728659) (lf 990874391325884436) (lf 1728659) (lf 1728659)) (lf 8523817079)) (node (node (lf 14026940559) (lf 1144046255808168048) (lf 14026940559) (lf 14026940559)) (node (lf 8120639513) (lf 1022399588180606988) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701903) (lf 846759199626461206) (lf 69825498701903) (lf 69825498701903)) (lf 3260681)) (node (node (lf 12550627467) (lf 1117019162029260902) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 1044959919260631078) (lf 1597507) (lf 1597507)) (node (lf 66527500754985) (lf 103365099356196) (lf 66527500754985) (lf 66527500754985)) (lf 3375445)) (node (node (lf 127004935774371) (lf 9371873826633658515502) (lf 127004935774371) (lf 127004935774371)) (node (lf 12175202411205714526218) (lf 7674638245168773726220) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175177957) (lf 14765490236) (lf 16175177957) (lf 16175177957)) (lf 3383707))) (node (node (node (lf 5033385995) (lf 1080966174210916410) (lf 5033385995) (lf 5033385995)) (node (lf 11879702697) (lf 9150548944137946316878) (lf 11879702697) (lf 11879702697)) (node (lf 103367511405016791359471638) (lf 828743701605318676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1144050661371723990)) (node (node (lf 10403111059) (lf 95668115439662) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 1022413881966198798) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709823844560) (lf 91269800181786) (lf 123709823844560) (lf 123709823844560)) (lf 3244321)) (node (node (lf 105014166282395) (lf 1035930175722176556) (lf 105014166282395) (lf 105014166282395)) (node (lf 109964384813188) (lf 15235252284) (lf 109964384813188) (lf 109964384813188)) (node (lf 132506789404873) (lf 108862791794726) (lf 132506789404873) (lf 132506789404873)) (lf 3375457)) (node (node (lf 7046832169) (lf 9150620984139798331438) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784527) (lf 990900779068473356) (lf 52232238784527) (lf 52232238784527)) (node (lf 16175194287) (lf 936856480941473860) (lf 16175194287) (lf 16175194287)) (lf 123155906297861))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 126454441500774) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 927843783054819386) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300615) (lf 114358605185036) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718383) (lf 13154107460) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403045515) (lf 1144016568994218042) (lf 10403045515) (lf 10403045515)) (node (lf 16174686377) (lf 9150593980134220103758) (lf 16174686377) (lf 16174686377)) (node (lf 135804250415303) (lf 103364025614356) (lf 135804250415303) (lf 135804250415303)) (lf 1693419988264353848)) (node (node (lf 1220629) (lf 1035923582410866734) (lf 1220629) (lf 1220629)) (node (lf 855787295844221098) (lf 1022401787740766228) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1013430876934635680) (lf 104463939911706) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309861)) (node (node (lf 105014032031895) (lf 123151745384492) (lf 105014032031895) (lf 105014032031895)) (node (lf 1630279) (lf 124807858077766) (lf 1630279) (lf 1630279)) (node (lf 132506789388457) (lf 11140841510) (lf 132506789388457) (lf 132506789388457)) (lf 3424613))) (node (node (node (lf 106501) (lf 125353251864620) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 8412679170193105797178) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192783) (lf 87970459942926) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 14496284760) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 96216999387275) (lf 1008923970718318599) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685041829) (lf 9371972927815693402198) (lf 12685041829) (lf 12685041829)) (node (lf 66526963769431) (lf 14765162516) (lf 66526963769431) (lf 66526963769431)) (lf 25502253116)) (node (node (lf 3825410071) (lf 125354929586252) (lf 3825410071) (lf 3825410071)) (node (lf 12819325103) (lf 1022405086678351898) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 101165807632416) (lf 128108474179749) (lf 128108474179749)) (lf 3227961)) (node (node (lf 123705863954577) (lf 1117018059967332396) (lf 123705863954577) (lf 123705863954577)) (node (lf 8486466157489772093574) (lf 5903597691702104670220) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 103366441533496) (lf 909355) (lf 909355)) (lf 3539307))) (node (node (node (lf 139271) (lf 1008901983103090734) (lf 139271) (lf 139271)) (node (lf 34637904994319) (lf 9371981919621785370682) (lf 34637904994319) (lf 34637904994319)) (node (lf 1080987069898670224) (lf 107761669537806) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023651)) (node (node (lf 3288473615) (lf 1144039658604183652) (lf 3288473615) (lf 3288473615)) (node (lf 3825623063) (lf 9150621013826612281444) (lf 3825623063) (lf 3825623063)) (node (lf 1117015867454455960) (lf 96767089967126) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 140204243271870)) (node (node (lf 14563942553) (lf 1117010365936238678) (lf 14563942553) (lf 14563942553)) (node (lf 12819243169) (lf 15235022880) (lf 12819243169) (lf 12819243169)) (node (lf 135805189808295) (lf 108862389141536) (lf 135805189808295) (lf 135805189808295)) (lf 3260743)) (node (node (lf 55528357437477) (lf 9371783754641110941742) (lf 55528357437477) (lf 55528357437477)) (node (lf 15638012103) (lf 6936669403027247153164) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 107764756545596) (lf 1941613) (lf 1941613)) (lf 3473785))) (node (node (node (lf 1253521) (lf 1008908580038639674) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651726) (lf 1144037459110920268) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 186922882973716) (lf 84672327663636) (lf 186922882973716) (lf 186922882973716)) (lf 8523800663)) (node (node (lf 14027071633) (lf 102265185058860) (lf 14027071633) (lf 14027071633)) (node (lf 16711622825) (lf 1022420478901846028) (lf 16711622825) (lf 16711622825)) (node (lf 53332690018385) (lf 7674737329858134196246) (lf 53332690018385) (lf 53332690018385)) (lf 3244303)) (node (node (lf 1812111373) (lf 837765192095219756) (lf 1812111373) (lf 1812111373)) (node (lf 13356277955) (lf 1022435874480783408) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738601) (lf 96768163708966) (lf 66527500738601) (lf 66527500738601)) (lf 3424599)) (node (node (lf 1035923583082487942) (lf 9150548926545760272430) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663115) (lf 7231970430594467725324) (lf 1663115) (lf 1663115)) (node (lf 7584211023) (lf 936853182406590526) (lf 7584211023) (lf 7584211023)) (lf 136348368306183)))) (node (node (node (node (lf 1138823) (lf 139648581017726) (lf 1138823) (lf 1138823)) (node (lf 12416589993) (lf 1035930175722324026) (lf 12416589993) (lf 12416589993)) (node (lf 131405666967695) (lf 9396011020) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129454063665) (lf 114362497499206) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 13624369291) (lf 136348502523980) (lf 13624369291) (lf 13624369291)) (node (lf 483379) (lf 9371972923417646891086) (lf 483379) (lf 483379)) (node (lf 135804116066455) (lf 855765299369590804) (lf 135804116066455) (lf 135804116066455)) (lf 136905775325369)) (node (node (lf 1237015) (lf 102265185206330) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 124804502634516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 811043) (lf 120956614590490) (lf 811043) (lf 811043)) (lf 3457325)) (node (node (lf 720663361889681550) (lf 139646433067052) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 98531217821732469624815622) (lf 124808529166416) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 846773493277622320) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408231))) (node (node (node (lf 1155205) (lf 131950321729580) (lf 1155205) (lf 1155205)) (node (lf 33538393350181) (lf 9371909862027747311674) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901283135817486237712) (lf 96766553096206) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085497268139327664) (lf 15570108510) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 96217938911371) (lf 1035945571099918422) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416491669) (lf 9150666042126304673878) (lf 12416491669) (lf 12416491669)) (node (lf 123709622509769) (lf 6125039690877872898070) (lf 123709622509769) (lf 123709622509769)) (lf 25502253116)) (node (node (lf 5972893717) (lf 139648580960332) (lf 5972893717) (lf 5972893717)) (node (lf 17114325167) (lf 1022413883174158368) (lf 17114325167) (lf 17114325167)) (node (lf 9003056068993060733092) (lf 7305766425083811184672) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3391803)) (node (node (lf 1008894837821472912) (lf 1144040757645852716) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436416071) (lf 639588119208902668) (lf 5436416071) (lf 5436416071)) (node (lf 13355938164704931299370) (lf 891813887597920312) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3441009))) (node (node (node (lf 335889) (lf 1080959577006932014) (lf 335889) (lf 335889)) (node (lf 91277957943849737030778894) (lf 963883575726948428) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 712787) (lf 972855591146553358) (lf 712787) (lf 712787)) (lf 1859763)) (node (node (lf 5435957261) (lf 1080990363466727526) (lf 5435957261) (lf 5435957261)) (node (lf 4228276263) (lf 9372063007504822370404) (lf 4228276263) (lf 4228276263)) (node (lf 14765670554) (lf 8560117995003019984918) (lf 14765670554) (lf 14765670554)) (lf 3416479)) (node (node (lf 3959644171) (lf 1080987066475348064) (lf 3959644171) (lf 3959644171)) (node (lf 12416589985) (lf 1044959919126413348) (lf 12416589985) (lf 12416589985)) (node (lf 9076843046387410583718) (lf 120957017243680) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440973)) (node (node (lf 15369281699) (lf 1144009971320061998) (lf 15369281699) (lf 15369281699)) (node (lf 14564335817) (lf 6936696424625011425292) (lf 14564335817) (lf 14564335817)) (node (lf 7584194605) (lf 108864268189756) (lf 7584194605) (lf 7584194605)) (lf 3391869))) (node (node (node (lf 1646745) (lf 1035930175722176517) (lf 1646745) (lf 1646745)) (node (lf 26941189365801) (lf 1080990361923141708) (lf 26941189365801) (lf 26941189365801)) (node (lf 48934106587207) (lf 990879888884105236) (lf 48934106587207) (lf 48934106587207)) (lf 974935)) (node (node (lf 1543675923) (lf 123155906297900) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115755) (lf 1022431474018287628) (lf 34638576115755) (lf 34638576115755)) (node (lf 1585320401457315920) (lf 114359276273686) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211543)) (node (node (lf 4093911061) (lf 1116988373152940076) (lf 4093911061) (lf 4093911061)) (node (lf 14161600707) (lf 1022435875017654328) (lf 14161600707) (lf 14161600707)) (node (lf 108807751456828358694338600) (lf 101166210285606) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227993)) (node (node (lf 3288670247) (lf 9150593962542034059310) (lf 3288670247) (lf 3288670247)) (node (lf 12248998395249496195084) (lf 7305766414088694906892) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7449927727) (lf 14765506622) (lf 7449927727) (lf 7449927727)) (lf 102265185673274)))) (node (node (node (node (lf 1204363) (lf 95666571690028) (lf 1204363) (lf 1204363)) (node (lf 3959791659) (lf 7896134307331279798330) (lf 3959791659) (lf 3959791659)) (node (lf 936862535504150670) (lf 7305586271203111387150) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507192074449) (lf 13288325190) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5167751181) (lf 1008919575289135182) (lf 5167751181) (lf 5167751181)) (node (lf 1532083) (lf 9150666037728258162766) (lf 1532083) (lf 1532083)) (node (lf 9076770979996205891734) (lf 107762072190996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 136904835801273)) (node (node (lf 711652314142883974) (lf 1026922980225876026) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 499771) (lf 1022418280549646358) (lf 499771) (lf 499771)) (node (lf 1859747) (lf 90170691190816) (lf 1859747) (lf 1859747)) (lf 3440943)) (node (node (lf 855771350710796430) (lf 1080981565829988396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023060679) (lf 1044959922616074328) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579047833768) (lf 108863462883376) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211625))) (node (node (node (lf 122887) (lf 837765192095219717) (lf 122887) (lf 122887)) (node (lf 90671650296583557193433100) (lf 9150593969139103825978) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132505178595529) (lf 7674692289463813898254) (lf 132505178595529) (lf 132505178595529)) (lf 811091)) (node (node (lf 6420178585566483398790) (lf 1144031962022789206) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 846777896962130068) (lf 9371972933313251541088) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 136903762043033) (lf 87970996813846) (lf 136903762043033) (lf 136903762043033)) (lf 1720444884563640382)) (node (node (lf 10268893333) (lf 1035941174596911182) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866527) (lf 1022424878290599968) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563847118798918) (lf 104464342564896) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3522875)) (node (node (lf 3422855203) (lf 837765193303277614) (lf 3422855203) (lf 3422855203)) (node (lf 5973286981) (lf 7674512144379207122956) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 118759604551736) (lf 1941675) (lf 1941675)) (lf 3391859))) (node (node (node (lf 1187975) (lf 1144009971790233646) (lf 1187975) (lf 1187975)) (node (lf 97318524477583) (lf 1144027563506122828) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430134467) (lf 127552879132686) (lf 14430134467) (lf 14430134467)) (lf 2040053)) (node (node (lf 9731956877) (lf 1117024657909678192) (lf 9731956877) (lf 9731956877)) (node (lf 11437512784544570687526) (lf 9372063014101892137072) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1835229) (lf 7674692293861860409366) (lf 1835229) (lf 1835229)) (lf 3178761)) (node (node (lf 10671579275) (lf 1117018062517633124) (lf 10671579275) (lf 10671579275)) (node (lf 104466222547104) (lf 1022425978204897318) (lf 104466222547104) (lf 104466222547104)) (node (lf 66527500755045) (lf 8560036937906308562980) (lf 66527500755045) (lf 66527500755045)) (lf 3244369)) (node (node (lf 6912532515) (lf 8486430111093989425198) (lf 6912532515) (lf 6912532515)) (node (lf 5302231115) (lf 87970325725196) (lf 5302231115) (lf 5302231115)) (node (lf 893005) (lf 972880879913992252) (lf 893005) (lf 893005)) (lf 3506557))) (node (node (node (lf 1812045835) (lf 1080966172666970117) (lf 1812045835) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 1144046255204073548) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 91269397528596) (lf 52232641372183) (lf 52232641372183)) (lf 17114783975)) (node (node (lf 10403094675) (lf 136350046027820) (lf 10403094675) (lf 10403094675)) (node (lf 11584825526706189451290) (lf 15234859020) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709890961569) (lf 127553416003606) (lf 123709890961569) (lf 123709890961569)) (lf 3326231)) (node (node (lf 1279055281267048460) (lf 963872580610506796) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 5167980613) (lf 1022425979681292348) (lf 5167980613) (lf 5167980613)) (node (lf 128108608659657) (lf 103365233573926) (lf 128108608659657) (lf 128108608659657)) (lf 3244383)) (node (node (lf 3825541157) (lf 9150611976940543574062) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 104463000387596) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 891820484667686980) (lf 16175194343) (lf 16175194343)) (lf 117658348077061)))) (node (node (node (node (lf 1597587) (lf 113258757996588) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 8855364999165921312826) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 6493974567954688507918) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 14765654096) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9664831620) (lf 1117005965339246599) (lf 9664831620) (lf 9664831620)) (node (lf 12550824083) (lf 8855446079352376918102) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 936830092662407188) (lf 6510288983) (lf 6510288983)) (lf 9187586568371679461560)) (node (node (lf 963857191810515078) (lf 1144016570537721914) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228341807) (lf 1022435872735952918) (lf 4228341807) (lf 4228341807)) (node (lf 13134568226422340206628) (lf 7674638256163890004000) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3260721)) (node (node (lf 1297089471455625232) (lf 1117015860944044076) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023109831) (lf 1859804) (lf 127008023109831) (lf 127008023109831)) (node (lf 893003) (lf 11811930160) (lf 893003) (lf 893003)) (lf 3359083))) (node (node (node (lf 1171591) (lf 95666437718062) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307602444) (lf 9150611983537613340730) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132506252353681) (lf 104463134605326) (lf 132506252353681) (lf 132506252353681)) (lf 2023669)) (node (node (lf 7600842271574514024582) (lf 1117015860944044039) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1098981675118133396) (lf 9150666047623862812768) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1008925627905540248) (lf 7674593214670058078230) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17114775790)) (node (node (lf 10805780629) (lf 1008923974879150166) (lf 10805780629) (lf 10805780629)) (node (lf 12819341489) (lf 124809335013408) (lf 12819341489) (lf 12819341489)) (node (lf 131407277777095) (lf 107762877497376) (lf 131407277777095) (lf 131407277777095)) (lf 3195205)) (node (node (lf 11476983971) (lf 8412553062806469427246) (lf 11476983971) (lf 11476983971)) (node (lf 7047159881) (lf 990874390789013516) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 990896384243122236) (lf 1859787) (lf 1859787)) (lf 3375481))) (node (node (node (lf 1187973) (lf 927843786745823290) (lf 1187973) (lf 1187973)) (node (lf 131403384938639) (lf 1117010363385823308) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973368901) (lf 82473304375316) (lf 5973368901) (lf 5973368901)) (lf 8121147495)) (node (node (lf 10805715085) (lf 1144050653720461432) (lf 10805715085) (lf 10805715085)) (node (lf 1405189058262794264) (lf 1022401787203895308) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825364418639) (lf 103364159832086) (lf 69825364418639) (lf 69825364418639)) (lf 3293449)) (node (node (lf 837756402512576650) (lf 1144040759793533030) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 15235072038) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642341) (lf 990906278237306916) (lf 66528037642341) (lf 66528037642341)) (lf 3424597)) (node (node (lf 127005338427555) (lf 8265105211006091182126) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893198019) (lf 96766418878476) (lf 13893198019) (lf 13893198019)) (node (lf 16108069092) (lf 12617236540) (lf 16108069092) (lf 16108069092)) (lf 3408255))) (node (node (node (lf 9597722763) (lf 1116994971095728186) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849705) (lf 9371909873022863589454) (lf 132503030849705) (lf 132503030849705)) (node (lf 103367511432038939215052822) (lf 101165002326036) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2039929)) (node (node (lf 12013723795) (lf 927837191353778222) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 1022420479036063758) (lf 103916399648923) (lf 103916399648923)) (node (lf 1013430876934635680) (lf 96767358402586) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277089)) (node (node (lf 88521357582479) (lf 1080966172666970156) (lf 88521357582479) (lf 88521357582479)) (node (lf 1026930679425286276) (lf 1044959920871243838) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404841) (lf 936839988267057190) (lf 132506789404841) (lf 132506789404841)) (lf 3408225)) (node (node (lf 7046897705) (lf 9371981913024715604014) (lf 7046897705) (lf 7046897705)) (node (lf 43435743043599) (lf 891789698342109196) (lf 43435743043599) (lf 43435743043599)) (node (lf 17114718439) (lf 114362363281476) (lf 17114718439) (lf 17114718439)) (lf 123155906297863))))))
set_option maxRecDepth 524288 in
private def p30818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ef436d80529ea710c4799cf3300a53d463c387c50fa53d3e24481949e87067c7a184ac8edb1db4376c7c90dd93d3625d80729e77051479d47b78fa21edc31e4f419e821bc27a5c0ef02213d2609e81169e8f12ec7a2c43f00e51c8e3e287228f731f143dc863c8edf1ef43b746e58f921b927a1c76f1e831ef437e4f3f8f261cca371c7cb0dc53cf60a38f3b81ca01ca79cc0e700e53cde18e83589e6b1d742334f338db61ef43ab4f318692189a797c6e70e0b1ef43824f2d918e232c0394f2b81ba01ca794c14900e53c9e144828700e53c9610b831505e93c8e2fe82669e4311541b783a09da7181c7694f1f8cee17fc3604f1d86421e0210dc21704360722781cf030d811d9e3e287669e3705241078f1981d201ca39bc73b0e6d1e4e3d987929e2f0c8475447db8fb61cb435b863505e13c563a687cc9e27135432486c69e233af42e24f0f8fa21dfa755c50b1d553c3633285eb0d693c2e06d80b89e130e2c29b4e798bb6025c73c4f07812e0de41f94ec9879a01ca71ac5530c4938ce719830d1c6a0a7476446dd8dba014a719c5c3044a089c71947278f7a1c9a395c77b0e553c1619a86c48e1b15142ca46d58daa1c32781c64b060d3c062f286b49dff17f431547a38f4616ba77ec5f90d7d3bee33c86be9d87194414e829f1d861352367c6cf0f9d3be621186149def1b5477ac7cd0d4d3bce110832706153bc605a84189ddf01ac03781ae9ddb17e436247818cd21ae2369c6d30f013bae07e811e9dd317947354ee79b0e0b3467a44c1893e11ea25ec4bd00de1302772c6791dc70cac3614ee182b2391276fc26d0c2912660ed826a8927126432484929dbb17cc33483250d6d3b6e1f183df00453b663528ed78da23b5633285eb0d6d14f6285853c9da70cd43604ed1840e08042954ecf8a26145c0f1479f8daa1e7c2d74ecd8d5a16bc3e687dd0f3d3b2e14183569d930a7c763c3e71d853b16047815b1d870f940114ec18aaa14e275fc7910fc13af628a851700453aee33384df0d693ae675a8eb78faa1d463d987509d6b173c2118eb387ae025c1f84eb18c263abe3e787d10f593ab671d87aa8e27173c75686130e261f743d547a18bca1ada397cd37192205b45fb4715816a088419982668da33a7c3ed424f8a1616bc3d086cf0e2a1e3c3ef824f0a7a100435e43ff8a161cbc39986cf0da21c543c787a3049e14f41ff85ae8e2f1c5c3c8c7c50f213ab610a82710495390e72185ae9d570e2c29e47698f261ecc3b44e9d8d7a3a741254ea9851e0bc2753c219051e0be2752c44f08f13a8e22a84cc9d43107c3084e9f8fba1f3238cc7b30e313a7638c87b30fc53a6e0f0860303c91b763d486dc85830d9c1d142b7856e19141604e9988aa133a07cc0fb01f2194a74bc297060d3a56325865109213a4e018814100e53a362a283c71d1934ee0dc81d286ff144428a837e9a7334e41d783ad1a7534e66a083b51a713a360218e8c9d23010c10280729d1f01ac03480571d1b079401083a49d1701141e380729d1335543078d4a9d0f0414017810c813700bc04d47038f961c0a741c0431d053a1610080430372079212ac2551d013a0e0f2800d00e53a06021820303cd1d0e3e487429cff19c473ec607065e1b0273dc2e705d201ca737c3d100e538de333844f1c3b387435687cd0daa1cb43da82f10b5618f270ec59d0b4218f417887b90f8a1cc2554ce4f135716b41f947a580ce12fa3a9c7530b5e1b4c3d24763889e127c23c444792b62b4c223831d0cd21d8c55484db0d721f7c367872f0652290c147832d13f626ac10c831305e11d8e569895b0ec6111a548c60908391d8e18e84e506520cb452189fb0be60864737814d1c8e1d8c5484a6f82a6055c01148cf88aa391c26a88cd87ca0e8a3a6c7dd0e59111e4ad84e515a6233c466874d029a054c0ab81591486111c5378e1d09b62aa471b89fb064617cc10c8e6f851e19a417c8e5b9ca61ada71bc0b50c12106420e83c30732008c10f82670502112a70ec74d02b2290c0a6828f0cd20c8435c87df0d9e1cbc72d82f294df2a442728763888229bc21084dd1c41111e27283e1099629bc54884dd08423874220c44100d6111a3a6c74d0daa1d8c3ed8e6f1c6e13541f08a911ce317c47354e379cde113422a8aa90cce127c35a847b0be217cc0878a9113f602d40cb474d9c6e290c4d58a6f0e9a1df42ed80971cf22a447238e6f1ce22aa4191849f13f613c405a8199032539e62108e4987ae0fc271bce49135638dc3ed86d50f9a38e271bc8cf119a38dc73bc30f1ceb170c11282271c6338c426a4e738732008a279c42109e539c66f88e6f89ba136c5488e471551393e2ed8e4e9cdb0c8c2f982190d76394c17a4e6b8cd21ad2734c297057d399e0c88259031d399628885289cc71bc43de86e69cc30b9415d4e5f87961a6272ece3b0ef9396e18989aa9cb3115472bc3e1099939561f084d49ca71f7c728c7d10e5d393e04b823c9c9b10842774e4b879a165a724c4dd09b62a4455481591c8f0f84722c45509a9390e3e887a09c83175c3534e3f86621b1271ec28f05ed38ee3ee87da9c731764355c3190d5538de334829d119e1ae435a831d064a17842f8895b13f62a4411080b504d6099c10181e49c6b134c328830c9c67134c718c45b08ba008a2c8c36d0751163e2c780710b21) (ReplayFast.packedGroup 6 0x45a7e5c43b0a093f260a484c69f8f155c3424fc584ce09a410f81e49f8708841834fc1810e02fa7dfcd551a9a1a0469347218db21c8413c4fbd8aae233e2e988ce9f771f247174fb98bb21ab25e3c67500da12dc3508bc70d393c2e0438f0a9f6f021c05c4fb581fa057a7d9c6710d7d3ec6140827d00e53ebe2a98fad893a1a827d5c32f1f53181c362478b88ca1d843c54fa78bae1a927d2c6791cf90bd610c82f49f3b128c71342f5862e1ab478a82f49f37181477d4f93894e389a7aac0e7035d3d2e36984ee9d9b086418b8ecc9e8f06641ac4f3b8422164a784c01f022d3a9e07e81169a6712a4341427b8db21c8413d44598926124422c8116978f19542c948cf86f214723eec4a70d051f4610885968f9719c43e140bd81b602f220bc5bb082d1f266dd86811c4d1f161b383a48f87181435f47bd89461a0a127c5f5049d0ffe2fa83fe8f7700f47ce47b5807e3e6a3d9c0591a651ec621e8f468e2709c438945298a2214a23d4c66b1e111e9e02288ce8f47142c7c9479d82de2f1a3cdc0391e951e662858f548f1b083c79d421b8056086a24cc21f09311e1e18f8ea68a77142c29d451d8a12147229bc50b0a6d072e01581ca839300ac0e4437b805a0dea04cc0270131044601c8110814700dc051438f807a0e3a1c6c03d07190e4601e83908a73142c29c47858fa21e1236fc7dd0dbd0d963ee83648f071f743c6471f8f521c7a374c7a90dd11d663d487588e8f1ea43a347458f7a1e62378c7bd0de11cee3de87448e231cec388476b8f061daa3b0c7830ec11be63c186f88ef71ecc3d147758f661ec23b9c7c50f851d7e3e2875e8e731f143c343dd8e720f723adc7390f391d2e39c87728e931ce43ad473f8e721d2239ec77b0f351c863bd87208e0f1dec38346cb8f961b2a385c7cb0e7d1b263e486c88dc31f243ba463d8f7618f236fc7b50c7916be3d385ae87bb1d2c1ee43658e7a0d9210ec70b0439014e37080528db31b7c02946d78db2014a366c6d700a5001e36680068d971b2c0034ec18bc6142c760451f8a12147a290c5090a41101e02284069f2300fc7c84ed78a2a3b5a7a4c0411e913dc632b8f709e1700fc7854f638a263d8a790c0451e413c163038f049d37010c74d4fa381c2026a768c5111da10b0602282c08e2b182438a4eeb80823baa75dc5f11d7534ee1008d3a9d1b081c7464fa181c6026a7adc0810135078602181e083c7010c0f141e5808607920f4c04303d10e9602283a4875301141d443a3808a0e8a1d0c04507410e9e02283a68b2301142c841e78086079a0e9c03303a50276017809c8387145c0e143718a2a0dc2086c031021902ee01f80ba817f00fc05f45518a26154208cc0410231046e020811a823f010408f411d8082047205ec03f017902de01f80b6817300fc05c409f805e027a08bc041022d14ae288852a8a5f1444297454f8a26153a2a6c5130a99152e289854a8a93144c2a4437d806a0df21c1c03507050e0601a8380870b00d41c2452d8a2214b2298c5110a61233601f88cc9d9f17747ad4bd980863b3a1bfc03506fd08ce119822f17b13e7e1f085c48d931b240034f9d81aa0ebc7a94f9b816e0224045c08b0b893e666d08d9b0d0236321b7c3a50a2a0dbc3294f978b82089c11286531f2b115c22c80229f2717ac29c48cd81ba10247c84407880e23327c8c08b01713e3e32a85830d311a8e3518f8d808a124a72fcc3f048a35ea294c6551cbe14a27c5ccff1f07058c5ef4f4d98fe05846804f0f8cea1254321869c9a67044c25b8d328d4719d424986a3092934ce33a8493092a0f0c351c36f07451a86350863f0d4532365f98c8d02da34ca76bc3c507960dc26f3c4b91e992f260b0816d179130f625d8504981732940b68c0a9827327c60983fb193520ae61e8de707f6379202ac0330062015418882e5056d0156032806300be018402a82830bfa18ac7ae857b1e1e39fc32b82e51ee20a3432586510d3a20ac2ec805f00c601840328e83050617f476b82171ee60bc417b831d029a098c2e184d49daf0194031805f00c23c3c14185fd1dae09a413183590b8613ec0d78f6d82f6135276bc32d0fdd20ae415881910660c8476b80351eb63e044134f0f850617f411083271d06098a02ac0351eb600c402a800d0066018c7c1865705ca3dc415b828d0c960784188869b1ef6154c787831d1efe3e2c7b6831f0642215a7c5c815063e2062787cf0f0bb23db47c4c2171f0f3dcc178472d8a1617bc336872c9edb1764435883910e214240ec85ef0cda14e477bcef70f193c3e41588151032142c2f7866d03b208647b647cf9e1e1f3a7c2c1a906b11cb60ec85388dab1b543964f838cae0a5c7b84f818ba21a9a7bdc5131ef53dfe3388f668e1f1ecc3874b2782ce2c9a7bec5fb0872106a7bdc57b0ce63d8a7bccbd702ce33ea7bbc5fb087218aa7bac57b1d3f17dc3134cf98d4e1f6e74f87da8eab1ecc3aa4bcf978e2f3c0b38cf8978f05840b68bc69ee73bdc39644838906194a7b8c03100663d627b7c219063e0bc27b6c5391e7e0bc27b5c5bd0c553da638c873296bb07b45ae4f678bf21b027b2c5f906621b027b1c5f70a953d8626b8e589ebf19d425886989ebb17f414186269eb7144432a85830a513d6617282bc8f131ecc3c440a5806e02927abc6ff033d3d562f585368db7)) (q (ReplayFast.packedGroup 6 0x404340811b0fce0e5c0394049891a123c3294047833200ec615803d18962c14025848d091e194c08081c1008e07940f4806d0406081408b832d06b1011e01e8c4b160a123c246865308da31448ab803b1856151462b80470d0230cc15082a5187605bc60a4047808e01240268f429d1b1dbc3a2404b98a200ec615803d18963a3429985450a8e012c62b47458dfa067a025cb050202455c01e8c4b008e0124026804b22be30cc340811b00de04dc60a819f08c61bf4623874506ce15bc28c8380a2bf04ec8724e8d98a200ec615803d18961f14623915f1d0a3a34614852f18ae146c45584a31189457e746915f02761a828afc11b1d1a0074350915d840a0792453cc51007630ac01e8c4b114e128c45f91590f8a311c2318c1522b703d409b811aa2b315142a38698a2af13a462a454f840608442a75155853a08941834fdb8aa23f6c2a451538a620834732515181ce03a41ab4e5d8952197472e84f0a29f03647e8514d8c42186c2e2514b808200fc0cb5149865239de0ac8ec31ced451e73a830c9cef056473b4ec38ca23b0a8a2c32b1dd9450e28281ab035a44fc2c591418c5a0d3c350513f9cf601cc2c686a0a27712c433a913b087e10f473d869d0d42190c2bd8407092144ee2dd85b50a0a18ac31281ab227544f633486b6a23b17e488e513b8b163c9a89ccfe50d6918be793862d8c5e16c431647a98a161ea289bc139023144d635291339f9e1a0a898c6790d8544be00e81e09faf179c28585591fad44b63c187cca2571f543ba8610a2530cac82a4ec389aa0f9c761512788aa1242892c39f0cf61242891cee102b2170c18751218abe1a0a88fc1590611447619586c0a2370f8420a51198d063f4c29b51178d6e169c17851158d0a1dcc3d751138cf61522888c5730bee1892887c1a309661412886c5f91df5442e3408464a213422c35b4fcb834e3f2a883c3cd07091a7e2ba869ea20b10842208e1ea207154c1368612a203192c15c50fd852e43f287fc15b21fb39a415c8141021943ee2e586a4a1f31e143d650f78abe147287ace3b0d6d43ce18b86aea1e3192434f4e5d9cba1ad2877c4550ca543b62238ab8a1d7039c27d81aea1d31a443458652a1cf03e486f50e58236040608080ff0ca51bae39f86eaa1c7057c81780b6a1c30a74112830ca1bf04fc08650dd804e033c36650db8a460e0286cc14501b23b2286bc61d0c2e171286ac69707a6165429890bb8d2e42ec869c5dd0b29434627a862aa19f1964298441b8e7e1bda20bc417083543362768e26a19703a422550c980ce1312863c3c7074d431630383390d89430e23b8cf0a183051c26250bf8c1e38ba85ec07100d2112285dc6970b2d42e607e8f48a16f043426390b58cae03e2758c5cb1d6142ce1708350a163005403950af8206194a856c20103c142ae244811aa15303dc08650a78cf21b02852c07f01ae02e2729c6b71ca60bc2739c1151ce53ac675886a4a0ff3b6c83f50a38416074a850c125212603cc37386f102213b2601a8ec8a13f149c1c2509d88aa125284dc59b0d6d426636f87bea12f0a3c70e5095818e031468f509380f60292848c0d30192307a5accb8516b214d45cb508f8cca3b5475f8798a11b192c32884948f8b0f043e2508b8ee61f820d9c1b3039142261c38480a10f051c25f806b035d42162278466a107037c04f50818272047283fc6010b8941f60e28e4ea0f7035c04f50798842297283bc1f90db941d62e98520a0e703f408c5071943e1084508506f8b7a0c3a836c65d20b941ae033810c9d3b17cc74e50698c0219ec1cf8548a0cf197c3dc498b8bae262a832c5d10bb22692290c3790a413e5e14b8f971d2d418e36786aca0c30bfc329505f8bae417635286d10d713b9e7738dbaa0b712c482650598cf6194a800c6012001415e32c8e649fd719547f550558ce21b0a829c32b0636414636285bd1d2d413e3399044a05f0c9c817504d8cea4112825c671208941262518464a08f176418c8238a08b195c172869ca08704dc08b5041852e0c324c5c5d9131540fe75f872ca07b19ec2a5503b8a1619b43dc5039852e0c2281bc2c70f7140d6113830aa0670a3c818c31705e540be1108ff8a05b1674352502b8dbe1f32814c07100da131a813c1d91af511fe1c3847e8983113c2604e618cae3982812c28f05e5408e09e811ca0430c5c51a501f840a079a80ec06900da06ba80dc63f0c8a1b042de8306a03307646b84f1182ba056c1828f10a02f168c35a50158736008a809c0670895404614b82baa01f04e408b4fd9889e3f62806c44f08c93cce14b8652885f3ccc217500b8fbe402636786a4a00f174435250058106026a801c38709213fae3398feaa0030e7c20a4fff8c02190c31f839f0a921a442484ffd8cce127c7fdc77d09e13fe618d8e969fef194c1b5c36b06f93fd633b85ff0d7d3f0e1938fc29fe70b9434d4ff18e761d5a3bec77f0efa1b3c71d8fef8d4a166c35a4fed8aa60e1c2a44feb8aea3f7e2a4854f0b62180c7688fdf03c13fa62a98fe7893a1a0a7f2c6d10d4d3f8e30185488ec31d843eb4fe18bbe17127efc1b90a553d2e7d384211e961f5a7eec6a71e2a0bca2c0c4b90b021a627edc20703c13f6625184789faf1ea47eac6831fa71e0c3df45298b1214a27e8c087016d3f3e36787c09d9b0f5c7664fcd8276) (ReplayFast.packedGroup 6 0x48661e584c2a40304f490050db87a2436a205c3c7081545e60a39178a30704dc8c1519d840e467290bc3cb06f906ce0f681b2a1ef172487b47a98bda1ea2888c5dd2221485610481d2a12b032484a509181aa42424c5c5cb131541962e590648f4719943d1479b82461e6a3ccc6650f31484e063827917361c6a908c13f2151455e06d9156808f00dc02342a587820a92614c0d71851101e1e1840685830f041604d3b806634ea78bc609016a09aa72dc3211cb63c5a907c21706420bc2906d00b2279476614d91d8a4173f9489e52098ce23bf2903d1970a913c0e1958f02a40b0f4c2634f29841e3ca2901c3d10c4608442cc52018916046a8fcc14123f147fe1dd80d50d9947f6071809ea3f70f3c26151f985660ac28fbc6091fa147d632a852aa3e7036c05d91570115097e111825f011547c62da8418a13f0f3484f50b1887e42c41be51ef83fe47b609a86daa3d72e5408651e981c23d6a8f3c0db1fa147962de85c308391f4638a839f0fa1478e0718f5a8017050c005810c870300d40718073002a0e028f0c6750935477e06e80ba9cdf0844737408f811e02342e251dd81d20844311828aa3b7039c225440b8a7e102c1d147d18c461f428ecc299004542b60dc90aca3af0d9c5d851d581ba110a8e9ce3123a3056c0114f3982723ce28e7c60706721b028e6c25301b61ed28e5c3d707d9472625491c78d0e18cc23251c59d5e18528e1c6430c921a72864c3c307451d16062874484d301ac864426184d216f413051c18a16178c3cf51bf8fbe394481251bd852e0c6c73051bb8af61a828dcc45d099946de06c8fb69e470a0c79140fb827e043485480fb09a546d600d801f08b6057c26951b381be3d6a70cc66b09463f5a627cc4f1c320fec70851b18bee15228d7c28f0f7146161da835f07f246123b8c6dd0ee212b28d6c37d232e0da420a516b8bba14aa857c3a122d60e92082c105215d46ae1af9190a3530fe48c851a7805a0ed436e400b8022002c0a183cf00e546961e28072a2d301ec8b4468f8d1e1a5407c51a38c1a11028d0c147098d467e20d838ea33b15140f24f41970e3d040cf519b82921a5c1e984c2a333037c04d519786ce0f041be5195879612fa8c9c679082146461d7838ca31f084c039507382f241ca8c6c075018602928c5c5830bba189a8c4c3c50741461e07e811aa30b11dc1c6518381ea062c08c5181841a3a2a8bfce63212545f6409880f00e545ee30286c4a2f30f3c27d84c4a2ef03dc8ac40098012003c03950b5a16a0432158c0f902190a8e15882a30ca545d61d783f9085945ce033806b098d45c63db878f0a7945be33a8673074945b61098594a2d718042a54083810602142e2516987f602928b3c245014545960c48fd0882704f483944118c0a1b1a12dc41108261712129c25304b617128b1c47502214586042809a847f01b403785450b2d08de11b85a1047d41de015812900720efc83b5159828604323d2c06b0f4922ce06888b2a2af022412980ba9cdf03a47374bb187920df25d0c07b01451e763ce8bb102ca2ed23c2c7850f1d2e5e5cb84e9174142ae0438ebca14303148504b5d818a2c0a5a7c55514e12d265a48b5d169d2b965b5817115c91ca639482de9e87050c2634e8f826e03d40864c5781ba01fc04d4b4983f207cc5a44b4d805a00ac5a64aef8196034c5774c51801e015c04d4c2980fe02ea60ec6f30221305606186dc97371b940514b95802e026a59bc51b166d2e1e092811084f7034413d4b238c8e193424a48e1974a2e6c3408b70918b2e0c2318b9a917f2e6c5c884ed168d22ee1668b148fcf00c43f348b38db61d12453c4df126522060ab81531d79214e5c38b9508ea2c8a3f3c0f701023af238ac3d10c461c3607484488a8f179432e86b6808f00e40238c1a891b16c42db8266856b04f4855404b827a1224024c3c50985011e023803d1896012c0248c470cb20a92024c2b5182a00f462580490912118c62842b5809600f4625804909123144023803b18560ad415986570cb230a461982a5188e123462b82070e191236340851b11890a961b38380809700f462580490912314462a8047007630ac0388397078e0f0c1e08e8503ca315c6268c4718520074273851b08c6305486f86590a0a22ea024c03d18960124628804b00de0f0408d8c4701ea118c60a404b8092314401e8c4b0096046c09b8c1508c6311c1b3837c8097011c00f80f5182a19641c08463188d012601e8c4b008e04f41e286570985011e01d8c2b007a312c5828047027a12241e2811b003e04042a383a4808f00ec6158049040a081c3508c3318a2315c3408203160a00f46258047184e123461f81390096123c0808c550d86045c47081a906420c9445f888110a6137438a889e809700ec6158049040a081c3508c3318a2315c3408047184e04e408e88b30352127c4534049960a00f4625803b1856011c6138139009630cc024811b003a04042a381e4809304e401e8c4b160a123c0248101022e05e460e834b054a30ec0b48c14891b04e40c0811d022e03fc024404b808e309c09c803b185600f46258b05009612342478101034a045a246c11b1d1e151c080404d87c21062025c047184e04e401d8c2b007a312c582804b03ca00740e080490235012e628803b185600f46258041160a15142a3915918ae))) (q (q (ReplayFast.packedGroup 6 0x133474c85c307ce054c9248262a68719ec22a849b092215249a0c11324094cfe18c89788a5b17c433181d503be06e45198fbd25e214e451883f90aa614b48e550998ab24262818c28f25de1f343a69030a67b0c5c979d2f325d94cee0a68e98a6730c5c94d5337851e0c5c97687cd0e9a0bcc99ac14d2667135c74c533189ae37ba997ce3912f14cb67ae8261040e3f12995c5cb144a28cc2ac87bd201340243e053298ab24c9e211912aa64b04ec08d52fd8bba4bf2991c3d108854c862f2920c8a9b42b42a650f78abe43da98fc217062a4bac78a82f0a63b025c694817702ea0344085819ea637085c931c3d724c54c6633d839f224a4c5e85c849aa62b081c0f3531383b24a52761c1591d86448a988c7b70f721f7c3e9909aa61f1dcc38b82c324a14c362ac8536a61719747805099889e4262984c7930f314a8e22792a2a60f0b641ac5239829a13522eac09706f217543c487510e1e233c1fa8d290aa6107c91c530585063bfa729c3230be608647295303811e057a79ac44f09461b7c79a5301816a182477885c304cd4bfe37d819ea5fb15cc3134f25862a3c947dc52fb8506098297cc0b503294bde2ee8e64a137426c35252f59852064a918d22f24621332979c7cd1c761d3488b47a38aae1e8a7f4d0691fd244923cfc50b0f3d4bc62f5853ca05340a424a52ef8d4a4bb42e58a34a5db0c5c3544fed8cc2128c22787670ee611e47f687bca5d70c547dc52e9a4a24a3454e40b981b202e2973c20305154b4e33f84bd09ae4b4c52c52e59d4616ec77d52e39bb237843408da6a5c3174c29052df8b76391296ed1fd24b218aa96dc1591d314b6633c86529e4b3c547925257a56e495a96bc2a70ca54b060198031057d148616c83790e721d7c29088cf038a1a0415b810708d548f633f84bd25822a8a903c13724791c062f99222852b17dc2b992071cc90a4e14a82930d921c040e452d5a20e0e141e48624a5a7128c71252d1994e38942318e04a483056492052cf8be61ada453c8a7127d4b362f285cb244543d687a87cc9fa7155c7e38fd30f454b2e0ca8191010e02ea964cdd91b8e118c64352c780ea030c04c52c58796131a961c4950926115c1d152c18946376295fcd51194e05b46064f13866e056478952bd88ba057a180c3010b89298e2eb8a62978705cc5e150998cc242643de52bb87960e123a9c75323954ae633c91cea56f00d40198530a4af495c93552b587ae49fa936c44f24d9442e46783792215419e2859066a547128c3de92a308c94ace041809ca56316fc329529b851e4a6a763c2991d8d4abe8ec86528e2f113c38b529b889e4a6a956c4b10cea4272955c06f0889440e0ef910286f7146c1bd50f18c8643c2954c3bd0db54a9e1bc91caa54b182420c52a38aa60dcc73252a1876e1dc294fc6730a914a761eb877a9d9b175c2fa8ecca53719bc70e50f78d06117c87b529982c2119a94bc043008a154284bc663212d14b61b9852ca52b178c2ac865f0a714a4e33c9126a52310ac06586150b4a0fc2947c029005a11a2946c5590cbe1a12945c5e70c251c5e2858716a513058c1f8528787c21342942c42323954a0e1f08ef0a503085c694527f8a1617b43bd527da0fa0af23cfc5ed0f3d49ee33d8406a093113c82452738bce49ca7cfc6091f3d49e61bc90f6a4ef053426852758c1210523dec6610f7949ce2118610a1f3179c2af85c906f2108c87b90f90c2149c674781908e2f19ac3dc470784961c5c29c40078e0e001a937c5ff0cee152a936c4a308cd49ae86792670a5549a600d801f02bd499e1e6837ca4cb41ec0c94d29812e176c11d4c8399062fa40b68d28a4c7176c3bd526182e634a23ddc3f90f7505060a090a89df3179c77c430b84420c2a73ace751d860c32789c30f0b7a170c789525f8c92135292ec1c5219d496e041809aa4b3038404f436986d20e0a92bc1cf004549561b4837c9fd719542ba8feb24a7465c29752518cc2128c343524f808a0e74011524d8b761352708c38b1c21492e13182610c123eda924c1df0045491e2ac8ac89fb73f6c2dd8370a2e3010401f8194a2a7465c73283c71c953d2674a8ed19e92126a725d1530b2e39923b5ced10a56392c298463d8cde142c1c591710c7a0b543b58480a48b07142975243816a064a778c6091de149061108333061d48fe040809ca1470a5c91f80f71cd2428c15d523f852e43f40e9806d0416043415d51018c7e440208cc13b0231440e30182632206152a8a3c2211d2d02fe0ac914681133f0405f8089061948f607a8118a477154c91cc26d0c5948de2e8851e9d8f194414d8ec709a948d61f08f10a467133c268845d24630f9c011522f88b60f94266522d8bf61062915c6710d8148a62ab872ca44f0f1c1d0511586ae0d5413682d9222a184a912c7110fb1488e7f286b69e8b10f47a2522183520cb41ab51718a1645c283fc51320fd48362e5920ca417172c90550b1806a42c27ebc66b1fad0dbe022836e9cb719a472d521f80ce42a28f7c3bf23dd1f461e187d0a43b197489c516780f6459a821c0f52085435610990d4978f01bc5e347138bd21c4a907c28f241d486e2f2913c87030f241c04f3980823ce28b4c0c922d1458e0949162a36b0f948da50eb827e43aa86cc21321b142ee1e990ba8b0319cc2c04fc78cbe3f1a1b2c50d06c9) (ReplayFast.packedGroup 6 0x6441f393aaa77b48fc04e83e71c894eee05a8a908ea70f5c3a953b99cf226ca9dbc42123954ed672c84411c3e109c2148a56a0b3196414c90589e6b20d479a53b38a2219649499059093a3b1c14d82990d06055c9278553214d4ec678a8f6ea75f0cb49d6d3351f094eae08a924ea753179c2138610a74f178c30853a59f9e34ca9d1d007225a48a274ac6790ca6126c74a813d0202045a9d0c679273f0cc4361539da21e18b27b7c28f1edd4e6e3528fa70b9629da9ccc21905e14dde33d9376a6874d0c4f553979ea21a929cac4d7250d4e4e2138614a4c71794308509b8be2498a279c4dd09e51efe3e087bf0d9e38ec84d529d8bae4a7299ac2d905c20b8c99a534ba6961a129bdc31726f54e462f982190ef54e3e1cd8a6ea71b37049c5cbf702e632429c4c5f109ba39729c3c16f19514e1602081131e894e0e21c850506b63ddc31685b5200242ee10990baa6f318249bc5381894e13ba9a1c39f26854b7e0d492dea6ff0a0c9bec32d1f09392604b85db1c914dee33192f2a6f302d41324e4d89ba39329bbc39f09354dd626b8e56a4930cb4924537389ba109c2774e5b842e396a9b8c379083e472a9b7c06708894db62f884df0d794dae1968190a5e70a3c19092f2a6d3321c639816502e2319c7ad8bbc9cb7179472d53678b6a16ec31353658cf6180c2a5535f80da4d7a9b1c6d51a514d868cd8504a6b314048fd8502a66f115474c933709a94d4e0b58bd6a69f0cec1ab5335a66a1a129a6c21726994cde27c85b5260947fe309861123fe1a0a99ac5531e8a18b298bc2871e8a443e8878505095e3c9a988c57d0cf617dc1cb8548a4430a0c91052fd831e06441968c28a5df23fc8348906a5d3244483489188a1f04540c842918a1e0a4436f52df865a490a77cc67b09292e6e75a89828e373aec202ceb512ed024e1eb84231d6a3be430883f103fa154c04a8093214e09dc1c3871b17361012949c4550cf643d49a78490a4ef15643cc525f8cb24a8a91ec21504e234a2905d2df1df540c62ee8f358cb2495a4efc6c921b91c4e2ac81d90e250d4633c84551df644347fa85bb22a6391498b929285f30be41a889df06560ca44a949df86a20c74905833113be245479a9333029a40c279ac317253624fa4efc35124160cc4197831d0cfe17e477d84bd13be245491e84a317323cd291ec351066224fa905c2f906a20c7451c831725362a8c99a90250e6e1f6497649df937a4ce44ef47038e060722889c5d11f0d43d62899058a14f180c88942f986a20be4853832906a20c74990894ea14f0d4418e866305f243d419690a724364d4c4f650f585f20d4418e90a72436253a853c7df0d9e4bba17cc35105f20ca419393591f4e38e44c342f98cc60d4418e923d0f9a38ec3a6935305f20cb485389bc85f31ac41a8833b05061ac41a8833b0bfa0c74331923d0f9a38ec35b85f10b4e1e0476a874d09ae43d49058915114e0a3c17c83e124ed482e72c920b150548f67d386a9062e282a905c351063a4cdc97e8a30a1ef1b4480350f58cc643d41a84f3584320a3c331844f0f721cc43c382f102d23cd287ac31d122a0a3c18b85d12446169c7c350a7851e0c5c88b4785a4521e147de501987c2497c3e150098bee4bf255cd3110b3a168c87a86a4953b172c352902b0faa1f4c3c4877321ed14b62f2920a86a314b418d923d0a5a3a5c2de90a726c20a5c184902f22aa3c7c363863f21fe428c0e8835120220b6454e85cb20124ba254ec52d22aa40bc0f4923d1d2e16f48538297061205649b0899d13da2ae418c8e39153a40629b0c52d228a48f2987c20f1d252a763e98a9d261e25321a8c0f724220abc086835126bf019c14550ff852e43fa815c5092056401a9abc39906e14b4e14f815b061148f6296831b26ae4b4c4d0831924794b4e296831b052e0c240ac902f26b23e9c969535d864a240a9adc23118194d6633187cd1c764d4c48153578a5a0c6c74b85c326ab115426b84cca6a70c94967523987aa48e29a8ce65232e3f7a9a7c2991d8e0e74537505988aa41629a6c3131cb51c8e10b8e5a85af0764398872305ad4d2e2a98f5ca66300740af532b8ab2198c3c88773252a0b243425319827a48124f5c4552632391a296d33113d614b284cd251059611ea4f5d34b26560a3c776831f1e3e4d344ef89ed13d6142c84c534da18a4d3294cd2991c792a763e987730faa1e4c54e8a9f252a0b24974534d927e4bb43e9930f1e3e253231ec5ed0c794d2e33f932b097a198c14783211546113c2518b990f721f4c97589a0a69317742b98f5ca68b071411e532ba2624caa997c7d50fa61e4c3b99344a6570c8499a831725da1f343a68e3d042e2682296c52d22623bb451a8f1f2655047e080811e8a5b28e4998852d144a4cbc251844f064a26f448a86630fa61f343b387731c76494475d82cb143211f41f080b5070e2a429a3cfa70da23aea296c52d14714cfe16186848a5b4cc419289bd122a219c33f852d146a4bbc2e585e50faa1f4c3c987750ee64ccc0a98157267e28cc9a2d28d05924a5299fc67b0c064d0c9279103843e440a296d331122a0c944de84550cc6219c434867f050617f49248a330bd6135c5058e59099a3a6491785d71f4e28642da85c307ce054c01187d504c64cfc3c487510f2614b489c52498bfa11549a1839d09ae)) (q (ReplayFast.packedGroup 6 0x47941cc8a6e9ce74ae452385f1143a17844388875016a0a0c196826704c2065c0df82231ce64792128c203037e09440f040a380ea028a08bc11d022e19d4080528f9b3631e4940c4631b2949ae69f8d4d08c631ca930c487082d492604e923f044e0c325edc55703b22f6a8ffc7d51f4d459e91b8f51200d441619b8e7686f70ee41bd50d982da4982858c4392459425e0639166a0fb199c9b650578cca4bc2812c03f21b140067458073007e105a148c2e105213f7e2ab8acc9fbb3dcc8124f3f8bba3d742c39305087a0a0c910832d1f0a3cfc15490b1219d3cfe141832d05c63e12765cfab274238fc0d483310b761814361835706aa192426a8153264a302e96580db03292e766058d4e97333dbc79f931285af0a3c16b8f6e9197046c00b80ba9087046c00b80fd0176064a420c31f1f0d16761988eec88a716ec26644518c7e3bf21a8c32d1d950b761e784428523083415b414f8522053c2fc859d089e0d4471f8fab25da1f343a683171ede24020a7c59d089e0a441a88ff51f564bb43e6874d05ba0c5c7b788411086053c4f142dd93ca0b6e18b8f6e83af01bc9b7414fa5da1f4c3b987d50eea1e4c18b859d08a2114c33185cb251a15642f192951fba0b7416d91ff03ae053a464c6770f85231e31f86be8b3b0d44331867f051e167417c84bd09522e6445b459d8cc60a3c45b85ab0a16167435287d30f9a1d7c3a68b9d1192128c46348c98d4a1f343a6829106a20c5c84b8f6f063a3c7c4a190c513c522de3dc88ca902708241ad479584da34a2286c0d125210a461a8937b0cc6204c148844d089e22dc45c92ed062e1f543e987cd0ea21dcc3a68f6f13d22524141832d275a0be453084d71cae29fc73c899a8523204c306937b0cc60a3c7ef902b25da1f4c3e6875f0ee61ee481d874d05224a3c23384650d0e1a0c2d5850d06e60ee416d85530ada1e5446485dd20ad2326464831702120bdc0a7c14f0d913f7e409835126f6198c14784a320564bb418b8aa70fa6425c81d831f155a4d244f4481386a219fc40982f9097a12a426b8e249e6b059c60448cb8fa64bb2409c35126f60a3c409844f15624bb418b87d50f9a1d443a68f6f129227a40d4832d14c2266c10b8eb505ee29fc0a6924290274dec331828f27361f4c3e6875f0f721d342d5881309462e74463cb9909ee2d1418b929890270a3c331937b27361f4c3dc85ab0f9a1d343ea875106a22ac453083171c7a3dbc0a689e912924b7c4cd8eb514fd203e01e803908f916be5ce87b886a316bc88683508e231c448034351862e4bb43e6874d1ede16bc331867f051e203c54e86791cfa3bec9d085b106a22412407c6791cfa4e844844787863e24221a8c65906a10ffe1ff87868b5f16bc9bd8663051e0c5c97687d50f9a1d443a68f6f101e0be426b8e591e69203e97687cd0e9a1f4c3b98317118e203c409890d11f20a0c10b931f266a0bdc18e814d1fbd231e97687cd0e9a1f4c3b987d50e1e0c5c83e85d7118e177432c92b7119609b4141928112e1232e0d488cb042e4c7c17b831d029a452c80048cb906a4ebc4b848c78ea21e24463828312e227e410b85d4918f441446588c7275e27e2882c379119e154c316841f0872472c1fa8097132541f60d488931122273c141832d20034cd41ac4f359e6a23e449e8e79125d3cd672c8ea31d32055c0a9922f0b6a053417b85a1042e263c4c98f351d7226a27efd33706b13ae61bc93b695db3c5471e4a6d854a152246ec283249116be9bd85af05f2237453b84d72769237626b8e59276a441454c479f8c024d0a388c557274916be9bd879f11ba16bc38889eb0b9a0c5c97687d50f9a1d443aa87750e9a3dbc49e93ab12191c462d7879f11ba17349bd83170e2217340a68e47127a257c97685e726511c469bd8fdd12bd16be53686630b5e1c4433d85110cb2416497687d30ee61a0c2a993511fbe16d4022839d232e3914297803314dd1cd622a83e11cb2449427a90008e2316bc3cf88dd0b9a4dec33187111d72156434187c10e631b3c9764711a6f60c5c723814d1fba4eca2d7ca6d0f3e237422a937b093a1cd42d7867b092201141cb8659252600bc02f8833114611149768217012e179c2118aed253a1f522d7d37b14da0c5c39a879f11ba173432c8eb90a16178c2ac9327042e1cc40a68e450b6a0f541f285af24d61c4483e53278b9a264c99392ec9d732a544d78eb925d91cd624e879f11ba173422a937b1c8e44940a693b3062e3f72398c28f042e025c17b87310e6a40ec37c846102ed3f7614792ed265e3f729d9c31725da1f343a68e3d042e26ba536c79f11ba17349bd8663051e29b424e8a9d062e4bb43ea87d30f9a1d443aa87750ee61d343418f6f0aa615644fc8ac920d22a3c9d5c5e7012529b63cf88dd0b9a4dec536831725da1f543e987cd0ea21d543ba874d1ede27e49d58a8f0bce108c04992470c214eae22a937b051e391c892814d15924cac7ee4a6d8cc60a3c54e48dd8f3e4dec331828f1126224418b92ed153a1f4c3e68a6d0ee61d347b7892f139e4ecc4c78a7326564c7a3cfd37b0cc60a3c46e88db14ee0c5c97685d70faa1f4c3e687890ee61d347b78963140606a419693ab159a4ecc4d98ad3042e0bdc0a68e471c8a2a641ea879ea757236c46e88cf1f7a154c5699365214e077c1ce8a6f1c8a) (ReplayFast.packedGroup 6 0x25ac18c884b0d6e151c2d385f113ea275421c875513922784694923b0f79212e04986591096262638d87cd1c763b7481347558c863fa238dcfa70cb238e44c44093a05e1964049832d2649024e32c86c10c864d04813871b05b2494494a865d0d0e12748929329055a090450685d71f4e1f543a887550eea4c9491092990bca024a38dc6590e364a6499393248e371b0431f8603252e409c32c85cb0bca4cdc3ea87cd0ea21d543ba8e3b22064c940d485cb141a053c435871b14360f84921938f27751c6e2f2824101261c6a99bc659266d4d0632c87c10d9e4cde7d38a0ca04f1b047fa9026a62f3f347e752e9a0d244949a09376a52b053c5135027a04e19647fd911f8c8a463a30fc61f0b891f6e2f9821906460c5c3ed92eca22b00f401d9056958b00a4016846a94770ca488f46c1a22a1b042f9865d158a0c7435b87df0d9e38e45628a3b06521964478511594762b141949115204f19644ac4ac594760c6c88a86c1048219648aa8ac503d2409c4d481d9063235da813c6c1048228ec18d915503d2409c5624ef18732126a562ca3b06364454360865915920c944d183191b8128ee88a86c10cb23bc45648a3b0cba17cc1918ac50d6d3bc688a8659252a290436083250cb23bc2813c325204d4a5632c9295222a3fea94ac6c106462b1476a51158c7e1afc32c85f90d82414c94c92b72037076493e4fcf9d1e0ada545c31b061124167e78fa68d83196448286c113f219640a789bf06560c6c80d46c19516241432c93170c7e181c3604a8b8cb22414817832f1ff5241694a82f9120a445418e8659151640bc51d8ef19db217644bd4a8b8cb22a2c562c7310fbd2a2e32e85471daa1adc56285f115160f8421c8ef112a9445648292e9120a4a5417c902f0cb24c9432c81a9222a4a649109335855a4c9a88ac5eb0cba172c2ac8eb1222a09b41568358a653053c50d532785063e12992c14f122d241632c89f30cb227242eb8ed910970c744258849120a39dc0a789bea52b4a5405fc65910962124322814f137e0c6c05f8904a52b4a5497484a92546197c32c93170bd64bc435a877d09de1f843ef841f0ee61b3c69986a50aa6171c81792990bfa18a61418628a62f40bc7fd52f189ca196426e84db205e4dec50d8f61144d4a5632c929513e64ba60a7902f12314ade0a78918a52b12a495186590c7e4a52951c65f0b96156489a52959cfa4a5294cc14f14794a564fa814f1ece0cac4df527d8b964a5489686a4a4d70e1c0ea9056a31f0ca418d911e941b053c5064ffb829e2902739c6551ce53ed671d907c9f1f160c3164f1b845a0fca739c5f90ce214a2726c4a90cba3fea523c605082929160438fb494871054519c3c50749246620189188a5317742c1918b1f1e14a43128f1b0d3528a61e8918e943b0f849dd4a0f8c0a38fa4e0c7a505b921be26d86671e01100e3e28a33080628a424f886e92fb172c8058f0090df1f14519886f148e100c514866709b61df4277841f12fa1f34739497d8f8a28cc4378a47080628a433384db1c763aec35a8a1d0be64a0c4e0486f92fa172c437497d866221d45228403145219843e28a33094e1a943ea87d30fae1d4438787730df21a1c16c8e4d09b22874208859d0c7e192c3248a431caa05344be8a0f0632025c214817707e2041c2d6927c9c9b21d4522840314521f1451984a70fae1b4c19884ef1c9a45ec50e4e4d884e21be2ce8a428f9f109c2e584ef0f9e1a923e2c7c5148e21bc522887586624152439c4771c2921be3e28a4710de290c2e58403145219841988e3f0d8616c431f8ecb06221abc3e9875f0ee63932437c7c50b3a291a3e2ca0f1f4e1f4c3e68e3b035221d42018a291d7628741f087670faa1dd42eb844f0cce1394439886f1e7e270405a8ef1152242c420f84f5070e1f1452185e50d6e184430a831d03fa06540878e8f08fa49ac25084a511653cfe94c8fa69c9b128c89092a3147521d62018a291d7628741f0922f10ea3b744e04875816a3bc45488435074921c632e86b48807400c51993a1148e21d4507840314763e9c3e68e3b1dba3cfc4e044038ba221c480387d50ea2283c1eb8379256e0fca0edc7d70da61f543aa887103b611549d08a0f148e0f5c2108e4d09ba100a801c87103b64e8452384dd1ce61f3471d8e6a880712748018402a56f025c4be4871943a396443884d69f3f087c7cf4871943a396443888750352483621c850490eb21d452151e5828e01cc1e28e83879e105a43ac5cb1d0521c650784b1148a21d48868a4709ea13dc25784b3093a21c243aca43141e1734741891890e3197443888750bae3e9c3e987cd0ee638ec343868305b2154c8f2862f1d064ba28f2c87110ea17c448c86b71d060c7498b8f849d073a0c18e8a432742291c0ed920c9d0747944e08a4303521a943ea875110e221d45078499143a3ad44be4499816a391c1f092910c124a0c5488195043e12641e1843b02263a0c78b52998f9a38ec76e51e5a742291c76e87df0d9e39ce7d38a0e83b7076c52185e50bd2291c95c89c083b717840ed89c10be63bec52341db8bc221c443a92b9148e17c450e80b51ce6076c1f0928311024a4410f914d065a3f120edce732572291c2f88a1d10e221d413f91e526f2076c948c0b507c229bc1cc8a90a3cb4ae452385f1143a02d44388875043e)))) (q (q (q (ReplayFast.packedGroup 6 0x25432b86450e3609343ad83f3036616b42ea475b812e1c663ad831b1301093618883190eb506ce38c875107ea0fcc20f85ad07b60f5c316826d049a092c06480a51e5e06ca3adca3b13011c6e04985d10a121c6a364c0930ba2025428486570d92284c4968351139a1c6e191871a86a306a41a8471b8c860bd491c93908e130f5426a46c98cae191418d8a3b125915c610a8e428ac7024c2e8865708a21ab43ea8751012a0de44da85d5012e26aa2b0c4d70f2d1146228809489031654316422b889e08aa215c6430c7e126a1ecc3e11caa061485893748457127c232421b8c8618fc768849083bb0c5c1908fdc812b086c24081dd0cae025427284db04562abc7b08a968457025432b84e5043608ac52a84410852135c70f42938aaa257204ac21b0cae190c04a80f1a6ea2a1a04ac21b03ba195c32280f105260254990831d1276448c1908a2086cb10ac1fa80cd0c2902560ee80f10526179423680930ba2195c39a90070faa1f4c3e687890ea21d7c71d83650d6e3b643198a7111a623441bc88cf08ca11a42b18561025e1dc4215809507e90d9604990070faa1e24078873507c20a4c24081dd0d660d9430483d90ae21554467888c8ae30c8448c43d98cb219041108fe086cb024c80387cd1c76179432b83651dba27f21b2d0070faa1e4c3c485551d823ac4467824313990a4e10d80930ba2077432b8645152e1cd45688ed9052628043ed8a49231e2582149c321205e2922078c21b0126077432b864301e22abc54b8667089e0f844b0902b09aa05641478a4881e3086c0ee80930cae190c31f85711f4e1f543e687891c76233c2a9855501e222d44588a7d15560f84300854b0a9213541cd8edd13ce077c537894681e33e9c3e68e3b03ba3b7432184810cae024c28481dd0ba2086c2f283791f4e1f543e68789119e158c2b090750056113c3e9875f201a12942388667205606dc23480f106ca13540a68e3b0d6e1f5c37c83d910160a4c42543d98cae024c28481dd0ba2086c2f283791f4e1f543e68789119e158c2b090750056113c3e9875f201a129424084710cce40ac0db846901e20d9471d86b7063a15543ba832107b10d963a883d507c21dec1f683f306ca227c03c89de87b3190c31f84d502a6055c0ac8a21123221fc44189c52776440c80a42938e1e0c5c177877b07b60f640db802b0d920a4c37d931c8ae3086c0ee80930cae190c52f8a550cce113c1f0892d09aa0564815828f1425086e24081dd0126195c26f821b155e1c6c52f421b83ba17c404985d10a12195c3cf90070faa1e243a8889912c23b8453a8a4906f24a74467907523960c5c0fc83bd04361c243ad85710cca4bca44cc0930e36223632b888c8f3f077432b879f14ea2236446888f125a4c8418e83211cee284a3cfc3d50126174432b83791f4e1c6c3ea875107e6025c4d84703812e2fea240c1dd0e06120238dc5c906f21c6c7d3479786f2380a381c5e51cd61f7c36787968903195c3818481152d1c0e32b81dd0e06024a240c79f0f2e1f543c480930cae1f3471d8a75119e154c0ee8f0d15a21f4c3b3863f0e6a180455785490cce113c1c386b920560b442404797a00e024a381c5f10ba2142453a837907ae3e9c3ea87cd0f121d4494e8e3b20ea233c8e583f31e1a06d40fc83bd0ae2025c38187968f3f024c32b85d103ba1a943e68e3b0f3e39c454b479f8cae2afc0ee86b10126174435287cd1c763c34223879f097a2abc24f8e268f3f195c3cf484b923a40bc485475386424c823a7c63f0f851ce607484448e373adc942422b8c864dd20eec71b0c7e1f0c425809303ba195c35f8ff50bc2226449685d10a120de421192850ea61d3c3a887390faa41d446786ad0aaa08ac4d648998cae24ea425c1dd0cae258238dc1dd0cae2592360c8cf1ea21ab20eec65707fe07741948a4d065a281410c828f063a024c314c5d1062e3e1a0eec65707fe238c46f8e77149a024c2e8865707fe077456186a50faa1d443148eb914f118a604985d10cae0ffc35287cd0e9a190c54d8e55029a0c5c32b89b50823085c71e41dd8cae0ffc47188df15ae024c2e886590c8618fc0d48e7714f24e6c52683790faa1f4c18b87890ea21d7c46792850aa6155454d8ad51caa1cd430085490a962acc152839b201a371c537849d055a077c0ee8fcb05160d621ffc63f273d0d46196933506a1024e32b80930cb218a451f828f07fe2b3c334832126790ffe32c80930cae18fc1ff8e7d13ed0ffe32b80930cb218a451f86430c7e0c7c10c8957066210442ce8a8d0d8e3c7c56585bb158e172c26a866d03b205341ff46298cb2024c32b8645063628ec4ab459b8cd24bca05fc63f1cf9024e32c86570c8a1b04813865d01260be4254859b0b961a943e987cd0fae1dcc71d86d310de4dcc38d80bf24824a543cf93288b37262432c88991c7225ac813809305f22264352859b0b8e1b0432c8989109617dc978865d09521ad43be84ef0fc2107c3b98d330aa618a244cc899017f262405f4899a04e197404982f909521f4c3b986871a6607fc3af8ac50fae1b4c3e68e3b0d8219644c4884b0bee14cc32b863f25e2393435a84ef1fda04c42f880d3077a15b43ad805311321e7c455484b93ea40bc94c471b926a1d544a040938e361f3471d87d30ee61f543878093204e197436086591312) (ReplayFast.packedGroup 6 0x1f4c3b991210d06154c3e68e3b073a0f1423686bb1386234c43c832d26ca13740ef82f914de06a40c846bb812a197424e868705b21a0c2a98645231e10bc32b863f0bee152c35d81df065a0d442638061028e29bc0c846bb8cba212c35b831d13c2137417c81a918163e122d2d37b12310f6604a937b0c8619148c780950126195c31f90070faa1e4c31d85a507b21c6435d83ed093624641c387358aae1e6238cc64309ca4dd235dc6bb0126401c3e68e3b0c8a463c04a82f906a23b744dd46bb8126401c3e68e3b0c8a463c21780950946136c50682f906a23b744db45a58c8a463c04a80930b4a28ac2518a0d142118ee80387cd1c761f4c3b989d48b4b024c32190070ba219148c780950cae0fb448c85658f463b62228c37908a10fb683491250e6a4c649bb421b812a4dec04985d107da086c04a8509064a1594817877d13d6244448783791f4e1f543c490750e32239a2b2c21b012a024c47e85d10a6614241bc8fa70faa1e2483a88cf0aa6239438c8a6d0d750fb6407821b085e025432e80930ba222641f689ab0d4a1efc3ea87d30f9a1d5434387890ebe38ec490910b25c21adc31d83110636169c7c3891087db1744236865d09ca1cd427089210ef20de47d389890eb21f543e687890ea238ec46786b70aca16941f983ed019e10c244cc093012a19742f890f70d6d203e4078923101e025432e8fa70f9a38ec35b85f314c9203e21780950cba024c25184db09be0be45368921200e1efc3e687bd224238ec2a9892b0d6e10e42f9862d050623f210dc0950126086c44c880f0aae3b543f187e10f121dcc7de87bd1245226610d80950efa024a407c94309462834494477da6f60c9445584a3141a23f4817890e843702543be937b064a226418e80950126086c81787a31f4e243a3d1c7d50fa61e4c3b987a305923f1a10dc093012a155c47d831b25a6239410d8e39070e4c243ea477d812a024c3be937b123240bc40789068efb025404985570cba190c31f877c94db128c5064a65a6f622aa51dcedd120128361bc8fa70ec240323e2c65d0f8927f62ab911893eb025432e88d306a227864dc87551375234e04a865d11a61d5450f49dfa00e1f3471d89d58cba157c2a3933f1539262693c88b19ea23e9a444c3252641203e87b8edc8f931764192831924451f162ab8fd50f311df68478ed5070e1f8424887731fcd1d6e2fd84148ac30354067823a885f025432e8093085e17cc87b86b4885f025404989890eb622c4217937b06a2024c32c86450c7e463c4db87c506f217dc703910714d910be3ad860d1162025432e80930c8a190c17c89ab200e39343ea87d30f9a1df43c4875f0ece1dcc71d84ef158a34cc34386b501a615942b381310be215848c793750f92113c407910b085d1f2632e86b50be24dec50b4561812a197417c8093200e1f3471d86b50be2178472689ab0fa61dcc34381310efa13bc06989890eb622c42b08645012a463c9bd90028ac3025404982f90ee634cc2b385650aa626ac3af8ac50c1a196432b86430c7e152497482a50ac22224217475b812a1f243ad88b10cba024c3228643200e1f348c793751c761ad42f889b1a6f6287a3adc7c9012a024c3ad89ab89520be23e4c8b10352139404a865d0126190c2e88d5313561f2424e89b11c42034c80387d30f9a1dcc71d86870d6a04c42f8819f0dfe1d643418565086126c627a83cf1cae133c222806701c642a45ce47c98126025445881a90ba2354c32e86590cae1414803905d0fa60c743b989b10f920ab415989c9a70e377a4d8c6851c5e0b64901835893574c2c2f2855f0eb61f8c24e87751d421412458c0931162262687b8f0c91a727948178a2a9163024c45887d3200d22c604990f711612346367900691631dcc04a865d036618fc35a85e10be217cc44c8fed012a227c3aa88ab922640bc480489f922240bc47f4899923222368178906909717c42f989b89017190c31f84908f3f0f84858475b8cba4c2c84591208d774bbc48041b3a6f6025604a81b30d761c6e33386c9862e4bca04ac6c9012606cc04a86bb200e1f3471d84e50cae190c9ba8a7d09ba3c72364c6bb0126174404a81b309ca4ccc0a681dc8d7706cc04a84e50cae190c35d84dd0d9202540d986bb09b6137427286570c861c6c0ac93331caa29f238dc09503661aec26d84dd09ca195c49d8f61128d1aee0d98093200e1f3471d86570e36447c81786ba8e37195c04a86430366024c80387cd1c76139433486b50be21b269ba8a208d773b7448545638da21aea228c4d71c0906ce2288657036629e2115c49f210906ce32b845101260de404a84e50ba23e9c3ea87d30ea21d7c75c822b15363d84559409588a2195c04a81b31369093671c824d0fa906ce32b8451012a29e418c856281e30c549794095812a03c432b899f012629941bc86590c86135c18c809717d2371491f836909a503c632b8095012629942e885090c860c6c0d98a37133e1f5410b909b01e1025604980950faa401a0d9c3110d4d025636480950cae1d6c38d81b306a225ba3cbc32113891d6e04985d10ea20de43c490750baa093404a471b8cae23da38cc75107ae3c6c84d45d58b5a3c6a0d9c09306f21d442e880950cae19140d983230eb60fcc2d68719049b0c642ea41b38be61e2404988cf0aa641d41bc87510ba2)) (q (ReplayFast.packedGroup 6 0xfc406a8f52884b024c50885d70806292c43e887920b618e42128fa7093a1f543e987cd25261d443c98e3b12323b7476c89c3063a06a424c897f143e025c1eb83f307e2117c1fc903b059e415a212ca1109ca19747d387d50fa61f343eb87890ea21dcc71d86f90d0e1a0c16c85530a1e235c010814d03fe175c43e887b10f225fc18c809702ea05dc0958edd13864a4450f83d707e60fc421291a71ead235e0ab809310fa21e453791d921ea24647de8a3d039e0af49298e8f22ee124a287ca111f4e1f543c480930bae21f443c8ec71c8a43d42da83e507ce24647de8ed9147a0c740d4850f24ad234e2a985750f322462201c4030662246c19584038806234c89888d7128a3c7c4ad8fa920a2242418881d90bda24ac3c788d98bae418a46bd17b1271234e201891a91a344c451544038cb24e7c33c88d114563c7c32c840309b228d450885d7218a3b2c4e1831103b21ab489685ec8cb30564789864b0ca21962468c6c30d8a19242dd860509aa24e40ac8a1e918f11c423a8cf4916301148d248ab864a242a44cc297151509ee0fd827a901f12f4712480b830e42e23eec45507c2086c4f5424b8bde092a3e2c315042e0c8c2f98cf88f830f0c222463991b2235c4b0914914920c5c2cd86388f2b085c3ca463994ea175c35687cd0e9a258431c8ad68efb0c8494d466d8c0a107231cc8d911ae441452490c51ede280231bc4dd127508761e183a483b7267c71c81db13de087451b83172761076e4cf85d9043a28dc3be831712a2473c19c92b91e3e196c5508abb0a16113c0ed45ed8cd617b2318c0930b7e0f9c957459fa56213521f1c6490d7d0b5e33682d681630f8c058841c85ef3dcc17b43f58c6e18c431c8e1c87df0fd42cf83ee8f47144c28885948f073e9c7a890748efb2b0c10e8a370642087451b899f051e4c7a3aad3bb24d63c5a3a7c32124351a9e2e586a686db19a488b42778aa2152c1b6922684970c7c7b781d91ed2092a10ec21d06360a5c13b83088e3b08340e94719853a08941874711812643f22f6c5ed1d551c1614b918e8a930f941b843ff8bf23c0a13bc32912a108760ac895083b70a3c36f8ef48393064404381948367024c0198031057902fe0a78912812b025c57a4093839202542a48092812b08740d94093812a02fc2518093141a06cc31f8efd012a02fc2518a512546294a0e4c093012a02fc2518a0d0a42076c1ff81b2817f02540a78093012a02fc0d9863f1dc63fd49d18918817f06cc04a863f03923d9c05f8277029e0cac4dd4277a21a06ca0e4c1c90366025431f827713ca3b4c0a78a2a84ef06cc04a80931f4a3fd44fd8557070a272a0e4c093012a26240d980950c7e39f4771814f136d000e0fa82770e3a1c1436d800303911c262ff8efa83b7076c4944659a49a1b1a2a4c74f036514ee78a8f80817f02fc0d945218cc20e2c2f689fc88a319843ee42a58bde14da0d9c2a501260e1404981b30f9a401a0d9c783012a06cc0ed8a730cbe024c2e882a508a2298480387d50fa61e243b9851d1f8e1a0c24e845f101640ac1c382c50a7511463de88d10f8106ee0dd8228870b22c446742ad86360ca41aa42a5812a024c2af81b3054a29dc2ab8ad30ba2154c7d38a6d0faa2ac43a8906915323ae415682f8854b024c2e880950aae06cc1528a73070a2af44d586a5141a1f5455687511d723d8454a4385812602542ab81b3054a29cc2a98385152a10e431689af0506093410a89fe870b024c04a855703660a941568a72854b114415281db0126154c0d98095055a29b42909069070914860a78a22854b076c15286431caa024c2e881b3055a3e9c4c987d50ea21c2478342a58c86076c04983790cb218fc2fb85530a920a947b185d1036602540ad81591a7648fc18d93171f4e29b43e9875f0ee614848e3849d092a266c04b831917cd114632c863f0bee154c2a482a503b6114404946bb829e292a32bc6611fb118ee0a788848acf3764217cd4d02e230221c2c14f145d0da60bd91b6855b0f5c04983790ba2025480390f914da1f543e987890ea21d7c4678fbd07e64a9c2a983690126025446783790cb2190c21783851c021a046d682ad0566371c0b98c96870b127427b846b02da34fa1b4c1b30cb2190c152836907060e1476b863f10162ac48d88aac885f107c702836907060e1476b84fc83b706cc10e809503b60d460a78a14843b17fc46341db843a076c1a843d98abe17a41388eb083b70ca40ed4351836624ba0edc1b303b608761958f1e843718041cf9377030a10720edc893112239dc49741b58ba64dc20d9c21b07b202540d9937b0c8a463c2178095036a0be426e84db142d06d62178645231e025404981b50946137c5068a0683670f6423681b303b606d604980950c8a463c80387cd1c761f4c3b987d513be3b7431d85f100f228441a889b680f31d443c485d10a120de41eb929d119e41d41f981b50baa159c03c81c90e0a087231dc7d30ee61f543c48645231e025404989f5140e16967de891883b706cc2d280410c8a0f648c7842f012a197404986570c7e0be426e885f0ba21a9431d87110f9a076c50f8e3b1dba23744dc45a58c8a463c04a80930c8618fc24a849b093a0e1c3e285a507b202549bd8093200e1f3471d8edd012a1974217863f0c86125424e80930c8a463c24d8045200e) (ReplayFast.packedGroup 6 0x2a844e346298c9e3f0c1e6c31913050e0645d8b2c860f144c28b824103d22d7c1c0830703b20f34194831b048207b42e0864f06b60c348a7862916c2091457f46298a261f9a1c0c307048207b42e0864f0a260e0446a83cd06520cfc1a3830d0c521cca3f3c319135d1cce5b58b3102de2b943f38b0c8c53193c2e0830d03da1904166901120861f9c58c8b1502e22b721c0c5130a2e29f2183c3810a26145c12081e9060e2d7a1e6c5c11ff10e061e6828f0a2614441c0831127321ccc39b87930fb21cb47c08ac88703191c32081ed07021a6c34e83d304320a3c17585130a2e09040f48511152e0d6c1a981470676060c0d288e303b218a456448e38b7216fc4718afb16b600cc201820d16ae1074039840111492a5e32081ed0c9e294415c43818a262a5c1208380952f144c28b824114fb07a45af48e383da193c32082b8879b144c28b824103d22d7c323864103da154c34d82410a260e060a78a7c860f24640ec89c683db07b45d281ed0b7216cc1e6820f07020c1c0a481ed0b72193c28885b30a26190417292c114ca189414483cf1e4e238c79643cd8c4e0b94532438183da2e945618381067a0d240f68aaf152e2d7c1e68b80952f144428989ff140615544fc430783da191c3208699060e2b4253ecad503b228121c0c5b90b820d2419e8262860f145c28881ed0b6616e4313828703a6193c55785c106860c1c32086250c8e1a645a88ba5152e2df411a8af7157e0b8c1c08a7c95a329945d24acb8a2214541c14ac7956e15545604ac5958a2ce2532ca650a22144c31c8fdf15a52b16596853516852aee55d8ba49587144c28b915c957f3fec5674abb96be14d45c54aa18b82193c28885170c822a8246ac8d503b22162550d0a3061929f65d28b830a362d424fec15102aa3af245fca7d16cd0f361218b6883db0b9428985110b1e084c4fe859515760f4c1e383ab0c1a0f3428b81e50b72170432785b30c561c741a78343117e0c1c0f6435186a229e20f6c1ed0e930c6418b898283db2d345998b7b16f22d2c5aa8b770266034c01d81ed00a63d4c3a483fb08662bfc83d8aa0953b2a740b68163160d2a5e2888513152e26a255dc5b90b660d243154aaf8b7216cc79843cd8a22144c10983cc95432b9c5ba83eb16f10f361e685948d83174436048c5918a2c4a54ecb2716112a5e4da8557135d238e46a855711c52a3659b8b2a95174e5c28e4a878bc6179c54a4a7d9616118c5b14a7580d601a42c94a658a2629942af855515a929962888513248e2b3a529c60f16d1294628885172429292634e83d31e7528f607e90aa946f45cc500c3cf089127f61e887a293f716dc2de862693eb024c9608f9693df0f3c7a284c693d70f3c79549e19e1a3afc82b49df9a2e2f5c1188d2093ab0be40ed49cb9aa2387c2758e2a933f354471284ed1c3d25862d891f091eb2bdc589816d168d21f601780331ac24d6c6ce487b93561a1a439c5d70ab244ac7d3486d8b161634039485d8c7e190c0e5400b91ea21a4022803f0016218420b84f51c5623d4434803f008a218420b84f5008a010472c886510e633ca005c00b10fa217402b805d07ee108c2228e21008a00fc19ccc4d0802383a005c8f510d2002c19c888680172174005803f008a23d44348f7d10c20054020805d093a258426f8865096210ac22a888306fa126c43d8fa70cf61f543e989190f121dcc7de868310da264e2a992f692c300fc0228f7d10c2256e7108e1707f63152005c03f008a23d44348f7d10c213d419c88871c5617c447a886909f613d42eb805700b6137c43287f1096245c4441800b063a21ec653922302de354219cc03f008a3df443080430eaa3bb4886891910ca0e2c6be81d90fe20ce441e48f589ca0164022804100ba23d422a849b12a319d426348f589ca237602c805d097d235e33c8455039519b61f0866c91a7016402e9209098d21ee32e865f110e1d5448c4877980e342c0b38ca090e317c443847558bfe19dc94b45ad878a0f3c20a4571a45e29bc919450f8af64a7a252c5d90ae1100e0199180856b0f1415a8489003e0e820e5c041008a126a003c403000e072c250c96312560f6e1ed8fa689331f7c36784259c7223d21edc7cd1c760dde76e902f12110dd64a284db129d09be4a284df1271086e3258f488397001c0e5821a846f0a5c891421b82b222620e5c329000f100c5258007146a136c26e8a2b1236287c0db86a908aa0f84723821b123221f443c87d50f9a1e4c71d8ed51dba0c744e18755043e4a420dbc31912fd001e48d8a110bae13942018a4b01261094515866709be113c11b8a49000e28f4284837923fe1e2483a88cf038a154c0db86ad0fa61d7c3dc8469051a041c7ac41b781260c4417291010d35001e50891ff0806292c2728a110126109451584df046e292433385d70ea21c3c3c98fa70fa6001c2508471094a234c4bf8319012e09bc1f883ef0b5a0dcc9228e4e82131cb448c40078e1e1d4428c844f0bae21ec43b875f201a119c1ba83770212042c4bf8319012e09bc1f885ad0b520f6c727823b0f7207d40db8007039509be50f887b10ee107c94189c3042a08ec2b0826f1ea508de33385d710f621dc2518fa7141a1f543e98a3d0ea21c3c3af877324da4124343868302160dcc1bb855303fe25fc2978319012e071411e82370b5a))) (q (q (ReplayFast.packedGroup 6 0x11843258e390faa1a6c3c48553119e216a116c86300c217942ec80790cfe00c40178025006a2ef464b8b11046a08c41168c870d4e31e43ea8349069a1e4c3ba877b18fe31cc417836107d207dc09880cb0a360ee41bd87410e161cf436b91150add218e018803318e9217e0498ff281e319a40784831851a0a5c3dc844f10c520be2f28612904f176c78345a580f200d44138ecf105d118603c803511b63b3c817887887db19cc2bd869880f301e418c88a280f30184418865d15b214249bd82411f021f543e9878908c22b6c3dc844d089e40bc43183ed10be17c403c885a87db216c1f685a495b70b6414681b288c320c456c80611f021f4c3b9865d0a124dec7e3868724a211843dc828d205e024c48c90f510c51186018803508c2117c64b4ad995b21f4c3b987d50eea228c2ec806110621974019803500c60194049902f15b6433c29785dd0aa6165c342868305b212740d9865126f621e442d84a30bca18444318423224a217a56dc14f10d52b6671c88a291b740bc43548a3a05e2064030937b106320c403088db0cd24bcc45148db862a228e817887e912340bc40c487d982238241f58e228fbb1f74723483389ba21c231dc4dd0be244e2298c5dd0a61018631d8e7f0c76018402f80310066018c03282e5205e3dc415b88850ca20c444198e39042e1f543e6917d0ea21d3471e814d1caa228c43e88db1d6a224243ec32d05064c9c26b887c8c7740bc7d5863a954b2ed4635816318c52a8626c8e10953b19e484e4a8d9a1a3cd46514a3d87163a924f9c5d10bb2209a46fc32f232518ee31d88de935f17647c4490589621402462c3a30935230e48287bc917f172c76c426b808600fc2e185bb04d51c863fd84df0fe91b1e06d92e68b83081c1e385450b250e06013803718290c3e30783bd0e410ac604982b0860f0c1c6fe83fb1bed0c1e20083fd1be902be2e09083015d09665658373118902be57b8307015e03340618afd0c8e1934327864104b223542cf4259819a2b2c1b988be815f0c3c1838b23152e2bdc06180af01822b2c1b985110a262c241c088bb069e2c5457c8b3d16862cb45628b3905aa11d459a8aa504b22a348b282af15390e0605788bb07021b1c59282cd16bd1b1e45d8347135d0c3e1878af6860f2bdc0678b910d8e2bdc06680c315fa2d2c2e08147079e0c1c323864d093612fa363c5c1060e2bdc06186c716962c12363c34f16120f3c323864d0c821a6c24d90c08b8302bc5a3430795ee02bc183830f09f613d459f430f819e2e42183c6470c9a125457b80af061e0c1c36385c1162a13e459046c7967a13e45c945c1819a030c0578acb0a22144c2e08af9165e2ce45848a6508ea2b1452d83791549170627c8b9e860f2bdc06180cf015e2cec58e8b03171a17041838b8e8b8316fc3268f6c861f2bdc06780af152e2cec58e8b8d171e06a4183c473159614444a0837912450bb609f81ae815f014456580cb018a2ccc1838aef15b22c245328af315c62d2c575835f0a6a02bc56e82ed15be03cc187838f08362e1a187cb4b15d611dc57842ed95962d2c575835f11aa2b6c5788477233e1e6a057c0cb060e2ccc5778b0915e6031456c8a6515c62d2c575853505da00fc51e80ae85db2b2c288851300660c3c46140af860e032c59980c515b229945718aef16122bcc5a58aeb0a6a00fc56586470c9a170432785110a262b7c5a68031026e02bc573830d12320bb4574818b230612444f5820912aa0c3e28d8ae0815f2d340188aa1060e032c59980c515b229945718aef16122bcc5a58aeb0a6a2b2c5288ae10a360cfc32385b90b82193c288851315d20c3c48c8955015e1b1c57d89f2969b032c1838adf060e032c0b08ada860f0c1c0628c5716092d2e20685130a2a4322584c3d116112cde1af838c966703445b44b2b87661b72399c0db0e652c6e1098ec8860f034c0688b1b060e2d92550c04115412c9e01e803b16ad2c7e0988b6e9637034c5ae49af96a626bc5b64b1984263a4a58bc07524252aee55d88ae961314442898b08961b13ec5724b0b876247b2584c6231e7511a62278468960f081c1324a53974a294c5c84aff8c8e193432786410b3d2bee19181ec951717445454acb95962e0a429c85315f611c42398b1a95f72e1423b8b1e95eb04e48394ae5828e06ba56bc0df035d2b460bc81ae9587191c3268abf8082011424b4aaf82860f3c2624aa181ea3af246ac03f11a92a5e2898515043926564ca809714b129f64d584ac94cb080c12b8bd89493144428b871c8e6709648b2430780fe3e8a0f6c1ed16e20c1c16485130a2e1ccc53e47e78c263abc3534733860e0c740f687e7174a16e42e085110a261ccc131828311c6163a4d7c2d5162d18a632386410d361a740a1886c860f18a4183833f1701238e32385110a261904524869a9177144c28b820303c90e061c08b30860f0c1c471832d1175238e18388bb060e0c9c31483110a22247c4ac88f9051e17447c448bb8fce22ea46ac0310a2e145404380f7004522ee2dc85c104c61ccc5bf47e783da191c2d986410aa63d7434d8a64860f0c1c4b8851113f2174431483110636271c1478f888e67144c28b820703c918a63148b7303da191c326864f0c821ccc58c82bb2086061c2cf473383da2dac32785130c820b345aa8e85057118a618383170c52) (ReplayFast.packedGroup 6 0x3adc1f9400d801a18a24f5c00d13d527f600689fc93df00344f7486d801a21b2318c00d0c6122c600688b08ae300342b84b3b801a4e7259cc00d1ce52cde00692908a530034294462f801a18ba59ac00d23c92cce0069000965f00349c24b2d801a4a4a592c00d221d2c860068e7494df00345374b1d801a48c258ac00d1d852c46006924e9617003473b4b05801a3b1a581c00d24692bf60068f4495f7003479c4af9801a4762579c00d23a52bbe0068f2895d700348a14ae9801a39ba573c00d227d2b8e006913a910300344404ae1801a41fa56fc00d1f292b760068fb095b700347884ad9801a379a568c00d1e791e36006878c8f6300343d84a29801a3c9a4fac00d1c6527ce0068ec491b7003471848cf801a3a42459c00d1d15008e006802280e7003403948a381260d041a292111cc20adc32582990d36160c38e488b83b2222a448cbed046235723cbc3250f2d15962e88565200d222e2f68ebf20f9221625884fc90ff08b415e411f8c9a1924321811e90f3068c61e486b88b611541d445638ac61a9a433c00d079e3c62286c5cd0a1900c61dd803088d3051c2344863807a2c2a42dc29713e9086e328821a8bd3174c95345d58b421752046c08d0bd1215e09c8ad084ef16ec13b42d7863e0b5a428c4db1ff9213e1d68b368d8f095c363445788ae4d5a051c0c30145213604990109093024c79942b981260ae215fc093057d0aee04982ba8ccb05ec8a7424f8cca093a41fc0211fb520e604990fe852b177414a48318b9a4a1228bc51720b1208600683d304223cf240ec1fb1165206609180ef08ee001460e403189ce00c240ad21119211fbe022804108aa19d424b477b88ea313a3a0c045008211548f0470b99d20fec6764689808a00fc6a48c2507f6351232cd0fb0da221ba2f4c00d044a47422efc1431e86177c33a84be8bbf050c85b42bd81260af22ccc9ab03b6127c4a345958afe3a7a28ec00d1cf5143e0068a2888d33bbc262445f97ca30441ecc6811811029631085de800b1ba43a380a5000a0e32178c06b00d2165a058c00d0c1219ec1cf8551277602c40ef8edb1f2a045424d42b18052009c5d9422d82860ac20dec5cf042a09c411c41b3990e05b45f6407992a60c8448a40658646257a031c1290221018621484231431015600680731e52084434d4035801a03a47378f290d3500ce2ee858323e900c6097847314fa1db43cd402f837a074a012c57d0c49003602a822d006200341478884801b00c414681b301264b041a4833d00c6009400681e105e200d428c822d005e00cc0328f1f0b2a0a3c41c887f00c224642ab81d917b6355c1188d64806301e418b8079006a3e043e6874d07b21f4c3b9803105b2018c012800d03c23dbc331850f0d090f6617880251ede214203cc079045a0bc443f8663004a20e402a888500620b64031800d03c200d42e885090faa1f4c3c487930ee61ee4914891924de154c28e845f0d1100c61788035045a0154012803100660adc0d9864b08d2221441c887f00c20f6443c8f650fdd11a60198031056e0c4401a8469222606cc325803300620adc1888063004a00340f082f1006a146402a8065063a0c7c42b88511ece213c2cc926f1f024cbc426453b8a763dba178c2f1006a174402a8025006200cc1728f71056e0a3418884690bd2210442b45e985ca3dc432585e90c1a00d428c809300c6019434d8ff50b2517a61788055004a196442b884f08d217a232cc03300620b9415b83111ee20a341788219006a174442045e9806600c417282b706223dc414682f1006a17447bf831d1f0d0bc60318025001a078401a85d1045a024c02a80310066221441c867105ca1a6c15b855306220bc443c8f7b12323bdc39642f1845a015444280350a32018c032860d0b263c7c19887ee806b08b401282f1107200d443588190066433c2ee887904e217a4049852f0aa63ac2178c2f10cb2207418b8f6f1e2a390232cc659062a0bc436bcf731edd0bc60498025006600d442490cf0a5e16c42ee881508d20c54012828f00aa215c031806525d61f343a682f1063a48ac78f85968cb300cc01a85c7219e27ca2d2c70f0faa1aba2b7c3370cb1143e02a802510ae154c2ab926f109908d66c88bdf046a3562125c219049511a60128219042e2052230c1d90bd90c1e1838c43188a0fe462043e98bf610e488d409582ce33fa02ac22d00aa009404a883f10720fa47d3437b8bee143a1b0c31519f101560128055109e3b743ef86cf1f4e222a02ac025012a0154428937b107208b6018803301260c6c734405580c6009400681e1006a3b3c7bd8849109a174402a85b7102a03c476c8839063a3fe204acedd0fbe1b3c03ccfa71c722072030c31b1031017e36890fa804b0d8403090fb004a1f3471d87d30cd21d3c03c802f1ee240bc82d885b10320254418402589ae017c03283610c1a112c03090fb0f9a38ec3ea87750b9617941168079048200bc0128033006a40bc172837b1bf6357c6d88c030c2a498c0968231019a0ee4001437b8e9e219c214885a86c300cc03c82e500620adc188902f00c219a41b092f310310d8603080f106c108b6030822d01e208b403083170ea60dea1f4c7cd1c761d3a1bdc0790b4a174435687d3103a1d7c1bc846908d6208424e904c845b2244116836180f2024c7b8902f05ca)) (q (ReplayFast.packedGroup 6 0x1a47db4bd399062f4c6374c83990605c40b78bb897a743645e94c5b866e0652534c55f0ab229a262ccc5b18b136a609e90e49ad70f141d3400981d600226b4d18703292a1e2f28a86999333246d182d51ad12a9655281da9a3f04f48c34ccb9a9230842008d40975b2eb46654c69807a37d262ccd1f18b2049c6344d639c3a2492667c1eb03ce358a523c3a5148d33166e28125026233143078cce975b03445d64ccb975a03540668bd092ab105c1e28e3085270a4c4ab855912a92dee65f8b7b1b5132fe6b58ccb059232fa6b5c2cb05aa35aa68cc2cb05aa3462149c55f0525371609281311995035e06b807f1b8a4292718c6050832105c1ef83a4997b00e465e4c2d81a230b2717cf1f0c0e3f12657c2c9195d37de6fb8c2c9863034c0628c3098b704ac62d4df781aa37da65ec03d007632f25fac043040601ca5e2d18d21262f125c6cb8d17e9388e06780d317ad38466fd8adc9a3f04b40958123196131c601f8c70983f010c0394bdd8412083c15b4bcd985e45a46cb4bad975a032c0698bdc975b2f340678d1e97532ea460f80c317992e9e5d68ba71c213876214842712412e9e06780c9174d38465e880c318412eb606580d3018a2eb20e6c1cd0579316e098812518b530b684a90911859383e104820f05792ea606580c51751380e1e984c48fcf172c3f34e0185320a6c57c8b1106e137f605680ea9bf7180c94b408b8446022c1324df7818e30821e0c045078201ca6fac037182d379e06380cd174d37168e780ba9b6704ec8c34b2b807a2caa6d8c13d023536b632a8e649b173d74141848c9aff04f42624d6d828e46525b0c2e116c1146e28d8aa68dd70fec8b486eb109d35960c390429ac735946b181fd03de35b26b1cd651ac607cc6c54d6583e207fc0fd8d649afb35bc0f78d8c9af307fc9544d6191620f4c7f14d5f88ea458c20d8390979f40d40114bb3864a23f23cec9d302e21e72552c6390852109c52a4a8382d205ac5d949d3979e2a9240cc40110310b5e5418a1905ae274a68bc3af07f22062625c4011a2d224670f8c0d07d6381211ac95b07fa0fe46254233846a08cc4484095812a2f7a6acc37b123134ae69589189aaf163c1e382c11c95168e2d186de9aab0f242254d3585ca0d522a4c5490045269e258850489e713cc41945298caa14a23d8c9a7087a10fc3d8851d050e0d62287c14501ce143a1b0c21706c10db63a68e3b051e0c841b64d3381264b5a3e2c5d90f8934ae81f8edc93d700fc4f54d178186206268ac0f3077626ac2564d0b81d2188c1e8844499f3149c69d411981fa0462676c0ef170d1c5638a84b315d10406080913699d3051c25f4ce192fe053c31c4ca3803a005c1144c8f8976310656e937c970b265c9078ab08f6f182462047658a1619ac24f844f07161edc3b28ea492d725ac5c24c858382079263ad23f01d52e165c2898298e3036c0394c6b98e6319c0b18bbc98c7342c62ac1611941313e6938db709da36d2626c0d901b60d62622c043040e01ca621cca902c2354a620c0b51f891eae93187ab1c76486a612c5e50cd2185475687a0903b04c440e4395872a4eea60ec17302e231c260ac18902f60d5a601c43b086a01ca5fad0cd1c412fae0b58c0e97cf0b9488082b7045a411236ac6d51c792f6e5f58c8502da34aa5eccca11bfe118c70d4bb582e22f2a5d2cd551822058c68a4b9980d601c41454b9388e612b2030c06120e228d2030c0611416109c5034b9199fe342c3078d14971f0c845444b8d89d613a470d4b8b9afe36cc1668cec970b0c944b3496b864225aa5c1cb8314720c7c4f84b8386420c944de4b7f97060c7c5bf4b8391f62e06190890c96ff0c9448f4b7d843249fa5bdcd79059a33825bccd35191e05b45fa4b75914e24f44a984d91291229e45384dd09b624c216ec4f505b92b8e00d8021045126a60c7936b0175268e038806d097d097612e88cd0b8925ae18f897091e3115457184d48fcb17ec02644f38fca1b4c279482996ea268c4d4882911e20cb43ed896a92f706840d2886c9053268c4d4882912f62dde18b859a905320a458588f096eb25ec4148b4311e12b9e0d681ab15ce21b425c84fb0c5d2b9e0d681ab15ce21b421e9140934f10fc21e851d0d42188c1ac49a588aa4b624d1c9a3134e415419888f09347268c8a2814f12f5268e33f8fab12d63fd44d181d9134a163c2ac8d89203e07a469d81c120a60ae44bd831117311e461f286308a6f46fc3a7446f8cc21e443b990670a6e11bc3414b7383a60b84409429f82de2f5a0a8c29f02a20c223c5c3790f1641d25b8d1fd1ba52dbe037901296db33bc1f58bc096d72ef41f58ca096d3083410982bc882305342084b678b9a10a49d345738ae64bda5b2c2b9053207823b6c027019a1b72256c129095a1db403140838b6a16ec041919890b70c6c42d430f83fa0c3a5b1c14323292d861a9869984120ae22bac6730aea195434d44798ce60dec2bd83870d32127423c4b5f815606940ca4b5d9cc646322a1c5431d0916962eb83190b4a393a554c1a5034201ca2edc5db0e1e1d4404b8aa896b7027404f801720d52d5e2e58fe510dd2d56040815e96a7075c27f41a7a44a08f20d1c1a3034e01ca5a8c7a91d7e3aea5a6c0e105152d2e136937c967f12c459f488b864a222a5a1c32916152cfe33a91268c53) (q (ReplayFast.packedGroup 6 0x396422045c18b823a62625c20d03850dae1b59197093518c61e591ac8b83183422a8e59245e11043188f5b236601ac8b9867506b2061c24d83a30aea38742e08c4a8c6339648bb86310c1a110495f8147240a3872318cea3245e11543a086750c6131968bb92be96bb30346538c5316ba33ca625cdb919e60b346c24b5d96ba1e6a61bcd93198e0b2c6c64c35882e120c2df85b9083130a61e283a29847122c0ca49fd85fe27f4329400180022e1a610c6ef0de61b8c37492c704e2028a5fece091bfe36525e8c3d30d16130a5e1cdb919e60b2c6f74b959c4242fc6cf4b4f99ea36ec1658df09343268413889f094d31e5c534831f149929a63cb8a049487284c4c6872314f108d653482348a2b145428985bf0b72290a131c5b10b6e098a541cd0f194a05846a74a6ba3d22f4a2e4c5c90b9e20a24adc0190135255606e8fd08827354460681631a2108d65a78a6a816f183411a8c21046a02dc0a18413179247aa3dacb9521bd104e11a80b7028647ec3068ff5178630442098c8b22ee11a60b18b90882708d45e843079c96163a181c8e911fa24a44878315049508d67d985b90ce208b405b418b85ca0d6a06bcc691c3d02de7fa860d01ae08d405b87cb22f6408c0c58a82816f035c81180b701ae0c1c1988fa92046347c97a423581ae04f418191fb060608d4183c0d7016e037c09e8b9502350c0e06b90551f66104c6e1426993460a2a06bc0b724b2035a11ac5030979035e06b80b71fea183411a826920f62a0a134c0d7016e09a45e48f5a84d311a406b82350c1a332c7fa8bc318a908d605b80d708d209a47ad846918d5035e3e580b70ce2035c7fa8d6b1f6616e482a831d08d20c1c30687b5199608d41818c8b1c5a0cac0b7833919ad0c0e348810516aa0c0c26490e8846b41541958ff50f9602dc33880d708d235ac18e830718aa1a5c1ad831119ae08d463147b59f6616ec05b9055060e0cac26880812372057a234c7b5068e41541838469068e1b0c32486c50b763a7a3dac60d12aa3fd45e19179060e1ed42344955816e0c1c7d985bb01be051c7ad81af09ee134219cc2350672256a183c0b7060e0cc4862917b18520652421d05509790c1e43a83068e73032406a8c2e84d309a40718502860f06a425e40b7860e2ff43e186490c1a02dc39c8e56816f3fd418388431f562ff43e186470c0a25545e480b697fb0c1c5fe860d18433eac5dc8bc905152ff67fa83070c1a12f45e48bc317fa308439c852698434d64955850297fb0c1c5e8c4bd0c1a3fd45e191790f6b13dc70e43b387661db2229c6c30d8a1924229425d84ba1ed25dfc0cd019e3662189c3130d85210e18390c5097a2f24198917b03524b2c09e8842836706cc6964bb796da3392541c9550e730f3c27a8e308a4f3a4464543138d8a192c837430785ca3ecc04983070ce241542dc8da90f963fd473f8d6b063a183415b869b109a08341e985930a4e0cc4541835b26be1ce462e8ba7062630dc5db8c211a9235045e88d39196a312c6364313977e2ff421188eb062624425fec8e90626243a5dfccd717b60ff41fc8c3495073ecc33880930d360c1c1e982bb0ca216ec74f8ce889c72f040b68c5e860f415419f831101263ecc2dc8ff50f9635ac82a831d1cfe19c4358860d05ca44a419883410d36408c1e98ea11a860414934815f242e003c75284e50976138c66580eb00e607ac8118ff50f9635ac82a831d0cfe31945d48c5919ae0c1c64c819f0dfa1bfc39391a705be2a0a271c4e5175231645ce8cd718462efc0cf86fb0dc22ff42714ea589ae4afa750d05506822f2a6f3c9a30f4a0a2a6a1c1891f812ea66f38ba894031e945004bbd82e205bc5de4ccb89ea110264cc23519952ff623b8bfd1931308e6a1840118453a7e27b84cc9b93344465381671819370e2dd84d0986f372461b83ad1b8536066778d81059a36d2749caf9057d3a46608816d1c593a2e9af83589d1305b45ef4e7b853a008a73bd1e906b134c604082ff02bd2fc65f88d309943352c603cc0702da328273acd271a3b32dc1668d1c9bff183c6ff4c6b98d6329a739c1bf03c137460b0816f1a0531566458b9118aa05846e84de781a2379a721ce431aa131ae6a881611a212f2e6358bcb1ef139c60b3816917d92f2e635816102da2f2a737c12502623342735ccf7198e183c6774df78c1e37ca616cc2d1bed39a66718cc305923342732c2e50571398e197828a9c9f3774688816b1819390e6ee81651a2130465ef8c110c1e301a719c05d00b21312716ce2d18f138c65b784c49c5b32ac3078ca09c3b387c6ce860f1c5937d61e7844a80ab036c02a4dd198f2183c6554dc58aea3a12631cc631a9536c66b18d2093a7274c6a84c55972231546454d6398f2058467f4c8b9d12348205bc7b5016e16d400d8a4297e32fc40b68c8a990b005c6424413830e104a66bc93125362442642cdb1031d320e7c884d499033a1464282bc805f00bc15d4bcfa2aa05445e7402f805e0ada63dcaf9057530de61b8dd11b92335c40c8c8098d338746b184231265319601c8c6898c30f2c92a4bb980e22ee25f0c29905792f26035806709852f0e1e98597177301b42614a8398f605b45f049d3979231940b18bb88f3b1e744e98a83178631825dbc16f02e22eda62ec21118e12efe5df816d18b92ff60b68bfc98df) (ReplayFast.packedGroup 6 0x31c5d542459b1e30e41228d748d1b1a4c346865299b7354c2738d4a93eb058c60448a78bf60a0c1448fd1009901e658b80791c5627d445383e1099a2754324904480f301e47214be9960a0aea4cac31511dd01e658b80790ae239b414c8e5f1d1e48fc6ed8dd517d2336c239899480f3053458b807911de3c9448a48a7914e254a736c319062e25e2531c5d114c5397e73089d4999b04c40928ccc9c4b389467984751c2938166a8817118191aee35d86389c0336944b14dff87c21102210ca5708413696190891a9ae736946b982cd19b137de0a78ab2817f02fc4a343279732432a110c221064e3c8a6d4d0450c9639826a7c3c907860dc269cc5d91bed335e0ef82649953188c1ad49d78d6a3c342f885f313ad27de4fc89bf26f627da4fac15913e930d652b8ac0962f354471284e91c552c560fe86dc956b03dc9814a8392ca053c48f41cd85c20732540c09308aa335a524c14f11f50cce1998b14813b16d42dd862a810b41ec04e91fd010a10624eccb9d1eb62a0a4d7cca9181e05b46a941cd853207324c3c65d1d39108653b8421153122064e7831f142921069308c348903153c24048018bfa4cb23e2c5d9042e0bda3a1c5fb0839153e1e983cf0c590a162df88811c89002617280090c9e190433a933322ee0af4524869a80130a1400484b7096a153c3a1880114511d0e2a7828501ae253a2a7c285001212dc25a80d70e86153c51a8741067e415456e8ac113da26749998323029a3c923c0c03f008a105a142c2850cea1154424454f89ae4b6a142c28500120cfc89842858a9e002425b84b50f020a14514828300161fac3e287ec850b1e042a78009096e12d4144828722f909fe13f828500e51e062a78009096e12d43a1c34d067e45c4514454f8012153c25b84b501ae1d0c4048adc8e870c4406b80090a9e0d3419f87410f021aa43e68e3b0e86246c19189088e8712d44208ed51a9e1c347ff90ec8a9f00243a084b70cea12d406b8311069a0cfc56e87430e1a302c24487810d521f3471d884112d6261c78690ed0a9e31c40c98339029a287c73689d8930f03c400348419be234dc2758de88f03292c50189b30432176414788408e870cfc1a6809322e212dc33a84b500aa353c51b41b5836a18b217dc19505fa063a004c00909ae4b92004c78109ae1d0c00484b70d221a5c26b867525b643bc08b82fb17851d0e9b38ea28e4b091c58b42a79c723e044144009896a19d43c082a72576024c172869b0af6154c26b800906221c944d78e590e86175c36086ad10522a0455a87d5042e4ad23a1c0f1130d1c9633a809305ca1a6c2a9822d0cfe11b43548d9d1c0a329c6dc87d50f9a07ec09682df0f2638ec39287431a72166c48c4d399e1a1e6426e884e935f282c3608a3085ff26bc6fb8f8680130c6c33a8781045a12dc25a84d70cea024c172869b0b0615ec2c68553062234e402b8e311bfe38046d48c810bfa0bfc2db861d04c609941a0907b0012274a17fc5fd25664c140458f5505fe274a6ffc5830aa625ec1ac831d065a36a499d8dfe9c6328543608a409c030c7c47c828f135d37fe79282f51bef17444144def80324cc26d4c9cf0d8227e269cc5830b1a154c4368f2d0d82224a3c0c31b1b52035c188849d0f0206642cd8d389b53135c06b831114ee175c35687d50ea229dc5608e5927722a623c0c2e506b20c742cd86a90f9a38ec00387809a7328d435487d70da6001c27842a78066195476782a71fed32762718cb69857327463f4b8f971e286202ac03f00a90dfe1bf92be94cf0e64011454b8a96231252bcc2b14ce109c52b4c079b52301a632c2cb18fd0dfe8f48c6a81af3d841bf833f069a0d2492c80d7189a31947858f9109a3135c2684c659d4a050c74790a90321035e69c8c6509ae035a632c37f067e0d340c9925909ae31926e1cd271a6e0b2c65b4da989d632a40b68c0e9a9f19d425b802a9a83172c8e286a69a7318341bf83cf219534c62f285e312bd2e065c0832511f530ae2148a668487397c12182471855343e6638cf58596364a672cc9117ee059c6834095812a31e266bce0121e90e3e1af83ad071d32760b68be4810334fc3758d4680130bfc04082ff010e002217fc10502be0bfc877437f89ae0dfa610cf5b184132660b38b9098d341ec7ad819688d3304423491770a4d2fee5fd816d192d300664e816d1801308604d80851c892e7e7448c7888d311a46454a379e9e105a2e0c27113050dfe5cf837f0b8228dc1e991a0946f28dc1bf8c2122e63d6a610c5c106fe48140a18c6a946f17041bf920502864afa2e0ce1d06fe183472c8a3686ff0dfc6728691096e170408b437f9932339434b83590d2231a425b8675096a170423681af01be03641168dc908aa0dfc4488cd7181a36746108c5299cb31a470e4cd7994e1e6c6794c99868231a433a85c108aa08b470e869118d6326495f45638bca158a59bcb371c8d2e0618f8b8095af172c9d447b581be1ed222bc13f15ad0f7e324822c806b0f7c22b402b879e00d2001c02b00050d962e68364965b050c85a430f81aa0c3a439c5e310e52a260498b2c94cf2a242118a66996b0bf41ac406580ca2462652cdf71bd1326632981051a610dfe1bf921720c246d2636c07315f22da22e0c5c1029231b490284c7079e3872636cc690b821a5c70e4c698c1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e451089a18b96402c75d48b78ec249b2309c3591a161a822c0c44f035219cc0498d3505ca413c2c083110aea0d6434d84bb20ca384413685530c261cc415387d50f9a1dd471d928b1d76292a398ca1f144622244dc46138cde0a3c4d0877d116e179c30987310f5922de45b8acc93430a3c2cd902b151d22de2848610905f024c172904f0b02323a3ccc5d71f0d11be94682c508dd0036006863590ea27522b8c64b0d390036382800c86df376466f84731bbd098e14185ed0f5207542a982631eb90036006863514722894434879913aa39b435487cd1c763aec50c80b507c22874941843726ea135c32186510c92116c2b88d7506de077c85747998c6a28e45128667137a39b435487cd1c762e0c967463596ee2a8c18b800d051e19bc4ea844f253640ac5c18ab70bfa0a0c8c5400d801a18d43cc47e78ab21f9a3ccc32d158228e418b89f10e474ec43534635801a0c7431a8a35144a1794333805f0d6d18d618b800d065a18d21cdc5cb0bca1a9c89c87d50fa61e4c3b985590f3211c4341400d93aa0b94736839b001a2a8c51c8abd0d3f19bc147850b0c23113c45b400d8736003451a90ed0bd61c8c4ce400d87361a7c00685530c21003600685e50b9619a4878913926ea3ada34fc63514722b044f88abd1342092a31ac6690c6a28d44e989ec87370b94736839b1582166c51a439b953e003434f839b154628e455b844f0cde0a3c815439b8bca19a42e586731bf61a9c30891390faa154c75b87751fc643c4881839b14de3952308c5e50cd2172c35391391d6e1f543ba882f0c2209b420f9300953f39b46ed8635970618d234fc6730caa1a7a1fac3f51d992a1689986a8801b003425e429f82e60a7a531c329113128c633791ae9417160c0e94a01990e34b40b08d0293b33e2c69049d3851e394a4bcc64b21c9237618b86a68b9304940cf400d90ea0032184cb41161e05b4578429d9a8a326c0b68bfe834f310c68940ff980a327c0b68d4880ab0a745ed400d8612015407f81a706860cfc14488dd0b9225e43ce8b63028604340068ecf17ce00745b94979a0f632147d145c9a2ee0a247ad833f13a5069e07f83090a9e069c25f813d0286172483d818e834f0c2407f854f11ba1e9428e835b06220154194832d063a135c8bb88dd029a055c917857115f20af40e281cf14c6069c0ee89d8834f28c44de897914163e0410a8097034d276617a89f081ff01541968de701fd0a7660e8bd502de2eea07fc05506520cb418e830901fe0f4c34b835b097e04f40a1829d031e41ec5e546358d4e1f3471d921b15464a6c51c429d862205346ed85cb053a1abc31a87cd1c761e844f882f5147103fe184818b13b203fc02a833d1d5927668bb8055031203fc18489d906b6052417387a5097e22c474149d980aa0ca418483110f4a376c7ad8df50a4d0a7635787cd1c761d341798a39243628d207fca0105ca0154196830901fe0a7497e80930d3619cc54282d79722322c0b18c10853b03fc02a8329065a19fc1848189185a0d6c18880930d3619cc6678d6b150a322c662819f0dfa1c9c16f833905ad03fe02a832d0612202c8ad809318aa2a7c34d405581fe1a5c02a813d02860c240c88e771d49015607f830916660f4c345869100aa07266b4819281ff2ccc1849171039203fc4ec81491d224dd2134c225053a070a07fc1c916660c2407f813d25f24d7a07fc1c916660c248b882690322064c08d915b01b602d407f8b991c1e01ca134c1c916660c2468f92f916be09a24ecc28710ce16b20e4c2e50391274e26b8bd283930c240e481910326456c83d85c989ae274a0e4c30906aa0c447488b331a3e065406d8c0b04ae09f41419157039209b48b88b0b02a6024c34d864b0ce62b1c6388143057a135c58e89d9039e1722563c0930d3619cc6b5864b06223a4468f83cb0a92070c0e78b4f0b93376c2e48a870d4e1f543ba86131d6e2b1a599c2e5166531ee0c98db303292cce18483589087347c9654309897a0b94184832910852a7e3398a85953e2b044f68a85111643b2421c309068e210c2a78ce89087397c184833119d20f4c75590211bb50c2672f830890573a449b384d48613051c0d288431dda0c242d68e0307a6163459945ad8bf61e0444b85ad0c5d0c26421882b02b2051c8a5830912f6380a184c1470c5a225c317834d179e3ae4184482b905612f244bc5b50b761892415c843034a31ec0bd8af51ae225ec02288a91182225c434832109be20aa6b8c1470c5a362c1a682871cda22c41bd81e71706334e6d18cd3059a35c263dc843034a051c8a5886d1d3d210e4218dd518f53ab67488e5498f731ec25e4ea181260aec6b6c64b0d3531ee67483c51ada3a840a390a911ba3ab40a981571d2215240108c7a9d73194476b4eb78b36289426f8a189d5b3a840ac834d0622376c755c4d71c393a8625e8e9f9d223a7626b84ce9d23190c324869a9af7338c6d582cd1af53a262468efe958f2b1c55e4e5f879e33a26edcac1153e1df451a4ca5994a364a6eac3d319d132667168c99182134362da85bb24b527d66a689f51a19363e0f881fb1acd08fe1e3823f1889336e037806708912926524890a971b363c5c68cda9b1f2e346a645858b0e16140394d758e8615ec1b74c39879249525d5c8cd0c42186c8e64693882a47dc20b40c7819a) (ReplayFast.packedGroup 6 0x27e433981910caa457c2ba413b836a003409d81a9064628ac337839b138602d4196819512fe043c2278e390fa61d9c003908914390e6e515866f0be60c940038a390d790c8e0d483170e360c8419189e5016a0cb463d8a5d06b2265c5c2826d042e4d8a191c28f062e08647c385d714b9098e23183ee82772ddc00681a9036a0fdc09d8669264243ec18e83250faa1f343eb89bb0ea21dd471d86f925be4be47808a0912ee05348c384e10632025c0ba81210dc2143497f413b8352199c131813b063243ec3e983230ece0cb450e92f913020e1c087844f094611f2191c3190cce1f3471d896b0f4104ee33381a90bca172c35392cd0faa0c743ba832325be4a0c97c9187083e04ec5a5861486471a9c3e987730ece1d7c33392cd14d20e6c48c8601064a113c251904924a21ef489083730596154c04989f708fa14bc1c3854c84c706a43338263062243ec3e68e3b0f420c7469a42638cce06a42f285cb0d4e4b343ea87d3063a1dd419180b5250631ec1314323863a06a419189190e2e0b0c16782e506b23a046b743238ce60c944db82e5208a15d424e8a0d137d098e20f8edf06b1093e32e8667145906f618b86110b560bda0dac1bd0b3a06f4006824f064648849bf832d0c0e0c4416c81b5145e288c50a8a4d0bae14a435689190faa1e4c13141b5850611e450b8a09145a19a40da85d70d5a289c3e985dd0ee64d2a23cc28308f2175c41784df0da206d43568a3f0faa40243c98263123111e65098a0709be1b42127c323049e271c5178a23142a19bc2fa83d708f2293425285298a521f4c71c89828a531d7c824837306f22904049857288f30f5c2fa866f08f2129648c850b0716076429e878f094a260a23cc8870bee19cc294898310d62902127c24f13763cfc504424f849e11e42eb85910f7e0c6479f89668f7f137c36886ad14d23ed43e645919e7e26e223cc6671426281c4db83251116128c26f89190f7e38ac8368e270bee1a0c27a85c71c69093e42185d712d20c7423c8a1713760f5c2c8891903b2093c10a8976836b175c35686c10faa154c3a881b48b2321942fb86730a5225dc4358a2688f325a418e85d70352199c43f84df089e41f43f087df0ece1b3c356847912320e2c2c84479812611e24b4c1a922e21ec45758879097228a4317919b1f0921fe42589b9064a21fc48c81d912d225cc71c897492e7199c3ea87d30f9a1e4c3af8e3b0a7a403423886bc92d30dcc1bc8ecf143521fe43085f70ce614a44ba8a1b10d7085412648439096282450389b70cce137c19286bd0fbe1b3c71c8972905f28845368fa714361ea63e985dd0ebe1dcc92f432386461ea45bb814f0c0e2aca3d4c323062e0a0c19686070e361cc43cc85d7089e1ab43ea87d30f26098c0a78ad50cde0a3c80487b90a122b3a3ccc14f14f11d4e9bd8a548da321c436886a88c0f0b949bf45818cba4b3a191c581064627a40788968864716041918a7f0c0e2982191c21906461d4c1fa80f113091d4e18b8a4f051e1e622c0c5810ea61c6c0a78a048ea7160418b81a90e3621644e7828f2536175c18e86ad0f621f4c5758c3d0e2e12e44ff857b0c5d1cc60a78a9a8d9322949bd88a08d3f01cc51485948c0f0c7c1fa4581863e4ce2202c9dd26f6276a1fac31707e906f600681bd10ea06a471f8331273e10142dd86070c922f2442184d4880b06a471f8331273e14142dd86070c920ea626a815723be06540eb9186837b06f41d48405155a142c5588a8714fe28bc97687d514c24c6c4cd4405880a0ea600681bd0b020ea4569866b0a1618f452542d3889e0e2c33587d50fa61e4c3b387170f5217b416985531f5a11f21d4c3a90b961a943ea87511486288a32bc28f0e2d0ea61d486568b5337346e5847319a90ea634f85cb062e06a41d4866f051e4bb430887d50b5616a45d18b45171229cc3a882f707f24a2232bc69f152918f614786108b230ea46a2816502e205bc6848bff1936054c8f191590a0916062c881bd0b02246431e8a1f000e18e475d838b0fc21d9c32b463d923218f45a8855913a518f64f88a208b0316049bd86388b2306f438d8919001a164450f888b1386246450f838b000e06a419683a91bca113c31e82c305ca36ba2c8c00d037a1c6c48c859109be0e2c0d483a91c2d164648c8731264243ec3e9871705ca0b0c16882cf26fa33446b7827d22b632021d4cd6b075216441d3886b1a9e14122c0c66706421b220dec00d037a10145178df7080a28bc18b88b9156223743e6874d1ede20bc4f44405880a2ddc51544058b021d4c87d87d50ea21014504458196ee285a0dec00d143216041968a251496271c337809310fe293422784a321f61f543e9870f0ebe1dcc23287bd22420dcc2a98a410a5e07144c18319037921fe04985130ce60b9482785750d3629042a9844f22ce40ac0e2828d10fd28962c0831d267128662c0832d063a286442586670d6e1f7c3678a25151f0c749904a19851e0c5c71b46c980be1e822c0c5810d9228645118a4b21f61f543a88a439736285250cc6c9029e0c5c31c8a9b0bce4bb43ea8751148626d675a89b48d9319bc36489d31432287c75d8a398fbe1b3c512cfa7142128664d089f1812619bc2279321094643ec3e9875f0ee641243de925122420dcc2a982c3143614bc3dc8975140e07142d585a493a7)) (q (ReplayFast.packedGroup 6 0x72c05784f5026f214c55d40af806e193432381cb00b201740f684c30a0900de26b84e50c4a13e427a85b3161203a412c80af087a4c3c5148a510612238409b8036815f18943278258806f2c240f68acb005a144c0578b23152e22ec01b885316922aac9508b588b6707b431282590c9e16cc2dc8627087a1e8c03685bf0c9a42a426a464f89ea16e42df864d1d1e2c8c26a8a9711aa42a420e81d684b3189427a82588c4b18943278bbd0c4a13dc47a464fa2ee2bfa320c17f20851896282825924222bfa004c4b1001100de01b8a65164d0c261848b1f167900de01e80371601167e10682b883db16fc32681ed0999145626d84dd112907b626b86470c9a193c32081ed0b3e191c8224309826a04cc59841ed8b7e19342668bbd04b213dc18486470b721afc0f684b109ea14542d984e508221c84471862504de2bdc52948e3897212ec34b8bcf1452238a5e7c5b90c9e14442d9851321a22da42c9459fa2ee167a5ded23f15fd2eee02e805708952e9607e8b54968f00445dd4b29974a24ea589c05d00b61e8a57bcb47162605840b68b2923d22bda5ddc05902192ede8568be103c120062468800976b17e45a545418a82163a30fd0431795058e6838d3702c62fda30cc6190c3d2b1e73482cb158d11e62fc8478974b24449bd893c92f3024c4bc4ba3851216f42db8a290b0a18941e492f6956b16f42db8ab4973718e425389448f0f1e1c48d41bb83762f841144b899b1e35f25c2cbc1195a059c62f4b6d8cc619a44b24b6b9c0a37725b1cff108612d7e69182cd1a352a7e1498ba49487006c9334a0194022a7c5218c7296a334dc64881611a0d05de8d98176969718b4869862a968b45cc5724abd81ae02da127cabd049d2d0647388f926f623da59bc92f125a2cce9bd890e961f29241928a829617035c578c63912c64dec48d4155979e05540114aed91621252575c65d22121a1a56bcb6d0f362daa512ca251c3507ce0f98b2a84ff17f413f90d08f8303743e04ad597f634fa569c4e71b692b3e014802d192d2b1e16a8d6e957b2af49a98cfa957b05945da4ab7956e47a46158d26956f3d346934aada3c62a1a4b6c96d19a52a8e92c8bca953f37440b48cfa952b47a4543c1b314f72ef45eb817318e5299e6968ddf09d6374a52ac3c31719290e0b28c66947b18e451cc14f000d289e2738a258c1e38a2511cca71a2205a46ee4a1993a636622e0c5c1138d28568fe8b8c810333ec0408c2693cb0a1c4f24a0d808a06940d088b315520f0c3164405880a26e2503c2431b26359c1248c2e940745cc5c649f989623c3a4fbc0091e1d27c673a8ee709d636024f2c041165e2c924e9cd97185e36543758cfe939f16dc7b5487f8bee21fc81e499b8bf6258431549979c8a391c04e932326cd26362808b1713a925de5c689d492e70ec41db8df892db332416582c9197525a637880628e4b07ec39248dd81c6496a142c2851f3e2cda445c4550926125433d87a68cab195463e487f8cf64c4494b857f155121e61648cc090d739141428d0c9087124c24a867b074520be5fc816d19291efe24a927b09251e660118adf1de11e5e3c08a67082d18fe31f864309291e561fe90928907121c241400180721bec37e86ed00021b6a224c0dd089108fe11f854505e11d4e0f481e7003201a405d47318e62288a224c40d0891096e05d822904b51c6e1fe8c488dab32bc658453f8a7e182a210c421186919ae0a789c28cab34940b68be288930f0c22446319bae11d466e461198fe34040b38be48c0f0f0c8ed45f58cd628f2214c5f5149e10a453d45f5884e41e22d6c4d9084e4e022c8c753140d15362ac90fb1d5e2b5a29ec55308a114a6238847719b11436035809a894b3d6c8f18bc90a0902162fd808488f3177431544118e0a02d21e6c60304cd08ee2e78271042a08ea1cdc217043225b2191d37b13190a7e20b83c7112d093e6968bed02c6340a10fc21f19ad08f69b4829f036506f604981bc836b3a3c5e54177981a37740b98ca6827747741ad40b5836a283c00681b5016a05dc09d8a2f089e17ec21c81a90a0a260c24e86310632176471c8a150faa1f4c04b92830e1e1d7c4e38465042a0de411e824f148104ee0bb81b5001a02d421c81a90a0a1e7c1f4928301560f1409d84c30f3205246fb85d7062e1ab43ea870f26720c744b587951f09093e2ee925c82ef06d400680b516ee17ec21c81a90a0a02143cf83e901560f1409d84c3009605240a19283015604ec1278439035214142fd8631093a2f2c0c4872f06aa1e5c18886a90fa61f343b98e3b0d0e3b741658bb7136d04ee21c81a90a0a1e0443c886d0b5902d60da800d027605dc5258317156206a499c831d063e280c05a92df18f629dc4d9814d26fa09b423c4263941a3ebc36041bd8a3a1a720bbc13b001a06d40de8a2f079a2854227866f0352172c35687d50fa61f5c3a887670df20c8c05a832d25be06544c1814d021e025c0bb8a1d25060e1c20f826308f90c8e2e586ad0faa1c3c50a89c7247a260a0dec317037a23743e6874d1ede27a496f8411133506f60de92df029a0e6c1914479842e1b54694439b8cde0a3c18b8e410f9a1d3471e85ab0c210c8e18b898f11ba085c57641bd8cde0a3c18b81a90b9607b435387d30f9a1d347b7844f2672053c38b81bd20560c7453489ff029a) (ReplayFast.packedGroup 6 0x10e4591892115062f842658eeb116e2f54110861b050e18845988a711ce60c046b940e39d1e038a0dac505027610fc21e851d0d4221b430b85830c3a4b5404983ed08720e9c0de865b0c92139420883db0b86132c46681b509ca10442c186170c46154c21f843d0a3a10e40f68ca914d60c74188833b048209940ea83f10be20a9c3ea87cd0f2638ec29c907d12850fc6498929b113d0f6e26a803706e23bac0468ab5029506d627284110b06154c539413b827614141f8856707b6075c0da91e3215229ec543845506361094544852b0c72053c327452b950e262c18d8a7b0d521f3471d87d30faa1dd43a88093083e17946a0926324361854136831d05521e840c289ad063a154c534898f091a0c842aa852b147d1e8624987c1032910960eb842515e106d60498455160a135487a85b50b76101c46e81b5092510967538b6d092612541c3867b11190f6e1f885670276141422a8e55083e0f6c58f86150c7227943ed84250cd518562e585e521f61f543e687751c761854549921a8c8f03f47538fcd178d184e33a80930d3a0a845b943f18276141420f861314ee41342eb8fa70faa1d443238a9907ae0fc404b89b28c8f115472a83db0d75184e09d8505083e159c87d87d50ea2191c3d08b4315120d4430987a281c72f2c26a80e322c11e865418455109219ec4da46478ace43ec3e6874d02761154282841f224a39540a68647168610941a88613149a29a481946478276115489285671369184e43992b68acf413409d4425865a10d458f92f9022631021edcb1f126a40bc5ea935f215104ee2b384e50822141420f83db027610944a2863904de3e72212c64714a61e844fc82d9084a1f543e987cd0ea21d7c3b98e3b1062118c343413b8a0a107c17286a10aa6342c09d83591586262c18e87aa87b7141427284110ace184c323841f163e0f6c3d0c5cb0bca10943ea87cd0eea38ec30a8a930f41184e5ed85048acf139420885670c2522de06e8fb68c272a0c49088b71a9a0c6c0b78dd88acf141427284110ace2f8c4a4891f26720c741728612905f20bc69e4be385ca04ea2b3c4e5082214145ed8a830ace2f8618d8b208acf478c18d89210acd2f6e1f0843b086a14748e18e5509ca104477584350876147409d92690d4215c4822916f08762f6c0a58b6918052f6e85480f714a22a4419d8e8a97ab32d41ad4037806e435a30cc0370c31237601b88dc956b00dc55a4979806e25e2180c0370601120e01b848284b700dc12d468d806e1a325d5c03717552f4e01b930284bb00dc12e4bcf806e34ca045c0370115040601b8100934b00dc4d24bbd806e2f9a041c03701052cb601b8b2c87bf00dc1ef45df806e177a116c03704592e5e01b91cc96e700dc8774117806e045a5acc0371d29023e01b808e84bf00dc12f4b49806e47ca59ec03723f1212601b884884a700dc1294105806e0412151c03705451a3e01b868e967700dc85a4b31806e4532593c03721cd03e601b80f88b8b00dc2e24653806e194a592c5cb24c504ee350831b205e04ea591c2e105c62bf258fc2e105c6300a589c78711752c260b68bee9603024c0e7853095ff24440a7893a95ef0bc4293483195ee21c475d826f1062248a212d0fb08492bde824893095970c5c18c8980958b4dec4894ac39b4a22ea2dcc963127a252448f85b9197e4a6a55dc01b00420f9446d44318eb210c254bc3e124e924d618d884c80ab492402a45a78632169a0aad15502a9248654b89648b4f0c5c473424d9556487436885a711d624841268934955724b43608956954724f4497891f07ea243254bc4a312912a4e1368f3694e716fc538c31911f118a62eb88f912b224f4153809706f20f5c3144a6b806e0c6c5f390e116e52996192890094234dec508446fa1f61f4c3b985e30ab211bc93e49f78cbe2992495c4e508211f6e3ed89f687b71ac449583db15e129962f1930c936b2a0c4af89b5205e076448648b7925e25944a488b71f4d26a67228e4711160f9c03589a8911b294c87d87d50fa61f343c98e3b24ee1e8449489ad1e7e2232529c9ff264240bc35f4a51810e438a4fcc9f9205e27fc87d87cd116e38ec51d49ff91564c824fcd0fb0f9a38ec4fc88b7017d27e64a38ebb127527de79f8a108c9f001c32749e58cba38040a7800720be28424dac96524fa257a032c06513fd26b63a7932b1231263e5388a931d6a26b24bfc3e1254923d65518c5491c701b485448e189be3ad449148d594f2108c54d42d3945625fc48c82d3143d22ee4a29339123522b699c891e8b73108c530898f0b7229ca454c2071901214e75792728f632c3c5b687a08f4729e44da8a9a8d7f0c8448e464f8da2287a326c8ed09be23aa323c65d0cce251a2b8c6450ae116fe2df892e8c4b00dc95942d385a63ee22dfc6c112b116e61698e388b6727e44fb455783522792289c4db1f2507b657387b080df01bc0f6421f8c06087a288c13319990d860d48b3a861306a4592425994d6390a0f6c0711ac104de1d88d5e815f17641b040378b7e193426681ed0c8e193401b805d015e04dc27b81cb218102be01b80af04b104de01b8ac303da2c4c02280430082144c09b425983da2c4c02280430082191c32685110a26072c7198853116a22a445688af0aae2e5c56240af83da00dc589804500860104323864d0a26))) (q (q (ReplayFast.packedGroup 6 0x327213cca83016e3eac589426f84de451413c892f04f206d41379145093a08ec4a4844f01260c6c5f0883922ee071449a878b0292466c4ac921925ed09e60da826f205e1274811866904f20bbc47e8923176617cc2278aeb15720b1416c828d058e330c18d90ad05710bbe8178669093a3e9c3e987cd0ee638ec34382d914763e9c3e9875f014e49b213cc23b125a08ec0da826f205e09e4169c31911ed09e62eb84f50d5a09e400f83e508b6456476b84c3029224d213cc7cd1c761f4c3af88ab093a251c806907d06f224ec4ab83e9222228ca137c60d036a13d4811823b09ca038c90b82790d6219a41378b0f0676338c6f88d371bd2378c09280d3076a067c05f86ff09be10c2137c49d05064c14137862d0b8e0ab62a9913484f32ee427a8279055a0d447fa82d304da0c0a156c4f50b4e0ab405f42d38a9e2ed2156c5d70d5a1f4c3af87d50f2609e424e844f201a119c1bc8107150617e477e8ff50d8a192c51983e9055a24641698479067e0d0c15d42d3937e118450d42ad863a4a6a13ccfab150509be14193050c5a17742a9919b06b60c44555423b836a01941728be122ee24d2114c7690be9029e083893480cb06d4258892b036a01947fa80a7063a2dfc25d84b915ba09e2053c0a7036a12c40328ff5045222b44a442298ce608a41168b510e5e39dc5aa8695020908a67fa84bb09720cec56e921b0fbe1b3c15686a6814f029c0da80651fea12c41374065836a12c449580a7036a12c40329055016e0c7445d4065814e06d425d84b904522b74258826d04de0b4c5c080651292142c337888112d60c6404b8e41089e1f543e9870f0f7234a411d82ef11f50b4e05381b509ea12c411484bb09722b7413780e314660cec69a82e506220b4c20b8c5d23ce3ab2169c52d154509be70088ba845306d4258892b014e06d407192170962262c11482ad04f20c74137832f0f963ecc05b85b11b5a1a5c169839b051e3e1a137c1b504f20ab425880e3146613d419d8a9704dd09e6172835884df0c7411480a7131606d40719217096213d417282791b5a3a442da84d5029a48fc1378b951fba0b4a137c46904de001c99c8ab084f30b9405381b50962408c27a868b045a22a413c82e5063a22ec2b185b884f3262c357831d05ca0cec12087d50ea222ec1f885b911c21932114c0a7036a12ec25c84b109ea08a433890551cfa02dc18e8279055b0c440c5427992360e6c14782fe8453038c519818b05ca0c441ac831d06762a5c04980e31466485c81182790d36196c45d92cd045109e64c5867f0aa629d42c9868b188a027c0f5820d045a32f45d682bd18b20a34582814d04f22e2c4178655234e1ca213cc6ad0f9a1d341798919000e22fc71841f983f23572053c0a70af606d427a84b9097618ba114c629125d029e0da84bb097213d4514862f0d2e0d6c18d81b5097612e451484f50c5e1a5c1ad868b165a163425892091f1e154c1ac8c81062221b449589cf0676038c2fe8265014e2be415e81c51a721ab43ea87cd0f121d3428f88290b7e483c48b41ed83b2360a0f4c4590786432478492c283af243c0a7892c837b2ab450041b5806e023c2ce8505006e023c8628331273e4e8471f917b0c9216ec1d4413b8b5214a4318408f8276141401b8ff51f5606d4047920b03ae06f421f8eed013e0c7452480bf03d2128c4fa41bd9626292405f81bd062e1c8a0ebc32b0625023e2828037036a04ec7d58ff50996414c0eb85f91dda292418e8def029a07a40f685c5011e08a20f6c5c70bba0bd448c890f0f0a245a0f4c93b123a0fd449641d7a0a605347d58ff503ae3a9c54e8b13149202fc2e581bd063e0bd20dec91908de24720dad04b006d04ee2828037086a10ec80c917b1f363fd47d5832b22ca038c1d2866c81e3478c8548a8681c749a455d40378a0a04ec21f843d0872038c0da860d083e139482d8b23055a4dfc8fe81bd15120c8c265815703da03c48ef802103d208a4598803706b20d6c5d48b891f7e3e6418e8187062214440cf86a90dfe1f3438f8e3b0b0209e2191c9a915763914747855702260f9c636936681e310e482d8b23055a03c49bf8093083e132c0ab81ed004208a4598803706b2061c249919725ee0c8c56585d70d5a1f543a88eb30bd220a2078ca2101e226420dec1bd06a21cc42eb87491c821f543a88eb3029e260a0f6ca89087210f453783a309263a3c0e68b2e837b29e454d8a05149a29a41fa40e3836a141409d843d08aa038c1d38505027606d40de8439029a07b41ed8b33083e175c7d387d50ea22ca47598b4087b70f6c191ca1301e20c8a1edc439083e175c1ed85d715961ab43ea87511d6623da1edc1dd144107b628284cb03d90e9e282813b036a115421e83a701c7038c44543a78a0a04ec0da81bd0872107c26581ed06a21cc42eb87490d5a1f543a88eb311f107b659181ec837b10e421e843f0a3a46ec4788b3f0d420e8c3118bd524d106d6495850502762c8c0de81b50a0a04ec21c843d09ca0e9c1f683db17c10fb605f84df16510f6e26581ec874f0e9c55d83a106fa0f6c7dd8e271b76354c70b8e0712e6188c01e802d103a367a1edc94717c2247435f9338874f478c26583a71f7626bc311861d0c2e03dc5ea8bd2874f053449685d703ba24740f6cbd50636186c3108adb06a906f60da85050276) (ReplayFast.packedGroup 6 0x30da27fc2e11b19137e7478c7888d30254663806d00e2039c62282cd1acd025622c84691b32039c002885723fa0252238cc79079e0f249408d9a88d3116463c84690696363409683411b260f0467f80290272010400284df035e05fc6cf8047185e1ce41fe90930dce35e46d08471040e0b246b3447180e63b2445983d313a6365c2388d9a89bf11641e080df012912960b48cfe88d3116463c83c119fe05a46c8445981ea437a17dc3d1188900160028d9c80ff07fc595400580fe331c27282fb1b3613dc27a8e8f1a42366463c80d3025611a46d884a5185e11642448d97075e00147ab44a5830a10ea234c46d05f6366c27b807f198e3a3c63c84599a4201fc663813d02c2461c67f42fb80fe331c020849d036a420c03f8cc7008212740da82fb012a0f0607e8179201d0bee22c807f89ca043c03f8d211b3a0f046cc84f51b3e366c23981b5007e003c1d48fa10ff62f7c05a817105f636421e0c469078201fc6ce8b47036911a62348c2f078201fc69091770286367c67f83fd214211b423b8d9722b208b41e28049003e45ba234d07b007e0f0403f8d9d13b245dc0da43c180fe34845cf8c7900fe34840b0923f19fd04de05a9269058a462203fc4691b32129467f80f31b3a13dc6cf8d9b08e6018c37986e9026e31e4947816717be466403f9197179904de6ce84f71b36367c23984a519fe03cc03186f30dd213942348d99027e2d1c3da8bdf177e04dc06c8795185d04de1dd8129007211cc03186ed21ba07ac3798759095a137c1f58d9507823b246cb8da107f2157409b44df83d645d42198d970ad622cc6d044c5a32e365225dd21118f112966ce921118f212946ca84691b3213dc6cf8d9b077612ec61787391032465c6cb44bb8cca0da48cb8a96896f25a43ab44a586e6484494784f71b3911e61fe8d9e88d313e46ce43b98772368222cce8f198d10ee821907b173d10c683d8c2e87db364414fc34b068230da13bc213116509be21b829e84b31c2c60c4255981e2f5c2748c08849706b40d580728433188c28341a3896219d40d18f5f0c862afc35082190c5a10f421f851c8433092c25881a30d42083c33a8f5f0c862afc17481b515fa0862125c4b10495068e258857b0b1609540d18b3f255a1e9c13780fd04b109be258826f0b1616342bd88850a022bec351426f887213f212cd00f0369068e12a858b0b1a15ec25881a3241a14143d98afc84ab12c43f7424b87522b9a10cc6a1069e141a0f6ce8d14f9045e79084ce817b3a140dc8e9b253d00be1e9829100e500ae1f68331065e0cac08b802b149200bc2cc84bd017a47740f68ff51d0102f6198802b005e045c25e8599065e0cac52483ed06860cfc13281ed06620fb4015831d04da0cbc1958a49022e02fc33782190aa609540f4824b017a09da12ac5ef03b21c1a125c331005600bc08b832f068e0c749af8b99049610ea0f6d26f03da07a2125c32f064e00be198832f0056045c1f28347005e2ee45e4828b04de092c0a1935884970f94197802b022e00bc5e48bb905160d1c198833f04de0962017c3e5068e0fc2015c3e506560d1c015811707ca0d0c19f904b13461e947318289050e00ba08bd10d0862045a0f4c14f12b9045e7cd832f17321c349af83ed06860cfc198834704da3fd477d825503d2092c049811713e22652125ca67049507a64ea84c703d110ee7fa84c508762e344a7890311de1c4c4a6424b9206092c4a640bd8c0a02f4026406583b2361a015c67100ca3ecc2dd83f10a06133425d8643005507a67cd86790bfe17e40f48b8c887718e40ed80b7171902f6198832f0e66406405e44319fea0f94198832b0cf23e6c218920a87c718141f18e56886b19ac31c443188aa0d1c1f884af1016038c46241e999b607a2017cb390ce200ba212c4b1016d00be049904b005e1a6c0a1886c84ef19dc2fc926f0aa209dc2be83a115c618621f6c32b07da0cfc198832f065614cc12a88fb03b2169c6bb43f1836a1402132c20304c90fb67fa891887cb0cc419587f1062e0cc4197826d0fda1d54125880687130e242ad908e87b719d459e8f0e847317647dc922504710ea60208f8c874f02dc825439b8cea2dca191c5e30fcd0c7e22a87911c890bfe491892b05fd0c4e0da84fe85ff26142ec8923062605349ca8a4f0e0a282418b8fb90faa1dd417f8b7714c10bfe4918a590662167452e88751e3e0bfc9d4431392461c145048317130a176410b828f05ed0bfe17f8a5e86070c94334870085ff156452d42ef86da3bd2154cafd145218aa132d0ad16c90936049867505ca411434d84b710d9001606483fb000902ce25784b3145102260da84f5047a12cc2578a29013a18bc11d845509aa45dc05982a917aa084c18d829700e64e0c0448c74816712cc2578a29013a115426a8ea70c5e154c4e785fd260a40bc91f85c70bba2d0454180e31bde02cc049831904ca1c74594824d090e277c65083f918010aa619d80e306b20d5c90b82a90542024c87a90d484cb126c08283a3233a2c440438264816728a43cf8dfd016631b2163c9cf04c90b1602684170c0228ca13cc89709a908f611d81b504f22f245f09177094a0c6c11e427984de06d427a849d204608ec13c86b10cd202fc57890fb0fa61f343b98e3b1d761ec490d8b290c121afc54b804d009241ec34381430596)) (q (ReplayFast.packedGroup 6 0xbd6124805900ae016c02e917d22e20c74124829f02b2221c44985d7029a0bd41c6433780b601748be429f8492016402b805b00ba0a7c8be829f007e1fac18c8e390f9a38ec1b68edd0fe208843f6429f807e01040c74249a28a0f9414f84e5221a011401f8f7d1dda0cdc18e8011001e057c1ed87f104921fb41fa87f287cb0a7c272910d1dda0cdc77e8649241217e43aa8011001e016c02e914507ca057c5a584f9099d0cde19b80b4853f016402b829f0b3a06ba14fc8d3075248243aa8045007e0104238818f053e00cc403880d094e2a8433687f488e3004400791450b3a057a234c317026d115e006803288772d1c5e5443180b20114020805d0e82131c249440189962cc214fc03f00820a7a1f7c04500820fb671388c71c2d0f6e01f8041031e1fd21eac0430082337c6bb82cd1b4d0ee602280411c490eb61668d88871b016402b805b00ba45f41968858870b1c6c70542c78bfa0b1a1c1d0fb0fae1b4c1c188af0a9a22521c1c4a70b5a4a8c44d42ed808600fc97d42d5808a00fc0208ce707fa305a159c77b1c190a7e0c787fa849317e43aa803f00b60a0c1978fc48473179c9c94103820639ec0af41c7909a06ea09bd3b10d5104ce0498af90ca5048618b86d682330f843cf85fb172e3dda087c0b3096612bc317936709ea3a8a07cc0090c2500ce01980f9122a0c5c08787231205043e07c8915062e00cc477810f1cb6254a087ce7f13a903e647782f903b640bc481803304e2085418c8095038a08e2019c9d5129e00cc4a588ef1c721f5438787510bb20c643ff87fd124a135c04b8783070a209c1bc83ef038e17541ea83d70ac20ef47a9922f099a048408583830c922cec649403391de38e43ea83191d9e00cc1b981c50bb6249204ac31b052e3992048c29b057501468b980090f4900160488d21012a0fb40488d21000a014407c8c7905da115c5ef816b243e33fa07cc0f91b22043c0b98bde821f024469080f91b22037c7ad84a481f302446908095053d024607c8cff0122366c028800522ee31e45cf816f23c641ec6c88d9f1b3230bc1fe84eb1266266c20b894f01ae2af409b895305fa25fc9ae8d9281f302446cd8199000a05344ec8d6322b2005c28685de812306640288d9f012211b42398cc7240e36c45cf811917aa2e92048c0051b3e13a4028893f093a03e4663809107b62752048c199000a31e40488db081f3066402880050876410c6178db1173e478c0998d9880a301440188d211f16043c07c405180a210c2087c4df00a230bc0c28cff0062058469040a1830e0d5a028c05119fe00c46908005021e331c6cf80a11b3613a4006846d026636648f18e8f173d04ce2748133077629f43b787448143014467f810f198e367c0c38d930082024c0188d21014200147478c79173e05bc8f18d911b3213ac1fe800d091612148988a3713fa2e3a087c05119fe043c07cc0311a4203e491f8b9e81f3367c0188d21000a45dc6cd84e9001a0f6c4d581da80a300c4028814d0142063a028ce8f029a36c4018cd9f012a331c02880050062366c0a38249185e00fc06c89eb030622c40398d991b26365c1e584771b2a461439f86f705961e6c6c68c7905aa437c1598d67003a1a3c07c915d0cf612f2124c0311b3602546638005049211b423b8d97078a33a2124c0a1049200c46cd838d079e0f2c1e28a18871b01445548249012a02840cb8cc719fe03cc0228d9708020e34379851f068a36321c6c6e9231a45a45ef91fd1b31092625d817b185e09246cc87390062366c04a8cc700a2345c6cb8045078a2aa2124c17d1b2600c46cd8147012a331c02880e7079e307c16a8d66806302546638005006233fc1c68d9904920d140cb834b1b2205ac62b8bde849336340028095198e00c467f838d1b3209246c891fd02d62f7a1c6c47309ce3452124c095198e0d0467a409f83724672018c5011b1a0514908817d1b2605ec6178095198e11cc24e8051000a31e40188d9901ce11c40398c1f0752359c13082491089014627f82d900a2027c04a8c36813f014498384fe80a30e3463c809f1b36014467f800502fa061c6908cc71b3e02460188090871b01444718cfe813f027c028851119fd027e0368071000a131c0288cff1a4245dc63c809f001205bc6c8409f9a42014467f8d9f22ee001400684eb012336648f18b9e80a301440a68069013e2762028c38d185e011c0a6805121062f7a028c4ff012a331c0938069000a01440f58071004e030c0488d9908860fdc8cb918d1b2a1b9c23483b90db502460618091004e13fc04a8cc7024e01440f583ad0d9a1b9423c8bc4875b0ed4262438d89fe0b641c68d21012a14721c6d07b1f0501460348051013e2f7a028c52919fe009c27f8d9709da348404a8cc701e6147c3798747024e01a40388005075a01445df844307ee367c23b838d109e0d741be8d94875b00f40f5806900e2001459586dd1b420ec41d683af1b3636546cc92bb0b0e112a28fc095198e049c08884771b3d13b62948f8b0a5201a402d800523fa21ac6cc800d09da147a294c5291b2e01a47ad852b0a223482295cbdf1b3e032c0138cc709fe07ac23b852b031230bc200918d0dce1bc44318ced1b3645dc63c452b9a1e13fa294c09509fe0b640c38f471a41147e4d18d9a8a3b060c61b451189fe140604a82d902fa) (q (ReplayFast.packedGroup 6 0x6a447d44c590ea23ea25dd3a111f50e761ce84bb1232156499587af16ce26da25dc4bb063a3c7a25dc9c7073a198c25d84a91376113c26d886f0fc21d9c3b99098873b0c741ce8f1f12324cac3e990fa873b23ec05a88fb0cfe11544db85cd1f4e26243ea87d3137e1d4499589190fba19ec28b8405063e090c21191cb073a0dcc41f44bb89ca19a44be845509ba05769ba89b880e70574039425d81ba0972252c1a312550ee622a82b326a9009601285f7077201a415440258bee10f40124485852e2dca23cc36d0c5a141c1448287008511c64e783e513f5111622a8e9909aa13d404e42d582762d2a081c28905a9002e00581028267002c099410f8016043a017c00b005d0fc600583f08497002c125443b8016216a189c00b06250c7e005831e8113002c044424d8016093213fc00b04fd10c60058b228167002c05940e38016038a01bc00b006d0aa600582a8847b002c11e408f8016023a0dac00b036908ee005823a87f7002c55d4155801605521fac00b17d10fbe0058ba287cb002c287428580160a121edc00b0f310f560058aa88773002c34f43a980161612199c00b06650e360058a8080f3002c03c438b801631b21c2c00b1d250e0e005854886f7002c38a436d80162b9a1b0c00b12f50cde0058b1a811b002c04643098016219a058c00b01610bd6005882085db002c58c42dd801627ba16ac00b10d90ace0058790853f002c1b0429d801618ba135c00b1669096600583088493002c818424580162c82121c00b14dd08860058b1c8397002c582416d80162c0a09dc00b15f903fe0058af880e7002c579406580162bba02ec00b15d1016e0058ec880b3002c570405780162b7a022c00b15b9010e0058ad88083002c568403f80161e32018c00b1451008e00589f2802b002c46d40138016008a008c00b00e5003e5bd801109d6003a008c0111a322d7a008c6d51965003e5bc8655059621e2005c03f008a003c20b800b00b2015c02d805d0022004c00a84110ff61fd44d0917c802b002c0098457007e01040218031002a1fea021c00b0026115c01f8045001e105c02080150fe900c6008800b016e1d5400780450062201c1c580431c1a108c3f94043801e011401f82d508e60e12018c00b0026115c01f8041002b02d40d48c5a8027004400980150eaa00fc022800f082e002c1c1803110ea22d2018c03f008a003c20b800b0eaa0e0c01884d9008500c600580b7007e011400784170062010e43a88a08063003c022803f0082109c1598258802b00440058013016e1394007805900ae06bc5c64013802200fc022800f082e002c0188895114a2d5c18c881e802300fc022800f082e004c008400b801600543fa8031801e0e3200ac00f0f01004619c889c8017003c01f8045082e0ea438288d70e82002c19c86c8801f0044007801300ae011401f805d002a1fb41358a9108890056008801500b2016c02b805d22fa3cfc3f94015801e004c02b805d22f61112008c015001e00448a5401580262eea007c013001e2eea008c4e50026015c02e81590021003e272801300ae01740078329002302d41d4845509ea395c222400f80b2016c02b805d00220054007815f065645f40098a8f1011005600a801300ba476c00a80450082139427d84f909261044032401580ae003c04d843a8027004c01884e50346104400a804309f613e4032c3b90ff5010e0098015008a00fc7be833903521fd2018c03100ca010c0228013007e3df439080150ff61fd41f791790671019602b80590062092419b4043802600540188045007e01042498f7d09f60ce43fa4031802606a400a4013802a092402c8057008600fc0d780131182104443f88bd0cd217ac01881db26f621a411088470f922092018c05900ae00540d780130e821042009c015008201941a580310b66004a018c05700b200540d7806506960d04176834d06360924021803f008204ec0188d7b048629a49bd885880cb016402b8015035e0924021803f00ca03fc1a7834504c200c48a5824310b221549bd8159107903fe124806500b2015c00a81af01fe0ca409d831707a904ee443800b11060ea4289886481ff016402b8015035e452c07f83170632056440d40ff8082010c4b6406580b2015c00a81af008a010c020837b05ca05b407f817d05da019418c896c80cb09240218835104620b440b84db00c903fe02c8057002a06bc172804506f60924531914b065a072c350855301fe0c5c4438d2b107903fe0e5805900ae00540d7914b065a0d1c172816d04920114021803f008204ec45c884501fe0f6c12241cb802a0b940b6805d19d105b633a81cb168e194415d4013802a004c02d805d168e33a42b886a114160af200ac01501ff011401f85fb07c2107200ac29f00ae011401f804118a20f9400a829d167e124c5a38b9d07ea0b74609868901fe05b45ff83fb175d0a7600a83e509ca314417a84110fea1fec1b6804506f6201c1c58b47053900561f284e505ea00542088720802b0f9417a829f029a011459f8015111e20342eb815903ba220a00ac2f5053e011422a8041093619ec32d8493093a005402e837d10ba10c40ac88070fe6175c2b291351326200a218d37b00150fd63fa88a102b2053c43043e598a20bd45a38431135e0f6e28a8456871b011401f833886db203436883190fd5) (ReplayFast.packedGroup 6 0x337c09486f30dd21bbc079801f009e374c073813f00722e8412080c11b2201746f090771aba082400883c90786371c6e7802d06be0e3c0f986cb0a6635dc0d881e2818304ac66f81290dd2007c0278dd301ce04fc84b8d7705f637841df81fd070247f45f6404f803e013c0f68d030182036461d80cb1bb204ac66f80f31bbe0dbc1fe917f00c5032e00f804f00d6032a027c01f009e13140f6804f019f0f7c267404f9bb20eec0958cdf0072013c09480cf17da437437681ed1a0603cc02dc36f00c5013e02780cf17d9013e0f5801f027e013c1f58dc70766016c15781f91bc1013e0278dd9077604ac66f81ed1a0603cc07a824708660dbc25b424783fe376207acdd901ea07fe2738dde81eb013c6ec83bb0256337c0f68d0301e6007c09f8ddf06de0554031856b0de6437c6f0875901ea09dc8ba8dce819f1ed400f4077803e484403b409989f23d5203bc01f0f6a007c0ff8dd908da04ac66f8d0301e6018c37b874b0252091c6e383b705f229f46ee84f91ba6437c37786e30dda00e45f6807707d6437406780f501320abc1a7823285f311b40ff8dd90256337c68180f31bbe018c3798493048e371c1db8129003e04fc01c84e509ce374c7aa83c307aa47f40f58bed0eda0e046c88c3b006211220ffc2f9095e07fa17cc0cb003d091e00f82470796032e6ee813f09ee032a12ecbb109f9091e0959197092507b6908801e825f484468140ed8d9a1bb4031401f9a5a377c00f84e509d613a46e98dd9079e177a065c40b0459007e00f803301960be40ed800d0cea08b200fc0cb028604ac66f8d2d1bbe04bc236810d045a007c0768487170e373c3798ddd0e8e13d490b8dd31b8e0fe48d5412f8196377c0a1812b19be34b40869177045a007c00b80ed025e373c23b824f170e3e8437992171ba61d1c8c28dc6825f0f1420d8a3281970fc4095836f1bb2337c696812500660034249812f1ba6475c8fe8dc717da0edc06581ec825f04ac66f8dd906de049406983bb03d904ae097812b048e0974187920707e20032187c25d048e04ac09781bd0a0a115a123c12f1a5a377c2748dd909d6374c1e7812b09ca091a12ec12b025e347c12e41f1a32e373a095c1ff08da07c40978d2d061e374c28280d30912373c01e83af066e321c014812b081e014c39f840c881f04bc1878505095e04f40f58011081e04bc187850521720972207c12f066e0974543818701c20d5a206d1ab2322371c1ae9216866f0c3c0978505091608b2187c12f07e213d46ee41f1825e3a3c0de812f03fe0fdc6ef8dd30a0a0fe40f84247827a12fa0ffc4d71bb9031606580c50a0e2fb2097c45903fe321c09781791a0639c406f8c20825f103c6e98ddf03ee37642738033048e06b40974247990e41ec288412f83ee103c6e98139008e30ec064840d17da144c92c8dc11bb2321c0978029000a0d4c123830f1bc20cdc964451383ee3764643812f0052103c6e983bb1bbe139c0ff846d068a0d1c6d3800503f61dc496492e314864662206cc8702ce1032288ce710819103e0ff85131a06103c08a90df0a1f143c643440f8a22103a289c51101ce215a288c40d09f24cec0ffc1ff2101103e09c8f5483ff2bd468181f71bb2377c0c0915b190e07fc2078dd30a1f47f47384475a59230e41e48d550886465c3a1440f89ce00320ffc4e5207202d20fbc4c51bb907c615a8dce81eb369c0f881fb03fe07dc1d98d771b2237846ae80f51b8d10361e08d028767369c0fb84751ab909767478a0080ff039c225907b17da009c2068dcf1bbe11dc207803901e6044437983b31b4e143c5d58005059603346e0807f04ba18746f0450f830614361658dc087670f9401f8de1000a07f41d94507a0f630ea280c4eb23c6374a23acda703e207fc6bb8cf91bc10a6e14d82b884af149438e40f581ea14041a78da681eb0bd46ec80e5041204fc07a80f70806017466f8d03225e373c6e9825708ea1bac61d450185b2024227fc2e110260ae2278c60d217913be0da84d689db0cfc0ca44df879e13ec674441b8ce619ec261438fa2c6106c1c744c589ee135a205c951097d0e3e23a838e880f11b43b78a7c837f0d9c20590db233a15140df84070b8912ee27b8ae48083080c020447f84ae479a228c675029a0c7a1cec5cd10a63e9a156c441199606720aac0f3172505460a88154833b13e40da40a785b2029a0cdc4a709b23d2a0aec19b02ba26f408789bb09b2136c156419b873a05744de84c5021e26ec253866109de107c47d84ff0fa61f343b387731c761a1c228819b137e157c4e1859d138e1ad435c884b05960f8423f875a833720ec0ae89bd098a0e7408789bb094e13bc27884ff0fa61dcc22883bd0336067441b86610d0e07fc36c873d0f9a38ec47d85190976271c50789b90f9e16744e144bb8cb23c342b6439d89be1dfa156c4ed138d057647d84e5016a043e0ae810f138613144db8fa70f9a38ec1ce854682bb12ec4e3410f82ba26f4262910d138e19744db88fb0bae06a41f8849d055a043a0aec15d221a271a276c9b9141e23ea0aec15d0fbe137e36784fe82bb115426284e510660572262c4df138a13144dd8675077113164e284c5138e137c4de8659138613b427fce3912cd13b626d86670fa61f343b38e3b0ec63c341c38d5889bf139447d80b5138a137c11d890489bf))))) (q (q (q (ReplayFast.packedGroup 6 0x3bb402e828700722754007817702e5003e0dd8fa3176e03f44ea8153161e003c2008c8c82ef017425e831b067e0a0c144803902be11540bb9375259505de02e84bd09160ee20b9cb8d08022c5a069c675063e03e4069416986ea258a0b0c0db17e9055600882e1126905161a28e9682730db40d182e905ce04e409d936082730ba409d8478825f485c12e412b836a09540194129847a140a092c31b003d02860bc80a081a74e8433a815702a6115409982b3208a217c172802122b212d414880dd056e0f540c3832d0316126c1ed81c701a6095c29f85c482474ab40bc89a6822f015c24b410385ca0174081835b01ba228c1b692090482045c19d8935052e04fc1868f55139d045e08182e501ba01741ad88a306c220aa081c2e500ba040c31693671d22045c07284cc822f0b940818e9126ea0174081862d05ca03e44e086a082070c6c1889209022e15ec08141178622160c69c83028207160c2a981170f1e1cb4081853b1591045e72886cf1ede3e04520411180ba0c6c0c5410988b60dc2081c5530af6042207dc8ed2672239a07acb8d006503563228d6c80bb017401c8289050e0b9406a84d6801f0cec00740f3864214da039c0391419008e011807281df4a1c08b40bd840202f2076c185148901be035806e81cb13d40ce40dd86a600e41aa4001824a000202ec05d00720dfa02ec0dd050e0b940a1810300ba3a4444b917709a5037601c82e50d42188c4cf8289050e0354069845681ab010c0da82190d4101e626b807881a70a2412640cb97d6344a062c317021d030e6e28d3a813f39b43a48acb26f6137418c8974807f2d840084039807e00e41a783471d1e135c5e1405d80ba0c24350407f958e35ea01cc09f069a0d3c1a38039018a01fc56383c102d233f41648d0080ff01fc04f80e503422fd4101834d00720d3c0b9826505760adc42680c31902192c69d806f0aee496422f8aca818b0d341a3803924b24e2a061c34d069e3a8417a8da880ff0d3c49a85a700fd027e04f80c3069e0b2463f409f98ee027c1a6834f01ca04e45fa820304ca0aec640864b0ca225e41cb806f0921030e1a38c90813f0d1c6488c5f069e3192048cdab1bda1a046f9403f813e06ac0d4834d01ca0d3c1a38091018642a401f884d0576192c36180c48187030c1a38899069e0d340d48091013e06ac27280e5019619fc01f810d05360824125804307562dfc6718d071be205546f640cb8122031613280c4819319443258aed043503165878d7a81870d1c36186c50c924932048d0430122403a04fc34d013e007a060c4b90131027e1a68347228e06a42d340998b121a8203fc34d003d01ee18c882880ef0c5c0db403f9b523a8414880428007157c2f285d10cba401c54591671d6244d43ea87d30f9a0edc11787750ee638ec59286850d6e035409a8325000500b683d8d11082600b46e48183007d00b66e48413181a05ac01682ab0c822f0a031c67500121a7202dc4cf0c922c9a027c3d3188900fe06c92871f2203ea00fc01f007203146964039803e00e461d80c317da03245b84039a0f6007c5f680cd1b2204ac66f834f1b4e0d1c286401f807e3764027801f03fe374a00fc039009e139401f8dd9003e377c2748d2d01ce11d201cc03f1bb2013c6ef84e71ba603742748d2d02560dbc66f801f190e03bc09180290072018c379805b0dba01dc2318dc680ef0f240f583b3028a0042027c12b009e00fc1b7404f80f601dc02d803f1bb204ac66f801f190e03bc9648ddd095a26ac0da8ddf00fe013c61d407f803e321c0958cdf103207c2027d025009d01ee02d803f1bb204ac66f801f190e03bc0918029007203b203bc05b007e37640958cdf003e321c0778123005200e4076803f003e0ecc964405b807e376400f83bb076e0efc1d88dd31b8e37846e781bd07ca369c0958cdf059a06fc6bb404f9bc207f41a78d90807f013c01f8dce809f07dc00f8ddf037a374c0d98d2d018a04ac66f8c871a2e141a01fc01f03ee28040d991e9007e00140f781fd03ea35dc6f0809f1ab900fe01f81f71a5a0314272812b19be007c6438123005200e40de8dd3009e1b6c37e85c8809f0ebc1da8dcf1b8e0d9c90b404182ee288a01fc04f0256337c00f8c87007e0f2c1e28dcf00821e6c23b8dde8083371c6e9812b19be1bcc3a391851bbd00fe0278dd30256337c00f8c8701de048c02d814719d2131c236867f02221bd4379872b007e369c1668d77008200140fd82de807f04ac66f801f190e048c0148039007e1a5c0028de101aa0ef458a405b80b6340c0278dd31a5a034c0958cdf003e321c07781230366377c280845708da3d0202dcd2d003e0584643404f809e340c00f850e809f0f3c00f81bd028e039c00881af02fa2f741708352803f007c097802d8256337c079801f009e374c03b802d09be04ac66f805b1bb100b60168dd9003e013c6e9807709bd00b637987470256337c079801f009e374c0738077027e04a40168c3b00fe377427c8099030600346e0807b00220b841658da680f7024c00f81831b821274095836f1bbe371c0278dd300ee337c1e883c31bc2373c165838f00f6213c6d385331aee0fdc26e82af0ea6357429790c50a3501fe6ee804f1ba60f2400f80e70256337c27c807f088500b600f802d0186420c5f6407b8a6a0e3a016c07b0256) (ReplayFast.packedGroup 6 0x115406684d507ce02e4047848b03c502e6088810b0c1a039c22a80cd1caa13541f385bb0b86039482180b9233200e443b842326423cfc18e826711fd044608580cd26420c741908899121d042e0858e991d460f0408a8455056648041f8410b822a1154272846d01ca04440ab815909960f040c28187024600fc8988f4f093a480451b813306ba0dc41b9810b06721cc2085c3390b2217947d387d50fa61f343a887750ebe38ec1b2846508d618cc08586b509c21ddc370873b0df6067c6a591a91a8d044672283e707f6115408a8021036a480409940e79cb23a641e090b916a63a9a066c3c121720fc2065c3d101ce0042063c0f705790316331913481470f7c74e408b81260a843294075942a2f2a035cfab141e3e6c30283e12032038c035804d043a19b2030c4db128d011e31c86bb271226c2010d3a1004200540d48039034a011c03a80dd02fa0ca40458455132e391472a8dff1b022a94210937b00c1022e010807501ba0cb40be90ad22020c7a03ac075068a0b640238021003e4e8400a80390342069404982e100ba420c05180c5013e0984246874915964dec063915d1d3619ec1cb806f0116045a063c1d503be06e448c82330ed63f4c41440c5803e031450381e1215a00740e081108147008400a843b02a23a5c32483930b863b5c24940758352135c0108039182a3a62023c1a9008e05f499940478042009e17280dc80430084065817b0682069400a81a901f231a41a5846d00720684002804702ea0904130809f00ea031c5e08c1b19a2009c06687250146035c373849319e247bc11f8cf6818f0b2c6198be501461b9c378879b242231fa03ac047187e36ac5fb8ce3018e01d405181fb004e049c37392130e4e1b6c06b82df095637b20bac021007200140a68341002a06a407c831b069644c4188819900fe05d440a90ad020e0af45db817f8c9619448144175a15a25ac35487d70df205d41188d5b059632e204fc261013e362a065c1a901f22752010c1a9266500560d48039034a05e40bf8181002a098401080cb2262298c07c8a07132e391c18f8e99055a10142478338819705e4531802102fe060401c801504c2281c062801e80af136c26e89d0804305e40d0811b002e456c0d481a50136135c6e44015830205fc0bc8039034200841a5805722b6046c4bc801d002e0af48568e85002a0f3202bc0cb030205fc01c8201215a015c74240cb9d1e00840bc834b03960af202bc05707a900562e18014813f0bec7444021813e42b4065820503c2008400c8e8f0709032e8568fce813f06040d081a5013e233c06e409f8302027c06e4057891a180c10f867b072e022c03780570921027e0bf8181007201c40bc81a9034a0b9404f821f079a170c1118014813f38bc185915d0f6e256c00f809f0195044608682be81e334145f9816b1b7d01e605b83f080db0044176859e8027003c2a782970026273c1868e970c5a02740499177057605248cd84830eb62da4008902f1a8631d2018c8f9064a2392009c705052e004c15d81bd00720d142388e968027004c03690a90489004e009813f02763d52009c11107e2004c018811100f1017617182e1002100c614b832b223a0ffc81c80dd16c2454432485c305c600446a7808c80270174009803101ce0a5c078830c80630a5c009830d00620b8427f9211109900c602e829700260c3474b83291d4e044400883c30925004e02e82970126170c113822500ae00c407481ef07de00440e98d4f05720afc009834301ee40e2018c2970b7a16dc02e803103e207cc07383450022167c4fd41f3852e01740f981f589fe04ea0f9c031060a170c26841f187a2189a01fc1b51d4500c602e803f027600c47aa8356807f00c402e8069216606bc21880dc80630ca4113822500ae170c0a88d4f052e017401880e7007d00c61948227044a015c2e181511a9e0174018835680bb04441718935027e01741ad4111852e0444730829702220aec0a482bf04160b72088c14302220b7414b81f121d613fa088c1f121d604420f8c32902b240e20f7c20f0d3107b61f88b8d001907a691783a083c721240718132838f1f4c3f08fee837f1d743af8e3b0fa63fba0d9c60d19b506c601c80048117088c045825f04cd06761b48087257a395a097c12f25a1060e67b83ad1b7905de6db8ad31b7505ce303841d088101ae7e88fc112aa01ac52340fd81ce2c32044c1e91231003e02e800f050e02240a183df00620c241e988970999022692c800f00724afa02ec00f00ba00e44c6400fa4b205cc01c8bcb011205cc0ab817701fa139400740fd899602240ab828300ba1c140b98177069206ec59880b504b22752044c2830306132c92c817300722a1c04486210c360c0407e4089850600e402e81b70306479c044803302e6496454389af067e1cbc1a48ab7008e229c5d38b8d1942301c24e82b117ae309c63983fd231a04b449d893d11d61b9c35985d91af244d2044c0390111060e92c817300722f2a07ec61b01fa2cc20bbc17300722a540b9803924b21e720b9c173007201740bb819d0066060c0d881b323fa16644fa41b780563bb20d9c039171906c60b99333033b00e40da84f502860f7c01883d304f1060e99984bc82ef05cc01c925924e200e419f824e82e700e48bb84ee81fb328c5e9400f86920a0c18d81bb067e)) (q (ReplayFast.packedGroup 6 0x478c01a80071739004e005831b09ee002c8bb804b0c96000400980248097002c22a8848804b0bac0038054801712bc01f845501c6002c33c87c31fea1b0c90583a3101610ac5ac400b807e038c2578455009601a40598445019a126c01283a30f3e024c043800b16e50096034803f01661114066804b096612bc01285b501263a8c91f810516e6039427b815f053a021c2bf80eb019101a601f84b100022bc2025c03f0962000432d867b009601a435d8639029e284448c80070bd6023c70086bc811f1f7c3678fa680d312cc25780b300d23a8c07284f7053a4d3c1ad90bb04fd01a62da85bb013a4d9c15480fd042632a2025c4870cf6196c01f84b3095e12c400083110096023c18e833b067e02841f484450bfa0b540348fb70152039475185c3160e4d9a054c29d040e0b1a050c6bb0c72053c5088919000e17ac35e88d90fbd023e24584b100020194059835909f613dc04e8ea280cb18e40a78007169d012e243867b096612bc258803f00020cf41a4804b1c022c3c1f484450bfa200463782d480970aac1a5833d0e5e0d24258803f00022bc491f8444807f000422a84e508da008438293a1007e068c1f8849d095e12cc059844502ae054c8bb804b0c96196c33d848700ca0c449de808f18c24aec1be8ea306ba03945d685dd053e09fc2a9909f057a0cf40548bf116f202841d783f916c64642054ca8514d102866978b091911023e1c18b01039a04ec2404065834600840fa835b057e0a7c04e916d213e0424124404b807e00841f8804b016611140ab8093095e068c382845509360dac1598b73070e0e34751828d01ca0a7c032832d011e0d6c15190d4811f0c742a9814d01260c445e78531011e198c0a7815d12320a943c786cf054d023e0478a3f0d82284a047c2f30e6e1f6415340659f0a0a841ab404b812602cc222848b0142061c5b982a11f0900fe382800108aa00fc08a80650962012c2458639063e024c159815701da2dcc751829901ca1e5c19c814f143d019601083f0807f008422a8065007e1efc189406580021c149d092ad0c72008435d8a111f4e1f3471d808f00ca0642047c6390cba0c7419692cf0869019600092ad0c7245dc91f8a39135d00d621e843f1d4616ec2e185b5245e396422a80ab096604ec03280350c961654864849a80cb16ec2e1803526ce0bec625403586f62fd4104854b0c96070a00ec0d906d2320a000c0c5096612bc30680a90b6a3a8c072801d011e4ab4032923f006a04440004035a2ee16c43ee8961235a0bc404380350715000630680a90b6a3a8c07280c509ee023c956801d00ca48fc5d69177096612bc2d88efb09ca11b465080b901ce148c56a83b5071a42ec178859718b2013c0f58e75033e000427140b982ae02e2032c01d247e007405485b5018a3a8c25984af01ca023c08580650223007405485b5018a45dc75184f7096612bc2d88efb01ca023c9568a87022213b405c41119e161ccc06d8045259501964b0873301b60584032807e8217007405485b5018a45dc75184f701ca149a062c0a90b6a3a8c072801d011e4ab422a8ef9092642340da91972422031401c800517fa38b42318a24818b484430683c716d2165a054c01d011e4ab43068455015246cc0628ef90c7e125424980ab01ca48448cb91530a82042c908887d17b2183c0d8410b846a38a465584631c11031600e80a92366023c23684f722ee13ec72c83691c3e314c71583fd16b902ae9178e5908aa3be424990c909f902a600e83f122ee02a407291e3257d02a600e923f011e03140548195015600740ac81570a06132c1f89177096612bc956860d150e4e84196833d067e06ec29380eb0b8a039c00885790c15039e95d838d0b1d02a6055801d018a055c28184cb07e245dc25984af011e4ab40c480e70152094c008852704260d62073ca870126183405d8c0b189a149c15090f505e102ae00e80c502b2055c0a983f122ee12cc257849d011e4ab4272846d07ee283c14280e7031202ac0088a7b194226bc3978e2309c229a43bb86e10cc62a14951805d039a1cec37d85690722316412d819f1a8d039e049879705322102062c0c5003a140c26583f122ee023c95684e508da039c04384550fba042c1cc84870265042e3068a970d26479c57b40e787ee2e9c20b9197194226bc56a84e1076a1ddc3bc86f10eb22b5c21640c5803a0fc48bb84af011e4ab422a80c50cf244c47fa849b0746038c17e8a86818b45dc05cca8719420c6c59b84231651007604792ad0c1a115474c84d501ca16d42dd801d036a12bc63080b9018a23d411680930cf6392c3128a9e818b183406286251795031611680930cf60c1a05cc45509aa3a64306801d036a318425785bb0b6a039472a808f255a063c83d80b905ae024c0e590f5060d02e60c78e671691007622a84d507ce16d43068e991caa023c95684f71df218fc249888b22a6355c03880212332039401c8c991722304486f816b003a0a4c00f81e50556060a047c10b0c1a039c22a80cd1caa482c05c808f09aa0f9c8cc904301ca00e464c80c50aa60442062c455019a13541f3920b018a19d40f140c586a209141a08898811f02e4085860d01ce11540668e5524160394821808f134e23d424e8553018a29e433185cb226903162e68c63018a2352088c39d127902e6085860d01ce) (ReplayFast.packedGroup 6 0x1e4c3b387730e6a24a41cf82ff09464944227903708f9012e05c80e50f9a38ec75d804a81cb03947dc88e881cb0c6447440cd819a0b4c4b280e50b362472072c2d30249036620f84391c9202e2066d053123a0c5c829891d01420c742fc8efb2536029a062cf61017102a69058ff50c8d00960548024817302e406280cd1279031682980d8817324e406c82eb01ca24f405c87cd1c760312072d14501b32bfc06c893d1cfe482433888ff127243ec3ea879310be154c3968ff5126d03665bb8910819b033406c889e819b1ac4066800081b317949a688ea819b040c4448938819302e43e68e3b019a0bac06480cf86560282066c0cd127202e43e68e3b12222bfc3a7893d084a412a066c0b90f9a38ec3e980cd12222bfc14781a306da24c411d844f0cde16ba066c2eb228a032649e80c59dba227a05cce3911d502de272800b082102d6007828a80cf142403340b3837e119a056c54d123102ae30680a30156172c4b7870502422602055c60d014602ac0568271140a179418c934d024a0572056c0ad016602ac18d8a690c1a00149af8349007202d49328162816b39dc854872e81670cfc00240ad803e1c1456540ab815602b42e78120815702b405580a10c1a02cc50780a28167076c059821504e2173c51086ab0faa1c3c82381c5063620e444c40b384e2173c11c87ad0d9e1834059856f014502ce56586ae815b02b4829815c815b02ac05081db0b9e18340518a0f13b643cc3ea87511cf22732055c60d0662028a053c0a7015615bc4a340ab945a0c5c055813713cd02ae4a38a2d065a0c5c7d4859b156502a601580a0814f2acc0538b771459029e05387df0d9e38e44cc40a795663b7481789e6814700dc31c40898b32028c04480bf15fe3f5c01b40a3807e18e2050c4e52262028482980b4814344c482a8453047a00e4012409d894e00dc5cd408f813a12c404782fe813b0fc40d4890e811f13942368411121d004600881ad0f4902368bb80a2802300e43da8011011a10440be84e501450046047813f013a03f425d80dd05c20174008854f215203c481c8e1d0f0e3eac700409d882213941ef813f21523a7202cc41712c20164519408f811a06a426b82ab011a00541a08bc2811b484425d80ce80230f4c0a48010810f21242648898810724044868659121101f621b922c80f3051c027403586620cbc524402580f2009401a8638804b001403c80250106002c03e827111d9020e4a28ee5007d01f64808f05017d009623680791fea3eac829803f011202dc70c83f1004a2bfa03cd14500f244347fa8089017e075c4618fa70aa61f5431687931f5610e4524846115fd01e68868947125a3e9c3e98ff5228a257432b891c80a71dcc3ba87930bb2085c17b865f0ab20c8c8e089f7251a1a0c5b3827304ea0d8c03e83b1026a0f740294069845217b2033c44f1461019602e80dc80c313643b240559c76405c36f404b80160bfa01fc14f1235004e74380671eb5000600080371506172c35287d30ee61d7c3ea879301260a5c817890d2626257c87a804b1291000600080370b961a943e68e3b007e01840098033106640bc02a40618b961a943e68e3b0a8e40bc02a8ebb14c9015676e88fe807f00dc2e586a50f9a38ec3e987730ebe00fc8178edd1202012e93680a724a100fe01b85cb0d4a1f3471d930b0faa1dd400987dd006640bc01f85592546139c931403f9dba241a000c0370b961a943e68e3b2616151c3e987730ece1d7c0008b29007e1f744d6403f87c22db401b8ac509b6115c587926d0946113c9288609020e0b2c23e83871522105483d80ad01ca37248dc8a5080034c2c75d84dd158a00040194037806e00fc4b28ee90fbe1b3c71c88f6807f23dc71c87d50e1e0c6401f890b247a24b201fce7d0cb619dc33c895d128e142c817863d123900de01b8965006a076c2e5809305a61a9c3e6874d007e0c6c47b891d042e048471e890b029a39f40e589a50c92251c72a84d9127500de01a81db00c218dc723814d006e00fe169801e806f0c4418d80f3123900d601b803512ca40bc4ff4037806a25942f2891d11ee1afc05740359fea257428585cb0d4a1f543e98793006a002c01b89471276113c518860522f60f8c80c83e1123a0cd40728665083100de7fa895d0a16002c4a3844f08c228c44858f0512390096012806a806b000403c40258f8619248bd86051caa05b41f1866501ca2582005c00b08aa00fc0128013019a00d424992ad01c600041f880ab007206b40d5834106960394032862d078e311442189cf249619943f24035807e0094066800b092600d48988025002600fc00083f101ba02ac8d99211007206b40d5827701ca18b4700938c806b00fc012800b07e203349088345211a0aea012c0130016000422a8e9909aa03940da85b50b7600e4315802500ee007a012c0011d32039422a84d50b7616d400581b5007218ac1a0834b004a4ab403240258002004c22a8e9909aa482c07285bb0b6a002c0da80390c5600fc70083410106410c672401380163b940098e99113209141a080368027002c1f8803f0026056c005900f0155004e0ad8ee5001600fc01b90df019a06b40d58493126a055418d8393011a0512005c00b00260c6c12240138096122c00582eb096612bc000845522ee056c0098221004a06b40aa40258a06))) (q (q (ReplayFast.packedGroup 6 0xac06784a0808702dc015c02b13da26742ec89d50066115c31a867515820c7c199814d03ba28d2015c99d1c721f3401986351c763b74560401381ba000e001833f0072004c127802b001e007c0228ef30b4d00ae19f80390026093c007832d008a000e19f800f00562ef4001401380720cfc00983f122ee2a52009c043001e00ac19f831d0072015c023801f04da01645b580e1002645842664059a08645dc07a841f23c604ac2178171196e354c23981691292172c612404780ae011c19f801f06860cb40c3826500b1018e8f189ca80b3003401c917703da478c12a81711a39015e007833f007245dc02b80e900b2018c1968187211a13fc1454063867e169c00f405980720d0c19f91e900ae007c7029177001e0ca46b28f0f092604ac05187d102e23efa02bd177209a25da023c33f003e0d0c01c8d27156e05940b88d0117ca1ccc6b291e322ee39bc6278db5062630c46db819f08ae0eec20386fc808b08245a640438072006c54391e91401000e0018317003d000e021801f0632260c021801f00ee43ec3e68e3b00063b740ae4003a1f61f3471d87d30ee61d7c13685e51d62154c00f8319012626049908003063a26b4473882901ba494c29782d9214e0dcc8e4841080871c4441c829b0686226201ec0dd00360d6201dc0f9004d00be01d803d1022278440240299dd6047c72a40238c8a0d642b880630021006e19f8039004644c40db8fab22f600a4605801b26be036c4654029a0a63c7c8bd905522620222011c00f005e008c02180290072047c7759023023a2e3472a8cda808700bc014802306920cfc01c826d0622370c5a78b7502d213ac02183e11132135422680451292247c3538d410cde0a3c2d187cc808b17946a0404396ea05a4275807f04a211fc1f0826d062200046a085e11a6201342e28575014900be01c833f005e06541a4800f0d8e01fa017c02300520cfc01c802f001e347c5c6818516de0722017c02f027a00a401c8048805f008c08d915b002e00e4023402988ae008e19f80390052008c01980430321008e19f80290072008c017828308aa010c44c84d5032237fc0224043808600be01780390052015c9999177171a0164074800f0895015e014833f0072015c0c8803280af008c0ed802f00520d2419f80390066065411b80db170602d48bb8211012100be19f803900ae47a40178033046e2e0c397405788aa00e426a83e7008f3e8c5e5404596162e32017c029004600e401780b502fe383a021c02923d2008c1a480390506015c022814b01ae275431c814f00850116014803900460a0c02b828104fa0c6c8f4804513aa016406b88b106122bc450e8c07008d016652a849280af008c07b810d0072050c4ea804989ae2c5a021c283069200e44d7800701ae2e340a5849307860112017c0e9140500a622a8039005213541f38fa30c3e115401484d507ce391c19f88990046275401c83110226064c06d80bb050601146ff8b8d0916035c03786390d76111c6708663131618ec2f5934d143d00a601189d5067e00e4014800f005e2c5c5c684cb01d20c9c1568395089500be0ab8185022611542448c23056604cc9628108805300e40078ea721722dbc5c640238692024c031401ba74206dc9af81c880130044010801b00122d12008c01b097a012402180110046069400a802f0052017400d800d0072051c0bd905504c2268c26f88b1169e013e503805706722772021c023034a006c021804980363a74674864907a6217a021c17b134609aa020c17d06820fd2017c05d028e0d040178ea0805301740a3804f005202f410088b08053035415e4023a10e006e0d68023008607ac27b81a90036002c27d803900ba051c0028db90052387403c8bd10d22361408082cd19e500a602e84f71b720044653812d005213ec70f8e2b097213943dd8e1503d246d4077819d0589008e005801109ee13ec272803900ba051c261804907a60f2c70e80051c56387c6dc8ca71c2a2b3c0fd80228037002c00d4023825a1eea00dc4f71c5613dc01c84fb0022006c6e4922f05d60164020802280b318b470e8006808306b40a383d3188a092c1068268803701041a081a9035a13ec7ad919920f6401438c801b002e01648c483390191010627b804080bb02fc27b81ad0696017425780418022010205fc147017e06bc1729172817f008417284bc812f0074043c67f09ca003c1b680050476354406881391b7207ec098819f0dfa1c9c16f404b862a1f1200ec0e701ca002c02585d7019a3e9c3ea87d30f9a38ec0758087003a2522043d053017d007605c875101da025c24e80930be221c435b83f1010e192400e80f106e64bdc2b990c711da036419c40f1a396107c1fe911106720b04623408781260a544a1850b010e1ee42268849017d021e18e8093051a0c84329891308ba116c04390df025d03b632d865d1dfa252204bc0930ee60f5c341855325ee0dcc04b40eb8f523e9a073c0e701ca02e4005804b12824d1c012895881cf012c07280b907ae002c2eb80cd1f4e29b41bc87d50ea2025e1f9809711d9039600580cd009610e43cf811907d241ec2ee8129232e3e9c44887d309ee1dcc0728a6d06f21c0c47640e5928220a43de9251012e0f62025c0cd009624bc82981d680971974025811907d2171c2ee83870d4a249c3ea87d30a12) (ReplayFast.packedGroup 6 0x9c00b800901be0d2c15e809b00321a845b48052802f008c000804f004e41ec001818d027a046c00b80510135008e8fe804f004e008c350834918a9008e00d868d0075006e01382a10036000c011405d882e00da027c00300020b94013905500360174069802306b2003415e800902f206940d0817b01861a842018261169e2da40658417009d0176013801b24220aac001835880af02f45ab8a56804f000c013405383a616241ea404b837a2e32022c0591cd60b2c6524043811a2e3201fc01301623f2201dc003007900de50b8b7714fd00ce5138b9480632b2c2548a8c80530024014402f8e0a000200ec01d07da33ac2398e12805702dc000402980ba0372005c0910001000e0008329065a000c003831d004a0014055800b00be151a005c74900150096172800106520cb40018007063a024c00280d3004a004c00f81a10022069402b87490d4215c46d491012436154c03681c50fc602643c4923700f500969908311001717042e586a70f9a1d34005812112e1002e10b8ea8800f0cc4000c02b0002002c00383a700560094000401d870e231c86183ec800f001c0154001805600a4000801c805300ac04385cb005e00cc82d82e50aea00a448f894912be1a94227850b14621f4a014c02b010e00bc17285751a6200cc018802b010e172c35287cd1c761f4c172905b006e44f448989191d761c5c05c82c305a200a466840378b960bba019c02f00560b9418d80950182004c0e8824a805f00ac005802b010e172c017895912921a94284844f0fa628c4021891e805f010c0158031010e1794172802f064202bc07d40318056021c1888a8f004d00be01589171226098c047402b805600c4017891f063600ac538801e805f0bac0158031005e003c18b88f90bb2085c71c81210f9a24343a68ea91c7a0c740a68033091a00d626b802c806700c4017800f0056022403b83d1006602cc01f8a828067475420484d080633fd4017806f1df600bc8298033006202e47d58035006e175c7d383d703361f54489894316fa240201bc0b91f5600d417f806f001e129c49488fd0a421184493879300d21f1c29e8060806b033c829891d014e257448584610f1e394416d4031a0a601aa017c035005e00dc0228663006200cc025809d21f6414c01b87d30ee61a0c2ac8fab0075012e01b90530b96244c3fb87f912860a3c18b90f30a9a1f543e987cd00a623b2022c0350062414c01780370066172c78f832f008a02e487d87d70da616b44898121120101164648030806b00c401780330e12414c01b803501723eac2a6803a806b414c01b919311be00ec80d80348077172c4838121123100c6000802f805600bc1d389490cde00c448f828f21f6113c3e9902b207628c44ac895f0b563fac47c81c50b4a24ba018c02b005e0e9c4a48033237a041c87d8761045500be022802f0cea024c0158485123d00be049839b051a19d422a82b3008a00ac722814d009623e2015cb770076025c019902f0d6200ac0178889010500be015902f062200cc01780cd008e24040cc8850805f00ac2cc84d7101d00ae019902f052e19a404986b1073643d40008f61017213742f881c7005e275c3b987df0d9e1a9471c85a111ca23dc01888f30fd2076443d8e5d071200ac4c340978b4e00ee3348033024a1aa43e987cd0ece38ec04b8f0d0d721ad448c85f101721f7448984c1089e0b4401d4097824a00cc26d84dd018a244a022c60d0089001e04b8006810f021c003401d803a001a04ec60d013900fe01f80068107183404140d5894a001a068c60d02e5027e04f8006819f482400340cd8206001a02ac055000d011e0238006801f003c00340c9939e001a039c073000d02fe3068606817b18342144085810a001a05dc3a9000d02d63068dfe8167200400340b18a9e001a054c60d23b502961b08006814727ec00340a1a2d6001a048c59d000d0226982800680fb4b7400340798c1a392a03bcf5d000d01be2fc800680d3177400340678c1a163a030c627000d0166316800680af0d14008869c80ab09bc03e4047801e062a01fc00f1ee900ae098827a800f00ac003803f0662415431c814f0ade2342015c047000e00fc19890550c72053c236802b09ca12f424f8a0f0ade287c78f8deb123201841678068808f001c01f833120aa28f2003c02b008e001c227849f09b6214433380b3038e1d9c23d803b02de1aa43e68e3b05a21ae201dc1c700aa1ee43e6902c800f00fc02c802100ae0c4401d8057062e001c02c802b09ca4ccc18880470c7226ac7268e2722ee272202cc03f00ae1c1418b8a2a80af011c01f80570e0a166c5154057808e00ac35487cd1c7600fc27287050cd2166c76e8007021e3c3435a90ed0be202c450f403b8076000c0c540479366011c558805714961aec18a821725d61f343a684511c79015e382803e808f00fc02387051495011e4d9802b25d61f4c3af822b0f9a1d343ea870f042e0c54175844f0bb2139435d828f00ce40ec71e8acd21da059c9a28fea807f011c01f8b7712c5011e24c803f12c60ddc48d4045a0aa0cac3e586710152115454e8ff50936038c614403f9f56242401f863920aa0cac234891a807f414c01f4043a37a0c6c17282452422004e009835a805700ac021804512360c5c023800b1289011e3be929b12c60c7405040458086)) (q (ReplayFast.packedGroup 5 0x40018021002200140d48008800b0b9400240098006002c00a800900420044003817b034206940be8003001e009404f80710039002600a80070006003c005834b0682002400c801b034a06840bd809f003a005c00382432422073200ec00702f600841e0819913aa000c1ea807300aa007405382ff006e13cc5538a2f13d2174c090401b800e37bc934901d02be03fc0e980c68033055c00040158056005400bc4d7245d005604980070006000412181a50342073c05d80a0800f000400a80170006006400d800718d5006e001801501aa135a00cc34b0012001200ac019002e001c1a58341003600043088ce5002a0b2c5c2401b804600660158019003641ec001800f000e0004042818f13aa016403a81a718c613ac1e98d7f027a0ad4962846d010100668fe801a802f00ac00080192082001c00b8021002200340138da90062007a013c017004700040038015034a31a41a280408037001c5e54019800200640d08003001e001c06480a30196072c5b44019800616f42db800700fa2f2a00bca01000f00ac26b8b5b0002104c010802d22b6065c1a08e4e800b0294350400380560064001800506960d047d58ff522f6001c0d984f11eaa079c00a807e800f000400b800500320d2c0018abd13aa05dc1a08fab1fea00e400a8045262a01fa002c005000e000a002c003002e00147d480aa800b007c001801b0006414c18b800500023c7c9d0891908de285a002c0031e3e001200dca0f0001001600b800320a6275418b80ac8007000c00d80b50002001400b801922f205ec0be8179083e00e405491a3017e034403893bb003a180405582ff03ce21cc50389e2803700040108018800b000c05a84d0800700640008005002a000c01a8196800b00bc000801902f605e400b89d5004e008c01c8021000a33bc710801b1c350016002842700760f1c0194027800200640be80288047000400c817b02f2009c0118339092600ee00e805c804f000400c817d004b06940324023802e2754000801902fa05e4188834b02ee008c01c802107aa011410380571b01008e00b89d5000200640bd896102fa05e40498017009a00e4300802308b60e641b3867d00f2022c033804502ed008e00c800100420e9200dc4731356029a00cc4d7002e275400d80630031006e00b89d5162e005c5b5800101ae003495f8aaf0085006600084130006499200bc027002e192417280230012411200bc01b0126005c33a8652802f005c00c84d70126013c02d4019802e009c1558022802f005c00c804f1795008e012803c8033009c00482e50006000400d86a1002a0af4049869d0a8601fa00bc01b0002) (q (ReplayFast.packedGroup 1 0x401584d71395000e002800100560122000c0010056000c4ea80f90019000e00280070006050400940038056000c002804713aa003c01f804a800b) (ReplayFast.packedGroup 0 0x178005000e000c00091e300124afc8bb8006801300ac26b4001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30818 : (runProg 6 (evenMask 217) (s30818,get4 s30818 0) p30818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4531 := (m.poolC true [38, 49] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6005 := (m.poolC false [5, 39] [48] 0 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h42 h62 h64 h78 h86 h90 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u46 := (R u62 (R u42 (R u14 Z2367 14) 42) 62)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s30818 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4096 u15 15),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),Z5307,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1995,(R (R Z6868 u64 64) u128 128),Z1995,Z1995⟩,⟨(R u117 Z2844 117),(R (R Z7811 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4411,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1216 96),Z5732,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2215,Z7131,Z2215,Z2215⟩,Z3072⟩,⟨⟨(R u65 Z428 65),(R Z4928 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1481,Z6074,Z1481,Z1481⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z7352 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3488⟩,⟨⟨Z737,(R Z5112 u86 86),Z737,Z737⟩,⟨(R Z1762 u106 106),(R (R Z6598 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2700,(R (R Z7622 u64 64) u128 128),Z2700,Z2700⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4154 u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),Z5539,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2032,Z6940,Z2032,Z2032⟩,⟨Z2901,(R (R (R Z7841 u64 64) u111 111) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z281,Z4544,Z281,Z281⟩,⟨(R u90 Z1315 90),Z5799,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u42 Z2244 42),(R (R Z7162 u64 64) u128 128),(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R Z3103 u128 128)⟩,⟨⟨Z546,(R (R Z4991 u15 15) u102 102),Z546,Z546⟩,⟨(R u27 Z1566 27),(R Z6218 u46 46),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2585 u58 58),(R (R Z7433 u64 64) u128 128),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3550⟩,⟨⟨(R u96 Z790 96),(R Z5177 u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1813,(R Z6702 u111 111),Z1813,Z1813⟩,⟨(R u53 Z2725 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4217,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1129,Z5576,Z1129,Z1129⟩,⟨(R Z2077 u102 102),Z7009,(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u121 Z2932 121)⟩,⟨⟨Z334,Z4672,Z334,Z334⟩,⟨(R u90 Z1340 90),Z5849,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R Z2291 u106 106),(R Z7224 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u68 Z586 68),(R Z5023 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1635 96),(R Z6338 u111 111),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2647,Z7468,Z2647,Z2647⟩,Z3639⟩,⟨⟨(R u65 Z851 65),Z5230,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1848 68),(R (R Z6763 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R (R Z7740 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4380,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1176,(R Z5679 u102 102),Z1176,Z1176⟩,⟨(R u42 Z2140 42),Z7053,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z372 68),Z4727,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5974,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R (R Z2423 u15 15) u45 45),Z7259,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3359⟩,⟨⟨(R u14 Z653 14),(R Z5051 u15 15),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u1 Z1666 1),Z6454,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2678,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2678,Z2678⟩,Z3713⟩,⟨⟨(R Z964 u91 91),Z5279,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z6833,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2806,(R (R Z7768 u64 64) u128 128),Z2806,Z2806⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4108 u15 15),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R Z5523 u102 102),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2007,(R (R Z6877 u64 64) u128 128),Z2007,Z2007⟩,⟨(R u117 Z2848 117),(R (R Z7817 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4471 u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1228 96),Z5737,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2224,Z7138,Z2224,Z2224⟩,(R Z3076 u58 58)⟩,⟨⟨(R u42 (R u14 Z447 14) 42),(R Z4933 u15 15),(R u42 (R u14 Z447 14) 42),(R u42 (R u14 Z447 14) 42)⟩,⟨(R Z1496 u125 125),Z6110,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7380 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3496⟩,⟨⟨Z745,(R (R Z5132 u86 86) u102 102),Z745,Z745⟩,⟨Z1771,(R (R Z6649 u64 64) u128 128),Z1771,Z1771⟩,⟨Z2706,(R (R Z7632 u64 64) u128 128),Z2706,Z2706⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4168 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1070 u86 86),Z5554,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2044,(R (R Z6958 u64 64) u128 128),Z2044,Z2044⟩,⟨Z2908,(R (R Z7848 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z315,Z4596,Z315,Z315⟩,⟨(R u90 Z1325 90),Z5807,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u42 Z2254 42),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z4997 u15 15) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1582 96),(R (R Z6290 u64 64) u128 128),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2607,(R Z7449 u46 46),Z2607,Z2607⟩,Z3585⟩,⟨⟨(R u96 Z794 96),(R Z5182 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1817,Z6719,Z1817,Z1817⟩,⟨(R u53 Z2731 53),Z7699,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4230,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1146,Z5581,Z1146,Z1146⟩,⟨Z2081,Z7017,Z2081,Z2081⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z341 4),Z4691,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u27 Z1346 27),Z5856,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R u109 Z2328 109),Z7238,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3317⟩,⟨⟨(R u68 Z592 68),(R Z5028 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1643 96),Z6350,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2660,(R Z7476 u111 111),Z2660,Z2660⟩,Z3651⟩,⟨⟨(R Z885 u26 26),(R Z5252 u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1857 68),(R Z6775 u46 46),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),Z7748,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4396,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1180,(R Z5693 u102 102),Z1180,Z1180⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z7071,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4909 u15 15) u86 86) u102 102),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1439 96),Z5994,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2461,(R Z7275 u111 111),Z2461,Z2461⟩,Z3386⟩,⟨⟨(R u14 Z658 14),(R Z5064 u86 86),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u65 Z1692 65),(R (R Z6490 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2683,Z7578,Z2683,Z2683⟩,Z3721⟩,⟨⟨(R Z969 u91 91),Z5284,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1931,(R Z6844 u46 46),Z1931,Z1931⟩,⟨(R u53 Z2810 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4049 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4119 u15 15),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1015 68),(R Z5528 u102 102),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2016,(R (R Z6883 u64 64) u128 128),Z2016,Z2016⟩,⟨(R Z2880 u64 64),(R Z7824 u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z228,(R Z4510 u102 102),Z228,Z228⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5743,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R Z2236 u111 111),(R (R Z7144 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3092⟩,⟨⟨(R Z515 u15 15),(R Z4968 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1500,(R (R Z6165 u64 64) u128 128),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3534⟩,⟨⟨(R Z754 u111 111),(R Z5145 u86 86),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1790,(R (R Z6670 u64 64) u128 128),Z1790,Z1790⟩,⟨Z2714,(R (R Z7651 u64 64) u128 128),Z2714,Z2714⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4178 u86 86),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,Z5566,Z1088,Z1088⟩,⟨Z2055,Z6986,Z2055,Z2055⟩,(R u57 Z2920 57)⟩,⟨⟨Z322,Z4610,Z322,Z322⟩,⟨(R u90 Z1329 90),Z5813,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2274,Z7191,Z2274,Z2274⟩,Z3211⟩,⟨⟨(R u4 Z563 4),(R Z5003 u15 15),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u96 Z1589 96),Z6306,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2611,Z7455,Z2611,Z2611⟩,Z3593⟩,⟨⟨Z811,(R Z5187 u86 86),Z811,Z811⟩,⟨(R u4 Z1827 4),Z6732,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),(R Z7719 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4242,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1156,(R Z5658 u102 102),Z1156,Z1156⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z7030 u64 64) u128 128),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z351 4),Z4697,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u27 Z1353 27),Z5863,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R Z7247 u64 64) u128 128),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,Z3335⟩,⟨⟨Z637,(R Z5039 u15 15),Z637,Z637⟩,⟨(R u96 Z1653 96),(R (R Z6398 u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2665,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2665,Z2665⟩,Z3675⟩,⟨⟨(R u90 Z905 90),Z5259,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u68 Z1863 68),Z6787,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7756 u111 111),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4402,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1186,(R Z5699 u102 102),Z1186,Z1186⟩,⟨Z2194,(R Z7079 u111 111),Z2194,Z2194⟩,(R u121 Z3026 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z4915 u15 15) u86 86),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1469 u61 61),(R Z6018 u111 111),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7286 u64 64) u128 128),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3425⟩,⟨⟨(R u14 Z666 14),(R Z5072 u86 86),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1706,(R (R Z6530 u64 64) u128 128),Z1706,Z1706⟩,⟨Z2691,Z7588,Z2691,Z2691⟩,Z3729⟩,⟨⟨(R u4 Z978 4),Z5297,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1948 u46 46),Z6850,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2820 53),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4068 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4134 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),Z5535,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2027 u111 111),(R Z6914 u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2892,(R Z7834 u111 111),Z2892,Z2892⟩⟩,⟨⟨Z251,Z4531,Z251,Z251⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5749,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2240 u111 111),(R Z7154 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3099 u128 128)⟩,⟨⟨Z541,(R Z4974 u15 15),Z541,Z541⟩,⟨(R u62 (R u14 Z1520 14) 62),Z6194,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨Z2560,Z7412,Z2560,Z2560⟩,Z3540⟩,⟨⟨Z758,(R Z5162 u86 86),Z758,Z758⟩,⟨Z1802,(R (R Z6685 u64 64) u128 128),Z1802,Z1802⟩,⟨Z2718,(R (R Z7677 u64 64) u128 128),Z2718,Z2718⟩,Z3795⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4198,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1098,Z5571,Z1098,Z1098⟩,⟨Z2064,(R Z6998 u111 111),Z2064,Z2064⟩,(R u57 Z2927 57)⟩,⟨⟨Z329,Z4620,Z329,Z329⟩,⟨(R u90 Z1336 90),Z5843,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2285,(R (R Z7214 u64 64) u128 128),Z2285,Z2285⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u68 Z577 68),(R Z5008 u15 15),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1599,Z6322,Z1599,Z1599⟩,⟨Z2635,Z7461,Z2635,Z2635⟩,Z3613⟩,⟨⟨(R u65 Z840 65),Z5224,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1834 4),(R Z6744 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4252,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1163,(R Z5673 u102 102),Z1163,Z1163⟩,⟨(R u121 Z2125 121),Z7038,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 (R u90 Z2981 90) 121)⟩,⟨⟨(R u68 Z365 68),Z4712,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1394,Z5954,Z1394,Z1394⟩,⟨Z2406,Z7252,Z2406,Z2406⟩,Z3352⟩,⟨⟨(R u109 Z641 109),(R Z5046 u15 15),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R u96 Z1657 96) u128 128),Z6430,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2671,(R (R Z7511 u64 64) u128 128),Z2671,Z2671⟩,Z3692⟩,⟨⟨(R u27 Z935 27),Z5264,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u53 Z1877 53),(R (R Z6805 u64 64) u128 128),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R (R Z7762 u64 64) u128 128),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4406,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1207 u32 32),(R Z5706 u102 102),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2210,(R (R Z7117 u64 64) u128 128),Z2210,Z2210⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4920 u15 15) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1473 u61 61),Z6042,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2495,Z7297,Z2495,Z2495⟩,Z3456⟩,⟨⟨Z732,(R Z5108 u86 86),Z732,Z732⟩,⟨(R u42 Z1729 42),Z6546,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2696,Z7599,Z2696,Z2696⟩,Z3754⟩,⟨⟨(R u4 Z986 4),Z5302,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1982,(R Z6860 u111 111),Z1982,Z1982⟩,⟨(R u117 Z2834 117),(R (R Z7802 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,(R Z4087 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4100 u15 15),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1002 68),Z5309,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1998,(R Z6870 u46 46),Z1998,Z1998⟩,⟨(R u117 Z2845 117),(R (R Z7812 u46 46) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4412,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1217 96),Z5733,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2217,(R Z7133 u46 46),Z2217,Z2217⟩,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4930 u15 15),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1485,Z6078,Z1485,Z1485⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z7361 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3489⟩,⟨⟨Z739,(R Z5114 u86 86),Z739,Z739⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6626 u64 64) u128 128),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2703,(R (R Z7626 u64 64) u128 128),Z2703,Z2703⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4156 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),Z5541,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,(R Z6942 u46 46),Z2033,Z2033⟩,⟨Z2904,(R (R Z7842 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R Z302 u15 15),Z4550,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u90 Z1316 90),Z5801,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u42 Z2245 42),(R (R Z7166 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z548 4),(R (R Z4993 u15 15) u102 102),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1568,(R Z6222 u111 111),Z1568,Z1568⟩,⟨Z2598,Z7435,Z2598,Z2598⟩,Z3575⟩,⟨⟨Z791,(R Z5178 u86 86),Z791,Z791⟩,⟨Z1814,(R (R (R Z6705 u64 64) u111 111) u128 128),Z1814,Z1814⟩,⟨(R u53 Z2726 53),Z7688,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4219,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,Z5577,Z1134,Z1134⟩,⟨(R Z2078 u102 102),Z7010,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z335 4),Z4674,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u27 Z1342 27),Z5851,(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨(R Z2292 u106 106),(R (R Z7226 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R (R Z3260 u111 111) u125 125) u128 128)⟩,⟨⟨(R u68 Z587 68),(R Z5024 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1637 96),Z6342,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2648,(R Z7470 u46 46),Z2648,Z2648⟩,Z3642⟩,⟨⟨Z859,Z5231,Z859,Z859⟩,⟨(R u68 Z1851 68),Z6764,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2751 117),Z7742,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4386,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1177,(R Z5687 u102 102),Z1177,Z1177⟩,⟨(R u42 Z2151 42),Z7058,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u68 Z373 68),Z4728,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 (R u90 Z1432 90) 96),Z5978,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R (R Z2424 u15 15) u45 45),(R (R Z7264 u64 64) u128 128),(R (R Z2424 u15 15) u45 45),(R (R Z2424 u15 15) u45 45)⟩,Z3373⟩,⟨⟨(R u14 Z654 14),(R Z5053 u15 15),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u1 Z1672 1),Z6462,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2679,Z7567,Z2679,Z2679⟩,Z3716⟩,⟨⟨Z966,Z5280,Z966,Z966⟩,⟨(R u117 Z1913 117),(R Z6836 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2807 53),(R (R Z7775 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4111 u15 15),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R Z5525 u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2009,(R (R Z6878 u46 46) u111 111),Z2009,Z2009⟩,⟨Z2857,Z7818,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z214 65),(R Z4498 u102 102),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1231 u86 86),Z5738,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2225,Z7139,Z2225,Z2225⟩,Z3086⟩,⟨⟨(R u42 (R u14 Z453 14) 42),(R Z4934 u15 15),(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,⟨(R Z1497 u125 125),Z6122,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7387 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3521⟩,⟨⟨Z748,(R (R Z5134 u86 86) u102 102),Z748,Z748⟩,⟨Z1782,(R (R Z6650 u64 64) u128 128),Z1782,Z1782⟩,⟨Z2709,Z7641,Z2709,Z2709⟩,Z3782⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4170 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1081,Z5555,Z1081,Z1081⟩,⟨Z2046,(R (R Z6970 u64 64) u128 128),Z2046,Z2046⟩,⟨(R Z2909 u128 128),(R (R (R (R Z7850 u46 46) u64 64) u111 111) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z316,Z4599,Z316,Z316⟩,⟨(R u90 Z1326 90),Z5808,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2259,(R (R Z7172 u64 64) u128 128),Z2259,Z2259⟩,(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z557 4),(R (R Z4998 u15 15) u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1583 96),Z6294,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2608,(R Z7450 u111 111),Z2608,Z2608⟩,Z3586⟩,⟨⟨(R u96 Z803 96),(R Z5183 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1818,Z6722,Z1818,Z1818⟩,⟨(R u53 Z2732 53),(R (R Z7704 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4232,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1151,Z5583,Z1151,Z1151⟩,⟨(R Z2082 u102 102),(R (R Z7021 u64 64) u128 128),(R Z2082 u102 102),(R Z2082 u102 102)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z345 4),Z4692,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u27 Z1347 27),Z5857,(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R u109 Z2330 109),Z7242,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3319⟩,⟨⟨Z595,(R Z5036 u15 15),Z595,Z595⟩,⟨(R u96 Z1644 96),Z6362,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2661,(R (R Z7478 u64 64) u128 128),Z2661,Z2661⟩,Z3670⟩,⟨⟨(R Z888 u26 26),(R Z5254 u102 102),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1859 68),(R (R Z6778 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),Z7749,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4398,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1181,(R Z5695 u102 102),Z1181,Z1181⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z7072,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,(R u57 Z3013 57)⟩,⟨⟨Z384,(R (R Z4910 u15 15) u86 86),Z384,Z384⟩,⟨Z1447,Z6002,Z1447,Z1447⟩,⟨Z2463,(R (R Z7277 u64 64) u128 128),Z2463,Z2463⟩,Z3390⟩,⟨⟨(R u14 Z660 14),(R Z5067 u86 86),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u65 Z1694 65),Z6494,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2684,Z7582,Z2684,Z2684⟩,Z3722⟩,⟨⟨Z970,Z5293,Z970,Z970⟩,⟨Z1937,(R Z6845 u111 111),Z1937,Z1937⟩,⟨(R u53 Z2817 53),(R Z7788 u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R (R Z4052 u15 15) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4120 u15 15),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z5529 u102 102),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2022,(R Z6898 u111 111),Z2022,Z2022⟩,⟨(R Z2881 u64 64),(R (R Z7826 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z237 14),(R Z4512 u102 102),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨(R u57 Z1253 57),Z5744,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2237 u111 111),(R Z7148 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3093⟩,⟨⟨Z526,(R Z4970 u15 15),Z526,Z526⟩,⟨(R u14 Z1508 14),(R (R Z6166 u64 64) u128 128),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3536⟩,⟨⟨(R Z755 u111 111),(R Z5147 u86 86),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1793,(R Z6674 u46 46),Z1793,Z1793⟩,⟨Z2715,(R (R Z7659 u64 64) u128 128),Z2715,Z2715⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4186 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1090,Z5567,Z1090,Z1090⟩,⟨Z2056,(R (R Z6991 u64 64) u128 128),Z2056,Z2056⟩,(R u57 Z2921 57)⟩,⟨⟨Z323,Z4611,Z323,Z323⟩,⟨(R u90 Z1330 90),Z5815,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2275,Z7193,Z2275,Z2275⟩,Z3230⟩,⟨⟨(R u4 Z564 4),(R Z5005 u15 15),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1593,Z6310,Z1593,Z1593⟩,⟨Z2613,(R Z7457 u46 46),Z2613,Z2613⟩,Z3594⟩,⟨⟨(R u1 Z814 1),(R Z5189 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1828 4),Z6733,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),(R Z7720 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4243,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1158,(R Z5659 u102 102),Z1158,Z1158⟩,⟨(R u57 (R u42 Z2093 42) 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,(R (R u121 Z2945 121) u125 125)⟩,⟨⟨(R u4 Z352 4),Z4699,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u27 Z1355 27),Z5865,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7248,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3337⟩,⟨⟨(R u109 Z638 109),(R Z5041 u15 15),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6406,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2666,(R (R (R Z7487 u64 64) u111 111) u128 128),Z2666,Z2666⟩,Z3677⟩,⟨⟨(R Z913 u86 86),Z5261,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1864 68),(R Z6789 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4403,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1195,(R Z5701 u102 102),Z1195,Z1195⟩,⟨Z2196,(R (R Z7081 u64 64) u128 128),Z2196,Z2196⟩,(R u121 Z3027 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4916 u15 15) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1470 u61 61),Z6022,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R (R Z7289 u46 46) u64 64) u128 128),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3427⟩,⟨⟨(R u14 Z669 14),(R (R Z5103 u86 86) u102 102),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1712,Z6534,Z1712,Z1712⟩,⟨Z2693,Z7592,Z2693,Z2693⟩,Z3732⟩,⟨⟨(R u4 Z980 4),Z5298,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1949 u46 46),(R Z6852 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2821 53),(R (R Z7796 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R (R Z4076 u15 15) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4136 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1041 53),Z5536,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2028 u111 111),(R (R Z6916 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z2895,(R (R Z7836 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4536,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5751,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2241 u111 111),(R Z7155 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z543 u91 91),(R Z4975 u15 15),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 (R u90 Z1527 90) 96),Z6206,(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2576,Z7414,Z2576,Z2576⟩,Z3545⟩,⟨⟨(R u14 Z771 14),(R Z5164 u86 86),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1803,(R (R Z6686 u64 64) u128 128),Z1803,Z1803⟩,⟨(R u53 Z2721 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4199,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1100,Z5572,Z1100,Z1100⟩,⟨Z2065,(R (R Z7000 u64 64) u128 128),Z2065,Z2065⟩,(R u57 Z2928 57)⟩,⟨⟨Z330,Z4651,Z330,Z330⟩,⟨(R u90 Z1337 90),Z5844,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2287,Z7217,Z2287,Z2287⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u68 Z580 68),(R Z5009 u15 15),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1605 u91 91),Z6326,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2637,Z7462,Z2637,Z2637⟩,Z3620⟩,⟨⟨(R u65 Z843 65),Z5226,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1836 4),(R Z6745 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4374 u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1165,(R Z5675 u102 102),Z1165,Z1165⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7042,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z2999⟩,⟨⟨(R u68 Z366 68),Z4718,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u27 Z1403 27),Z5958,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2407,(R Z7253 u46 46),Z2407,Z2407⟩,Z3353⟩,⟨⟨(R u109 Z644 109),(R Z5047 u15 15),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6438 u111 111),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2674,(R (R Z7521 u64 64) u128 128),Z2674,Z2674⟩,Z3696⟩,⟨⟨Z944,Z5265,Z944,Z944⟩,⟨(R u53 Z1881 53),Z6816,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2763 53),(R (R Z7763 u46 46) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4407,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1208 u32 32),Z5721,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2212,Z7122,Z2212,Z2212⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z422 65),(R Z4923 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1474,Z6050,Z1474,Z1474⟩,⟨Z2498,(R (R Z7306 u64 64) u128 128),Z2498,Z2498⟩,Z3469⟩,⟨⟨Z733,(R Z5109 u86 86),Z733,Z733⟩,⟨Z1735,Z6550,Z1735,Z1735⟩,⟨Z2697,(R (R Z7604 u64 64) u128 128),Z2697,Z2697⟩,Z3756⟩,⟨⟨(R u4 Z987 4),Z5303,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,(R (R Z6862 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u117 Z2835 117),(R Z7804 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩,(R Z4088 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4103 u15 15),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z5311,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2000,(R Z6871 u111 111),Z2000,Z2000⟩,⟨(R u117 Z2846 117),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z208 65),Z4418,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1218,Z5734,Z1218,Z1218⟩,⟨Z2219,(R Z7134 u111 111),Z2219,Z2219⟩,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4931 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1487,(R (R Z6098 u64 64) u128 128),Z1487,Z1487⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z7366 u46 46),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3491⟩,⟨⟨Z742,(R (R Z5129 u86 86) u102 102),Z742,Z742⟩,⟨(R (R Z1764 u102 102) u106 106),Z6634,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2704,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2704,Z2704⟩,Z3776⟩⟩,⟨⟨⟨Z35,(R Z4164 u86 86),Z35,Z35⟩,⟨(R u117 Z1067 117),Z5552,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2034,(R Z6943 u111 111),Z2034,Z2034⟩,⟨(R Z2906 u128 128),(R (R (R Z7845 u46 46) u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z303 u15 15),Z4552,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u90 Z1317 90),Z5802,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u42 Z2246 42),(R (R Z7167 u46 46) u111 111),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R Z4995 u15 15) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u27 Z1571 27),(R (R Z6230 u64 64) u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2599,(R Z7441 u111 111),Z2599,Z2599⟩,Z3581⟩,⟨⟨(R u96 Z792 96),(R Z5179 u86 86),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1815,(R (R Z6710 u64 64) u128 128),Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z7692,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4220,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,Z5578,Z1135,Z1135⟩,⟨(R Z2079 u102 102),(R Z7013 u111 111),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z339 4),Z4683,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u27 Z1343 27),Z5853,(R u27 Z1343 27),(R u27 Z1343 27)⟩,⟨Z2293,Z7227,Z2293,Z2293⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u68 Z589 68),(R Z5025 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1638 96),(R (R Z6345 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2649,(R Z7471 u111 111),Z2649,Z2649⟩,Z3645⟩,⟨⟨Z864,Z5232,Z864,Z864⟩,⟨(R u68 Z1853 68),Z6767,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7744 u46 46),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4388,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1178,(R Z5690 u102 102),Z1178,Z1178⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z7064 u46 46),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z4904 u15 15) u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5986,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2454,(R (R Z7271 u64 64) u128 128),Z2454,Z2454⟩,Z3382⟩,⟨⟨(R u14 Z655 14),(R Z5055 u15 15),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1680,Z6470,Z1680,Z1680⟩,⟨Z2680,Z7576,Z2680,Z2680⟩,Z3718⟩,⟨⟨(R Z967 u91 91),Z5281,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R (R Z6838 u64 64) u128 128),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2808 53),(R Z7779 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4112 u15 15),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R Z5526 u102 102),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2010,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2010,Z2010⟩,⟨Z2859,(R Z7820 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z218 65),(R Z4502 u102 102),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1235,Z5740,Z1235,Z1235⟩,⟨Z2230,(R Z7141 u46 46),Z2230,Z2230⟩,Z3087⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4936 u15 15),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1498 u125 125),Z6126,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7391 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3527⟩,⟨⟨Z752,(R (R Z5135 u86 86) u102 102),Z752,Z752⟩,⟨Z1787,Z6654,Z1787,Z1787⟩,⟨Z2710,(R (R Z7642 u64 64) u128 128),Z2710,Z2710⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4172 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,Z5556,Z1082,Z1082⟩,⟨Z2052,Z6976,Z2052,Z2052⟩,⟨(R Z2910 u128 128),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z317,Z4600,Z317,Z317⟩,⟨(R u90 Z1327 90),Z5810,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2267,(R (R Z7187 u64 64) u128 128),Z2267,Z2267⟩,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨(R u4 Z560 4),(R (R Z4999 u15 15) u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1587 96),Z6298,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2609,(R (R Z7452 u64 64) u128 128),Z2609,Z2609⟩,Z3589⟩,⟨⟨(R u96 Z804 96),(R Z5184 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1822 4),Z6725,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2735 53),(R (R Z7711 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4234,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1153,Z5585,Z1153,Z1153⟩,⟨Z2083,(R (R Z7026 u64 64) u128 128),Z2083,Z2083⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z346 4),Z4694,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u27 Z1349 27),Z5859,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z7243,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,Z3325⟩,⟨⟨Z599,(R Z5037 u15 15),Z599,Z599⟩,⟨(R u96 Z1646 96),Z6370,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2662,(R (R Z7482 u64 64) u128 128),Z2662,Z2662⟩,Z3671⟩,⟨⟨(R u90 Z892 90),(R Z5255 u102 102),(R u90 Z892 90),(R u90 Z892 90)⟩,⟨(R u68 Z1860 68),Z6781,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2756 53),(R Z7751 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4400,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1182,(R Z5697 u102 102),Z1182,Z1182⟩,⟨Z2189,Z7076,Z2189,Z2189⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z387,(R (R Z4912 u15 15) u86 86),Z387,Z387⟩,⟨Z1450,Z6005,Z1450,Z1450⟩,⟨Z2472,(R Z7280 u111 111),Z2472,Z2472⟩,Z3422⟩,⟨⟨(R u14 Z663 14),(R Z5069 u86 86),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u65 Z1698 65),Z6498,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2689,Z7586,Z2689,Z2689⟩,Z3725⟩,⟨⟨(R u4 Z973 4),Z5294,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1945 u46 46),(R (R Z6847 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2818 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4056 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4122 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R Z5531 u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2024 u111 111),(R (R Z6900 u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2883 u64 64),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z243 14),Z4520,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u57 Z1254 57),Z5746,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2238 u111 111),(R Z7149 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3094⟩,⟨⟨Z532,(R Z4972 u15 15),Z532,Z532⟩,⟨(R u62 Z1509 62),Z6174,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3538⟩,⟨⟨(R Z756 u111 111),(R Z5158 u86 86),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1796,(R Z6678 u111 111),Z1796,Z1796⟩,⟨Z2716,(R (R Z7666 u64 64) u128 128),Z2716,Z2716⟩,Z3793⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4188 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1093,Z5568,Z1093,Z1093⟩,⟨Z2061,Z6994,Z2061,Z2061⟩,(R u57 Z2922 57)⟩,⟨⟨Z327,Z4612,Z327,Z327⟩,⟨(R u90 Z1334 90),Z5838,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2276,Z7196,Z2276,Z2276⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u4 Z566 4),(R Z5006 u15 15),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1594,Z6314,Z1594,Z1594⟩,⟨Z2623,(R Z7458 u111 111),Z2623,Z2623⟩,Z3595⟩,⟨⟨(R u1 Z817 1),(R Z5191 u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1831 4),Z6738,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4244,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1160,(R Z5660 u102 102),Z1160,Z1160⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z353 4),Z4708,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u27 Z1358 27),Z5867,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z7250,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,Z3341⟩,⟨⟨Z639,(R Z5042 u15 15),Z639,Z639⟩,⟨(R (R u96 Z1655 96) u128 128),Z6410,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2667,(R (R Z7488 u64 64) u128 128),Z2667,Z2667⟩,Z3684⟩,⟨⟨Z917,Z5262,Z917,Z917⟩,⟨Z1871,(R Z6790 u111 111),Z1871,Z1871⟩,⟨(R u53 Z2760 53),(R Z7759 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4404,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1198,(R Z5702 u102 102),Z1198,Z1198⟩,⟨Z2198,(R (R Z7094 u64 64) u128 128),Z2198,Z2198⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4917 u15 15) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u61 61),(R (R Z6025 u64 64) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2491,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2491,Z2491⟩,Z3428⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z5104 u86 86),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u42 Z1717 42),Z6538,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2694,(R Z7594 u111 111),Z2694,Z2694⟩,Z3750⟩,⟨⟨(R u4 Z982 4),Z5299,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1950 u46 46),(R Z6853 u111 111),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2822 53),Z7797,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4080 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4142 u86 86) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,Z5537,Z1044,Z1044⟩,⟨(R Z2029 u111 111),(R (R Z6931 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2897,(R (R Z7837 u46 46) u111 111),Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),Z4540,(R (R (R Z279 u78 78) u86 86) u102 102),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R u121 Z1279 121),Z5797,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2242,(R (R Z7157 u64 64) u128 128),Z2242,Z2242⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z544 u91 91),(R Z4976 u15 15),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1553,Z6210,Z1553,Z1553⟩,⟨(R Z2581 u58 58),(R (R Z7422 u64 64) u128 128),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3547⟩,⟨⟨(R u14 Z773 14),(R Z5174 u86 86),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1805,(R (R (R Z6697 u46 46) u64 64) u128 128),Z1805,Z1805⟩,⟨(R u53 Z2722 53),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4200,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,Z5573,Z1101,Z1101⟩,⟨Z2073,(R Z7006 u111 111),Z2073,Z2073⟩,(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z332,Z4656,Z332,Z332⟩,⟨(R u90 Z1338 90),Z5846,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R Z2289 u106 106),Z7220,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u68 Z581 68),(R Z5011 u15 15),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1633 96),Z6330,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2639,(R Z7465 u111 111),Z2639,Z2639⟩,Z3621⟩,⟨⟨(R u65 Z845 65),Z5228,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1837 4),(R (R Z6747 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R (R Z7732 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4376 u102 102),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1169,(R Z5676 u102 102),Z1169,Z1169⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7049 u46 46),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u68 Z367 68),Z4720,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u27 Z1404 27),Z5962,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,(R Z7254 u111 111),Z2409,Z2409⟩,Z3355⟩,⟨⟨(R u109 Z645 109),(R Z5048 u15 15),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1659,Z6442,Z1659,Z1659⟩,⟨Z2675,(R (R Z7530 u64 64) u128 128),Z2675,Z2675⟩,Z3707⟩,⟨⟨Z947,Z5267,Z947,Z947⟩,⟨(R Z1893 u45 45),Z6823,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u117 Z2780 117),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z193 1),Z4408,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u96 Z1213 96),Z5722,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2213,(R Z7125 u111 111),Z2213,Z2213⟩,(R Z3050 u91 91)⟩,⟨⟨(R u65 Z424 65),(R (R Z4925 u15 15) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,Z6054,Z1476,Z1476⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z7331 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3471⟩,⟨⟨Z734,(R Z5110 u86 86),Z734,Z734⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z6566 u64 64) u128 128),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2698,(R (R Z7617 u64 64) u128 128),Z2698,Z2698⟩,Z3758⟩,⟨⟨(R u4 Z989 4),Z5304,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1986,(R Z6865 u46 46),Z1986,Z1986⟩,⟨(R u117 Z2836 117),(R Z7805 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4093 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4104 u15 15),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R Z5521 u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2004,(R (R Z6873 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u117 Z2847 117),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4420,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1226 96),Z5735,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2223,(R (R Z7136 u64 64) u128 128),Z2223,Z2223⟩,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z440,(R Z4932 u15 15),Z440,Z440⟩,⟨(R Z1495 u125 125),Z6106,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2506 u128 128),(R (R Z7369 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3495⟩,⟨⟨Z743,(R (R Z5131 u86 86) u102 102),Z743,Z743⟩,⟨Z1765,(R Z6642 u111 111),Z1765,Z1765⟩,⟨Z2705,(R (R (R Z7631 u64 64) u111 111) u128 128),Z2705,Z2705⟩,Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4166 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),Z5553,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2038,(R (R Z6945 u64 64) u128 128),Z2038,Z2038⟩,⟨(R Z2907 u128 128),(R (R (R Z7847 u64 64) u111 111) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z310,Z4595,Z310,Z310⟩,⟨(R u90 Z1319 90),Z5806,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2248,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2248,Z2248⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z4996 u15 15) u102 102),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1581 96),Z6234,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2602,(R (R Z7443 u64 64) u128 128),Z2602,Z2602⟩,Z3583⟩,⟨⟨Z793,(R Z5180 u86 86),Z793,Z793⟩,⟨Z1816,Z6716,Z1816,Z1816⟩,⟨(R u53 Z2729 53),(R (R Z7696 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4228,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1137,Z5580,Z1137,Z1137⟩,⟨(R Z2080 u102 102),(R (R Z7015 u64 64) u128 128),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z340 4),Z4690,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u27 Z1344 27),Z5854,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R Z2294 u106 106),(R (R Z7237 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨(R u68 Z590 68),(R Z5026 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1640 96),(R (R Z6346 u64 64) u128 128),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2659,(R (R Z7473 u64 64) u128 128),Z2659,Z2659⟩,Z3647⟩,⟨⟨Z877,Z5234,Z877,Z877⟩,⟨(R u68 Z1854 68),Z6769,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2753,(R (R Z7747 u64 64) u128 128),Z2753,Z2753⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4394,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1179,(R Z5692 u102 102),Z1179,Z1179⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R Z7067 u64 64) u128 128),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z4907 u15 15) u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1438 96),Z5990,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2459,Z7272,Z2459,Z2459⟩,Z3385⟩,⟨⟨(R u14 Z657 14),(R Z5059 u86 86),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1689 65),Z6474,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2681,(R (R Z7577 u64 64) u128 128),Z2681,Z2681⟩,Z3719⟩,⟨⟨(R Z968 u91 91),Z5282,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z6840,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2809 53),(R Z7784 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4118 u15 15),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1013 68),(R Z5527 u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2013,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2013,Z2013⟩,⟨Z2878,(R (R Z7822 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z219 65),(R Z4504 u102 102),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5742,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2235,(R Z7142 u111 111),Z2235,Z2235⟩,Z3088⟩,⟨⟨Z493,(R (R Z4967 u15 15) u102 102),Z493,Z493⟩,⟨(R Z1499 u125 125),(R Z6158 u111 111),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7392 u46 46) u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3531⟩,⟨⟨(R Z753 u111 111),(R (R Z5137 u86 86) u102 102),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1789,(R Z6662 u111 111),Z1789,Z1789⟩,⟨Z2713,(R Z7649 u111 111),Z2713,Z2713⟩,Z3786⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4174 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,Z5558,Z1087,Z1087⟩,⟨Z2053,(R (R Z6981 u64 64) u128 128),Z2053,Z2053⟩,⟨(R Z2911 u128 128),(R (R (R Z7852 u64 64) u111 111) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z321,Z4604,Z321,Z321⟩,⟨(R u90 Z1328 90),Z5811,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2273,Z7189,Z2273,Z2273⟩,(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u4 Z561 4),(R (R Z5001 u15 15) u102 102),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1588 96),Z6302,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2610,Z7454,Z2610,Z2610⟩,Z3591⟩,⟨⟨(R Z806 u78 78),(R Z5186 u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u4 Z1825 4),(R Z6728 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7715 u111 111),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4238,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1155,(R Z5654 u102 102),Z1155,Z1155⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z7028 u111 111),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z347 4),Z4696,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u27 Z1352 27),Z5861,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z7246,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,Z3331⟩,⟨⟨(R u14 Z607 14),(R Z5038 u15 15),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨(R u96 Z1649 96),Z6394,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2663,(R (R Z7483 u46 46) u111 111),Z2663,Z2663⟩,Z3674⟩,⟨⟨(R u90 Z899 90),(R Z5257 u102 102),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1862 68),Z6783,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2757 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4401,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1183,(R Z5698 u102 102),Z1183,Z1183⟩,⟨Z2191,(R Z7078 u46 46),Z2191,Z2191⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4914 u15 15) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1458,Z6006,Z1458,Z1458⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7282 u64 64) u128 128),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3424⟩,⟨⟨(R u14 Z664 14),(R Z5070 u86 86),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u65 Z1700 65),Z6514,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2690,(R (R Z7587 u64 64) u128 128),Z2690,Z2690⟩,Z3727⟩,⟨⟨(R u4 Z976 4),Z5295,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1946 u46 46),Z6849,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2819 53),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4066 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4124 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),Z5533,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2025 u111 111),Z6910,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2891,(R (R (R Z7831 u64 64) u111 111) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u14 Z248 14),Z4528,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5747,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2239,(R (R Z7151 u64 64) u128 128),Z2239,Z2239⟩,Z3098⟩,⟨⟨(R Z540 u91 91),(R Z4973 u15 15),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z6190,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7410 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3539⟩,⟨⟨(R Z757 u111 111),(R Z5161 u86 86),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1799,Z6682,Z1799,Z1799⟩,⟨Z2717,(R (R Z7672 u64 64) u128 128),Z2717,Z2717⟩,Z3794⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4197,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1097,Z5569,Z1097,Z1097⟩,⟨Z2062,Z6995,Z2062,Z2062⟩,(R u57 Z2926 57)⟩,⟨⟨Z328,Z4618,Z328,Z328⟩,⟨(R u90 Z1335 90),Z5842,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2278,(R (R Z7201 u64 64) u128 128),Z2278,Z2278⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u68 Z574 68),(R Z5007 u15 15),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1595,Z6318,Z1595,Z1595⟩,⟨Z2634,(R (R Z7460 u64 64) u128 128),Z2634,Z2634⟩,Z3596⟩,⟨⟨(R u1 Z819 1),(R Z5223 u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1833 4),Z6742,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R (R Z7726 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4250,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1161,(R Z5662 u102 102),Z1161,Z1161⟩,⟨(R u121 Z2123 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨(R u68 Z361 68),Z4710,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u27 Z1363 27),Z5870,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),Z7251,(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126),(R (R (R (R Z2400 u78 78) u102 102) u106 106) u126 126)⟩,Z3351⟩,⟨⟨(R u109 Z640 109),(R Z5044 u15 15),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R (R u96 Z1656 96) u128 128),Z6422,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2668,Z7499,Z2668,Z2668⟩,Z3691⟩,⟨⟨(R u27 Z932 27),Z5263,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R u53 Z1874 53),(R (R Z6792 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u62 (R u53 Z2761 53) 62),(R Z7760 u111 111),(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4405,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1203 u32 32),(R Z5704 u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2207,(R (R Z7106 u64 64) u128 128),Z2207,Z2207⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4918 u15 15) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u61 61),(R (R Z6026 u64 64) u128 128),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2493,(R (R Z7292 u64 64) u128 128),Z2493,Z2493⟩,Z3430⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z5106 u86 86),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u42 Z1723 42),Z6542,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2695,(R (R Z7596 u64 64) u128 128),Z2695,Z2695⟩,Z3753⟩,⟨⟨(R u4 Z984 4),Z5300,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,(R (R Z6855 u64 64) u128 128),Z1977,Z1977⟩,⟨(R u117 Z2833 117),(R Z7800 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4085 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4148 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),Z5538,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z6934,Z2030,Z2030⟩,⟨Z2898,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z4543,(R (R (R Z280 u78 78) u86 86) u102 102),(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨(R u121 Z1280 121),Z5798,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2243 42),(R Z7160 u111 111),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3102⟩,⟨⟨(R Z545 u91 91),(R Z4978 u15 15),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u27 Z1564 27),Z6214,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2582 u58 58),Z7428,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3548⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5175 u86 86),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1808,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1808,Z1808⟩,⟨(R u53 Z2724 53),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4206 u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1102,Z5574,Z1102,Z1102⟩,⟨Z2076,(R (R Z7008 u64 64) u128 128),Z2076,Z2076⟩,(R u121 Z2930 121)⟩,⟨⟨Z333,Z4663,Z333,Z333⟩,⟨(R u90 Z1339 90),Z5847,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2290 u106 106),Z7221,(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R (R (R Z3258 u111 111) u125 125) u128 128)⟩,⟨⟨(R u68 Z583 68),(R Z5022 u15 15),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1634 96),(R Z6334 u46 46),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2645,(R (R Z7467 u64 64) u128 128),Z2645,Z2645⟩,Z3633⟩,⟨⟨(R u65 Z849 65),Z5229,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1838 4),(R Z6760 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z7737 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4378,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1174,(R Z5677 u102 102),Z1174,Z1174⟩,⟨(R u42 Z2138 42),(R (R Z7052 u64 64) u128 128),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z371 68),Z4726,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5966,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2418,(R (R Z7256 u64 64) u128 128),Z2418,Z2418⟩,Z3357⟩,⟨⟨(R Z646 u78 78),(R Z5050 u15 15),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1663 1),(R (R Z6446 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2677,(R Z7553 u46 46),Z2677,Z2677⟩,Z3710⟩,⟨⟨Z956,Z5278,Z956,Z956⟩,⟨(R u117 Z1909 117),(R (R Z6828 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z7767 u64 64) u111 111) u128 128),(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4410,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1215,Z5724,Z1215,Z1215⟩,⟨Z2214,(R (R Z7127 u64 64) u128 128),Z2214,Z2214⟩,Z3052⟩,⟨⟨(R u65 Z427 65),(R Z4926 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1479,Z6062,Z1479,Z1479⟩,⟨(R Z2502 u111 111),(R (R Z7342 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3472⟩,⟨⟨Z736,(R Z5111 u86 86),Z736,Z736⟩,⟨(R Z1761 u102 102),Z6594,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2699,(R Z7620 u111 111),Z2699,Z2699⟩,Z3759⟩,⟨⟨(R u4 Z990 4),Z5306,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1990,(R Z6866 u111 111),Z1990,Z1990⟩,⟨(R u117 Z2843 117),(R (R Z7807 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4095 u15 15)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30818 ok30818)
