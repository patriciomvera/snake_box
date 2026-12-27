import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s21833 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 95665028186156) (lf 90119) (lf 90119)) (node (lf 90673421238059478307602444) (lf 9371972927815693402198) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 972895731106496662) (lf 8560081966206000955414) (lf 972895731106496662) (lf 972895731106496662)) (lf 3309863)) (node (node (lf 81604190059559036492267526) (lf 95665028235310) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 94905178124558541550665754) (lf 124804905271322) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076771388835266596) (lf 7305703374689027883040) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375473)) (node (node (lf 120409073901723) (lf 112157702848564) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 1044959920737026108) (lf 1597507) (lf 1597507)) (node (lf 8523735143) (lf 1153018272770555942) (lf 8523735143) (lf 8523735143)) (lf 139646432870405)) (node (node (lf 88255274378863047984037892) (lf 918836586081779770) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140421) (lf 6493929531958414721038) (lf 51132727140421) (lf 51132727140421)) (node (lf 2072827) (lf 1153025970828460092) (lf 2072827) (lf 2072827)) (lf 9297942726354516951070))) (node (node (node (lf 1105927) (lf 113254932594732) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 9372081021903331885156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 137453651968154) (lf 891795195766030358) (lf 137453651968154) (lf 137453651968154)) (lf 3473719)) (node (node (lf 1140973581) (lf 8043618181331607306286) (lf 1140973581) (lf 1140973581)) (node (lf 33539064504365) (lf 1022418281489170468) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454243913) (lf 7969840204539308245024) (lf 62129454243913) (lf 62129454243913)) (lf 3416479)) (node (node (lf 2214846491) (lf 1144039658134208564) (lf 2214846491) (lf 2214846491)) (node (lf 56630687948871) (lf 1044959922616074328) (lf 56630687948871) (lf 56630687948871)) (node (lf 13577312604388730732592) (lf 1153022671488221232) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 963882476215304197)) (node (node (lf 783718705347707014) (lf 9298140900131284402234) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1695823) (lf 8560009904213916385294) (lf 1695823) (lf 1695823)) (node (lf 1153061709118619886) (lf 1153035866970128452) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 1026907583170396190))) (node (node (node (lf 598057) (lf 981896874993221676) (lf 598057) (lf 598057)) (node (lf 11879645328) (lf 1022424876948422668) (lf 11879645328) (lf 11879645328)) (node (lf 1040415) (lf 7231916395095520575514) (lf 1040415) (lf 1040415)) (lf 3195205)) (node (node (lf 14026940557) (lf 8043744282121173909550) (lf 14026940557) (lf 14026940557)) (node (lf 8523341879) (lf 1044959919260631078) (lf 8523341879) (lf 8523341879)) (node (lf 614443) (lf 7969930276531855818784) (lf 614443) (lf 614443)) (lf 86870479208478)) (node (node (lf 88521357615255) (lf 981896874993221686) (lf 88521357615255) (lf 88521357615255)) (node (lf 5436416069) (lf 6493974566855176880140) (lf 5436416069) (lf 5436416069)) (node (lf 1728691) (lf 8560172052492199690288) (lf 1728691) (lf 1728691)) (lf 1144031962157006934)) (node (node (lf 11342766245) (lf 9371909871923351961676) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 855762000700489742) (lf 1712209) (lf 1712209)) (lf 3227913) (lf 9298077834343338311710))) (node (node (node (lf 9597722763) (lf 119854284357676) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930775) (lf 1022435872199081998) (lf 34638441930775) (lf 34638441930775)) (node (lf 6241853521) (lf 7305649331493499338784) (lf 6241853521) (lf 6241853521)) (lf 3514795)) (node (node (lf 3825475609) (lf 119852807667764) (lf 3825475609) (lf 3825475609)) (node (lf 139650796044446) (lf 1022431476971077688) (lf 139650796044446) (lf 139650796044446)) (node (lf 7584194637) (lf 1153018272636338212) (lf 7584194637) (lf 7584194637)) (lf 9060614188)) (node (node (lf 2214846489) (lf 119854284357686) (lf 2214846489) (lf 2214846489)) (node (lf 1663051) (lf 7231916387398939181068) (lf 1663051) (lf 1663051)) (node (lf 16577781975) (lf 7674692312553558081592) (lf 16577781975) (lf 16577781975)) (lf 837756396002181150)) (node (node (lf 3959808043) (lf 9371909873022863589454) (lf 3959808043) (lf 3959808043)) (node (lf 1761491) (lf 7231844335302459260950) (lf 1761491) (lf 1761491)) (lf 3211543) (lf 9371972897029367824414)))) (node (node (node (node (lf 548899) (lf 102258474123308) (lf 548899) (lf 548899)) (node (lf 26941189316623) (lf 1026940569324912730) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108003719927611542) (lf 7674674279463350894614) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3522861)) (node (node (lf 81605370723245044522893318) (lf 918829986595913774) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 105016045559963) (lf 1022418281220735008) (lf 105016045559963) (lf 105016045559963)) (node (lf 1062975421309026468) (lf 8560081971703559094304) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3482023)) (node (node (lf 12684894363) (lf 113257214492724) (lf 12684894363) (lf 12684894363)) (node (lf 14161600707) (lf 124807723843652) (lf 14161600707) (lf 14161600707)) (node (lf 8523735087) (lf 7010609516003201613862) (lf 8523735087) (lf 8523735087)) (lf 119855827861558)) (node (node (lf 125355601207458) (lf 8043708259921224646714) (lf 125355601207458) (lf 125355601207458)) (node (lf 100344827939109294114947140) (lf 675618015605342222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2072701) (lf 7969930291925018607676) (lf 2072701) (lf 2072701)) (lf 927828389891833886))) (node (node (node (lf 581639) (lf 7516635180) (lf 581639) (lf 581639)) (node (lf 8781505959233624260750) (lf 1144052852273938544) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8389369947) (lf 972859989058846742) (lf 8389369947) (lf 8389369947)) (lf 3359035)) (node (node (lf 2214731789) (lf 9371783754641110941742) (lf 2214731789) (lf 2214731789)) (node (lf 8389107765) (lf 1022425978070679588) (lf 8389107765) (lf 8389107765)) (node (lf 13282160193960214593576) (lf 7231979448788838760480) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3359103)) (node (node (lf 2214846479) (lf 139646433361972) (lf 2214846479) (lf 2214846479)) (node (lf 118211393167559) (lf 140753059471464) (lf 118211393167559) (lf 118211393167559)) (node (lf 974947) (lf 7969840213335401267248) (lf 974947) (lf 974947)) (lf 1135019264605519877)) (node (node (lf 1035923583015338118) (lf 1035930176393625658) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465167) (lf 6936768483318561112078) (lf 5436465167) (lf 5436465167)) (node (lf 1148555360443678910) (lf 972886377337913414) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 1144001175226859550))) (node (node (node (lf 1646727) (lf 1144026463994478636) (lf 1646727) (lf 1646727)) (node (lf 3959873587) (lf 124803965747212) (lf 3959873587) (lf 3959873587)) (node (lf 8523571279) (lf 7231952423892539605018) (lf 8523571279) (lf 8523571279)) (lf 3162439)) (node (node (lf 1812127763) (lf 9298140893534214635566) (lf 1812127763) (lf 1812127763)) (node (lf 34638576148527) (lf 1022420481317765168) (lf 34638576148527) (lf 34638576148527)) (node (lf 1941707) (lf 972865486616985632) (lf 1941707) (lf 1941707)) (lf 95666571690028)) (node (node (lf 105014166282391) (lf 981897974504865846) (lf 105014166282391) (lf 105014166282391)) (node (lf 7047094345) (lf 7231844329804901122060) (lf 7047094345) (lf 7047094345)) (node (lf 7852564533) (lf 1153030368069730352) (lf 7852564533) (lf 7852564533)) (lf 1144034161180262490)) (node (node (lf 11879653541) (lf 8486529206778466173004) (lf 11879653541) (lf 11879653541)) (node (lf 7583965261) (lf 936826793993306126) (lf 7583965261) (lf 7583965261)) (lf 3178765) (lf 927828392173748254))) (node (node (node (lf 10403045515) (lf 1135032458745249836) (lf 10403045515) (lf 10403045515)) (node (lf 93696104730989123407855638) (lf 1022405086409916438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 827491) (lf 6494001599448057430048) (lf 827491) (lf 827491)) (lf 3408231)) (node (node (lf 50031738740763) (lf 918836583665713204) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228358177) (lf 140752723574840) (lf 4228358177) (lf 4228358177)) (node (lf 8389501005) (lf 828752497564123172) (lf 8389501005) (lf 8389501005)) (lf 95666572230702)) (node (node (lf 270353) (lf 125351842578486) (lf 270353) (lf 270353)) (node (lf 6107553867) (lf 8560081960708442816524) (lf 6107553867) (lf 6107553867)) (node (lf 17248886969) (lf 1153025970560024632) (lf 17248886969) (lf 17248886969)) (lf 981871586225520670)) (node (node (lf 11745452171) (lf 9298185947122674466894) (lf 11745452171) (lf 11745452171)) (node (lf 14698569923) (lf 8560009908611962896406) (lf 14698569923) (lf 14698569923)) (lf 3326231) (lf 1134993975838375966)))) (node (node (node (node (lf 1597575) (lf 119852807651372) (lf 1597575) (lf 1597575)) (node (lf 91277957880799342247591950) (lf 9298194960918998990938) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14564384969) (lf 7010609507207108591638) (lf 14564384969) (lf 14564384969)) (lf 3522863)) (node (node (lf 113811198697611) (lf 1026916379263418414) (lf 113811198697611) (lf 113811198697611)) (node (lf 9224227824150620029082) (lf 1022425977802244128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108203214782563297027211302) (lf 7231952427191074488352) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3424627)) (node (node (lf 1548449) (lf 1135024762163740724) (lf 1548449) (lf 1548449)) (node (lf 11953940559313576148996) (lf 124807858061382) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911023) (lf 1153035864956862502) (lf 16040911023) (lf 16040911023)) (lf 927843786880041018)) (node (node (lf 30239724216359) (lf 9298086856935755857978) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912724033677) (lf 6051252710184853962766) (lf 114912724033677) (lf 114912724033677)) (node (lf 14020088513050138345532) (lf 972880879779774524) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 86868935213086))) (node (node (node (lf 1630343) (lf 963872580610506796) (lf 1630343) (lf 1630343)) (node (lf 7583703087) (lf 1022405085738827788) (lf 7583703087) (lf 7583703087)) (node (lf 745551) (lf 6493974574551758274586) (lf 745551) (lf 745551)) (lf 3522875)) (node (node (lf 5436088337) (lf 918829989012013102) (lf 5436088337) (lf 5436088337)) (node (lf 16912982202) (lf 140752723410980) (lf 16912982202) (lf 16912982202)) (node (lf 15638241449) (lf 8560145022098342395936) (lf 15638241449) (lf 15638241449)) (lf 3473791)) (node (node (lf 2080595991) (lf 963872580610506806) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 7674485122781442850828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 7674701315354766327856) (lf 679987) (lf 679987)) (lf 981897974504865797)) (node (node (lf 3825541159) (lf 1144016568390123578) (lf 3825541159) (lf 3825541159)) (node (lf 114912858267791) (lf 8560081961807954444302) (lf 114912858267791) (lf 114912858267791)) (node (lf 3195139) (lf 1153049061915164752) (lf 3195139) (lf 3195139)) (lf 8043618172535514284062))) (node (node (node (lf 109962438246534) (lf 1135020364117164076) (lf 109962438246534) (lf 109962438246534)) (node (lf 12483715234) (lf 1022405085873045518) (lf 12483715234) (lf 12483715234)) (node (lf 8523538463) (lf 1153024869035114522) (lf 8523538463) (lf 8523538463)) (lf 3293511)) (node (node (lf 84023517438318590189256710) (lf 9298185929530488422446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823216705583) (lf 1022435874480783408) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958059) (lf 1153049058693939232) (lf 1958059) (lf 1958059)) (lf 102263641554988)) (node (node (lf 105014032031887) (lf 1135020364117164086) (lf 105014032031887) (lf 105014032031887)) (node (lf 14564270279) (lf 8560009903114404757516) (lf 14564270279) (lf 14564270279)) (node (lf 7986798679) (lf 1153035865627951152) (lf 7986798679) (lf 7986798679)) (lf 1135033558995271782)) (node (node (lf 15637815465) (lf 9298194953222417596492) (lf 15637815465) (lf 15637815465)) (node (lf 941365585509941392) (lf 6493947550754970746902) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293453) (lf 963857189192777758))) (node (node (node (lf 9887652990688889487364) (lf 138546787516460) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3825655849) (lf 1022420479572934678) (lf 3825655849) (lf 3825655849)) (node (lf 1876195) (lf 7674593220167616217120) (lf 1876195) (lf 1876195)) (lf 3178857)) (node (node (lf 10404369013426501148682) (lf 1026922976333217844) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094107697) (lf 1022424880169648188) (lf 4094107697) (lf 4094107697)) (node (lf 15906676941) (lf 1153024869706203172) (lf 15906676941) (lf 15906676941)) (lf 9060139060)) (node (node (lf 11208532131) (lf 138546787516470) (lf 11208532131) (lf 11208532131)) (node (lf 13758980235) (lf 7674674273965792755724) (lf 13758980235) (lf 13758980235)) (node (lf 140753999036600) (lf 8560181064089500958776) (lf 140753999036600) (lf 140753999036600)) (lf 1144001175226777630)) (node (node (lf 33538393350181) (lf 1135020364117442638) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 6936723451720333836310) (lf 1761367) (lf 1761367)) (lf 3277083) (lf 95661135872044)))) (node (node (node (node (lf 106663500660870) (lf 138546787024940) (lf 106663500660870) (lf 106663500660870)) (node (lf 97318524477583) (lf 9372081016405773746266) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241869851) (lf 855766398747000854) (lf 6241869851) (lf 6241869851)) (lf 3473717)) (node (node (lf 7600842263877932630150) (lf 1144009971319881774) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1548349) (lf 1044959918857977888) (lf 1548349) (lf 1548349)) (node (lf 9076843046387410583718) (lf 1153022670414479392) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3187075)) (node (node (lf 1302559) (lf 1135026961187029044) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 124808529150032) (lf 15369543875) (lf 15369543875)) (node (lf 62129454063665) (lf 7231952435987167510576) (lf 62129454063665) (lf 62129454063665)) (lf 102263641997370)) (node (node (lf 88859811084653856798556166) (lf 9298122885732774887482) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8707800064226900869260) (lf 6936696425724523053070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139105000063164) (lf 891817185998585918) (lf 139105000063164) (lf 139105000063164)) (lf 918821190502891550))) (node (node (node (lf 204817) (lf 1135009369000722476) (lf 204817) (lf 204817)) (node (lf 97318457376912) (lf 1022418279878557708) (lf 97318457376912) (lf 97318457376912)) (node (lf 1040471) (lf 7674566195271317061658) (lf 1040471) (lf 1040471)) (lf 3473729)) (node (node (lf 11879456911) (lf 8043708253324154880046) (lf 11879456911) (lf 11879456911)) (node (lf 4228341791) (lf 1022420480646676518) (lf 4228341791) (lf 4228341791)) (node (lf 893003) (lf 882793494069411872) (lf 893003) (lf 893003)) (lf 927828393717252126)) (node (node (lf 34636696838159) (lf 1135009369000722486) (lf 34636696838159) (lf 34636696838159)) (node (lf 4899528773) (lf 6789077436038792790028) (lf 4899528773) (lf 4899528773)) (node (lf 2023603) (lf 1153025970023153712) (lf 2023603) (lf 2023603)) (lf 1135020364855738446)) (node (node (lf 7046766629) (lf 9298086866831360507980) (lf 7046766629) (lf 7046766629)) (node (lf 8781587041621250719886) (lf 8560117990604973473806) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3547567) (lf 9371783745845017919518))) (node (node (node (lf 2885787659) (lf 117655261069356) (lf 2885787659) (lf 2885787659)) (node (lf 93091568025198314593337380) (lf 1022418280012775438) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 761889) (lf 6789140497428692369440) (lf 761889) (lf 761889)) (lf 3490125)) (node (node (lf 117658348609670) (lf 102258474139700) (lf 117658348609670) (lf 117658348609670)) (node (lf 140200551866527) (lf 846777891659677752) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224444023323630321834) (lf 7231916400593078714404) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 125351036813317)) (node (node (lf 855771900802187406) (lf 1135024762163740726) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15638012101) (lf 7674584201973245181964) (lf 15638012101) (lf 15638012101)) (node (lf 2023655) (lf 140749300269104) (lf 2023655) (lf 2023655)) (lf 1144052852877934716)) (node (node (lf 3154485291) (lf 8043744299713359953998) (lf 3154485291) (lf 3154485291)) (node (lf 114912656949392) (lf 6493974572352735019030) (lf 114912656949392) (lf 114912656949392)) (lf 3244303) (lf 9298140884738121613342))) (node (node (node (lf 13758472331) (lf 837765192095268910) (lf 13758472331) (lf 13758472331)) (node (lf 1515688) (lf 1022405086678351898) (lf 1515688) (lf 1515688)) (node (lf 1876069) (lf 6789194540624220913696) (lf 1876069) (lf 1876069)) (lf 3359083)) (node (node (lf 12550627467) (lf 927853678659469364) (lf 12550627467) (lf 12550627467)) (node (lf 1441185969646010416) (lf 972880880249536572) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 7584211047) (lf 1153035864822644772) (lf 7584211047) (lf 7584211047)) (lf 112159246352436)) (node (node (lf 12013887651) (lf 7896125300132025040954) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 1153029266142167052) (lf 14698504387) (lf 14698504387)) (node (lf 1024123) (lf 1153035866164822072) (lf 1024123) (lf 1024123)) (lf 7527055295275178770462)) (node (node (lf 90671650296583557193433100) (lf 981902374027870294) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839052823) (lf 7010555464011580047382) (lf 5839052823) (lf 5839052823)) (lf 3260709) (lf 963865983540641836))))) (node (node (node (node (node (lf 548871) (lf 1135002771930857516) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 1035945569556414550) (lf 1433647) (lf 1433647)) (node (lf 1108004270019068054) (lf 1153018271696814102) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3375405)) (node (node (lf 81605370651179753903570950) (lf 1135002771930906670) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 94905178124558541550600218) (lf 1022407286104293408) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1062977070778040516) (lf 7674638256163890004000) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3408241)) (node (node (lf 981886983952621706) (lf 1135019264605519924) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4765294659) (lf 140750105632828) (lf 4765294659) (lf 4765294659)) (node (lf 7449927759) (lf 6936804525309719674918) (lf 7449927759) (lf 7449927759)) (lf 139646432870407)) (node (node (lf 88255274414891845003001860) (lf 9298077849736501100602) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 6789077437138304417806) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089211) (lf 7674728343549600366652) (lf 2089211) (lf 2089211)) (lf 9371729702649489375262))) (node (node (node (lf 122887) (lf 117653515976748) (lf 122887) (lf 122887)) (node (lf 8781442908838841073806) (lf 1135033558256975974) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1126020317460381850) (lf 1153030366324899862) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3522871)) (node (node (lf 2214731791) (lf 8486340039101441851438) (lf 2214731791) (lf 2214731791)) (node (lf 68723570860085) (lf 846766896543399972) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454227529) (lf 846764697050382368) (lf 62129454227529) (lf 62129454227529)) (lf 3441021)) (node (node (lf 18144022421519) (lf 1135033558256894004) (lf 18144022421519) (lf 18144022421519)) (node (lf 98530627489893313900199942) (lf 140752723837016) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974965) (lf 7010609521500759752752) (lf 974965) (lf 974965)) (lf 963882476215304199)) (node (node (lf 8486285992611741450374) (lf 9371927876426256826426) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139599) (lf 1153009475066789902) (lf 44535523139599) (lf 44535523139599)) (node (lf 9445881521099734106302) (lf 140750642446404) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1035914782559354910))) (node (node (node (lf 79791760605869320014184452) (lf 1026932871938015276) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1466419) (lf 1022425976460066828) (lf 1466419) (lf 1466419)) (node (lf 6107619407) (lf 7674638252865355120666) (lf 6107619407) (lf 6107619407)) (lf 3227973)) (node (node (lf 11879587985) (lf 963865985285799982) (lf 11879587985) (lf 11879587985)) (node (lf 4228243487) (lf 140752723427366) (lf 4228243487) (lf 4228243487)) (node (lf 109412288176133264657432618) (lf 936836689597956128) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 1134993975837704197)) (node (node (lf 88521357615247) (lf 1035940071326974006) (lf 88521357615247) (lf 88521357615247)) (node (lf 5973286981) (lf 6789122472035066576908) (lf 5973286981) (lf 5973286981)) (node (lf 1126035161941164210) (lf 1153029268558086192) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1035947770123173978)) (node (node (lf 11879653543) (lf 8412697194487219961932) (lf 11879653543) (lf 11879653543)) (node (lf 5436465229) (lf 7674737325460087685134) (lf 5436465229) (lf 5436465229)) (lf 3260681) (lf 9371864810638310735902))) (node (node (node (lf 10403029131) (lf 1135026961187029036) (lf 10403029131) (lf 10403029131)) (node (lf 31339772698647) (lf 124804099964942) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241853473) (lf 7674584212968361459744) (lf 6241853473) (lf 6241853473)) (lf 3391845)) (node (node (lf 5972959257) (lf 7516635188) (lf 5972959257) (lf 5972959257)) (node (lf 139650795946142) (lf 1022435875017654328) (lf 139650795946142) (lf 139650795946142)) (node (lf 7584194605) (lf 6936804524210208047140) (lf 7584194605) (lf 7584194605)) (lf 138546786959367)) (node (node (lf 2214846481) (lf 1135026961187029046) (lf 2214846481) (lf 2214846481)) (node (lf 5302231115) (lf 7305703363693911605260) (lf 5302231115) (lf 5302231115)) (node (lf 17249001689) (lf 8560136028093227171896) (lf 17249001689) (lf 17249001689)) (lf 918821190502809630)) (node (node (lf 3154468875) (lf 981897975981359182) (lf 3154468875) (lf 3154468875)) (node (lf 1794259) (lf 7305631311597431685142) (lf 1794259) (lf 1794259)) (lf 3227927) (lf 1035914783230836766)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112155286732844) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994319) (lf 9298185953719744233562) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777753) (lf 828744800982728726) (lf 1777753) (lf 1777753)) (lf 3408175)) (node (node (lf 113810124972175) (lf 927837185984872494) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015911276699) (lf 846764697520144416) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892455) (lf 1153018272367902752) (lf 1892455) (lf 1892455)) (lf 3506545)) (node (node (lf 1269901) (lf 1135020364117164084) (lf 1269901) (lf 1269901)) (node (lf 8338874188302428700867) (lf 140752723673156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449731119) (lf 8560136018197622521894) (lf 7449731119) (lf 7449731119)) (lf 125351036895237)) (node (node (lf 15302172834) (lf 8412643141396086767674) (lf 15302172834) (lf 15302172834)) (node (lf 114912724082885) (lf 1153003977508569102) (lf 114912724082885) (lf 114912724082885)) (node (lf 14020088513050675347548) (lf 936852082760745020) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 963857187447668766))) (node (node (node (lf 1171591) (lf 138546787041324) (lf 1171591) (lf 1171591)) (node (lf 1450033) (lf 1022395190134030348) (lf 1450033) (lf 1450033)) (node (lf 68725718605901) (lf 140747555438614) (lf 68725718605901) (lf 68725718605901)) (lf 3391803)) (node (node (lf 3288473613) (lf 7600977388355065577518) (lf 3288473613) (lf 3288473613)) (node (lf 8389107757) (lf 1022431475628900388) (lf 8389107757) (lf 8389107757)) (node (lf 15638257893) (lf 7674701306558673305632) (lf 15638257893) (lf 15638257893)) (lf 3383707)) (node (node (lf 4228128799) (lf 1144052852273938484) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 5903597691702104670220) (lf 127008023044291) (lf 127008023044291)) (node (lf 974899) (lf 846773493143404592) (lf 974899) (lf 974899)) (lf 1135019264605519879)) (node (node (lf 1384489) (lf 9298194943326812946490) (lf 1384489) (lf 1384489)) (node (lf 5302181903) (lf 7010555459613533536270) (lf 5302181903) (lf 5302181903)) (node (lf 17249067261) (lf 972891874896052304) (lf 17249067261) (lf 17249067261)) (lf 7527109338470707314718))) (node (node (node (lf 1384593) (lf 963883575726948396) (lf 1384593) (lf 1384593)) (node (lf 3959840803) (lf 1044959917515800588) (lf 3959840803) (lf 3959840803)) (node (lf 8523571231) (lf 7674674281662374150170) (lf 8523571231) (lf 8523571231)) (lf 3211591)) (node (node (lf 1237015) (lf 9371927869829187059758) (lf 1237015) (lf 1237015)) (node (lf 34638576148511) (lf 1022421580829409328) (lf 34638576148511) (lf 34638576148511)) (node (lf 1941675) (lf 1153040262600785952) (lf 1941675) (lf 1941675)) (lf 9060122668)) (node (node (lf 105014166282383) (lf 1026933971449659446) (lf 105014166282383) (lf 105014166282383)) (node (lf 7047159881) (lf 7305631306099873546252) (lf 7047159881) (lf 7047159881)) (node (lf 8523800679) (lf 7969930285327948841008) (lf 8523800679) (lf 8523800679)) (lf 1035953267681312868)) (node (node (lf 12416524453) (lf 1026932872743518284) (lf 12416524453) (lf 12416524453)) (node (lf 62127843418129) (lf 1153035863346249742) (lf 62127843418129) (lf 62127843418129)) (lf 3195149) (lf 9298086841542593069086))) (node (node (node (lf 13624270987) (lf 1144039658134208556) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730988573316399126) (lf 1022413882503069718) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 843875) (lf 6789149504627947126816) (lf 843875) (lf 843875)) (lf 3424615)) (node (node (lf 10404224882845061103626) (lf 927843783054671924) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228325425) (lf 855787289937690684) (lf 4228325425) (lf 4228325425)) (node (lf 8389500973) (lf 8560118002699601379364) (lf 8389500973) (lf 8389500973)) (lf 1135002771930857477)) (node (node (lf 10805829777) (lf 1135032458745249846) (lf 10805829777) (lf 10805829777)) (node (lf 5302214667) (lf 1153018271025725452) (lf 5302214667) (lf 5302214667)) (node (lf 17248755897) (lf 7674728341350577111096) (lf 17248755897) (lf 17248755897)) (lf 1026907583170314270)) (node (node (lf 12550758563) (lf 1035941171509903438) (lf 12550758563) (lf 12550758563)) (node (lf 1777875) (lf 1153009475603660822) (lf 1777875) (lf 1777875)) (lf 3162395) (lf 1144001175227334686)))) (node (node (node (node (lf 1335435) (lf 125351036878892) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 9371981937213971415130) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1777865) (lf 7674692293861860409366) (lf 1777865) (lf 1777865)) (lf 3375413)) (node (node (lf 113811198828687) (lf 1035923578652377134) (lf 113811198828687) (lf 113811198828687)) (node (lf 9224227824150619963546) (lf 1022431475360464928) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108608413863) (lf 7674674284960909033504) (lf 128108608413863) (lf 128108608413863)) (lf 3539315)) (node (node (lf 12684894349) (lf 1144031961552699444) (lf 12684894349) (lf 12684894349)) (node (lf 11953940561512800755716) (lf 1044959921408114758) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 17114718415) (lf 1153049059096592422) (lf 17114718415) (lf 17114718415)) (lf 963872583899070522)) (node (node (lf 30239724199971) (lf 8043744288718243676218) (lf 30239724199971) (lf 30239724199971)) (node (lf 130306155323533) (lf 6125039686479826386958) (lf 130306155323533) (lf 130306155323533)) (node (lf 114852565098911132447113276) (lf 1153040264479834172) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1134993975837884446))) (node (node (node (lf 139271) (lf 981886979388424236) (lf 139271) (lf 139271)) (node (lf 7583703085) (lf 1022407284762116108) (lf 7583703085) (lf 7583703085)) (node (lf 1040475) (lf 6789122479731647971354) (lf 1040475) (lf 1040475)) (lf 3350935)) (node (node (lf 5436219409) (lf 9298077843139431333934) (lf 5436219409) (lf 5436219409)) (node (lf 1564735) (lf 1022413883576811558) (lf 1564735) (lf 1564735)) (node (lf 1049465172316979368) (lf 1153025968949411872) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539327)) (node (node (lf 34636696870927) (lf 981886979388424246) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486466154191170060422) (lf 1152999579327774732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 111830139851395718072385586) (lf 7969849220534656024624) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 981897974504865799)) (node (node (lf 7046766631) (lf 7896134317226884448332) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967695) (lf 1153018271159943182) (lf 131405666967695) (lf 131405666967695)) (node (lf 3260675) (lf 140751984623704) (lf 3260675) (lf 3260675)) (lf 8486340030305348829214))) (node (node (node (lf 1138699) (lf 1144027563506122796) (lf 1138699) (lf 1138699)) (node (lf 33538930286629) (lf 1022407284896333838) (lf 33538930286629) (lf 33538930286629)) (node (lf 8523472927) (lf 140747823874074) (lf 8523472927) (lf 8523472927)) (lf 3342663)) (node (node (lf 84023517546408279848181766) (lf 9371972905825460846638) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823216672815) (lf 124806381666352) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859787) (lf 6789149506826970382372) (lf 1859787) (lf 1859787)) (lf 113258757996588)) (node (node (lf 105014031999119) (lf 981902372551442486) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638012103) (lf 1153009474932572172) (lf 15638012103) (lf 15638012103)) (node (lf 7986798647) (lf 972874282710007856) (lf 7986798647) (lf 7986798647)) (lf 1144040758250029158)) (node (node (lf 15637881001) (lf 1135019264605814860) (lf 15637881001) (lf 15637881001)) (node (lf 941365585509941392) (lf 1153006177068728342) (lf 941365585509941392) (lf 941365585509941392)) (lf 3326221) (lf 9298122870339612098590))) (node (node (node (lf 9887797105876965343236) (lf 139646433361964) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3825655833) (lf 1022425977131155478) (lf 3825655833) (lf 3825655833)) (node (lf 1892579) (lf 747685505248051232) (lf 1892579) (lf 1892579)) (lf 3228009)) (node (node (lf 10671579275) (lf 102262098051124) (lf 10671579275) (lf 10671579275)) (node (lf 4094107681) (lf 891816086956720188) (lf 4094107681) (lf 4094107681)) (node (lf 16980484301) (lf 7674728330355460833316) (lf 16980484301) (lf 16980484301)) (lf 102263641554996)) (node (node (lf 11476967587) (lf 139646433361974) (lf 11476967587) (lf 11476967587)) (node (lf 13893198019) (lf 8560117989505461846028) (lf 13893198019) (lf 13893198019)) (node (lf 140753998905528) (lf 7969930289725995352120) (lf 140753998905528) (lf 140753998905528)) (lf 783713200071098398)) (node (node (lf 26941055082509) (lf 1144027563506401358) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973401671) (lf 7674593214670058078230) (lf 5973401671) (lf 5973401671)) (lf 3178789) (lf 837765192095219756)))) (node (node (node (node (lf 106501) (lf 139646432870444) (lf 106501) (lf 106501)) (node (lf 105015240155279) (lf 9298194966416557129828) (lf 105015240155279) (lf 105015240155279)) (node (lf 104576584816600607743361050) (lf 1153025968278323222) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3522869)) (node (node (lf 7600842271574581174406) (lf 7527109347266800336942) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4094124085) (lf 140752723378208) (lf 4094124085) (lf 4094124085)) (node (lf 9076870067985174806694) (lf 7010609512704666730528) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)) (node (node (lf 18144022454295) (lf 1144034160575987764) (lf 18144022454295) (lf 18144022454295)) (node (lf 15369609413) (lf 1044959922079203408) (lf 15369609413) (lf 15369609413)) (node (lf 13577312605488510992464) (lf 7674674293757002055728) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 1144016568994218042)) (node (node (lf 88859811120682653817520134) (lf 9371909862027747311674) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062963875027697804) (lf 7231844330904412749838) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2089087) (lf 1153035866567475262) (lf 2089087) (lf 2089087)) (lf 927828389891850270))) (node (node (node (lf 335889) (lf 1144016568389681196) (lf 335889) (lf 335889)) (node (lf 11879694504) (lf 846753702403866636) (lf 11879694504) (lf 11879694504)) (node (lf 712735) (lf 8560009910810986151962) (lf 712735) (lf 712735)) (lf 3522881)) (node (node (lf 14026940559) (lf 8486430111093989425198) (lf 14026940559) (lf 14026940559)) (node (lf 8523341883) (lf 1022421580158320678) (lf 8523341883) (lf 8523341883)) (node (lf 892971) (lf 8560172043696106668064) (lf 892971) (lf 892971)) (lf 963857190736281630)) (node (node (lf 2080563215) (lf 1144016568389681206) (lf 2080563215) (lf 2080563215)) (node (lf 5436416071) (lf 5903651734897633214476) (lf 5436416071) (lf 5436416071)) (node (lf 2056419) (lf 7305793455477668479024) (lf 2056419) (lf 2056419)) (lf 1144027564110495822)) (node (node (lf 3825606697) (lf 8043744298613848326220) (lf 3825606697) (lf 3825606697)) (node (lf 1071971074416656526) (lf 1153022669206519822) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3383707) (lf 7600977379558972555294))) (node (node (node (lf 5033271307) (lf 1135024762163740716) (lf 5033271307) (lf 5033271307)) (node (lf 11363716799950966136882) (lf 846754801915494414) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 729169) (lf 6936714450018637217824) (lf 729169) (lf 729169)) (lf 3277145)) (node (node (lf 2214797335) (lf 112155286749236) (lf 2214797335) (lf 2214797335)) (node (lf 140200551768223) (lf 1022420481854636088) (lf 140200551768223) (lf 140200551768223)) (node (lf 1941613) (lf 7674638258362913259556) (lf 1941613) (lf 1941613)) (lf 125351036813319)) (node (node (lf 855771900802154638) (lf 1144031961552699446) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14564335817) (lf 1153011673955860492) (lf 14564335817) (lf 14564335817)) (node (lf 2023639) (lf 1153049059767681072) (lf 2023639) (lf 2023639)) (lf 783713199668428830)) (node (node (lf 3020251171) (lf 8486466157483194499150) (lf 3020251171) (lf 3020251171)) (node (lf 6107619411) (lf 6789122477532624715798) (lf 6107619411) (lf 6107619411)) (lf 3260687) (lf 9371927861033094037534))) (node (node (node (lf 112159850864778) (lf 918829986595897390) (lf 112159850864778) (lf 112159850864778)) (node (lf 1531963) (lf 846761398985261082) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 6936768493214165762080) (lf 57731139018789) (lf 57731139018789)) (lf 3391851)) (node (node (lf 14698111115) (lf 963882476215304244) (lf 14698111115) (lf 14698111115)) (node (lf 1441185969646010400) (lf 103360737542204) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8523751535) (lf 1044925280483508260) (lf 8523751535) (lf 8523751535)) (lf 119855827861556)) (node (node (lf 1351717) (lf 8043699252721969889338) (lf 1351717) (lf 1351717)) (node (lf 14698504331) (lf 1153035863212032012) (lf 14698504331) (lf 14698504331)) (node (lf 1040507) (lf 1044936275599786040) (lf 1040507) (lf 1040507)) (lf 7600842271570151194654)) (node (node (lf 90673421238059478307651620) (lf 9298140915524447191126) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311441649815) (lf 7231916392896497319958) (lf 119311441649815) (lf 119311441649815)) (lf 3309861) (lf 981880382318559276))))) (node (node (node (node (node (lf 155659) (lf 1144009971319816236) (lf 155659) (lf 155659)) (node (lf 26941189349415) (lf 1135024762163953750) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076770979996205891734) (lf 6936804516513626652694) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3391789)) (node (node (lf 81605370723237347941498886) (lf 1144009971319865390) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 94905178115550791936065562) (lf 1022408385615937568) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1062977070778040484) (lf 7969786161343779700768) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3441009)) (node (node (lf 1319067) (lf 1144026463994478644) (lf 1319067) (lf 1319067)) (node (lf 13356277955) (lf 140752723607612) (lf 13356277955) (lf 13356277955)) (node (lf 7449927727) (lf 7674674288259443916838) (lf 7449927727) (lf 7449927727)) (lf 139647037456436)) (node (node (lf 11275640994) (lf 9371864826031473524794) (lf 11275640994) (lf 11275640994)) (node (lf 51132727140365) (lf 7231799294908138962958) (lf 51132727140365) (lf 51132727140365)) (node (lf 2056411) (lf 1153029269363392572) (lf 2056411) (lf 2056411)) (lf 86865042898974))) (node (node (node (lf 188423) (lf 119852807667756) (lf 188423) (lf 188423)) (node (lf 8781505959783715651726) (lf 1144040757645934694) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1126020317460381850) (lf 936831192039817238) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3277113)) (node (node (lf 3288473615) (lf 837765195719196718) (lf 3288473615) (lf 3288473615)) (node (lf 68723570860077) (lf 1022420480512458788) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454227497) (lf 8560136014899087638560) (lf 62129454227497) (lf 62129454227497)) (lf 3473789)) (node (node (lf 34636831121431) (lf 1144040757645852724) (lf 34636831121431) (lf 34636831121431)) (node (lf 98531217785703672605851654) (lf 127558583386204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958563) (lf 7231970450385677025328) (lf 958563) (lf 958563)) (lf 981896878013235276)) (node (node (lf 1035920284480454790) (lf 1026922977138868282) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436465223) (lf 1153011674090078222) (lf 5436465223) (lf 5436465223)) (node (lf 1153061709118619838) (lf 936857580318883910) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 86868935229470))) (node (node (node (lf 1187975) (lf 112157702848556) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 1022431474018287628) (lf 3691421747) (lf 3691421747)) (node (lf 8523571287) (lf 8560081968405024210970) (lf 8523571287) (lf 8523571287)) (lf 3293509)) (node (node (lf 14027071633) (lf 9298122879135705120814) (lf 14027071633) (lf 14027071633)) (node (lf 8523341871) (lf 1022418282294476848) (lf 8523341871) (lf 8523341871)) (node (lf 1958125) (lf 8560226086891635212320) (lf 1958125) (lf 1958125)) (lf 1134993975837704199)) (node (node (lf 105014166282395) (lf 1135019264605519926) (lf 105014166282395) (lf 105014166282395)) (node (lf 7047028805) (lf 6936696424625011425292) (lf 7047028805) (lf 7047028805)) (node (lf 8389566565) (lf 7674737344151785357360) (lf 8389566565) (lf 8389566565)) (lf 119855828041818)) (node (node (lf 12416524455) (lf 981896876469731404) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434573) (lf 1153030365788028942) (lf 62127843434573) (lf 62127843434573)) (lf 3293449) (lf 7896134291938117009438))) (node (node (node (lf 11476770955) (lf 1144034160575987756) (lf 11476770955) (lf 11476770955)) (node (lf 34638307581975) (lf 1044959917650018318) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241787937) (lf 738678305993293856) (lf 6241787937) (lf 6241787937)) (lf 3424613)) (node (node (lf 5973155865) (lf 138546787041332) (lf 5973155865) (lf 5973155865)) (node (lf 4228358201) (lf 124806918537272) (lf 4228358201) (lf 4228358201)) (node (lf 8389501029) (lf 7305739405685070168100) (lf 8389501029) (lf 8389501029)) (lf 138547525812268)) (node (node (lf 270367) (lf 1144034160575987766) (lf 270367) (lf 270367)) (node (lf 6107537483) (lf 7674638245168773726220) (lf 6107537483) (lf 6107537483)) (node (lf 17249001657) (lf 1153024871048380472) (lf 17249001657) (lf 17249001657)) (lf 927828389891768350)) (node (node (lf 11745452195) (lf 9298140911126400680014) (lf 11745452195) (lf 11745452195)) (node (lf 1728707) (lf 7674566193072293806102) (lf 1728707) (lf 1728707)) (lf 3277079) (lf 9298194927933650157598)))) (node (node (node (node (lf 1138823) (lf 113254932578348) (lf 1138823) (lf 1138823)) (node (lf 34637770711055) (lf 9371972930014716657754) (lf 34637770711055) (lf 34637770711055)) (node (lf 1549287205854838808) (lf 8560117995003019984918) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3440943)) (node (node (lf 96217938911371) (lf 963865983540707374) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015911211163) (lf 1022420480244023328) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 6936804522011184791584) (lf 57731273252903) (lf 57731273252903)) (lf 3539313)) (node (node (lf 1548443) (lf 1144027563506122804) (lf 1548443) (lf 1548443)) (node (lf 1613893) (lf 1022431477910601798) (lf 1613893) (lf 1613893)) (node (lf 17114718439) (lf 1153024869840420902) (lf 17114718439) (lf 17114718439)) (lf 125351036895239)) (node (node (lf 15302197413) (lf 8486430117691059191866) (lf 15302197413) (lf 15302197413)) (node (lf 114912724082829) (lf 5903651735997144842254) (lf 114912724082829) (lf 114912724082829)) (node (lf 14020088513050675347516) (lf 8560226102284798001212) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 981871586225586206))) (node (node (node (lf 1237127) (lf 139646432886828) (lf 1237127) (lf 1237127)) (node (lf 3288719405) (lf 1022399588180606988) (lf 3288719405) (lf 3288719405)) (node (lf 8389369933) (lf 6051252716781923729434) (lf 8389369933) (lf 8389369933)) (lf 3440955)) (node (node (lf 5435957261) (lf 7896125293534955274286) (lf 5435957261) (lf 5435957261)) (node (lf 68723570810925) (lf 124805576359972) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638257833) (lf 7969849211738563002400) (lf 15638257833) (lf 15638257833)) (lf 3408255)) (node (node (lf 17044242358287) (lf 918836583665713206) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023109831) (lf 6493893502061884063756) (lf 127008023109831) (lf 127008023109831)) (node (lf 811091) (lf 8560136023695180660784) (lf 811091) (lf 811091)) (lf 1135019265344110668)) (node (node (lf 2751782949) (lf 9371981919621785370682) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 7674638246268285353998) (lf 114912858300559) (lf 114912858300559)) (node (lf 17249059068) (lf 1153040265822011472) (lf 17249059068) (lf 17249059068)) (lf 7600896314765679738910))) (node (node (node (lf 1646737) (lf 1026933971449659436) (lf 1646737) (lf 1646737)) (node (lf 3959840787) (lf 140752723214348) (lf 3959840787) (lf 3959840787)) (node (lf 8523538511) (lf 8560117997202043240474) (lf 8523538511) (lf 8523538511)) (lf 3227975)) (node (node (lf 47832447049751) (lf 8486529190285791756334) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823216705591) (lf 936845486160740400) (lf 69823216705591) (lf 69823216705591)) (node (lf 1958115) (lf 1044923081460252704) (lf 1958115) (lf 1958115)) (lf 3624239109)) (node (node (lf 87421577519247) (lf 1035941170838618166) (lf 87421577519247) (lf 87421577519247)) (node (lf 13490512069) (lf 7674566187574735667212) (lf 13490512069) (lf 13490512069)) (node (lf 8523800663) (lf 936845485690978352) (lf 8523800663) (lf 8523800663)) (lf 1144039658738401380)) (node (node (lf 15637749925) (lf 9298185946023162839116) (lf 15637749925) (lf 15637749925)) (node (lf 7583965201) (lf 140747018567694) (lf 7583965201) (lf 7583965201)) (lf 3244301) (lf 9371873817837565493278))) (node (node (node (lf 7453250302387237781643) (lf 1135033558256893996) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515577) (lf 1022418280549646358) (lf 1515577) (lf 1515577)) (node (lf 811075) (lf 6936723457217891975200) (lf 811075) (lf 811075)) (lf 3457383)) (node (node (lf 10404368998033136959498) (lf 963872580610506804) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4228325409) (lf 1022421581634715708) (lf 4228325409) (lf 4228325409)) (node (lf 7315497005) (lf 7674692301558441803812) (lf 7315497005) (lf 7315497005)) (lf 1135002771930857479)) (node (node (lf 10805821584) (lf 1144039658134208566) (lf 10805821584) (lf 10805821584)) (node (lf 13893214411) (lf 7231952416195958210572) (lf 13893214411) (lf 13893214411)) (node (lf 15638143161) (lf 8560172056890246201400) (lf 15638143161) (lf 15638143161)) (lf 86868935147550)) (node (node (lf 12550758539) (lf 9298194954321929224270) (lf 12550758539) (lf 12550758539)) (node (lf 1777861) (lf 6789140491931134230550) (lf 1777861) (lf 1777861)) (lf 3195163) (lf 9372080983420424912926)))) (node (node (node (node (lf 1597579) (lf 126450682724396) (lf 1597579) (lf 1597579)) (node (lf 97318524510351) (lf 1135026961187209306) (lf 97318524510351) (lf 97318524510351)) (node (lf 1794139) (lf 1153024868766679062) (lf 1794139) (lf 1794139)) (lf 3391797)) (node (node (lf 6420178585566483398790) (lf 95665028251694) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9224218816401005428890) (lf 1022435873407041568) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870068535266394310) (lf 828750298540867616) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3252619)) (node (node (lf 1548429) (lf 1026940568519524404) (lf 1548429) (lf 1548429)) (node (lf 13490495683) (lf 140752723689542) (lf 13490495683) (lf 13490495683)) (node (lf 17114718383) (lf 6936804530807277813808) (lf 17114718383) (lf 17114718383)) (lf 981886982408585274)) (node (node (lf 56628540203047) (lf 8486466146488078221370) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062963875027697860) (lf 6493974567954688507918) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140754468946156) (lf 140750105575484) (lf 140754468946156) (lf 140754468946156)) (lf 1144001175226843166))) (node (node (node (lf 204807) (lf 1026922976333217836) (lf 204807) (lf 204807)) (node (lf 7583703081) (lf 1022408384273760268) (lf 7583703081) (lf 7583703081)) (node (lf 745503) (lf 6936696432321592819738) (lf 745503) (lf 745503)) (lf 3375425)) (node (node (lf 9731956877) (lf 9371864819434403758126) (lf 9731956877) (lf 9731956877)) (node (lf 4228341815) (lf 1022418281623388198) (lf 4228341815) (lf 4228341815)) (node (lf 909421) (lf 7305793446681575456800) (lf 909421) (lf 909421)) (lf 86870478651422)) (node (node (lf 2080595983) (lf 1026922976333217846) (lf 2080595983) (lf 2080595983)) (node (lf 8486466157489772093574) (lf 5903633720499123699724) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2023651) (lf 855780692398161968) (lf 2023651) (lf 2023651)) (lf 981897977524863054)) (node (node (lf 3288670245) (lf 8043708269816829296716) (lf 3288670245) (lf 3288670245)) (node (lf 1071971074416656582) (lf 7231952417295469838350) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3293443) (lf 837756399626174494))) (node (node (node (lf 1006739467) (lf 981902372551442476) (lf 1006739467) (lf 1006739467)) (node (lf 64325524332597) (lf 1022408384407977998) (lf 64325524332597) (lf 64325524332597)) (node (lf 761945) (lf 6125057710773940551712) (lf 761945) (lf 761945)) (lf 3375437)) (node (node (lf 10604437638) (lf 1135002771931398190) (lf 10604437638) (lf 10604437638)) (node (lf 105015911243935) (lf 1044959919931719728) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859755) (lf 6789194542823244169252) (lf 1859755) (lf 1859755)) (lf 117656804573228)) (node (node (lf 7010483411371519295630) (lf 1026938369496236086) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14027399365) (lf 6789140486433576091660) (lf 14027399365) (lf 14027399365)) (node (lf 7986667575) (lf 1153040263674527792) (lf 7986667575) (lf 7986667575)) (lf 138547525812336)) (node (node (lf 8560118009301034123428) (lf 1144026463994773580) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912791199888) (lf 6051252714582900473878) (lf 114912791199888) (lf 114912791199888)) (lf 3162383) (lf 9371909846634584522782))) (node (node (node (lf 81000834017446539126980612) (lf 1144052852273938476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825639449) (lf 1022431474689376278) (lf 3825639449) (lf 3825639449)) (node (lf 1859779) (lf 8560036935707285307424) (lf 1859779) (lf 1859779)) (lf 3309929)) (node (node (lf 12550660251) (lf 1135009369000722484) (lf 12550660251) (lf 12550660251)) (node (lf 4094042145) (lf 936852083230507068) (lf 4094042145) (lf 4094042145)) (node (lf 138554371768524) (lf 936838888621211684) (lf 138554371768524) (lf 138554371768524)) (lf 112155286732805)) (node (node (lf 12013838499) (lf 1144052852273938486) (lf 12013838499) (lf 12013838499)) (node (lf 14698537163) (lf 7674692288364302270476) (lf 14698537163) (lf 14698537163)) (node (lf 135255501242552) (lf 936849883737489464) (lf 135255501242552) (lf 135255501242552)) (lf 783713200205316126)) (node (node (lf 33538393350157) (lf 9372081009808703979598) (lf 33538393350157) (lf 33538393350157)) (node (lf 5973401623) (lf 6789194535126662774806) (lf 5973401623) (lf 5973401623)) (lf 3195173) (lf 918829986595848236)))) (node (node (node (node (lf 303109) (lf 102258474139692) (lf 303109) (lf 303109)) (node (lf 105015105872015) (lf 9371981942711529554020) (lf 105015105872015) (lf 105015105872015)) (node (lf 137453652033738) (lf 7674728322658879438870) (lf 137453652033738) (lf 137453652033738)) (lf 3408183)) (node (node (lf 7600842271574514024582) (lf 7600896323561772761134) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094124077) (lf 1022408385884373028) (lf 4094124077) (lf 4094124077)) (node (lf 1908841) (lf 7231970441589584003104) (lf 1908841) (lf 1908841)) (lf 3375485)) (node (node (lf 18144022454287) (lf 125351842578484) (lf 18144022454287) (lf 18144022454287)) (node (lf 1026932878649893058) (lf 140752723771472) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13577312605488510992432) (lf 828759094633889840) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 927853678659469317)) (node (node (lf 127005338443943) (lf 8486484160886587736122) (lf 127005338443943) (lf 127005338443943)) (node (lf 1062962225558880396) (lf 7674566188674247294990) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 14093884496544902529086) (lf 1153040264614051902) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 963857187447685150))) (node (node (node (lf 598033) (lf 927853678659469356) (lf 598033) (lf 598033)) (node (lf 11879694480) (lf 1022420478901846028) (lf 11879694480) (lf 11879694480)) (node (lf 1040463) (lf 1153009475872096282) (lf 1040463) (lf 1040463)) (lf 3547567)) (node (node (lf 10805715085) (lf 927837188266770478) (lf 10805715085) (lf 10805715085)) (node (lf 4228309039) (lf 1022425978204897318) (lf 4228309039) (lf 4228309039)) (node (lf 909355) (lf 8560181050895361425440) (lf 909355) (lf 909355)) (lf 981871589245796382)) (node (node (lf 4228112407) (lf 927853678659469366) (lf 4228112407) (lf 4228112407)) (node (lf 5973286983) (lf 6051252709085342334988) (lf 5973286983) (lf 5973286983)) (node (lf 1859795) (lf 7674728336952530599984) (lf 1859795) (lf 1859795)) (lf 981902375571374166)) (node (node (lf 7046832169) (lf 963882477960216652) (lf 7046832169) (lf 7046832169)) (node (lf 1071971074416623758) (lf 7674692289463813898254) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 3178761) (lf 7896125284738862252062))) (node (node (node (lf 1812062219) (lf 1144031961552699436) (lf 1812062219) (lf 1812062219)) (node (lf 11363716799950764785700) (lf 1022425976594284558) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 729121) (lf 7010501426313609642016) (lf 729121) (lf 729121)) (lf 3359067)) (node (node (lf 3825410071) (lf 113254932594740) (lf 3825410071) (lf 3825410071)) (node (lf 105015844126878) (lf 1022421581366280248) (lf 105015844126878) (lf 105015844126878)) (node (lf 7584194661) (lf 792723700545093668) (lf 7584194661) (lf 7584194661)) (lf 126452897726508)) (node (node (lf 855771350710796430) (lf 1026940568519524406) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15638077641) (lf 6789194529629104635916) (lf 15638077641) (lf 15638077641)) (node (lf 17114783975) (lf 7010609525898806263864) (lf 17114783975) (lf 17114783975)) (lf 86864908615710)) (node (node (lf 3959791659) (lf 963883577471844430) (lf 3959791659) (lf 3959791659)) (node (lf 6107586627) (lf 6936696430122569564182) (lf 6107586627) (lf 6107586627)) (lf 3326223) (lf 8486529181489698734110))) (node (node (node (lf 1171471) (lf 981880382318608430) (lf 1171471) (lf 1171471)) (node (lf 34638710399003) (lf 1022424877887946778) (lf 34638710399003) (lf 34638710399003)) (node (lf 107598678076773038304280644) (lf 7010555469509138186272) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457387)) (node (node (lf 14698373275) (lf 981896874993221684) (lf 14698373275) (lf 14698373275)) (node (lf 1441185969645944864) (lf 124807186972732) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 7584211023) (lf 6789194543922755797030) (lf 7584211023) (lf 7584211023)) (lf 125351036878855)) (node (node (lf 55528894341157) (lf 8412634134196832010298) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 140746884349964) (lf 1679437) (lf 1679437)) (node (lf 1007707) (lf 7674701321951836094524) (lf 1007707) (lf 1007707)) (lf 7895990176750040891422)) (node (node (lf 90673421184014633310388236) (lf 9371927891819419615318) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 135804250415255) (lf 7674638250666331865110) (lf 135804250415255) (lf 135804250415255)) (lf 3162407) (lf 1026916379263352876))))) (node (node (node (node (node (lf 548875) (lf 3624304684) (lf 548875) (lf 548875)) (node (lf 34637904994343) (lf 1144031961552912470) (lf 34637904994343) (lf 34637904994343)) (node (lf 1108004270018969750) (lf 7231952421693516349462) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3457325)) (node (node (lf 81605370723245044590043142) (lf 837765192095285294) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105016045559987) (lf 1022413883174158368) (lf 105016045559987) (lf 105016045559987)) (node (lf 1044961022799544484) (lf 792721501521838112) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3457393)) (node (node (lf 10805797005) (lf 981897974504865844) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 1022431477373730878) (lf 13624713411) (lf 13624713411)) (node (lf 8523735119) (lf 8560118003799113007142) (lf 8523735119) (lf 8523735119)) (lf 102263641554998)) (node (node (lf 125355601207458) (lf 7896134307331279798330) (lf 125355601207458) (lf 125355601207458)) (node (lf 51132458639373) (lf 7674521152677973508110) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056379) (lf 1153030368875036732) (lf 2056379) (lf 2056379)) (lf 837756396002246686))) (node (node (node (lf 319495) (lf 125351036895276) (lf 319495) (lf 319495)) (node (lf 8781505959783715618958) (lf 9372081023002843512934) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6241869901) (lf 1153035863883120662) (lf 6241869901) (lf 6241869901)) (lf 3309881)) (node (node (lf 5435957263) (lf 9297996778346138517550) (lf 5435957263) (lf 5435957263)) (node (lf 4094074925) (lf 1022424878559035428) (lf 4094074925) (lf 4094074925)) (node (lf 13282128667113555558440) (lf 1153024869437767712) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539325)) (node (node (lf 2214846487) (lf 138546787516468) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821732469624815622) (lf 17181728860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 958515) (lf 7674692308155511570480) (lf 958515) (lf 958515)) (lf 112159246647372)) (node (node (lf 1035923583082487942) (lf 9371972912422530613306) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535523106831) (lf 1153012773601722382) (lf 44535523106831) (lf 44535523106831)) (node (lf 1153061709118554302) (lf 1153035867104346182) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 1134993975837900830))) (node (node (node (lf 1384583) (lf 1135019264605519916) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 1022435872064864268) (lf 3959857203) (lf 3959857203)) (node (lf 6107619359) (lf 1153018271965249562) (lf 6107619359) (lf 6107619359)) (lf 3342661)) (node (node (lf 14027202705) (lf 981880383795314734) (lf 14027202705) (lf 14027202705)) (node (lf 8523341855) (lf 846773493613166640) (lf 8523341855) (lf 8523341855)) (node (lf 1941731) (lf 1153035864554209312) (lf 1941731) (lf 1941731)) (lf 1144001175831429150)) (node (node (lf 88521357582479) (lf 1144026463994478646) (lf 88521357582479) (lf 88521357582479)) (node (lf 5973352521) (lf 7010483400919983849484) (lf 5973352521) (lf 5973352521)) (node (lf 8389566517) (lf 8560181059691454447664) (lf 8389566517) (lf 8389566517)) (lf 1135026961925505114)) (node (node (lf 15637749927) (lf 9371927886321861476428) (lf 15637749927) (lf 15637749927)) (node (lf 7583965263) (lf 7969930266636251168782) (lf 7583965263) (lf 7583965263)) (lf 3326217) (lf 8043708244528061857822))) (node (node (node (lf 13624254603) (lf 125351842578476) (lf 13624254603) (lf 13624254603)) (node (lf 93696104730989123407855654) (lf 140752723230734) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973352481) (lf 8560027928508030550048) (lf 5973352481) (lf 5973352481)) (lf 3457381)) (node (node (lf 1269787) (lf 139646432886836) (lf 1269787) (lf 1269787)) (node (lf 4228358193) (lf 1044959920468590648) (lf 4228358193) (lf 4228358193)) (node (lf 7315693613) (lf 7674674287159932289060) (lf 7315693613) (lf 7315693613)) (lf 139647037456428)) (node (node (lf 270361) (lf 1035953265466703926) (lf 270361) (lf 270361)) (node (lf 5302214723) (lf 792710506405560332) (lf 5302214723) (lf 5302214723)) (node (lf 17248887001) (lf 7674701319752812838968) (lf 17248887001) (lf 17248887001)) (lf 963857187447603230)) (node (node (lf 12550791339) (lf 9371927887421373104206) (lf 12550791339) (lf 12550791339)) (node (lf 14698602707) (lf 720658409925640214) (lf 14698602707) (lf 14698602707)) (lf 3293463) (lf 9371981904228622581790)))) (node (node (node (node (lf 1335431) (lf 117653515960364) (lf 1335431) (lf 1335431)) (node (lf 91277957943850287122169894) (lf 1035947768579670106) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1777879) (lf 1153022669743390742) (lf 1777879) (lf 1777879)) (lf 3457327)) (node (node (lf 113810124955787) (lf 981880382318624814) (lf 113810124955787) (lf 113810124955787)) (node (lf 9224227824150620029098) (lf 1022424878290599968) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 108203214782563847118798886) (lf 7010591498306157215776) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359091)) (node (node (lf 1319053) (lf 981902372551442484) (lf 1319053) (lf 1319053)) (node (lf 11953832472922519257092) (lf 1022435875957178438) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911055) (lf 7674701309857208188966) (lf 16040911055) (lf 16040911055)) (lf 139647037456438)) (node (node (lf 1368103) (lf 927843785336537146) (lf 1368103) (lf 1368103)) (node (lf 130306155323589) (lf 1153006176531857422) (lf 130306155323589) (lf 130306155323589)) (node (lf 14020088513050675216444) (lf 1153035866433257532) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 1026907583170379806))) (node (node (node (lf 1368199) (lf 918836583665713196) (lf 1368199) (lf 1368199)) (node (lf 62125695688749) (lf 1022401787203895308) (lf 62125695688749) (lf 62125695688749)) (node (lf 745559) (lf 6125039693076896153626) (lf 745559) (lf 745559)) (lf 3473723)) (node (node (lf 3288604689) (lf 8043699246124900122670) (lf 3288604689) (lf 3288604689)) (node (lf 16980091067) (lf 1044959919126413348) (lf 16980091067) (lf 16980091067)) (node (lf 15638241481) (lf 855771896305139744) (lf 15638241481) (lf 15638241481)) (lf 3441023)) (node (node (lf 34636696870935) (lf 927843783054671926) (lf 34636696870935) (lf 34636696870935)) (node (lf 7896134315035445444742) (lf 6789041407241773760524) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811059) (lf 1153024870511509552) (lf 811059) (lf 811059)) (lf 963883579015348302)) (node (node (lf 3288670247) (lf 1135009369001164858) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967751) (lf 792711605917188110) (lf 131405666967751) (lf 131405666967751)) (node (lf 3162371) (lf 140751447752784) (lf 3162371) (lf 3162371)) (lf 7896044219945569435678))) (node (node (node (lf 1646761) (lf 113257214492716) (lf 1646761) (lf 1646761)) (node (lf 12550824099) (lf 1022399588314824718) (lf 12550824099) (lf 12550824099)) (node (lf 5839118367) (lf 7674692296060883664922) (lf 5839118367) (lf 5839118367)) (lf 3260743)) (node (node (lf 84022336846697872777953286) (lf 1026916380069101614) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576082975) (lf 1022431476434206768) (lf 34638576082975) (lf 34638576082975)) (node (lf 1958091) (lf 140748226527264) (lf 1958091) (lf 1958091)) (lf 3624239111)) (node (node (lf 105014032031895) (lf 113257214492726) (lf 105014032031895) (lf 105014032031895)) (node (lf 14027399367) (lf 720652912367501324) (lf 14027399367) (lf 14027399367)) (node (lf 8523800631) (lf 8560226095687728234544) (lf 8523800631) (lf 8523800631)) (lf 126452897808486)) (node (node (lf 12416589993) (lf 9371972922318135263308) (lf 12416589993) (lf 12416589993)) (node (lf 114912791199944) (lf 5903651740395191353366) (lf 114912791199944) (lf 114912791199944)) (lf 3260685) (lf 8043744273325080887326))) (node (node (node (lf 1155085) (lf 1144040757645852716) (lf 1155085) (lf 1155085)) (node (lf 3825655861) (lf 846759199962005526) (lf 3825655861) (lf 3825655861)) (node (lf 811043) (lf 7231871362397781671968) (lf 811043) (lf 811043)) (lf 3539303)) (node (node (lf 10404369013426501148690) (lf 981886979388424244) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228259873) (lf 882808887701962812) (lf 4228259873) (lf 4228259873)) (node (lf 16980484325) (lf 846766896073637924) (lf 16980484325) (lf 16980484325)) (lf 1144009971924451374)) (node (node (lf 2617548835) (lf 1144040757645852726) (lf 2617548835) (lf 2617548835)) (node (lf 14698520779) (lf 7305739392490930634764) (lf 14698520779) (lf 14698520779)) (node (lf 140753999036632) (lf 7674737348549831868472) (lf 140753999036632) (lf 140753999036632)) (lf 1134993975837818910)) (node (node (lf 837765199679471754) (lf 9371981930616901648462) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14497235140) (lf 7674584207470803320854) (lf 14497235140) (lf 14497235140)) (lf 3244315) (lf 95661001654316)))) (node (node (node (node (lf 1597603) (lf 7516618796) (lf 1597603) (lf 1597603)) (node (lf 105015240155303) (lf 1144034160576168026) (lf 105015240155303) (lf 105015240155303)) (node (lf 6241869907) (lf 7674701301061115166742) (lf 6241869907) (lf 6241869907)) (lf 3424565)) (node (node (lf 7600770206283894702214) (lf 1135002771930923054) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224227823600260169882) (lf 124805307924512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394278) (lf 8560118000500578123808) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3449251)) (node (node (lf 103364831690892) (lf 119854284357684) (lf 103364831690892) (lf 103364831690892)) (node (lf 13758931139) (lf 1022435876628267088) (lf 13758931139) (lf 13758931139)) (node (lf 16040714415) (lf 7010591507102250238000) (lf 16040714415) (lf 16040714415)) (lf 1026922978682372154)) (node (node (lf 88858040197222780681601030) (lf 963872582355566650) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 936861435992506508) (lf 6789122473134578204686) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140754468946108) (lf 1153049060572987452) (lf 140754468946108) (lf 140754468946108)) (lf 837756396002263070))) (node (node (node (lf 204805) (lf 1035930175722176556) (lf 204805) (lf 204805)) (node (lf 7583703057) (lf 1022413881831981068) (lf 7583703057) (lf 7583703057)) (node (lf 712783) (lf 7231844337501482516506) (lf 712783) (lf 712783)) (lf 3408193)) (node (node (lf 10805715087) (lf 7896134300734210031662) (lf 10805715087) (lf 10805715087)) (node (lf 4228341807) (lf 846767996055027750) (lf 4228341807) (lf 4228341807)) (node (lf 893027) (lf 7674728328156437577760) (lf 893027) (lf 893027)) (lf 86870478733342)) (node (node (lf 4228112411) (lf 102262098051126) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 6493929530858903093260) (lf 1646665) (lf 1646665)) (node (lf 2023635) (lf 8560145030894435418160) (lf 2023635) (lf 2023635)) (lf 113258758275150)) (node (node (lf 3825541157) (lf 8412643151291691417676) (lf 3825541157) (lf 3825541157)) (node (lf 936862535504150670) (lf 828740402936217614) (lf 936862535504150670) (lf 936862535504150670)) (lf 3416479) (lf 9297996769550045495326))) (node (node (node (lf 1812045835) (lf 1026938369496236076) (lf 1812045835) (lf 1812045835)) (node (lf 64325255864357) (lf 1022413881966198798) (lf 64325255864357) (lf 64325255864357)) (node (lf 761937) (lf 6493992592248802672672) (lf 761937) (lf 761937)) (lf 3457357)) (node (node (lf 14362534022) (lf 1144009971320356910) (lf 14362534022) (lf 14362534022)) (node (lf 140200551866543) (lf 140752723509296) (lf 140200551866543) (lf 140200551866543)) (node (lf 1663147) (lf 6936768495413189017636) (lf 1663147) (lf 1663147)) (lf 119855827861548)) (node (node (lf 720663361889681550) (lf 117655261069366) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14564270277) (lf 7231862344203410636812) (lf 14564270277) (lf 14564270277)) (node (lf 2089207) (lf 1044931877553274928) (lf 2089207) (lf 2089207)) (lf 139647037456496)) (node (node (lf 1400875) (lf 9372081008709192351820) (lf 1400875) (lf 1400875)) (node (lf 114912791167120) (lf 6125039690877872898070) (lf 114912791167120) (lf 114912791167120)) (lf 3211535) (lf 981871587702292510))) (node (node (node (lf 9887797121270329483268) (lf 95661135921198) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11511025036863824265240) (lf 1022435872735952918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859747) (lf 1153012774809681952) (lf 1859747) (lf 1859747)) (lf 3342697)) (node (node (lf 14698143899) (lf 1144016568389681204) (lf 14698143899) (lf 14698143899)) (node (lf 3825606689) (lf 1022431477239513148) (lf 3825606689) (lf 3825606689)) (node (lf 1957999) (lf 8560226089090658467876) (lf 1957999) (lf 1957999)) (lf 112155286732807)) (node (node (lf 12013854883) (lf 7600977394952135344186) (lf 12013854883) (lf 12013854883)) (node (lf 13893197963) (lf 1153024868095590412) (lf 13893197963) (lf 13893197963)) (node (lf 140753059381432) (lf 8560226100085774745656) (lf 140753059381432) (lf 140753059381432)) (lf 6862972508620426952734)) (node (node (lf 33538124849165) (lf 8412697199984778100822) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106488855) (lf 6936768487716607623190) (lf 48934106488855) (lf 48934106488855)) (lf 3227941) (lf 927837185984806956)))) (node (node (node (node (lf 565253) (lf 112155286749228) (lf 565253) (lf 565253)) (node (lf 7010555477762724118670) (lf 1144039658134306916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 137453652033690) (lf 8560172038198548529174) (lf 137453652033690) (lf 137453652033690)) (lf 3424567)) (node (node (lf 1187857) (lf 7896044228741662457902) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 1022413883442593828) (lf 8389107771) (lf 8389107771)) (node (lf 62129454243941) (lf 7674692299359418548256) (lf 62129454243941) (lf 62129454243941)) (lf 3391869)) (node (node (lf 34636831121435) (lf 1135032458745249844) (lf 34636831121435) (lf 34636831121435)) (node (lf 1630279) (lf 124809066020952) (lf 1630279) (lf 1630279)) (node (lf 13577312605488510795824) (lf 8560118009296671146032) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 927853678659469319)) (node (node (lf 127005338427555) (lf 981886980865081402) (lf 127005338427555) (lf 127005338427555)) (node (lf 1062963875027648652) (lf 720654011879129102) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 141304358887615) (lf 140750239793214) (lf 141304358887615) (lf 141304358887615)) (lf 981871586225602590))) (node (node (node (lf 598041) (lf 963882476215304236) (lf 598041) (lf 598041)) (node (lf 97318457376912) (lf 1022421578413490188) (lf 97318457376912) (lf 97318457376912)) (node (lf 647199) (lf 7010555466210603302938) (lf 647199) (lf 647199)) (lf 3178821)) (node (node (lf 11879456909) (lf 9298086850338686091310) (lf 11879456909) (lf 11879456909)) (node (lf 4228309023) (lf 1022431475763118118) (lf 4228309023) (lf 4228309023)) (node (lf 811051) (lf 1153030366995988512) (lf 811051) (lf 811051)) (lf 1035914784774340638)) (node (node (lf 4228112399) (lf 963882476215304246) (lf 4228112399) (lf 4228112399)) (node (lf 7047028807) (lf 6125039685380314759180) (lf 7047028807) (lf 7047028807)) (node (lf 1859763) (lf 882802290162434096) (lf 1859763) (lf 1859763)) (lf 117656804786262)) (node (node (lf 7046897705) (lf 9298122895628379537484) (lf 7046897705) (lf 7046897705)) (node (lf 1071970524325265550) (lf 1153024868229808142) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 3211529) (lf 918821192918990878))) (node (node (node (lf 2885902347) (lf 1026940568519524396) (lf 2885902347) (lf 2885902347)) (node (lf 34638441930791) (lf 1022431474152505358) (lf 34638441930791) (lf 34638441930791)) (node (lf 663585) (lf 7231862355198526914592) (lf 663585) (lf 663585)) (lf 3318163)) (node (node (lf 5972893719) (lf 117653515976756) (lf 5972893719) (lf 5972893719)) (node (lf 139650796044462) (lf 1022425979412856888) (lf 139650796044462) (lf 139650796044462)) (node (lf 8389533805) (lf 8560081973902582349860) (lf 8389533805) (lf 8389533805)) (lf 7516553221)) (node (node (lf 1318945) (lf 1035947767908483126) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 6936768482219049484300) (lf 15638143177) (lf 15638143177)) (node (lf 17114783959) (lf 7231970454783723536440) (lf 17114783959) (lf 17114783959)) (lf 86865042833438)) (node (node (lf 3020251147) (lf 9298122896727891165262) (lf 3020251147) (lf 3020251147)) (node (lf 6107586579) (lf 7010483406417541988374) (lf 6107586579) (lf 6107586579)) (lf 3162391) (lf 9298185920734395400222))) (node (node (node (lf 43433863667727) (lf 1026916379263402030) (lf 43433863667727) (lf 43433863667727)) (node (lf 94905178124558541550665770) (lf 1022431474957811738) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 107598678076773038304280612) (lf 7231916398394055458848) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3285391)) (node (node (lf 102815008776331) (lf 1026932871938015284) (lf 102815008776331) (lf 102815008776331)) (node (lf 1441185969377509408) (lf 1044938474623098940) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 7584210991) (lf 8560081975002093977638) (lf 7584210991) (lf 7584210991)) (lf 138547525812276)) (node (node (lf 88253503491431971867082756) (lf 8486421110491804434490) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 5903633721598635327502) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007675) (lf 7969849227131725791292) (lf 1007675) (lf 1007675)) (lf 8043564129339985739806)) (node (node (lf 90673421238059478307651596) (lf 9298185951520720978006) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1108004270019068102) (lf 792716003963699222) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227943) (lf 1035923578652311596))))))
set_option maxRecDepth 524288 in
private def p21833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x160c7104df7805e37da713c4711c4d37d60188df49c13145c7044dc38b0a370a077c58501dd192605e8648834300bc0d041a5805e06920d4c02f03510cce0188332866300c4198432f80620cba19ac031066916962c185a48b47160c2d145a78b06169a2d0c5830b4116a62c185a8834f00bc0d344218b0a108220fc585083d0a5e2c38296883b161420e44238b0a108a726c5851c99165e2c08596861711d418540998056026204ec02b0139126e239849a81af00b406b40d9805a036204dc02b013502560158094812f00ac04b40d5805a0352242c4710909121e2388486893311cc24c449788e6125a24ac47309290a3e2c3828e8523161c14842938b0e0a4a14ac587052937462bc8dd0891311c42444e418b0a3902712c02f1c492d6e0fa81f116b516be2d7800a9d43155c2b84d139a2614646884e9f9d3e08c411988029d3f235411688709d3b0ccc23a83090a8539f626a84d300da3872672cca71aca0bdc6974cd384de39f40be8ce5091a334a74dc5350add01ae03580969d3300ac01782229d2f139c0be81fa9d2b156c20785729d27103c200437786ee023c0364e918a7209e42b84e8f86da0eea746c3e30a8539fe023800f031118c6318863d1cfd38de2bc8e368c5311ac2828553032a123a2cec5790b3916ee2dd86289d1718341074e898a8a13942c6c5790b193a1e30c86078d12181a742c165153537e60f08dbe8b1f15e42c74dcb83c2372a2cec58d1bf2167271bce370c513a0e353863b05f139f60be8e7c9d0309442a14e7f8d66152a73ec4e708d21524153824504de11fc12c86678cce1a2430c4e7b83ba0a746df4e79848a09bc1334e778c1e18ba73ac47b165139ce0d68ac0842b085410d82969cd3010c73480769ce30f5431a4e6f881e0ffa736c6890ccd170634a85c1008539ae33286970d45068e10b81a28bbf1a642ef4e698b9616fa733c42f086210cc4f04e6593b227f421b89e693b310e421e89d89cc7091c12488e49cc309a4357861f8d2e187a348c5490d2e1a4429946158d4218522eac6990ba9172e34d85ca9cbf030c0284e5d86b615ba72dc0c500a13966154829f11e1395e02181810bea16fa72ac02b045117de34a85f68e9b1d340284e53817601426ddcdbb05f13946062816c8b2b16042ca4e4f818605b2726c3e30839392e06380509bff18f4318466d8c421a2433644c3898637fc3174dfd8afe0b346fe46a9845a084a165c57f04920b2c13f459d8d5218a4295c57b0b3a14ac13f4e4987aa1a726dfc57f056a37f220dc57f057203a46df82810982106a723cd8b1a56391606383d9009e09026dfc2b91b7d38062358e009c8702e404b4e4189a614f42114e3f87de0c5c00c4e3d893e147271dc36d072938e61ac80509bb30abc2c38dd88bd71a642f545c38b86010a6dac58709ae07ac0f68db48c4f197c31345bb8b76180a33ec67d098538862af85a0884b161c2a0824f1c42109234fc587083e150414b45b78b6e1a7a1e2c3c50a3d38de2dd869d0b1938d60f384d89c67161c0f382d70a2a16a429c82969c63024c1dd46ab86360e5232ec6ab0cb937762c38ddc9c5f15e427582ab045a1644716c2fd080f1a7c3508636847b0f9400c42398b0e0b642d4408b811608e211dc23d009608ea200c4070a6e1002169c5090af6153c169859c9c570ddc1b980188a9715ec2a585010b39124623584909c5311cc287832d0ac2126a713c1c703821212712c47308ee068a33cc5bb0cf2130a2ccc5870b31388e1bd8e2186f2006270fc2330a39387623a84770031386e1e38d9a8caf1a2432b4e1987820eea70bc51d1c2b1a7c35086829c2736e43404599855e1662708c4fb1c1f15ec2ce4e0d8466147a705c47109de12126fdc5871bf5382604981e705aa0892308cdf90d5116e62dc86109c0f0bc4133460d8c1a19ae34b866a9c0b07841074e0383b208bc107467b8cf6130a700c321092137fe344867c9bfb092413f4dfb81ea0a5a6fcc6ab0d39183e344860e9bef068428881a48b8719fc2e14df5860a0cc26f9c1c102e20622078c02f0386085c0d040ef87ce107a002c0f1000a03ba6f8c5390a820ffa6f7cdef18f206fc6444def837606f464b4cbd9bde32ec1a08cc4996b32d465e8339197532d619f8345196937be1a48345196d37b61a6834f072937ae01781c500a133466688519198d37a623985830aba150a2fac69b0be9379e0e0802f02e20692324c0bf0182320a298c6990c91106e298841a8d1f0d7402844b7896e164c34e85bb0c521a3c13f84bf0a6512de25b84bb0a6609fc34886970c59379628b83be9bc7156c20883fe87ab1aac31443cf879e01341ea4dc988d215242738dc89bc309bc17d4ddf8b021662241c4710905377614984cb0b31375e2f186950bb128962c280f706de1082501c3e313d716141b784228fc7375c3f18a25086610f421c8a0f13d6280c6e2c58501ee37126edc5811bb313cc2cc4dd78882289231dc5b90c7537362c28dcc9bab16146e24dd388e20c6c2444dd18a8e13ac156858c9b8f0a042938dc69b9f1ab4315c6a10c5537361f383750839372e123827e9b9305f42404dc7850612ec2c64dc586ea370e1f384249b83130c356867b8d4219ea6dfc57d01d20a0a6dec22d0a120b1417c859d1b7718d46dcc6ab0d5136de27582ab0b2136d621183e90031) (ReplayFast.packedGroup 6 0x3c1406283d706b60d3c1ae8e511eea01d477382db028a052c7b181a713b608c46d88eac9ab7356c21784371171356e4608431116d276e6ad8d491aaa2ecc680848d07e60eac4ed4db1818a0f5c7b184cf06b610846d882331aaa11546ac4e21899e13141ce4db18ff210bc3fd407580ea3d9411982311c42133c2af85a51d4a39a43fb843f08621d6c3fd81451b85344e1ea87ff8c6a0bea03acf65046608dc11a82311d4a39a477380751eee39740b38f73038a074c0e58d130943009c22f8db119f205bc3ff801d0942127c72b4e5d846608c472e4f7780ea3d9411982311d4a39a472e82791ee70bdc22f8d789cbb331c1e387f680eb3d9411982370462157c73483cf06fa3dcc72e83d7017603045d18b5300aa01d42e485d5010210fc7a34f75809e012c1eb4f739eca059473483cf046608dc118855f1ed60f5c72ec35d1cb93dae0608f751ee601547b54f75817611645e64f7381820df404085d70b9601dc7b5c45916f93d962af85a51d4a39a47b983cf1ec60df47b28d5506b60f5c04f80c5017603046458bb316d6059402a80730b9217547b580809ee73a9411d8f6e9ee3331c22b8cce9edf35447b6c4571ab13dae1188f631eca35541ad83d7018a3da66458f6788b235627b2c40b08ba322c72880c502920f5c1a784009ec7031c1eb804f047d3d866f084071ebf137c2a382a90b193d3e32f86389e8b06dc00e802501ba170a795c5590a8502d605a8f2a9e873d0c7a78f4519593d761d883d69eb705d40c44f599dbe150a7abc40f06653d561fd80d69e8732c41a28f4319513d4e02584b29e873d3c7a14f519e9201d27a7c455195d3d3620c85ee9e97098c0b7819a9e8301547a04f498b96175a7a3c05501093d060418f410bad3d162b38cb28bdf032407680d10bc617ba7a1c3ed19593d062e580729e7f015c03880ed1e7b17ac2e4452b9b720f542954f3b8c6e18d43158db90a553ce62bf8f390cca18bc358852a9e7314a42978f379c1e373e6e7827e9e6b07240c44f338396061a798c24504de0962797c8f5053a2062796c2a7053620e2795c06100f53ca616f809305c13c9e1f384029e4b03240674f2380ba020a790c5bf0c0212a278fcc871aa6119c6a64f1d83c2084a34bc34d0d2d3c6e155829f0552202204dc0b701353c6630b825a8cb70afc32d4f17878626f2140c24705360a02206c5c30819196e06685551e21103632d840c9e2b13a42c84f13858638ba788c26f048a09a2787c98f07862602349c29f0d253c360be854908fd3c2e0be82589e0313a47804f0989ca13ac4334f078a2a0b5c2d44de1855237824abc5a50b4e14e44ab4f058aae1692781c55909353c0627588448cdb19b41334eff83da0a4a77ec49d092d3bee2a3858e8597077415282ca9df317042ec461b84920a02299c61b0a653bde0e281a692af134414747a58f4a10d44ab89609deb08b417c4317862e0fba760cec10b51255e21d843f12ae37344a74ef3853a07741414ef18a2e1362777c28905c137761578ddc9ddb07b411e4eeb86de3932774c4ab1b6d3b9e2ae850d0b413b9627582ab0b193b8e25585709dc30f8c1f746118c22163276fc17503093b7627a84d89daf091c1518ed69db70c141974ed9885a0f0c6d74ed78b1a39241404ed587c20fba65fccc7197e0e9c5d14ed387c2150a768c1c703413b3e0bb81a09d9b190c1894ecb861e3b2631980429d8f0d441a9856e9d8b079c1144ec380d20252760c4d105253afe0e782789d7b089411381e503493aee0f3828e9d73091c1404eb780d2027275ac3e31d670c6c1f746ab89e21aaa04bc069012d3ac626485949d5f1454756c5570b413aae1b7841c9d5313bc2ca4ea786ea3932752c5151c413a8e2168e8d89d2162a6dbc4f11b6d39a62898e209c0713cc2ca4dcb89e60e6a6e3c1c9031936f60e884b29b6f0c6c24146a187ce107234dc5570d33144c2d043b7899e0eda34bc30506651a5600d8e68896f15e425b46938af2371a344c57b1b791a1e2c28e8c842b161c10a467f8afe372a0d1c02f034519f60e78e5e8cef15e46db467589fe380a339c1cb04f1198e05f8240850715fc141447d88d211f20c0c01d0301060e00e818282ff00740bf430f803e0c3a188c01f062101d600d807480e3006c0384073803601ca03bc01b00ed034601280d081a7009406940cf804a033a040c0230101021601180848107008c041408980460222043c023010d066601381988337009c0cd4197804e065a189c01f06250c960148324864f00a4193432380520c8a247c46b091d181635086048cc31a84331400b8cfe002a2fcc67f0bf1173e33f85ce8bb719fc2ed464f8cfe193a326c6950ce5190e34a86428bff1a542ff45e38d2a178a31ec6950c99188e31e86228c3718f430d46098c7a182232cc6610cb11996344867c8cbf1a2434346178d2e185a323c6970cc918ce31986468ca718cc33b46418c66194a300c65f0ce917f632f86008bf7197c2fd45b18d3616c22f6c69b0c81171e34d85ec8b5f1a642d745c58d3217f2299c6930a65010e2e380428b7f171402145bd8b7e010a2d9c5bd0085002e2d9800a8b6b16d400545b18b62002a13fc57f04fd0a062bf8280850b15fc142458b8af2162a2c9c5790b2516462bc859088ff11a423f448188d21202035c02b00d5390e0158e429c43)) (q (ReplayFast.packedGroup 6 0x14282bc1c9048141560e48184a0a70fcc1d28322a0a3009406f85c0830306cc23d816f0301413e2ac8494a09b145c1dc504b837e03942e04003803e190c2e08003061d41261c38f408d1f07443475047818a0f627ebcfd704b5168e28a82db0b45411607c8e1ca08708cc77290419c2a147a81fc2310a3940f623a84730a7a14d41ff901f869e0cc2113cff50192407a10fc22709a2087a109c4ff042540ee23584f90cf140e62778ddea06f132c6ef50358d5a18ac30d50339c3a0c142a1824f0031025e05b8096a06305f466b502f8b96405a816c04b02d9179e13b85e7019d3f267e484a680cf0cbc0338332a0570e14814c0552051374e2788dd2a05302840395013874a404a2e1c01f0682170a813c4631a5540961a880509fef01747fb502382663fda810c3b1065d19063208042846b0e0c11a901ca03f375c067464b864e192c188501d815a0e0c039501b8282035280cc385202f015c03950158abe3fba809c33b0645179e31385e6a0230e841eb500f838a09e2806c0550142020a805c11902d940262328d2aa007172c2f69002a00f0f8c20f50058d8e01422d3c5130b4d400e1c3830f000e01ca800c38700e53ffe1ad80c507a10c1e183831c9ffb00a41818eca80cf143c24b406580ca019c26c4ffb875204a40414ff983823ed27fbc3a701053fd60968f2282a305447614ff386b60f627f8c33906060c8c187864b8bda192a7f7c5130b513fb614d82b70cfd3fae16d81a08a570aec0ee852a9fd3153c160826f1b76383a100c3f701a107e60fc84bb04013f9e0d6816f03051a3e063868e8cc30174040447f88fe19843344fe59fca2b2417b8ada9fcb0bcc17a8ac480d301a470e4fe39fc605943dc4fe3856a05943d44fe1805a387407980d49ce7028c52f4a9d953a39cc5574fdf80ae01c27eec47108ee3cd254ec1b903662a727edc0a9016229127ecc47108ee3cca7ebc3d50c253f5623d8a8e9fa7036c0684fd1805200945394fcf9512118c5724fcd8a6a14f42014b1f88e611dc0d24b17962e119c2328b1e962f2c642318b169f9711c423b8189839a06227e4c6010b7d3f1e021863306253f161aa80c107220f627e1c47108e6012402384b29f832b9c17b8ad49f7f2a5c57282f715a53b1e29a8ec680c7018c70e4fbd856616a27ddc0fb0031264e21c8992844b131426582249f7305dc1284fb7838a06927dac171030912660e181d109313ece2a3854510fd3ec60c48df3039a125a147c24f03d60a3a7d7c49b1da21252241c489039a120a7d6c3c9078e22aa7d5c0b71d853ea66da8294884b15042124fa78a9e383a0c6c1cb03193e962ed85f08a6705f42994fa38a2608e27d0cee51c2a387a7cfc32d01aa10227cec5ab1c053e6e6418cab05d6324a7ccc6a50cbe146a212c42306f610927cbc3e707fd3e56196856107fd3e4e2db858c9f2337fc3598e0e9f1f0b047074f8d893e13e470f4f8b9c1e12f413f4f89846607ea70fc4e31c3d14ce79882450a653e1e0e6818c9f0b0d6418e4f8389f60aec79c4f819ce20be27bfc23305f13dee0ee827e9ef305c40d04eed8a822d4c77682949ee70dbc1bc831c9ee3198434144b18c121a32257c4f1072a0e7424180c1096212bc0284f6b8a6e15d27a8c5470546163277bc0fd140527ae1f389ea9d9f19bc311826a9d4312b4767849a9a2304b47a04cd18646177632085dc873f17a42d94397873e13241cb4b53849e07ac14a49db8bf619122f4c5df0b8a033c0cb8119040602522e9c0b71c710ef632085e8876f0edc1de44a18a1a16a211fc2c5056e0af449d4235861e18cc2e9407593b608d47b8823519a208fc11982370462276c03a869b1d5e0f5c1e784a1017603041be811917462d4c02a8f51010112867c0843f1ef108d611f816519a208cc11b82311dce1a6c757823507ae3dac1e7423588ba117c0b38233046e08d41188f731b5a15b477b84a099a308fc1198237046a08c44ed8ee7009e3a84668816708be11747b98dad06be3abc0d384a18ce612846884f799f0210dc3be4cd1998e334422d835f19953a861ae835b0aae15ba11fc9db1d420f1c7bc8eaf047d3de675083a100ea3b9c19a8f7907ae031c05d8d4907562eca7bccea1078e35446d383ab17963dec11d4ea19d420df41e48eaf1ef208ec6a84f798d360f3a11fc04d009e08fc6458d5108ba0d6c6aa4f77818e0f62750c9db1ef23a8422f845d1d5e3dfc7bb804d009e0d6c11f8d509eff08ec6aa4f778aae1a6c7bb8d511efb03041eb4f77817e3dda750cc8b017e3abc7504f7993b63de40b483cd19162d4c66380a117463dec34d8f629ef33de4757823a9d4308fc0e781d11d413dee28a821b0b4d3de64ed8b6b1916059422f845d1aa235541ad8f41176602ec34d83d693b701d477389db0aae1a6c75785a51ef2013406180b7066a3dec1e38f7d08ae3dfc7c0c8b708761dea7bec5570b4a051403a89db0d363abc7bc80c3016e3b9c02683351ef6115c7be8f7f846235627bec3c9078e356c50188aa9ef72f2c6a88da704620eac45b843b07f21dec0a48c269ef3155c2d084cf0b4a3abc34d89db00ea05b40a284211ab608c47b78f77847e073c0e885709ecb08cc0384f3f87c603dc20f4ea58b9a01ca747c5131d1d397628a82db0b4d395e26284cf0735276e34d89da9b6304c420c8f3e93b7) (q (ReplayFast.packedGroup 6 0xf1c4c683bb00fa084c0ec8836a2d30db4218898ca2cf10a4077899ca2cb26a42d58074a2c326a403a90fd114608c48b084e10792147c34185b701de267421391630b5626aa8b1c677106d45864d484fb09fe26b487e88a2a2bf10cc4d6515d886626728adc5570b51456602a8080a2af0bbc6b4510d83ce44328aac0f520f5454e0e182288017002c2f880eaa1bf079c07a90de9de3079c77851518cbe18ba869d0d31cf5453e1b286649ff3382c7fc8496a04701748114dcb89a6372a8a6c55f0b49174e01585d2873f009c1cf5033806240ca261c1e1098637e224ac55d0929452e1e0839aa29316ec13f5147812637928a2c4fd078e146a8a1c1e104fd0f1627083c4a28339342648dde9cd710cc50a462d8c3e18b22c5ce6b0b1544fe14d8258a27b0c1418e513b878e147a89cc3c909c2147a89bc429085a21022dac01d0b6a3f9a135c027004a09aa4dbc3c7079226da89ac3c911f144c628b913089af135c111513387e217ba898c093044544be0ee912e9d633ac42104f8b84920b347c5512f89f637f2896d05b0c21392613f8e490b25418e27d9062a2570a4c2689104a253137c2c54f199e321a8a893c1dd1bf9449607b90ec9f3f03dc7cf5123855e4282890c2af210d3e7e2b08f9e8ccf03dc6e1425d8cce097279bc2d10a12078479b511fa0da133c350511d8c563dea868c36921a103ee07d837b0845163e151858ea23703dc07751198abe150a88bc52b0c05442e283910aa22713b4889467b8c5612fc33d50a181fa428288ac0fd1ba9444e28383631e71444628a906ca207101c881510f87aa3dea836c55f0b51087e049821e9f17416c8364e0d89c63832344c2a70d1118b631686af1f154436046806c8b1f163c33f510b89d60aac3084e358b06145471a510986de1a8284ec2d902024272883c2b904fd44162af8238a2070aac77a510188ca352a7d7c2db1fdd0cae1958fae9d770b5c75d50f9845643e224ac50d092943fe1189096a1fb157c87950fb846213fc28f50f982ca0afc17f50f78abe0ffa87ac165057e0bea879c51505b616a277ac2bd1de943c61ea84bea1df134c2a144bf897e14bc13f50ed86ea10822e8c2770ba201ca875c5af0b9143a624e826d0ae9439e4b282bd119543961a485c0a1c7145c1dd45d18c4e1742870c1e721bf0b5414950dd84de3dfa86dc86b093e21ba86cc5390ae9435e2788484a1ab09bc17c50d39c923b92868c50b0cc93be679180e11df1096e137825a929b13f44a650cf846213fc1418f1d023a0bf2866c881045a205a865c861045a231a7bfcee5080e0aac7bf4ef986923be2240c4811e613a0600b8e8085070adc0f08282a1930c340378396a18f139c23e44818cce1202862c3e70a85430e17882f719493e0614e8f811ef53bf615b8d228c1b13fc307865f0cea3bf470f448f841e183424750c18c1e197c107851d1dfb063c77e50bf81b617ba85ec1e104623e0413f45b58bf616d285dc50d0aba125a85cc23305f9186e689861aa16f0eec1b0866486ff0dfc28f4bab82522eaa85ac36d073532be17a82e7195d42ce15e82fca16330c40988bd8a15f2e6c09d8be0a15b1fa4855c2310f0142a65cf813b17cd429e8538bdb02762e5a853c12702522e0a1e2c4fd0789429616b90a383ce0a4a850c41f0842150426b8294a13f0a9c68a509d852e134426b85a90a6e108a647cd5d1a2e0bd4647509b898a133c1ca5099a06e0a5284bc4ff0a39425625590898ab2125a30ac6150c6d235e46b908910e5424e1a48fc8865700c41958018a12308cc818c2a72061423e26784229ee3127c5134f0d89ba127c7c68f711e1942360e8824091af08cc11688d682b700b4015815aa117031c120469f8d3e135c210508984622012721c2211c8608a2843c0f50525421669482e91909420e84182bd057e1e02841c7a70586225a840c4e303fd41fe05c82408913122424181849c63145c718507d85823e9a83dc1e705aa0a5a83cc6790d0141de0f08249032a1886133820f0c1e1882745c50504623a2a7d4c1011f5141d62a78db907aa383c25e8dbea07f13fc81f506786f23eec210837b00310de61f4837908393a2e0ca8e8b20cd41be14d84dd20de16ec7bd507389f60a9c1198fe8a0e30a7c0f08e891c9236fa837c17d03ba3e22836c29f0b1a1a741ea82bb0a9e36fc25e8610a0bb1a7425e905ca0d70d4c1974e3d846238f223fc4dd093e11fc8335069855a07641178dd11d2e182630486a68c2318447075067893e18a27bdc24705423dea6e0c57b1b81418e26f90629ffb0ce47fe45e781ba179a795c4731e553a8629c8ea09d3b00c474e4dfd8a9e37f2830c29b20c1412e1a5904aa0930284824504389be410a81fc4df207d089e09682268a570a742955023814e408a801c0a92005264e21989929a2302846884fa789f63e9a829c33d20a5396e0168e5a9fef029c7fb4ffb814e3fea100c0df04013d060508f408ba7074c2e95057817e415a7bcc55f1e0d3d1e0508f469e03137c7804f0989be3c220d1c1c3034507060e08f78894315742504edb869a3b6a6fac34d1be93e4628b8093045137f61668f911bf937062358dc10a95419614d823120c13a0e15482311d063d7a831c6111f4d418615b8f811fd9163e6ff86a70b1d417e0b58050a0bb0f5413f505b896a12ec79b5059839e) (ReplayFast.packedGroup 6 0x43c413c90db0466073c543448189023edc048ce310e9a11c423a831d1bb609e4023804b039e0abc08a91491b9638741eb808f01223ca47f188d715951206718874d162a461c23884751f6e0c746ed848102223eea240c74d08e211d418e8ddb05320c34239896f143a21bc27389250a9205f42404fb7809e09e2718d1871f6e38c28c7d19116193eee8c78a909c6328a42d68e3116513ede3a6919306ae3edc58a91870a6a14fc29d84730b5a2c9c2078e9d0b162b0c7dd5193a30e16b474d4b21867e0cf459051919636123455f518f950a123454c4fb7962a461c23980310ea616b4561cac316512c5623984771f6d2b0e561848d162946368c5907a9ee30e1c34a4f338a7a0fba377c70f0ea60654377474d88ee11c4799874c9d8f45b42cf4e3188e211cc7b8474d9c621d32742c1cf211538c629e856b07dd2c2e5948b0b08f62ac23a6d18d08e611dc0e781a5230e134c238847516522c2c5588ac308f628744b68195091a3a144698b150fc23b1c3a68e3106613f567ea8a98a31b461c2388b2916162ac456b847b143e08cc435518b81fe38728bfc4d50a7e45fc14a50f1943e43c4494516d89aa14fc8b65189829605b23c1c899057e1e0a8c3c1d304f146165558a3307062a9a8c1c5b71d1146065188a8703e62a0a8bfc6e7208945e68bc8874a2fb070c712517b955a07cc5244a39958a2a840f98a3895bf2ad42468adea2f321942148fbe87230e4418e517796221194586517588e611d41fd8332a2e713a42168590a2e311c43f084d30a7a10d420e8a0c9d0b04647278e84a2df15147728e890552206a3a6c471018e073c1a7874ca2db411414a4fd59faa2a0a8b5c10f020a39f28b4c42714313dc67b88a20a2cf10a421689c68a5b134c263852c9f7710a4509458b88ee11d47dd447d8b1611f24f7c4f909fa27ba12cc24705460962526cab115ae07cc5265165829205b28b1c1c71c49458623884731ea701347a9515f89f23e827ddcfbb1c81436e238847321b53f067e08a98a293043408a8e7ca25b146456b51158b5a15c27f2cfe5151a2a241788a86a2072c1457482f3153543c60be8872a1df077412382f705da452474b4e87848e15240ee817d1d2e3a1c12c50e3955a11ec584509d8ae60d7c6de506d86be12ca729c35b1ca508467a08210a04b0b141188d389e33333c6d984671b5d36b623284631b59164e78c85929d27103c2b74e8d853e16426d3cbcb0756369a726c031005a3a4a389c031005a3a3438a871307ce156c20447139d1a1c54726871b08721c4a726c031005639343888e07086e1c4a703c55f07ce381a726c3751c993e3e289836d077d3a3621784330e261c6c6e1c55f07c2381a045ce31011527ce118910321f526b621c843313f11aa60ec86a8933b153c1608e788a6f267429b89ad13e6370a703c02d006210226e2c737003127ce6e289f3087a44543e44dc5888227ca6e1c537133a26b44f9843908821f424f9c7eb0876281c21f911513e526b64ce8101200d267629b89b10872110421e89970f6a37144c745378a6e267416c89ad131e10dc88d8996935b44944cec99d0f6a10ec21f89971b9a263a4cecea70a6e26744d686c101fa10942ab8e8d07ce383a4d6c537087e26763d282d7117a448c4f88909109e151c4d64537933a381c29b80fd1b8514de29b8e8d887e10dc3e845378a6e1f2421d89dc8a6f3fbc1ba85371d19381e4ce87b51c0e10ec4cb4e07933a1ed480a843f131d26761f1855713393816080909d0a7215047c7466f870a0ea47a0466985ea0bbc6c0462384c6066a2dcc0312049142e2858249056a15540ca85030cd219bc31585b90c4637e47038e049b87370c267906c9f3f0f9c7cf4ecf82ca442a248cecf09213e9e282912c9b8314040ee84ed1b81393628983be9c6f0db48714551869e0cca281c5510a05383e2c290ef084514be2398561065a143c2a18fb9093514b603c839c8a5315fc2c686a50d3a43c472642859c6e0a1225bc52d0a4a14a429784b69b9f3fb48a890fe8b3b077415282bb0a47167429185271b9d148e70785230b390b361668fa6a2bb137c2c6512d859237e40ca8e77041d07ae12781eb052d26b613789ac9c0330540918bbe8a07140c700510b857e3782741c2bd1d0543162c290c4a0bb0aec82d912d20ba1632881cf4f05f9423e217843713c9303e5dd8c0f024632627c7d08f0b513e2e20390f49b6b046c17d428d851a36d20f7c17303dd025e0a1809693cf10fc4f34f138582442a746c0fd084539360f090d08ba302a40b385d08bf317e43124995932a3a324cec99d0b5138560b28f1293d7153c7c549ada2063b924cec0f7211d2636352865f207d1ece1a883328b3f26b44ce859f0f6610fc7268375131926b62cf84350f6526ae0618240932b385487d459f935626342cf91251339167e2cf842f13291a662ab85ab0d3126ae2cf843713290f1611983c49353103c1f0855b07fe37d41f7459f9352167c4d649a99352112488d899c935326344d48375133a167c8af49a98b3e26b4726915c92ff05e412848a384620bf2333c54f1f1d167e2cf855f1fde26342d484cf0862199c4ce459f8b3e053c2af840387c2103c201483784de3a0a2cfd0fd114626a411882b300ea167c8b0897f22ca26ac26f916713d626748b491630d4a183c32f90fb0782)))) (q (q (ReplayFast.packedGroup 6 0x290454b45d3810a174c54d4a7183a60142535c3771c39174e38d83ed0ba5299e1d88df48ba71c6c74d8a6b0ba6299a535c5350ae505062698471098e11d40a0831c94af051c06c49d9818a0f5a437d0590ae11d46239802b005e29745328a6314aa12343a84141821e0e6a042c71b010a050438d89d908e60e846fa886e93b31c6c1aa80c52021050623983a11bea0eac54840858e3611c423a808502822a441a6831d06fa27641c88a9714623d0409d8a6922ea290622a8a9493b311cc6fa807d11cf133426983ba82831c6c238847511ce0d541c8831d06fa27640a08a4293b30e44062807d13b227a60188e7c93b300c4156c2ad02d9239e38d807d11cd02264f4884d054a262a042c07d0e362764042808911cd178e0a480d4840314d42ba4089811211c423a8355063a0df40a0cf4102323942044c391011228dc08280a5072228bc0a08a2d025a3fd42ec85e30401050603e8a4081130e4403e8141145e017451080890072295c0414089872229240628089040645f451a820d147e45945178a2100ba28b41dfc41907f217ba0a0c31f0a6a1334269853d1ca210740a08145077e16a444c4089872201f45178a2100ba022452bc5d90bc608045168a41805a39f2510c0c5026604b451f916514590806064820107da291a50ec47108e636f2042c47108e611d4549835507220c74518837d0036015405080731e8217342e481190baa02141018a1d22c62a141048dbd150d287654c8a1d07da2a5250ec33f0046412c5448fd9150606e482880d514d127664ec8457152d276638d807d0782239e08788e692df069454e48e789a611c4263847507360c74024916a91a72ca48968b1c872311c423a835507210b4616880909133024429a853d08e637d42048e6713b111f62a284e508f9221644283f307ea29ca442cb0f07f229da437c3a907562c323c1cf4900e11d6689b88468ea31d0c21487508e372c2426387590e36377a3acc4d3098e1e0c1ce8a4116121d6453e84190a7a1074238847703162a9c22c8a8f02222bc40fb913710c51c6e088871a8f072c24087871a8eb32c24082871b88b22a3a387c02b00d1154623984750aa11c160e182191c491bbe02b80ab00e1054610d81508bf3009c0d985bc82ff09dc2fc817e8dcf134c26383950169065e0d88263032d0ab60798e1c847f028c0578a5683131d6408d811d149d024611f818905661b9c04887830dde0afc24082ad0f291bbe26684d508e6379c7ee82208123062411f86ef056a23dc13780908ddf062415984d50a7e37ea373c23f057a0622305c40f0ae9120615f82b50f71024641d8471134e024423b818b0c1623da156c4d50a7e06241598297047e024415f82ad0dde1b9c8c58770855b11c438d87e0847f08fc382888508e625bc23888e712d908fe239896f08e225b40c48091047e239c57382eb15a908fe0c482b3099a1354240822111321c3c0c482b309aa14fc11f82c3052e462c3d4418991a60ab4238896d08ee20b40c48705143a21bc54f4a1d855a20b4119897291a711cc156896f08e225b446988e7893e25ca469c2ad110b11c44b6882d09ce2abc437c17d11cd139e238847703150ab627382ad012214d42388473213a15c23a9c47308ee070c0d2471b90de00bc38d44e789ce16b238dc4cd09aa0b5472a886e85c71d4c55942ad855a0b8c238847310362494490916f0e361a92437c53f23191d66534812d14a10b8e273892b055b139c048847108ee0ab4510818b0dde21d2156c09109ce0b8c3ac84cd0a8e135474c82ad053209bc56e886f1d121a8c35386170c763cc46f0817d02be162c8bc486f88e2269c16a91708eb309ec27382b105591d360ee8e4885c70b8c3a6475384c629aa3a6c80508e2234c048847703161bbc44244e785c6024423884770316139c56e8aa10e9a1d4c3ac8a1d08e221ac239886f012211dc0c58aa1099a1354878849f15ce12048b0822315d202442b38ae323123f3a50ec47110d611cc437809108ee062c55090f1093e1c14573475988e2024423b818b09ce1d343778471012211dc0c58aa121e208cc562870501222b74239847704662b140d18471143a14d423a8ae715be15d41a88f568ea7234c0be88048e9b139c23880911242206c23989251252127c1198ae7158a1c168b0908c89cf0ab42398a7108e209bc157874c890311cc23b81c703490ab627382ad09021c14238874d91ee206c4908e7b0c5e1c6e494865f1f191206156809115b612048b64705812209bc56d4481805a00bc24042ad898e1d343828ddf0eb20ab4151917f0e351d363a6881b053a45b447b474d854e0a6c8b6883a89cf11cc437809109ce29c456d44e788e61d4c14e8ec685c711cc23b820303520b8c16f8abb032a02445388adc85c7139c7ee82e3032a11cc2388a1d0122249443786ef84de182e0be8aa085c714fc26a82e3052a0a64273822b08e611dc10181a9012211c455a826f055e206c492892112560764282820f2306182a171c47308ee080c0d480910dde2ad455d82e30512051455c82f315091bbe10184730dde4112273c4e708e60654048874d158a29c613789248e9b11cc0ca822d10dd139e2398477040606a4559820311ad1206538826315710b262a98505059241da048cfd90e9a461c23884751c6212041a6831d0122376c0888a831532) (q (ReplayFast.packedGroup 6 0x67c715488586b63dda437c0a9202d1f768ad821d1bc91e0e2ad8e928ea7077414e91068ea31d4465982eb19311d4617b91568cbb037c068441b8cba0f5420d474d8216043c61a471b818e1a3c437470f805a0142373c01f07060d047654697931a3d7a348c5472251191e2ab82388c6334bc5b581f719c1174e0f08fa68b6b1524785453b870a34f2291c2a50a450ab612282ac89670b041198dbb20f90f4e27d851c877b13ec70f439988ca147a1c8c4fb1c3e0cf6709907c85a30f247cc418983120e72156c4690d2108fe26f8590840304c45bf41a3870640a20c4c36d07ad058e275874c82830154050878322b102463188f7a80a702ec029408f869a44f2045c0bb069e3d72029c34f07620f4a01ec1330cc100ce031803d0066043c5344033807a018c08780331526029c029403380c600f4087847708e2022c79a8a83021629e4064853f09aa045414a8a8d098e377c54b8033010a0c34239839b1faa0ddc528818900ba023c548830301221d4c5428fbb02de167c15185b4812329e40c4847108e611dc3ef8a1b02aa068c7dd408f807215441f88f4c811700f4031810f150e0294029c37714a100f6042830d0a7a0fbc01e80ab014202b4031809f09a6014c5498a5f159e023c04881cf011605b2048c5350a7e050429d847306a23a741f8803d015a014c04780ab159e028452f8705157e29d45708263015a018c54980a114be00e404f853502da04640a5814301a62c1c7f78a7f0bc2024406480570b8e0aec0754141811e014c26684d30769023e029803d015a02ac56780a114be1c1455f802b00c62a4c53a809f0a6a133429e853f08e6023c1af83511636463c0a09189055a2c1c70782650ad610242d08e6712bd050601e80ad01562b3c0508a5f0e0a2afc53a8085061a134c263839908e211cc570826312ce250c23d8fdd2309023e3828abf005629d4042847108e611d4198905900a22b840e481d104c62aac58d918f08f6259a029c09f00a501a6042830d1e65014e042830d09a6131c1ce8ff2807b00f45218031145a018c5188039010a0c3429e847308ea04145248a2f07de0d4470e833300a610640989132807b28b41fc8085060628b401e8a45014e28ac3878a2f01920e940988390807b018c5188085060628b401c803d00d228ac0528a370736292c0828a2f0192288406885e50c9e0c9c246833c80d3018c5188085060628b404f870f145e032480583910742021418684d30a7a131c1ce8fff07dd018e01e80850152028c11f80631fb628ac1cd8705149628d42598a43060612340348a2d0e1e28bc064811b011e0c9c1de8fd2811f12cc1fc8a4280d302a403180a3145600ac034808f00c602a411f80a314561c1451a8fdb0736292c2598a43091a021423884731fba28cc23d814102a6058c3ee4141945e14d426684d50a7e11c42398a3f052e047c2cf87dd011a16a416888cc80c7018c0a08085061a1b9a031c063047e0e6c742820080c7028c1bb806314ba021411f839b14ca11dc2388f3514a611ec04f847306b6174c527875314aa12343a5905914b2098c4b345d386b60214051837700c62974181823f0736299423b84711e6a294c23d803d013e00b402881c314aa123401d8645062100ee01e803b0c02129a1c8c039007a0e42031c085047e0e6c051837714ca11dc2388f3514a611ec04f834f00620214186853d00c645d41f7406382be11c4527812720b229643a98a5504c61e84031815689670ec42398475203d0e6e1ae8a1c87230e44068432386060c8a1c8c5e50c9e0c8a11fc955047e0dde01580611c390c760d581bd03720c72042c71b07da021219ec75314690c762388477030e2a7a0a8c0b902a10b8e81785bc811f00b470e4085810a1c6c0478391162d023e171871b06b2021450e808f15a2118c569408f85c61c6c1ac84c708e211d418e84d30736023c38d82e306b211c423a831d1f9612cc1bb8085143a25541be84731f9a191c34b833d0ba60bdc57145d38ad22c8a259c47108e606ac259433d867a07cc2318aac867b3f4434a833d08c62c421bbc88501090b8e38d837707220b8c047c47508ee00b400c8fe101aa035c73e808f20790b8e1bb847108ee174c0c5808508e61c6c7e686970ea2191c7e88391110a1c6c1c882e3010a028c238847506aa0c741be847308ee40a42e685c1035625ba2e9c377010a1c6c1c884731f9a1a5c3a888850ba60214054801b08e61c6c1aa8fcd0d2e3f442388475063a0df41c88477005602ec00c805100a606ac44c4955815e02a451b48998c8e16f42e58073110b291c2318a488ea32c84587834b1625191e07180db14ed174e530846314c511f6014802715790dde58b808485c7007400d8a32828302c473940858e362904042802b0b1600ac087870f016e14d426684d508ee11d40b69189028e16a400c8377113102160a08a41010a131c08881051c82043c6ef916b13d21d420a0ca4102823f0c8b541418e362904171835902810b8e52085d30e360d6450e847108ea0c742b4849d0a6a134c29e84730722299c25981c7039a159c20e83ff14ae1c3c4428a7308fa28e43238a0512b208cc1714647947211c432389f712aa10a48bd82e28c8f135429f8545218e191c3518e891ba20a64152829511d911f642a885710b610a423e4a738222376a520c71b07da) (ReplayFast.packedGroup 6 0x33fa591c1b3037e31aa590cc750362325a11ac05504692c6e0df90e484033bfc00c4135963604d41004b1b971a04ec5e743a987522c6c5be838116f12c6e1c183851b452c5e0258278875336845bd83871b5d0e961d483a5178916862d585570b2a13142d04b0f870a0e9c6884a6786821b9a318c63116b6299a584c57f03c213fc83c90fa8b77077414e8e7b0b7628fa583c319090d2bc61aa83d88a4707742914ae983ba0a946fe4ae38056394a0b9c173030915062a083ee95c30e9c81185dd06491536123829b0a8e1532167c2b705360b3a56fc51121292aee28b83b494e7004c12841a582ee069200bce9d002e0cca4f5c9eb086610e442a49eb90ca10bc42e48df91ba10dc46f49e1933610bc4d1490f81720142113cc5517222f546168263044d1ff628787fc917700bc0e3805090d705d40c547d594e61f52434c4ff09fa13e445d4867811e250a42fc4330872243a42bc91b085e244a426c1f708f60642201c55b0805210e78783c9078e25da3eacced03e62dd2112c09304491f3e3e78441087610d44fe47cf8f9e1f6c21787d48f9f10e421987ce906b0f244d84827803e007400d8b5684cf153c13347fd8ab212ac7fc47c7887e10ec4f0476b9cce399236dccb108f632a200bc01704a11b6621e843308821f1a151c47b068a3c820c8c2a310be064441a83a381fa401a151c3a3086621aa0c8c1910ed60e8c4358857104e0e8c435886903221dac79f885f08522aea110c547054627aa0c8c27b03220e8c08c82e08323219c1d1886b104e153c1608e110d6618ec0c88835044221a4409829b04de43d442b876a84430e8c435854f0582384435685b70c56210c55d4191874621ac413854f05823844357861f10262674137819104421ff411d82311a2d08860c783a310d6153c1608e110d6618ec1104191904e0e8c435854f05823844357861f102626740c7826f0d6618ec56f856b0ad20644110c221087a21320c8c3a310d60b042a78e110d5e187c788826f133a1acc31d86d90db61ff411d8231032a064417f8d331a6e05a406d834b1f912b7e41383a310d6153c1608e110d5e187c409899d031e09bc359863b15be08843fe823b204908860f38f910a2e1dac87c822095bf0e8c43588270582213455f8e1a959f344c14048579e7e217c21c882710ae0f8413d85810a9e09242ad840f159e219c128881309f605e40bb829b1fd23cdc11587fd226211244264add89922b4607b8420908710b4214884310be280c77b80e70d2620d252bc247053609fa1d1c86700ea16ac43483a30552204a1d1c867074620d456f88570aae3c1c3fe80750b5621a4784840f15a2217c21485910d4a295c32f82b321f640541e3884c95a32944775876b10860b0c0b28ad08747219c03a85ab10d2155c1d187fd21e61dac56a843b10ad0e8e36c86db056e0e8c1078add10bd2b7e56f885f14a210ec3b54adf90ce01d42d588691e12155c21484310b22213434e8ae1106a3c1c3fe8adf104d2b8643380750b5621a421485570db21b6c1d1841b0ffa43cc3b54adf8aae16ac4338fa310d21dac15e81651ec2204a56ec42d1dd6210a56ad0fd0abe03542014ad189c20f244f94acf8a860fbc1868084859b40d41664acb8aae43ca55fcf7504f125ce4b983c9128d2af643983c91091148627083c90a410dfe27d81dd04660aec14e852b0c263ce4340837e95770b042a7829f049228dc82d8ab98d3a3a321a1c34306212ace02b80ea955f02847ef4aab89c2197c1bf8664826704cc0a04a2f854628ba553cf9f1ba92a862d58e68953f032409680ec953b08cc11688b094af1a9c31d86a50cbe08c481f90e905f1290e06483f513d119fe2ac8ee28c27077427d8233222e420225bc2b7096d15e60f0829f09fe08c426f90c10c5e1a948a185298a4e457225bc29f0a510e8e15b8429053e083a069c0d31bae403203dc06500f50b3e17e8e710cfd0a861ae83d8850715240be8a570542290c177910f0c25083e25b81e10af2137c27f82310b221a9434e86a70c1e197c33283d50c76084c10790fb21fe0a0c16782fd05f2029c1d181b31df12a5615f8a9182ca0bf2547c22f212d29fe2be914e94fb006c00e823303f129e615b90bc89af135c8264a778b56165a12ec25d1b9129d66ff86a7085216420d3c1a70352013c00b83308a7729d429d8d4d070634fa29dc3870a7529d65b38b6507022d82539c1f503e22d62533cb7703e633c2532c5832231298607a82d92255297e1ad8e4a94b30374067499589d2265252bc29d21dd291e26e8a4694ab161c77842a185423a1a12cc54704b11206160848094a703fc886432386720c8a528c2d91c09293e05091589497050c7d542cf859e433a523c4f91c79290e123913e8b1f151c2c74a418afa434251fc4e31f1128e615e8e8a946f0b0483a4a35803e3ff2519c35f03a2397a373c383000617340398001000e1b9a517c5b70c56091c7a884bb04fd15362a6905c8d8f00ac01883b70d8d28b6615812d179928ae15790388773131426483b88d8f28ac39d843f0d8d28ae21e84410d712886022816c943b1d24218873a93ef10f421887da85c7006c17149e9823603424c6c4dd09be25aa4b7c30306720c424b3c01b015a16fa4aac01b014216ca4a1c3e10ab639ba466c0930a2e0b5476248998a2e1584196849b228e))) (q (ReplayFast.packedGroup 6 0xbcc60980251b162dd46c180a9070e05fa113c56707da121c1f580f1001216ac2b18413022a04b411382f319d9089e05f8583047614541798c1315ee363469b837d004a06dc070816902fe0bcc6c1417f803a11ec1a28fc681e300242d585630ad6159c2c180f107d60fb41148487044e1b6c0bf42279686325c62c8c91109a09d4646417f8b06159c2b183eb07da08a4243800901e205fc59a8be917aa2f841cf884d17b905fe1f685830ace158c1f58229104e121c2d58413004a03741c990bb073e045c0bf8c63167a319c62f80c707ae0d141d085130476080c0cb82271721065e4aa85d51e8d05fe06e8257110a0df411d82030916065c6528b5102fe31d20cbc47b068a0c4c32285fd032e2cfc4268c6c891703745a48c6f193a05fe131816f03ee094c0bf439f8b5609d60868274872700bc0e1890f14be38f45ce8cc3196e32f45a6838d8b8201542e6900084af095c6624275847638cc1584257998632dc65e8b4d072e31c423d8387062623fc4e489cd0c8a095c27c85fb20860602113c15122b503c62b1856b0826159c05f9057164230bc1f583ed021604540968be5198a318c65b847b192630e40648c7102de327c07880dd04c6094c03085e90be6060a096c0bf110a0f5c1c680790726144c11d8663008e38742c185431c6a25fc26c40f198e230e464f8b9d04c60324129812d0bcd00262d585630ad6104c207856707d60fb422f8008817333a40dc8d7a8013160c1148487078203c405c8b21185e00241cb8227192a2d0c64b8c5919220e1423d89cd136e10a475389c2844f121c11380dd04ea2e4a113c827078232f4243822709160f341cf8b350dce2f82245cb3d18be02b4373439f804a0f0465e8253079a122c2df80430b8217f431985cd0b863274086839e8b871b9c1c08b3f06262d4424f8f4a873f2d2480c8c36844f2e4c1e68226801302e41e08cbd022a002464a8c9718b231ac6488c8d08f60e0418986450bf63f9c153818080130e7c06e8008873f0f0465e8be717d238c44ed400980c2042c1e08cbd0b8638c4012862518ca317c62a8c2d003e0e0413180c9079a0e7c0048eca8c4b01841e08cbd04a61d346528c6d19463274064826302de11ec1c085e90c7e0c4a2e1c3c1197a0f341138be917aa2f5c5f0801d02de17e423d82778bea060a113c025044e317c62a85c31ce5089e01283c1197a00747a280430c4a18cc42f8c7518e6318463740f18b0608a4113827701e21b6e0db81bf18cd08a67ee81c91eb103c6313848704ee08a413a80f08c4f00947294277878232f464a8b43192e39bc62c8c91070a173423d8ecc8453209c1e08b31197a010c2e086330b9a399c245822904ee1b9c59e448b969e1b9c65c427798c208a65a4902b173503c641383c1166232f42c18b930452009406e8bdb0b7e17040e186270c02173458f82771cce150c13081a502ee122c07884a70db63172114c3c1072e32545a18c9718b208a46484bdb81ba16fc3138e8710be1b9c6374b9387820e5c5f38b3517d22f545f08229870a11ec47f4227821602fc82b822902ae2c842438c2f21762e4c718822718662e5c6468c9718b23244096847b16af0aa43ef422796ae0f0465e80dd17b6029c113801d04a6010c6528ca3193a18cc630c47b07020c4a5edcb9104a62e625c9c48717262f6a617c02f038601425c9c487078232f485d83cd172603745f38be913b72f545eb8be102de11ec1c0818313b60c4a5edcc3317b62e5c64b8c591d1632425c9cb57078232f4113801d172616fc5f48bd717c217ec23d8fe6844f089c5c883a1074e0cd46304b939e8a189442f8b93185e31d46378e8b825a11ec3c74e87966a2d0c42f8b3e9ce7189442f4e6f992a2d0c8158b969ccf33345d0902b16a138c65ea8bdb04a62f72590c1ab1c622c82114c23b0cc60ac428a81c303ce0b5c1144e659d9a173272ac383203a1b9c2e684a51d99394e0118b7e8ae714e42b94d799af20bb46cd420d841a0502591c0551ff52c865918b2096bf0bcc5af4e4b81ba1b9a487c02b121d38f604f8b3100560142718c02f00a138966a783451a79065e0b781969c3714e42b8413582ca04d2707cc8b1a5e0bcc69043bf9a0e16b2098c131077d381605080ad175917ae2f580ed883203b26fdd0f3047537866f080a901622d926f0cb41015a320a6ebce2b1bc92cb65968b9501422d02598cb311bc2375a6f3c3c9078e1eea6f0c0ad014e2caa6ebcb4d01422e72598c0a90162028c5984dcb9a360bb46984c3d987a2e8c0968bea984f049c22c8bfe97972f2c0918c269b7b0fe47f84dbb9b7644046a94dbb88ce118c6a64db1972a04ec5ec4b2d8152028c5964da39a42322c1768d389b4308cc11887fa860b0d64182808f09560cc20c4c18907b11fde11982310fed34fe54e82310fe933961158ce505ea0bc464c4d3789ea01ea68bc031069a014203bc1f300ed344e11981909a23082c0a046c9846608c43644d078a26456a67fc2f51ac12bc605d8af099fb0bc464f4ca98b963d9261ac2330d2930ae22c8d7a979f03041ec4b8d829e03625bec2f51ac52dee2ba840f01ad2de60648db090bf098c13b485790be215a4f3c43513cd2d9e4d182b512c92d6e1d38ff70bba0c8a5abc02700462e4a594cb2916ae06f40d78d0696af2ca467e81b31a3d2ca60d881bf0376) (q (ReplayFast.packedGroup 6 0x37451a8ecb000616f418080070b9a17b4039831316a22d2c23d80671be62cf202ac37d17c232ec02a80838946344a02ac0dd004a30d45a440538ace15ac00483ed000201c42098089013e01540294071837a06d40dd839319d501562b5856700aa020c1a08345010e3fcc05d82f716e630340388bb8810f0bdc6bb408381060bdc603408381063fcc05d82f716da2ed4038c123046608c40a0405580aa021c0758ff3079e02ec1d080f105ee2e0c01180711816058482440f185ee2ce2075c2f7181a14646044087803e009406d80eb1fe60f3c05d83a1010e03c403882f7176d021e06d80250b82176409382f70462021c59740eb81b6009407580f10dce0bdc6ba40eb85ee2dc428c8b7280ab01540758c07183e038428c8c1d1fe60f3c05d83a1170a008c03840eb804a036c0418ff3079e02ec1d0807105ee2ed2041c2f71ad614646b6405585ee2db2029c41301120fb4000809f0ace020c02a8cbd196a0d141e7805317d22d445d083a10276412466640558ace15ac04483ed0002104c04f80091bde020c2b1858301d605a45348be90a322f947f9804b01762dfc02a83eb0a862f9c1c390010b9a190c189847908f63d6c5ea41699bde05a406e822719263fcc1e78c9501760e845cb90a7209105a601286e701e2330c7f983cf01760e840388b9e81e3007c2e085cd070e40040038eca81d7020c00f8b4316a22cd428c802501ba2d342e08ff3079e176405d83a116563fd459d810d05e22d12041cb491976146465b8ff3079e02ec1d08b9b00aa42bc0418ca90bad01c602a801b0b82065c2e6822f00e1027e04f80af016602940558b2b16922cd45a68ff307ae0df41d083b11b7a2d2a000c3ed011200242b1856b0826103c2b383eb03e236dc0d48275072e36dc1be85ab0b0605a40ea800104ae15442a1886b04520d1460080eb021a03c2075cb69022e311407582b084532d845fd8d4119b2128c0c881f71a4a04341588c4101d709ec02b80c9023621bc79e80ea8003160c0ea80e10452007c0018a350b9a00047658007046e01cc0868b5e800300940008073166d08de180800700e62d8c0189021046e0cba114c08516c22fec2a18025079a1a540868d2510d607dc66c41d598fe2f646448a87004a03740bf854310d6315a0d4c3970b06027c0198b2d07ae150c57183ad07660ec424a886b03aa05dc3ee81a883e30fb404480090ad6104c2b3822903e209d65ae8c791a322fd468f8d1d0036009406d8345200609d42de41f188260024044822907d60fb42b1856b0ace05a419083cf1fe60e8402280bb071a08dc086839f03e20d145b48d57176204a4824439f81c20e7c59b8bff17f62e0400d9003004616f21cfc0e1004a07c400f85b30b7a17545af9003175e048c80642378a2616ac2c181171cfa150c11b915a871b2d0463f8bd91912321c3138b95003603741a2838c864314ec1cf80e10642170c245810d03e2007c0018ecb0b9a001c0398b5e8b870c840128001166e2ff46008e5517f50c861908e248917038429d83cd003e000c76585cd000e117c0398b64879b2d841718c40873f2d0463f8bd9197a392c641427583720e4c66a425784ae350419c8d4684af0d1419f8d3a846f0a1c1584229813e0f646f0416987260e7a044c0090b56158c2b58413081e159c2c183eb07da04540448169046e08a467f8bcf1b6e095c7f2823305ea150c0c88d6310d611ec671423797ea346468f8ac51a3a009406d854308ca346c5e7837d1b6e21ac66a81b904e905a62b3840f082615ac2b185ab00120fac1f6811501120bdc2b3840f082615ac2b185ab00120fac1f68115011205a411b858305e62b246938543179e36dc435439383563ed4594432186820d246a0423785e640220b4c487073e0e4c0788321073e03840f88169046e0df45e782f31a4d0e7e0db81bf19bd0e4e07880b101c207c4190823707020bcc695432185e6335a11bc47b02fe009437e825317ed07c61798d248113160c6f78089044e324c63c8c9719222a2464680c10a860f646db886b18b211ec0bac1f1032102262c18175011233f406083d906fa36dc03c82371cfe21ac70e8542846f08dc1788ca4846f0c8411b839305e2316a1c9c345003e0bc423d8bdd0626009406e8ec886430bc464e41758b062f646448a8718fe321c63d802501ba150c0ba8c830c920f646db886b18ae11ec12988130556247a0bacc8918fe0d1400f8381079a010c51a8ecb02fe18cc640830118ae0c4c199817508f214347d8427582d205fa12bc2f51abd08a628c8b7c844f31e428c8c96825b0bcc17b8d2681e3430c1798d2c8113146486140098b56158c2b584130ace160c00480f10452089c04483eb07da09d408b812d018e0f5c0c48ea7098e150c11d8faf072504b66048d611aee35ac6738b711aea009406d81f7068a06e40548f708113159c20985630b5608a42b5840f0b0602fc61790bb07da121c1f5810b022a04b46258c091ac235dc6b58ce7023611ec12b823b214a3ebc00b8f1b011235bc50d832113fd095e5ab878e8453160c1f58228844f03c400485ab0ac6104c2b3858307d60fb41138257018e0f5c0c48ea7098e150c11d8faf04ea045c1c9cf0714e6040a12bc82701c2095c5f78cf516b233cc67b802501520d140df90030b79095e13a825705e6363212bc1b701c2) (ReplayFast.packedGroup 6 0x27468a0847e85433d4c15049cd83e6316a4e4cc5b1b8e31ea4e1c2a7053a23b223fc5ad08fd21ae3db829b0f25204e4358f1888ff204c23f49558a021676275859c929b364465184671b15226e44d845d08be36aa44dccc908b6330a40ac81508c611946c442a383720a8a172c89b05ce0b9463c489b991e0bc463e486b9b5a332c2308cc690bf115422c84571981209e22a8459194120566508461193d204e22a845919951fe6160893288ff333c22e8db2870f364422e8ca282ff02140bf8a3515510de60428387070229120dbcaad15ca06dc0428a97149211fc2eb8b18861f0de4187428589d6077414247dd885227123e3c085068a0ce45894751857228bc31b910a8e9b00ac01883b68e970b5411d474786ca3702396c99f118e37e44b044e5856e450a0b1c1631c9213940c8471b8f7e0f0c3e446fd95861d2a373cd79198d1b6e27c894c8db313ec7f4469589be385c11f4129825242a2324c4df208208fa313c4fb09f21f9a19dc33b15c1189605d8ff28bf7172c43745a9819216a22f9c7b108621eb22f4c2310ba5179e4fb86d90f99175e0568a668b8711043e345c181c6290a2d9c4e3151d0dfe270837e8b53036c4f441ad835a3d2a2c9c4ff218115861ad871a85c702a417145518a8e164a195c5610655150e2c39032826f34e409b8c468253049c0948b88841b083469c453b8db2279a28ccbab18f9128e69c8c0304c234820a7c14f09271d446d141a78926069a24fc05d153d1256183808f1bc9122e16282bb11350f4e7088e1307a50b7e11882330ff1056616f815888ff038406d8c0a816b376c05a44239c4610821e6c4dd09c606421d9c0bb1d85095e08a8256874b0e946d343b1800201d21d6c9ed06d228421cfc4df208245721cacc271b610e4e73b8f1c8007000c858438d9c02329a0b9c17309b10de6216842711910dce5e58cc686e332645f5826318ed0cd60d88d0a866709bc830432f8e5a109c3a34321884e218a187c8b3085222ba13aca2d18a5095e6728e0e823b30f408e8b8f02462f4a12acf41176508a61188212823b047408d8b8a840336842138d3e825f31f40978c3083e33a7c2148da083530dc4036406b80d6108a0d2c4c709a60e520d0c2eb18f5065e26384d30739059e147820082bb0f2447440b986f202e2001c127000504ee0e8890e80cf059c51a405380ce014a075c13b01d504b63d1849f0f4102260e181a480ef074483f405589021e5c15d87a8802f13ec4f740018ad6103c000856700aa42ec00b816d00960c3c2c183eb020a3cac0bb8077214a068203bc56701120156000801702da02dc06285a10ac6104c2b3830f04520fb4004816d018a02f405b80450096393c2c1833507d604148b585431dbe121c0d28077214a04b402a827504ae344c3ea8e9f093e0aa440a412d872e04b47d6815d046214ec0cb82a904aa094c190823880ef05b40258edf018a02f41cb80b71c9e09440bc832f05ba06a403b80551e3607c2197c515044506a60b680c51c9e0b740d4432193a211fc4e64313920610a447e430987922222167c23304621fba11bcda108621fda0aec2370a32057211cc3c712a107c674f853b128906a61f6810f072e06a20eacc051aba0994681415d9ae235ec5dc8c0d189a2c3c5b94017800205ac2b3840f0826158c0ae8fef1f46052c00b808987d6022200bc583002e00247c78ff282bb158c209840f0ace160c0ae850d092a08e4197830900e105760008413059e158c2d0840f04520c3c087815c832f115c695415d866a05ac1eb90f30232057c0ae814b05b2051480383ed072e07c40cb81d482bb16a426890870b521334879816b0b0604140ae809907d629cc2a1430f82220002167c5631bf509d65fe8d4d1a4e310c5b28cdb1c0a07dc5bc42579aee0bc46a7405596ea36346768d831b16349c05580548453159c114423788ae3472114c56316f5089e6b08d7d05d6349a0f8c12d10863eb411882ce83ab34f46a68d45175a2d941d59048835304b44218fad04620a6c77e41979b423a7c78d84291b1504ee09d8d6705d235820b4cf9b1b960bdc1778d6682c3137c7cc81408003103c06b80008283151c8ae413b85da0bcc6be411f8276047c08d8bf8827730fc0928bd0825b0f1c89a41219eea422a02ac38700a903c61868085060e3b72075ccab19260b9464f40b9802a040a04fc2311f59022685d8fb91bd1021e7ea91810321020e05c81b7037e33ea03bc0771ace305c1318d0e80ef01dc604825f17e501de13082651a0901c623a8e8080cf04b46b082f51a35014e6418cfd1925002628983bb076e0dcc19940078942145475e400382422f42000c567081e104c2b585630b56002404483ed0002027c038805300060bdc0338007068a30aa003cdb706fa160c0038077181a29b402a8bed07d621ac2a14077804a036c61a4007803e2ce45b9802501b605fc7658a3516aa0c040038b6e80cf36dc1be8d6d16da301c04180db004a1a5417181f5189204346af40039b6e0df404f8583000632445448b43192e0fac2a1805510d6316202ac34508f6399403b40039b6e0df404f858300aa000c1a28be916a2333411982eb21863d0c158828916f230ea001c00314d22cd41f5854300ce190c2e6807710d62f52033cbe906260c3c23d830106062f545f180079be6019a001c01f004a))))) (q (q (q (ReplayFast.packedGroup 6 0xcc042830d00ce131c022804900c60622033c4c70b2a00860198021010a0c340d28063020a3904033832f08520de43924067806600c418e802b010a2c445318b1914920c0c11a4063821e0082019c069004200cc062835b09aa041408783d714d63942019c0631fba00840348063146600cc7278085061a069401184c71bbe45b4266847708ea019c8b5810f029600641bc915b011a29340978aec80cf0214186847115fa2b945928aad21c6094c72c891e806701a4010803300c7162c01184c71bbe01a403380830ace45b427384c705ca021418681a508e2021c5268af700c600041c089ca8107021418681a5098e377c0108175021e2c9c1bc86310eb1019e034856d0ad600847ec810f091500ce209867c80470444010c0670106065c03481cd0ace008c01781b1006200b413084c71fba377c0bf837d110a00cc010810b06f206da010c4d50a7e0a54010871280671f1c0d88261151206b4541402180621f1c042801f004200b401985bd0bda45dc4b78063053e0a6c37f4063810a2a9423d8b00804701a40418085061a008c442852d1c39008e0418fdd00ce131c6ef8069039a159c0cb808522da008c4268a4d15b62c0457b8a9f147a03842eb402380ce020c03484c71bbe45b4042830d034a3f740e68567032e007c238847308ea103c3d983770046239c5268a8d15b62a945808af700c6038423d89b7054506c60d881bf03662ad20d8cae703622b020e6c19700ce440a0cbc08300d214d42b5856d039e3f640cb80c7162a15842dc8085061a11c42398b0b0df9065e034856b0e0905fe019808508e611d42078a350f662c4c7e8817e82eb14d42388473039a15c2043c085061a11c457e8ad3164a2ab48718174810701a404180670ad63f92041c06714d22a6a033c085061a065c239847500d2103c3d9806709a60e6c4428087010616ac11d8abb0ed5020e034806707363f742398475081e1ecc01181150ad6159c44287c701060de44694083821a021454b8b1915ca020c5248a8101c20e0c171439b80ce14d423e839b0c4911f6033853508fa189675f857088fb01a4263859500ce04541af813b164e0de408691491c820cbc2148724863b021419c83411619019e0348067010a0c340cb8625116a45220cbc115032d021e0868e4080cf29b452e8085061a11cc23a8069081e1ecc238847708fa15ac7df8fc1022a0de418e80670316021a033c08500ce45da469c5ad0762274c39384290b16271223eca6d010a0c340d2853508e215c44698b271fb204541bc847d139529b603485670e0b2c9c54d84651639122e042830d08e2122a23ec0851cea2ac2011c0230e0a11f2426c08508e22132534cad705ea2c1252ec063152602cc5434a4d9e3628c67968f2e804700a40118a5c839b0734836484d95062a34518884d1531135e28b84d6916b012402283d88b7f0d2c828448b961629340c841ad950a29a40198085003e3f442df85fd1f7606b2130c26115120374534426181b60384536412f891622d415b8984823f047c0978bd881ff059c07f801883ab09840ea8c1104c63422561cd511a922ecc6a18b5b188d0cd60df8334880b1014554c08f07dd2a7e0df81b919c509860ea826104be2fc2305c55b0c152a767b58de2951f10f421989e294e7206c219881094cf0b042a78e610ccd29660478404939b2d144e68c7a8a870f842ad894301fe150a522c2cf219905ce7c381cd09e205ca2d3c3bf0b4d290e11890b2945b076448ac5530a0a2452281c24504de140a30dc2b504de186a50dca1b13660f244ee4a1b878e3c5a500cda507ee30924ffc9ff089211144ee49ff93c611344fc49f7953a21124f7c22d10b123061ed88c092a70b14160888e922b065415e824504de1882460c555055910964fe88c105a6254a117c4891229040608084251f5107fe271822f03b207fa256c1dd03c22002037cf830a3e01bc1b0914a8507454487d41e583ca0a0a0cec19d095a4222114c1e1056e08a24f4c62f09c9279e288819f09351a1611986488af30adc2bc466d8d0a43fa1f9c3f507e63082244c4f10911140e2aa8195057a19b428143e584de3a0a107c2b7041d0c5e1f283168d1309bc3444489863612224f0cd9307ea3052316d06521d2373a133c2490c5a099a185c3190615276e2a39062895f0c6c25749d59bfe1a9c11f47ff946e09bc3ff485f88aa217a4e8c761056a1d7a4e7cfb7162e0f624e4c1cb0309270e8458e8503a215d2435c86b053e0aa43c349bb995e34d41748c868e37379c38d499380ae017459941e983d206a24a6c35911750b966ef85ac83430b9464d81a1191919a63348d2f05d234e224fc0a1093e3e947fa489b84c2296211ec23d1c7d217e6a9845d190d0c8689b83210eb111866dd8f1f08c2320a23fc36f06ea0f3a230c46119090c2e265848880b3016c02c866483df0d541a7830a80cb136403281ee8507067c11140b588fe0a0c4e880b50f9d055e42f889a816b03d408b80d7016a055a141c47f13b62534141899313c10a0e23f8ddb13b6253481c89bb13ce27244e784271402217448989c30506328a4e7c9bb085e279a4e4c9cf109227544e4890493cf219450b8a0d1236272614e8233050605f44e449bb887210cc4fc89bb06fe21524a6cadd1bbd205640a894c93b727443e74827857224ea1c3c827070d) (ReplayFast.packedGroup 6 0x55a12ac8f511062394488890b0a16248a037c4fb09c608cc0ee852b053a020c340806e841b035420141e98c561d4a0b7c2bf056a1ed20b3c0d5081e0f84202414f8a2a050e16b915a826f01e40f4413182322882083ce9f0009034e0698bbb008e09e2069c0d3005e00b414a86f081a7003c023810701a5044e1788004820f041c0168b8b01ba094c5df8111022a04345d18b33171e04745e689930b5217bc2f084270bf5041e0168b8b00620fe45e240d3830a2e92045c2a705521dba002cf67191600147b68e511aa1012e6688f228017098c0054005800a3da2005c0db1e490016002800b1aaa012c5d98ae31edd012e0058d550816300c002804b07f23524018835120bd012e03e81050016355408c804b06b60d5c1a88ac28097001482f81050816300c62380c9000a04640188d490756012c2f2810704f23482025c5db0c9e40347fb832316d635447e28d4280170ed42058c0307ea037c08c810f16d6015c2f784191ab100160028c47020a3da2002c0050096013c08c80d306fa002c7b38c8b021e2dac1f6839707ae022c1d08254801735540058c0308161174645400b80163554069837d04da044c64581310b9621bc12b8b6a8263002c069837d0226322c2f085c0822703240728119022617841fa80d08227172c2e3810f16d640a45d9814b0225034e7b4800b0232102c20d8c0301a62ecc0a58d39113617842e38113021e2daa089c41b01ce04dc6ac40d38232043c5b5840b18063564025804f0cde10646a88167093d001608c8d4901a6311c7b38c8b0016102c60180c9020e04c45b58d590bc2171c20c816f029634e4089800504fa34ba098c00b1a923d9c64580d3188e102c60180dd1ab2015c09841078816300c06e811907f20342069c00b04da35240a78c0301ba3da46018119020e050c0a28b6b1766128c1d583f901a5053e005826d0816053a0b7cbb300ba002c60180dd026104de6238057026d059e1d083d0801734847b4804b009e37ac68081cb0232002c0a18107028a04245d98b6b0c620832005c1111a5e311c20d81cb19c20074025804f1bd634040b78027008e04640878b6b0c62015c2cb8a4d04f62acc00585f10602173c0b38aaf02962eca20dc40b180603241da4137988e04dc076440b81aa178c69c8105188e051c5d980d7229a04640878111223635645b58d2f0832028413e80050be2176c330820312a6439a1dac105188d0e6e29d85e6873311746b9438d82be303c179838c8727065411681d90c410e3e07e842285870b0c451438b8a0a06542474295974e098c5c541fb89d60a5430481fa87070adc1c984e4835b156c0d64381853e078425b85250a4e29044f443798a8a4572166c31b1da9099e2bf84c2831308cc11887f50312212456582330ec605941198267070221041f382cd01ce107a166c233059a0de4417438184660b343b1882f01d205941bcc81f025e202a166c2330312212413382311ef21fd2133c2330ec6028c13384471081099e1198763103e06244248267105e0b342d5884702ca1d4440542cd846608c43fa81891d5e2122133c23304621fd40c4884901fa38ca0c4c233031220bc40582670ec6207c123829b057613ec1378a37059a299c31a8db484cf08cc0c4882f0576202c14d84fb04621fd4115881f0a9e09bc6fe826703ae063c8988378831308cc2c3843901460e04157881f03121abc30f880b0ab60b042a78f1101960f840d29039081e29642a043818466211c4058f5f0d3a36e40c44379846610f441e4377898a13241da43038872028a172c26f0552151c7f482f9096a3e4c31b4229853a0b8a051c229137e0b944e0830306ee1ef407a8e33014622b21bbc8fb02ca24fc15f8f6113790c0e47d89bf0a8e0aa44bc893f060645744de42e586ee0b944bc4377845226fc47d883f1ba21a8c34e861f1b7211043de893f133a0b4c21e818f115a23344d9422991f608a44e089bd107e41cc49f432f89f608cc27182bb03ba14ac79d8681073242e2051c2030aae08a44df80a311f626f427f82310552151c7af839f0d4e286c31d8fa30f7a0b0c54842298b560cba051c0a3137d038631585b70a521392051c979053e22b40f087230e4224fc1248dbf0c5e0f54307865f0c6a0ddc4de823109fe137c53c85e9148608a481f851f04e20384051909286ef24fc456907112f10cbe03a89bc863b4484157903686071a741ea8df9115a1a9c31d855721e61ef487a826f11f50b9649f883f053a44bc4de42e382ca42e20d2c55b03490a8e2ab85ab0b49027e04f89f70786213c11688bc852b13ac2c6426189fa19e211ac2ab1dca08cc716420f871e0e2c0cb41279966049c60d4163895a09240b141e585761fe20e6cda1219506de27084ed10e505ce1f090f6804300840b940658042019203dc02100f506ce0108a548363008453241ad804243120d2c0211da506760108686832f008426c4189908a41f440f418789f61a520bfc29f02fd03fe14780fe82ff106c55c417592923e544af412f8536186a043c40b10bd0216750904e81070a7430940698a220792033c5110339018e14f820e806713ac2914023818e0d6c82c4021810a0c34269853d08e2131c23b8033008e01a403385670042008c6ef8063073a22140c3841d0106021a010c4c70046377c0104083865e10a4216872480cf)) (q (ReplayFast.packedGroup 6 0x3dc09485010a961abc08191270d961b5c36a88c10321040e219870880df13cc03740f780220acc16082bb1bba1c1a019c045009200cc28783d6806700c40178f02805b00cc01680f70de603f437d8429084e1bfc6ec86f881ef03dc00880330e321b44839870681ef00ac00680450092166427983d8805700442cd800d008a00c4015804700920f641eb85ad06da422c0028de50d921b8411686e88067004415d80e7001a0114018802f009200cc0818dff0d6603dc27983d70a960964094c74f00de1b7207bc8b5001900ce008802d02520aec018802f088210a4098803309ee1404781874301ee1afa098c6b501ee1b5a094c6e5053a0cbc3aa410385023bcc365402d805600b408181290262040e08280110206056c16086b682b7040c008859b04c61af407e82e1006200ac0168c191b322f041fc83ab0d76373435c4103802203dc07a810308661c52081c0f701ce056c15981031bfe1acc00884330a961d0c017843d08721cd4714873c8207056c15980110866040a131c4330021040e77986d68023040c0088ea7001a040c022804907a23bac50e4241a23a1a0a081c045001a01241fa83d681a734341318d6480231d24726842f0e81003608182a1001a00ac0228031005e011c12080050d9208cc26b83a50da500361788755006200ac16782f10eaa003400780111b8a034c18087451c061c9c1e184271b5d0c0607b8eb085e31d5c006800f00221d346e280d308921d1476c8a250e4d034e02280d30d810a8608182a100ea1d3439b42cf87721652150c103005600c41d240d382da00ac0188cbf01a600b41b98123074e308a14ac681227109662878f02826b14ac34083bc82070a8412c802b00620edc01682950e720b3c35c8a21026a040c38880fd0e6a10a40944103805a00ac01883b70d7204d4006827b0206381c21d872e859f00ac01883b7052a0a846e1872f085e3cfc39a4295854200c40168431059e10dc14a84011e7e1cf214ac43700020a52167c43f0d7a381c21b86ba854339340158031076e1dac80380f70d8d096612c802b00620edc15085ab0e750a862d58045008e012421b8431087e1d043a4911b20090a5639f8e070e89096621e802b00620edc72684390e5d0896283859c843f36ac77080d91db628020d8c4fd227506564e1808682c708ec46b8004819727bc461407d80fa3532043c0871aa61164642407d88aa352a032c2b51f01008634c800780fa00840038f3f142a25c417889af11aa21c474f829d0ba6288c2178a05065a250a010cf3f00420bc400388a5133e24dc15e8065085e265a032c2f1000e229449b858307c206c42018943048614bc065831f0b3e14140ca4021800e0bc42898583053e008410f90711bf237fc3538f3f044a0db40b186771d1a136c032819082c710a40b18a08844b089421687dc844b0a7c6fc8dff0d4e3c5433b8844843f001c10f8ea712c1087e0038021056e10a42c788e28043001c75388c70b06144c178829f112a0ad401088b1085613a42c8869d07aa12b46df402186da10a4010816389e2019618d8dd300ca0e72010c8cf0a8a058a003c51322b60acc1d8807d06020a5400382f100420a7c7d982b1043e057c1c3421fa2ba1a9c31d823505fa1fc47b08a4482ef0a844e7857480fb397416d83be804308c403e400782ee08ac01082db012608940038e27043d00860bb823304620c0414a87f10462144c1d8855704660a7c2c180211d4e0c3c11f869d07aa36fc25e84c10fea0a7c11f86a30c2e1a9432f865709be0f241c4851b061a1274243857502f609b412c82ce80fb0a7c26f857f09fe078415b807c82ef0a54180829f09be15fc289915b056605dc27f81e100fb0c8c2c685250a4e0e0c272807d0c5e197c33290fb06c23862191c1e109fe15fc352869d0c1e197c1ea821321f612fc03e83c1216d05de180829502ee144c8ad82b30aae43cc34d84df06460ed41d88575093a1014753830e880b0a7c11f86950d3a12f427c83d51b7e224a1dac5130b060082191c29f04da15a417c86370c5616dc3498e8d01ce43b46db830e82ef144c8ad82b30aae43cc14f84df0af2425425583b51b6e09b40e282f91fd618dc0bb85b7033a0c3c74642958816144c2c180210602169c20d840504620ccc16d82f114620a52164c231064643a41644405880a256479f842f12c500861b680208837169c16d8405118a3cfc21788c888170c042ab90f30a26456c159840b11a2220c837880288170c042ab83b10816263431688e4881708c418081e10a26456c15985570666247c26e8a391246164c3178e7b103110164a190fd202a0bc411d8e9f080605247aa82b1146234a422e8c7a87eb00ac018874d1f1e22d2010cdb70042374a1c5c1dd054a275413f43238aa608c4314838b0cd612ec33643018aae169c16d82f10a260c0419188f4876b155c1d885748647229c1188939056609bc518883905f2138c0ec8639122a164c2cf43018b4e0b6c15982f1060221e4443854704de3dfc3f9430189be0c0441b83230d4a3a9c47784290cee2022191c4ff0c1e197c87d83c102ba3a3c03e86a910110c0611884ff11b2151c1548f5f073e1a9c31d845f05f906562a9819509210bc6289864685070a0c7f6429591ea240c4938883079213840f082b721f6398c8a8827e84af000475383cf020a) (q (ReplayFast.packedGroup 6 0x1174545403388de11ac0cc820704122bac0a98a5a80530d5472d80c501aa406c53d81ab004e2b1c237846b0292051c5758a5b014a082c01e85d90bfe19340cc8ab7038a253456c80dd15fd009e237846b004e0d54063802915b201145458e5b009230bc0d58aff156e00cc57c80dd0ce217140cd825f0bc62baa019c03301ad011606b802700662be42318afa8067061402481ab03922bfc0308aa28053073c071402795ea009c545802908ce2be2014c0271516039456c8af506ae00a457f81d10276011452d80bf1476035c23683f107f62bcc59185dd202500a605881bf00662a8c0e4802d017e28ec00d8028806706fc00e80298052035a013c0e515b2009c57c8357026200cc06d8aff066a072455180d700c300742358469007e00a401d8650804f030c0728ad915ea00d4237846b068e062c617802d156e06ac0e881c9004e2bfc55180dd003a19c43298601008617144b380a7033228ec52d820300c2051c04a418b88da0d641a68aff15e60374338853120a5039657a846d08d6073c0c5870f1a2e0d5c57980e51516406c2f18a7b15d6035419d814714b503960728af883172bd4061845f151503962338af481c70d54063870e81bb11ac23481bf0696129a06dc1c3006500a61fd8af3005200d401f833f0c81012e05880af15ea2b1c0e18184807f11b423583f107f62bcc19f8326806b00d454580db14de038c57c803f08da11ac23480d71eaa0fc41f68af30c962bba01ac105007200fc2368a7b006a2b6407280dd15f229bc06a80d70232051c1f883fb14b62bcc01bc3ab009500d653d8039006e00d4237846d021e2bec51d8057032629bc06f80c903162be20c9c10f147603542f18119028e2bac52d8ebf0ce62b1c55181f31a21062e2d785c920020fb45774177821e28ea0b1c517032d052e15d81dd053a444a036c1b100da1a0205ac79502fa1dc2036c57d06d20982029c5ad02c5011e04282af21c20c7416c90990a722d4c515818b1bbe132c26484c50b2e011c6ed806d021e0bec46b823b016a104c2b58bcf00a62af44b9814b02ea09bc84f4175879224120a5c9292062287a036c1170292052c201806d003205d40f7904682eb0eec3b54085855e0464870808502ea28ac5a9817716a6376c6ef909909b608ec0c582430326238c4148969045a40c20c9c5090af6153c16986b10d5e1acc30f863b04d6080443088170dbe21140c8826f1cf23c441b28469055a064c33283dd07b60f7c10281e305fe16c42f08fd284030b4c358850903b2080448b891d120211a453f42018a9e1a220bbc57b118e220444a8a2b0a9e062c467880108d21524153817d0a66105c6774085a1c22d4c0428a2b031608ec0bb88770fe242444484177a0fa1ac432f8ddb008e438451583cd1bbe13ec0bb851f07823eb41bb808f07de103c89c830282ef10cc6d04085810a05d6159831c810b43840ba82310b36165c870823b14562d4c0c58d2b19ba0214207856b1a3a094c42b4085a13214e46ef84c521c208ec51580471bb60fbc047808502ee35341e483ff060505d684c85391456011c6ed820102ea0c0c17dc40f15520ffa0bac4fb0b3644e421386811b7210e4169854b084a10f4207817484af0cb417d832f133243f43db843504ae2682197c43b086e1edc0108990865b16ac75743238be610d421f898885f710b419184e90b12155c87982fb065a1ed4008886b0f0e09bc1228550865b0594191851522b60acc56a899712623d8447643239596095c217843b0f61095e1be83230a2a401c75685ab04ae26ba191c4e91d4e3cfc2168323065a1eb42c488eb149a1644351861f0cb624ba196c43706473cfc75382fb841a1ebc21f898685e30bec191889f05e2446c45042f185e210cc454432385e210e4454431f8466098a17dc2f111521ddc1068451113d0bc617d889d05e20c0680a8aa1000e0b72178c2f1114210bc44f42fb85e210c445042f19e7e3a9c16b8777113e113c44e42d79e7e0832167c43312b904a6094841121b20d4c6f842b7878e24f2150c33d22710a7e4d68a17085e281a0f4c2b902ca08a411a86370a4e07a209ac4fb02690a360b282b905f628bc31b4281945e1872070c4df053e0adc031823101c218dc34182fd08ca43ea070c29f01c108a615c822884c708ec002425982f628fa11ec23100090036006838e81ff003407f4023801a008a080c00d0201084600684ae83ff003411e4185801a297a0adc00d113104c60068a32825b00345384129801a417a081c00d051903de006906680a3003482c4049801a1a3a023c00d1dd901160068e388067003472f4031801a19f2017c00d1c5500660068018805b0034028402b80221a643d340118a2600ac8ad802d002200c4017879c80630034714832d043a067c6eb402f885e3a9c3cf402d8eea08c427f83a1005e1e64016875f0556076433b86950d4a1274303860f217607fc0c78210805f0f244ca85470f0900b63d184f904621d7c1558695093a36dc096402b885a10a43cc8eeb0f3d0046289915b05ae1e5c14f875f04660acc3d184f907161924293845f0469003e15b82b511150036008800f0056011c0c28279001a0114018802f00920f642448ddb055e00cc38386f30da21c5c669859e802300ac016800d008a003c02483d90912280c6ed82990066393427980110af6) (ReplayFast.packedGroup 6 0x8cc27184fb010241cc83e854f05821ac435786ad07a6181c32f861f0b6e38341a483cb015a0aac8318059047e29f4259852703b60e14139827104d60182058c081015a01ce27182330a9e0b041e984fb20fa1ac432f8e0d06921acc31d86af0c3e181c83982ab20c6016453e84b305fa149c0ef81db04e609c4058826b0b7a172c2fa8073018d02b60409073123e0106040907d0d62197c8398041046613ec89c8ddb11fd010627d8299008202048399127123e0abc478406f846604d406d806f093a09b4305404180820a6404080598466138c27d857b072212cc83e854f058209cc35886af0c22181c32f861f0a4a149c53e90811c1a09ac0568aab00b22c6c75240618b7a09dc0fc404180820ac40ec806101a221fa030c04103ae0a642cd810705aa03d40308297072212cc29c849d04da4452083c44101a21e3a020c1d903ba075c27d82af05e2010470686811b72199c04040418b020f1c1e4898b008225f2081c7531ce208a200bc23300ca168404081dd054e374c774801f1b6e05ec00b849d147e12c470f40f989f240ec14a406584de0192079c08101db40e42c0840f1286069476a81111f72043418d815704a20f3c7228af1075e05e4111815881cb156c6ec816681c70e6464940dd853603a415c8ace81b70aec7c040d383120012068d0730101033e11d81cd0009032e11d823c80df0dfc0378302819305f46e490c903f1021607a8084818f060c0fc40c181e6023409b40918576024205fc5ab1235025e155868480d702dc04b806a817704f40958bea805b0d74062802c8167095c17840af84da0a6417981a08153068464782e905de3452053c519027e04ac5ca404189e60102052c8c9086222fa050c9a10862264204ac933086624ea040c969000f01844b68075000e16ac4b5400780c225b42ab80811296004404a8081129602844ae837500c225b42c485571fde001c289858305ba040c0cb8ef709e90286030896d0102252c008855709be10a40bf89351e0e224470a819081030204218895c8103020421f87a0812b3c1c49a81e903210206030896d0e161c345658a511122038449a406180c211043d04061859e10f4892894a80bb0b9c6504057850e0672004cee71cd20022017c02f0365013e8b3916913ad012e02589e3085e2772025c437086227e2024c7eb08721f42022c0450092112c228885480932194223885c808b1dc43b484450ecd010e6db831b09e21aac1ce835d1ef901061b68162807f0524691403d86de084201dc23b020d00e61588a4d003900de24d906b092d00d614d828c8067153c789403185be032a008c021002100ae16c895680530084015402785820b92012c0f90031008e2b98539026215c200ec025006200940148d8f018a402c00e8c150192009c01980231b0900ce00e8c1507da364c4f0865c804700940878b7700ae3654013801d182a032401185eb0b91008e00e8c15200200e405580cf01a234bc4f080291b1e009400e8c1506b6008c06d80d2804f36542f085c7004a009c00e8c150192015c0764031820a314200ec01d004b0094653401d9b2a007422a8d92804f043c5bb401d80620d6c72d80c52036314406b83fd07f603540a48d9501de106400e8d811b0e35940138131185e12646cb8d0d04be12344af40319b1e00a622b8d94804f0bac002401d83960072012c4591b29007667881c51a1a074c6cb804f0062001400e81ab020a043c6288b770c6202ac37785cd0bee06046c28025182a0fb42df8d92804b178c6c0820701aa04cc0a38bbe803f13c418d84831b6e0db41ce8e3b01820d74016400b80162bbc1f680288017007c57c846908da002c1a1401f801611b4234801f15fe0d14188401f8ace2c0a005c02714de191431f85fd0baa00cc545800b066e01041a0834506722bd457f8af3003e2b1c01280bb0182296c51d8123149e403410182090742069c55b4025804e29bc237846b025a22ec56c8623156d007e005834515fe0d040248af4801700cc545863f0bbe18cc00f802714de00ec57c803f004a02bc058804b007a2b1c57a8ab714f6008c0058ad8804b007c319803b15f2009c5378025006a010c01b8045158d00de0138a6f004a00d4319801f008606ac01d8af90bda061457a803714b6243c1af8aff0bf206e455b8aa30432070201bc03b15f2190c2e6863f0a62007c02e8af3006e02fc0d18a3a80bb11b423583a7064901160dd81bd15b215b457f403f804e29bc01280350236048c0928a7b14b62bac0a88ac7015e010c0d781bd036a2adc57f8aa302e20874768403d8152042c51d403b806600f201bc6330c8a009c5378025006a11ac23483510b7206ac02180a70166296c563813b00762bfa019c63f003e009c537802508de11b40878105147629ec02b80c90b5d009e0138af31eaa00a657c845515f5009e01480d5028e296c06b83f10232406c53d802715de11b419c8037014205da014c0d71516009c577846d08d611a41f8845d15f23d5457983390c95009e06a802715ea00a422d8af8805300a4545802708be2bd2014c02715ea11b4235901b0292051c53d8aeb14b60cec7aa8af2804f009c563835500522be40228a8b1cb6406c0d58a7b01aa04640a4814715d6296c10580a500ba02042ec863d0bfe00cc55b81c715fe00fc06b404588b22bea014c029007b)))) (q (q (ReplayFast.packedGroup 6 0x3de003879281e7001c48840ef800e2462076c0071031039600389b881c7001c4e940bf800e22ca058c0070f8102be0038944815b001c48140a9800e260a053c0070e51027e0038846812b001c4014093800e218a048c00710b5023e0038850810b001c3b74071800e20e2036c00710d9017e00384f480b7001c5054059800e1f7a023c00711a100e60038039056215940ce824f001901062c283e900e100e62b58ee11f6e0f8c01c85691d4e010408280471ee61072023c00700724284526856b0ad2435c1e788148083280c21083070992121201dc0070b5900e60e58565013d00460038047008220ac02c882909be00ec0088dcd104a00e47bc817f103901660038047008220ac2168429103e44244124047905a016c3af8047104601644128dcd08a6208202dc0471046016488d882480b310cc4164047887220b2020c0071056208c414803b0876004201dc03b159600e201dc821087e1d7a01cc0070fe213fc4158039046200ec40e85ad0082209421488070d22151c15486a7073e18ec1e3882100220594161404194a21d7c21f8ea7104100ee003882b0d9a1b3c07040399052032c3f84017800e00e2009c0070b5a00ea003c5a1002e001c00989ea802f001c009804110c2005c00380130082083402c8833008e204202cc4fb00260abc6ec90df108220940e682a0808f001c009804720fa2092023c00700260a6c15d811901521abc356861f0c563ae452b805f104a153c3ff90bf1e2101062198017800e02a442e85811036103c2ad81a5008e3b5441d8873002e075c0f08805008220b47dc825104de016442989a9078e2b7c288806713ce023c13c8129041e038a02cc581034a103c2ad8fb91daa250c0499131065203b424a89c31c6d01060098865086a1dc200bc81b081e3b541868047107616040d2824307c2004c432801710923acc0c88549105a0a6c1378fd71b7d005e14d8873036e0d9421383c9071219541ea8dbf1059001e05480410b42016c048829d04f6004c2c0840f034a3b54121830d000e24a450b8085143e10d407687ea800f08cc271840f1daa0c342ad83e103ba15fc00980071236005c2798ddb0636044408a892108d201b448681952169005e11984e302ea24141b2842701f20e2449286591f2a1a2c1e2890c800f16040d28243020608cc271840f1daa0c3414e81dd0afe09ec0428065002e001c81c840f0026044404a896501e61f0c02c87e68123016c4898a07046601944ad405b8026016c4fe899b055e376450380a30466109c1e48913054e391a02dc01307c2160420781a51daa090c186804711ee268c4d882a709c608cc04289a720723acc0888985015a02541b284270b3e0e2427c86590d1644e2023c40f1daa004c51580e50a86011a02cc36501f10106020859b00260a7c2cd8013081e3b5402c82af0222016c18d80950fc6029c04882bb122e1d1c48040a78866267a04ac7fd079e055a02dc2af0532103c76a830d0b020694121805b11e6029c042c17d0a92097202dc2af053216040d282430b36004c0ee82bb04fe37fc359854b0fc63ee47148a8e80b3103c76a90391bb6219a020c05901520104220805b20e61e5c51580e50f39016e3c3878b1456039202cc05900820214009843311dd010604a829d0576016c020409583ba13ec14e852b026a180c24e80ae80b313ec153809503ba14ac15d813520de180c24e80af00b1025604290730b36004c04a408580260212057c2591c1502b641a8984815310e42178013015202bc0568f9d123502b60098dd91c0616ac50b8865141a268c056906e815f02a400980af016216ac50b8865138e2834153817d0466152405f86191e62259205fc6070cbe3a5c25e9138816302bc00980be815f168405480131236004c50689c710ca05f450b83c9046600147228dc719f102a627780a9016203bc2ca85ab002621944e38a17015e2592077c4790026380c2d58865002e285a058c013017e3aa2057c29d03ba08cc6df85bb0c5e05ec32f8e0b093a1482054c0a91456004c4d1897b0b56095c06740a98026380c51585ab1345029e0c880411349017684282ef00b901f60d080a9015e0bb417b8d2280df3d3c77a40139e7e004a02ac07d08b6115c6a940138026280c279810d1bbd004e753805500de448c00985a1079e059405380ef05c232ac81689ab1a6208cc2209123016220ea077c0a70b42448c02a8ea701de206c47b8703121a1c0406d40ef888201ba053c5a122463a9c05389291212205c479814b1201029e03781651d4e015489180130b420f3c17087a5195609bc6b38b1702d9027e76f819c80271684753806f2246170c0d683e701ee004c077841d1f720b840bc84c9099e390c6ef8eb70476027c08480a680df168403740db83ba0a742bf84fd078e08cc70684e30d061a3431586050cf618ec779827f21020d8c1b3836b05fa093412590eb10dd01be89180551d4e036c08387ad0f921d940378788820f3a9c02a9123087a036e3e687710f721fac3ca84fd078e0904706405581b6015415982a281b70abc8918a7700a903460b787a480ab120402a82c7104d031e2208a068163401c073812f1059003e00782f1057a24ba056c1e516cd020e74a8061a30e1e0a02dc23309c613ec0ee8083026a0dfc79d8f831bfa41bc02d84a505f2174417e40598162) (q (ReplayFast.packedGroup 6 0x15ac652805d069603540918b99029a045a091c1bd1a22082c527823303e6176462d864d095211e40c640df82320352055c01b05d20bbc00e807d0ad6409c02e401b803602ac17a801d00fa037c2b58d7e81bf117400d40ab8036348c002807d0ad634cc23189ba803701f45a38c7d193632cc2b48cb1037a15ac6568039015607d47a1818902460744049801b17be035486f81b48037006c06f842f081902c615282848117062400e405980b205040dc808b0cbe04f40c184ff227202c4278860f0c0e021427181d90b6606c424e848502f607f47a081b7042501660a081b90116197c307813d030613fc02c84dd148e14740a3849d2176063c04281b70ce9022e31c8141027a072c07b8181011606dc86a41418a2a050c0af8051027a052c28a915b056606bc0d9814082bf08340ca842f1d4e05da0a0c0db0109042e0c4915c80a301443e2810b08721f32085c15f0f1101463e480510216062c0b981411dd6053c3dd871b0ef610b44ca41418f921f3427d817303161f2426f80510216156c2078ef7013a05043dd41738f120e6c0afc7c90216062c3cd83e5029e1dea028c0510315049e28a915a8217062c3d6879b0f12151c869876480a3151c3c44031a2b6042c72b8e210aae3fbc8ad85151ec6394477584a107da37d4043817301aa06d40e680310852014205dc0bb024d03f615e82c1100903ee02b84410089015e02280b900ae05944398011057e3d8440d40b9808a10d4022806b0882019a035c045086a01a2022c20d0ece01143b8842f00d10116022806b0eca3734219876880d7166c05c84490ed10116035859b008902e63b8806b80221d7411083a30ec101a60f281f100af015c008806b02ca07e41f38eab002201ac15f816500d2015c0c4810d19360b7421f80b904ae20ba05cc75101f901ae02b806903121db41d8810d070d01a6008805702be01a44e8876d1ec21d72034c05704020b7410283e70abe373407d806b200e406c05c80191e4e10241a88e4f00d20cc2102c15f0022015c0fcc43b03f1080600882bf205a447c21d855722b63fbc42c8e511356145442583c705be34c20fcc8310ea2203a07ecea71019015e07e85572142015c34f41f19e7e0796408854703ca00440c481ef8d46185c05b41e58312457443041bf885a06fa0c4c1e503120aa41558a7283cb07440c482a905560a640f290df05b2291411d87ef0022204415e84291a6907960c482a905561d7421a88108313074414c90a0828b10e43ce4141893a0b4475141158a06167a080c4290efd038e2a3854511e102f624e809c80ff02f403f8985086625ec6e68302817b01fc4c2843d12ed01fe05e87ab00fe02a621d80a280ff01fc054897a80ff02f44c0807f0d4102f605e8f3f12f502f6010843112ed02a64c080a911d23d7c353863b086225dc01087ab1d9e24b204ec575007215ba03fc09d06ea01fc3d6409d86ea0dbc21f809d12ed01fe106807e813b11fc1ba836f108610fc0c9842d041a261c1d8821e80ff11fc1ba836f10860dec05e817f01461ebc2168257016601fc04e8bc8817b0dbc05e80b30f560dbc054892d057e05947b088e8817b0ec423f837506de210c1bd8203013a0364071807f0179038e0a580c58f2e0f943c340bd86ea2e1c5e383f71dc23b6c5e140679236219405e869d07aa019c4d18e7b12c9019e08a82a9017a1a8c30b854712ca09141378f310b6a05ec50681150552285c0a086a50cbe2194119854712ca0f9413788cb1efe0afc3ed80f520f6019c50984f922be127486b9139138d019e255806700763a4205ecdd1022902de122825a80a301441f98c2880a30fcc1fc8da8809b07ac851829309a207b4195402b820a401a004c02b018a02dc0b580d9020a02f41f6839707d6030c02683a9000a107c00480e31b5e09d438d400980121f3a015c16d020200ac2b1805107623cfc7f7804a80a72224162894680a300ec015c3eb020a0444080802b083e104c0b68051000a005c870805308660732028c05100460a4400b40e38312038a015c16d0056005a071c9c50852038a080c11102da0514803816d020200ec1d881e38042012a080c01702da040416c82d503c300ec0298433019d02960da8262801f064c007813f02760b240a94091824a0244226808e800f001c05240a1800e0282029c00700a5077e00382548117001c04541db800e423a0e9c007064107460038a4c8397001c85541c9800e0eb20e3c007061d013e003804e838b001c0f841c1800e08e2078c00701e106fe00383128377001c73541b9800e42b20dbc007210506d60038e9e8367001c36241af800e1b0a0d6c0070dd506ae00386ec834f001c39541a3800e24e20d0c00712c5066e00389588333001c4644197800e220a0cac0070fa5064e00389908323001c4ef418b800e1f2a0c2c0071215060e00387808303001c3d3417f800e26620bcc00711e905de00387d882eb001c4d04171800e27ea0b7c0071421059e003892682c7001c3f64159800e225a0a9c00712a1054600389748297001c3db4147800e1f9209fc00713d904f600387e88277001c45f4137800e289a09ac007140904c600389f0825b001c4fa412b800e275a094c0071451049600388748247001c371411b800e279208ac0071431043e0038a14821b001c1584107800e239207cc0071255) (ReplayFast.packedGroup 6 0x9c0108a51079e053c7d681c7046e3532001c14f1dee00a400a8007004e137c00a80290006062402486a50d4e197c31d802500ae00c454a81b11115009601380490d4a197c01482d9004a08dc26f81b1117210bc45b4031804e015c0d88050802b00a42cd80270042005402c877f0eea1d6c01882b300361dca018c02900424054217877c802b00a400a84350331005601080290006009c0c4805700d60124353863b152a0b8c44782b3202a111c44640039dee053c00180210052166c030801f004e07140188429111e1fec00a887c806305640db8095008e065c0b2817d0a920a9c17e86151e61005615f801a800700540a780390232009c1d885870476071400180311d6e0a2c0d28b8d00aa0e52018cb5303fe07b403c8117013606a2001c1190b0e0a1c14481a501b201540014015829e00e408c8015047600c4088806c807300a42cd803900c3040402c4039804e0ec418b82d901fe04440138029047607140038029004e0ec42308429078222e427e887d0a8e0182012c025222208ea012c14f00e201bc80a8025079e00a40138fad00ae05a47828039038e3532038d015016101be0888014804b00948ad406d80ae035408f40258a1a134480a80270762009414b8df1099e13146f68df51c423df484d40258a2a08ec00a80270762042407a8057010d006e2a390dc802b01c41478025051e006c75d851503ce161c00a8019004e0ec42a0831903fe0c54078401b847601c400d811900ae01b4691816518f603545258bf702722ea2036c02903120254153819680af009c0da823301f5006e14780270036015c14981ed076207fa02bc01b051e009c1d883170049006e00d80ab21be2944010802914c2356a00dc28f0052161c013805700da42941498ebf1392132c26881ed162e273c03d801b00423eb404c8c4f1afa349c5ba87d502662ef2036c057162e273c782856b01ea05b440a401b82da006a02bcd0700ae01c41e7802701ea406c6f380ea80af01b40ea8057038601c407a902d00f901b6014806d01ea01c2036c1270ee9015e1478df722b500a6101823b004e08c4013806d0052015c08c800100ab394402a405780da00a408c8203004e015c001839507660004230405781be00a60378057004e13fc05580970c9208fc1e386a700a218ec014845f1485025e214806907ca0e8c3cf406987461e3202bc2d914a2008401380f503d602c427f818900d20f1c03086490a8e1514214822f00ad01a61d8809700d210bc425409789fe031c46e8907057a10a4699809708ce38ba063c1d9031213fc2a3869707ca41a482181fb093a02041e4817b21ae24f2037c59b00b20b6452880210aae009c03783c70382023c0c282bd03b209bc15389151dea04fc31c850d0c1901be01384ff018e054c04781851c1a09bc153806e818f10c425081a1012603bc516816e80db080c065802680c306241cf4057837e01b2022c0450109012e0c483788093062411f40338aa60e4a013c027086a00cc02580570092008401380fd018e02c403089370702253a030c0330096015c01080b1018e012401380fd00c2263c0c48a751bf1031e01090fd004e10c445e40b1a20a14344d440618862009a02bc03300ae00ec74a4057806600ec030404b841a00ce0138033085e1f42024c0fd020a3c22019c033004e10540f14033804e105414f40278066009c13d8536804f012c0138049132e10ec3da4049809600cc01380490fa23a9c21f89dc8093012c024843b0f21012601980fd1e360124058804b0a8e031c02b87bf03de3a8a063c0b10aaa033413780fd0162092402580d1050209a2024c04b018e009c02440c7804e10ec063404b9e7e00ce07e818900661f5c025802113c6009c21b89f88097285c067899f00661f5c01380b101fa245c2a3804b0d461a7430f8db9133a0b4c0c789ff119a231a067c0b1021e1a741ea8e7b10c100ce013843b13f1009e05880fd05ae009c3eb8189122e151c1378f8b0095009e16b812310c2033c48b82d70246285c08980b101fa151c0138033045638244f140cf85ae00ec067412382260b5c05890fd220a231c2868917141e21840e68a2c822703f40c482d70226267c05880fd021e1a741ea872d21fa1f5c165886082270b5c4cf82d7142e02c407e8221122d02c60588960809703f4744858d141213a4025410f81fa3a248b98a090097012c4e240b19e7e1e9202bc0fd0f6a091c2a3859b1406039c0588056820b3c04025c01f020a00f40254105881e0b3207ec0fd021e04142188130820b03f408281bb0251041607e810f004210d409e40fd8a6e041409e80fd0f4a10fc0b281311baa039c0978166820b446c07ec0fd025210e409a40fd81fa04f40108131086e04d207ec43b026902ae2cd818900b101c62ab8ec0801304140048cb305e63afc6b4400980e20a643348cb30012367422a8d9e80e3044c6b4406d815a109c077405d87920f1c072400b8016099a026c0fd002100262b5840f0011006e02680ab003601f4339806d201e0172036c67317ba27340088265201e31b202ec2e716822f6462b8c6903ee0994008405980b2058a026c05d009a074407a80d4809b02ac00d805d05ce2d040c4807d186209f43398c5703ee01c414980d72146013407681d7012a01b448a801080bb01f400d80ab18f6037c00e8b450ad2))) (q (ReplayFast.packedGroup 6 0x400940258002054c0cd8f3f08860682000c1890052457434e8db90d4a197c01280011e7e137c0d88233002241f421880668053009421885470a8a00940008f3f00ce238483e86b10cbe20441e28072804b000479f8189004a00ec014802d0a8e008c408402d9e7e000401280670312457434e8db920fa00040c480290076008c0084025804a062426f84290b221a746dc8001005200ec01691550046004483e8853085e3824466804110b900b6000803c8033006417840018006043400083c70aae00840018f3f21e6009401c40018002155c0108189005a048440a816b135642340e78574805b00040108f3f0312137c016803f05660b6c0248d291ab611744f9403f8002155c0108f3f031243cc25088690092011c324402d8002008479f818921fa00fc159802d157e349c024c0251b4100b6113807d13b200b41a78a9c807f43f40008f3f0312009420183871b4200fa000c001011500c624981210dcd00ae2168648804b0094214810d03a200a411d84350862006c01087f71a55009620a800303c1005601e8007800e0ec475383cf0056055a003c007002a05c421d804903b50056003842f086210d40248190800f2b5400a8025000e2b5400a802501422b5400a80250462002401783cf00ba1384584823b159900be1b183650235009688d82dd223d005656a8300801b10d40ba4009801a005400d802500fe002409580350492009c081809e804b00340048003025500560138009001a04ac00a80a3000601fc87e8024802b0034004812b034e029c013800300fe005401080e5015e0ad406d809e804b02fc056802520c9005621d801a801b0034004802f002a10bc4e34015802a3cfc00d402f8146002400680150036446c0278189120a151c77d86a30c2e02dc4a34015815200340048435138e156c2078ee1013a37341828f96801b009c001807f001a006c0f480fa801b000c010800d159600c2006cf3f15960054085869d07aa000c03f800d1fda10c44574015800601fc2a3800d90f606fc37b86f500c5002601380590012015c2cd803b00d5002602c805701ea00342cd80610076002415981eb00be00bc11d8068801b002400682c70035003602a8009056601640c480f503d6166c037804d00760034036822b002a12740c3802303a5005607a81eb20aa41ec0f38485160e1314264801514a602348a98662809b002423c80550b36014c039804c80df03d40f5806e80131104004801a80df03fc1858292801301642cd803b00d6166c01d805900da1d2c6cf800903a501b62cd803b01a501ae07a869f05aa1d2c034cd3f00090186219843d1369016603f805500b2088421988fd1d4e01fc02a8059044223e42838ae91015016603f88db00aa1534051843d086624f46e6894080af110400d4055804e02bc2cd803b0582002404f404b831203e41538124805b3dd4016404182b6022201ac01b0aae0154013800300ae01041d88035087e24ba01ac035086a238201ac2b909be151c76b8a2f01d21a0c4a4803521d24512020c0270006015c02a8557003608341d880410096020404e849d09561b6c0088fa11c3e151c34688d90c7608a2025c0030312012c3528e6d0c0e01641e082b7002208cc0f480c911b10166001869d07aa0164352865f09be155c05e851a80b312f427e892f11ba0ae452b40418762000c0c4855706fa0164020809d1f0a3b8202cc3c9013a127425586db02c2237a02bc057004e155c00d819d04860164081801080b3000c0d14057803610d40d040559d4e01540138003003610d400d893303d202e202ac01b086a3a9c0d0405182ca04ba024c02100350116000803a804708cc0028017063e0024159802301ea042400d80d50175008e75f801703ce008c022829680130c7c11980050092006c00b8003004603540048eef021202ea004c31f04660014024802301aa006c75f808b003a0a9c0048107042e086c1c68e4f06e1008e00b8ebf0046085400d80510aee103c06c8e4f0239014600d908d0186047474a80d88047006c70d802301aa01dc08e40499d7e005c16a80f520f6011674a8e1b0046035c03b8154807b00ec00b4039931222e4398873301c100c603f871d0e3e0384455401b804e006c001803b0062006c00180390f2a151c0c48f5f0d46185c3d48f3102f61a9432f8045016a08cc3f080051ba61f0c75f867f0c4e44e201cc01b006200e42a3843300d100e601881890036000c01d915d08721a746dc907d01061e7200dc0390f0e006c3dc803b09f610e43d7840f0062062400e8783093a04440b083c11025006e01c87870062155c01e82f10a2a1e5c0228fbd003500f601880c500730114018818903ba00e402487a921a636fc2a28dff0fc21a9c33b8429085a1f6c01e87c2809300c41128051086601242a38ea70f190126018822500a2255421990d30f3e1e8c55381448073009c13d80310762155c1198189021a00e4695804788aa34a201cc9c31c9e2052018c027010a01640c0907301ed00a601d801c804b02bc13780ac8033000c0098003004e06240128805009a0062012c027000600ec18f40198fde276c00840038006053c11d4015849e0062001c3a3029e00a400181c7002a009c02b80251a9a0c241e487f5017e1de433b8189080e2a52012c01500ae005472880270762021a00ac0030052) (q (ReplayFast.packedGroup 4 0x1600280110002000c0038f3f00160d840e48369008603bc02d8f0d012500160088001000a003e007812d011e0004008800303260614119806502a5003e000801100410016008800506c22b441b4800f004a019a007c001002200141b08ad106d20f1c077802f001212e4001855d02ea0a0c0cc800f018200c42d1402580020d8456880ef0066024a010c185005a054a008c021000200ec052802100760084000801704f6437c70480250532008c11581250db20042019d073034100c628880450ab20c5c01b819f03fd0016000800b000a06140a9812d005b41cc0474005800a002c1e3803d005300ec00082d521be008c0888011024a00c41608fb7162e0f5c6cd402582f2437c01180ec8017155c8798005800a00040058018801f000487e800f001704ec0d581ad02b20ad406d8094800b002c00280750002000c0038583008a100c0d28943062e3b544bf834d066212842868149041e055a007c0010006446c0504005801600ec11880051d7e3a52005c00f00160004014802501f2061422680f2805305440cd844d02a50096048826f048a0af427f9073006604da007c00b0002000c79f83b10aae08c410181df001e00940d0844303350096199811502fd002e01284ff0002004c00180071e7e3ba40e8810d079a002c05040138406) (ReplayFast.packedGroup 3 0x4e000400d8441000a001c0018001006a092400d810301f5000e00280070006005400080350492006c004826f001600340b280dc801b000401a801b0492040c049400b800200d400d8a0301ce0142004c10301d9001e0028003000e000400d800903263a9c0064009800210fc00d4007800e0024000801b006a0afc0b280fb002e08d402280e31d6a007c19140078312000401a837d016613fc11883e502ba00aa002c03d000700040018007031200ec00280fa800f000c01d812500960016011801c80030004008800f000e001400580130031002e1e380050076005c0088028800f001401d827b002d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21833 : (runProg 6 (evenMask 217) (s21833,get4 s21833 0) p21833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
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
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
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
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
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
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  intro h32 h47 h48 h64 h74 h78 h86 h91 h96 h106 h110 h112 h120 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s21833 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5069 u86 86) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1102,Z5806,Z1102,Z1102⟩,⟨(R Z2237 u111 111),Z7236,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3505⟩,⟨⟨Z302,(R (R Z5204 u90 90) u120 120),Z302,Z302⟩,⟨Z1470,(R Z6278 u110 110),Z1470,Z1470⟩,⟨Z2585,Z7427,Z2585,Z2585⟩,Z3826⟩,⟨⟨Z641,(R (R Z5359 u90 90) u120 120),Z641,Z641⟩,⟨Z1659,Z6562,Z1659,Z1659⟩,⟨(R u53 Z2817 53),(R Z7577 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4309 u90 90)⟩,⟨⟨Z887,(R Z5528 u120 120),Z887,Z887⟩,⟨Z1935,Z6905,Z1935,Z1935⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7740 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,Z4935⟩⟩,⟨⟨⟨Z88,(R (R Z5091 u86 86) u91 91),Z88,Z88⟩,⟨Z1177,Z5862,Z1177,Z1177⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7274 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3577⟩,⟨⟨(R u4 Z335 4),Z5227,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1505,Z6358,Z1505,Z1505⟩,⟨Z2672,Z7448,Z2672,Z2672⟩,Z3875⟩,⟨⟨(R u47 Z709 47),(R Z5407 u90 90),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1782,Z6682,Z1782,Z1782⟩,⟨(R Z2885 u64 64),(R Z7642 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z4477⟩,⟨⟨(R Z964 u91 91),Z5564,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1977,Z6944,Z1977,Z1977⟩,⟨(R Z3258 u111 111),(R Z7807 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩,(R Z4960 u91 91)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5130 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5998,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u48 (R u47 Z2411 47) 48),Z7335,(R u48 (R u47 Z2411 47) 48),(R u48 (R u47 Z2411 47) 48)⟩,Z3633⟩,⟨⟨(R u68 Z373 68),Z5277,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1560 32),Z6442,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u53 Z2735 53),Z7474,(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R Z4108 u120 120)⟩,⟨⟨Z732,(R Z5446 u91 91),Z732,Z732⟩,⟨(R u4 Z1831 4),Z6781,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2944 121),Z7665,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4620⟩,⟨⟨(R u68 Z999 68),Z5679,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,(R Z7005 u110 110),Z2030,Z2030⟩,Z3353,Z5000⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5168 u86 86) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1347,Z6082,Z1347,Z1347⟩,⟨(R u48 Z2465 48),Z7404,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3763⟩,⟨⟨(R u4 Z563 4),(R (R Z5319 u90 90) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6510,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2756 53),(R Z7511 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R Z4176 u86 86) u120 120)⟩,⟨⟨(R u32 Z764 32),(R (R Z5484 u91 91) u120 120),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1871,Z6821,Z1871,Z1871⟩,⟨(R u121 Z3039 121),Z7691,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4907 u86 86)⟩,⟨⟨(R u53 Z1038 53),Z5724,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7194,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3424,Z5046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5074 u86 86) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1135,(R Z5824 u120 120),Z1135,Z1135⟩,⟨(R Z2241 u111 111),Z7242,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3534⟩,⟨⟨Z307,(R Z5210 u91 91),Z307,Z307⟩,⟨Z1476,Z6306,Z1476,Z1476⟩,⟨(R Z2611 u122 122),Z7432,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3830⟩,⟨⟨(R u78 Z681 78),(R (R Z5369 u90 90) u120 120),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1700 65),(R Z6614 u110 110),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2821 53),Z7588,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4340 u91 91)⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z5534,(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨Z1945,(R Z6913 u110 110),Z1945,Z1945⟩,⟨Z3158,Z7754,Z3158,Z3158⟩,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5098 u86 86) u91 91) u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1181,(R Z5871 u120 120),Z1181,Z1181⟩,⟨(R u48 Z2351 48),(R Z7283 u110 110),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3589⟩,⟨⟨(R u4 Z345 4),Z5234,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1513 32),Z6374,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2692 u60 60),Z7453,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3880⟩,⟨⟨(R u47 Z714 47),(R (R Z5414 u90 90) u120 120),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1796,(R Z6710 u64 64),Z1796,Z1796⟩,⟨(R u57 Z2920 57),Z7647,(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z4505⟩,⟨⟨(R Z969 u91 91),(R Z5577 u120 120),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u47 Z1986 47),Z6972,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R Z3263 u111 111),(R Z7823 u110 110),(R Z3263 u111 111),(R Z3263 u111 111)⟩,(R Z4965 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5137 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1248 57),(R Z6014 u110 110),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u47 Z2415 47),Z7345,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3642⟩,⟨⟨(R u1 Z398 1),Z5290,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1564,Z6454,Z1564,Z1564⟩,⟨(R u117 Z2740 117),(R Z7479 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4124 u86 86)⟩,⟨⟨Z737,(R Z5456 u91 91),Z737,Z737⟩,⟨(R u4 Z1837 4),Z6785,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2955 57),(R Z7672 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩,Z4648⟩,⟨⟨(R u68 Z1008 68),Z5693,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u48 Z2044 48),(R Z7023 u110 110),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3372,(R Z5008 u120 120)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5181 u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1364,Z6174,Z1364,Z1364⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7411,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3786⟩,⟨⟨Z615,(R Z5328 u90 90),Z615,Z615⟩,⟨(R u32 Z1609 32),(R Z6530 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u53 Z2761 53),(R Z7518 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z4240 u120 120)⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R (R Z5495 u91 91) u120 120),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u53 Z1885 53),Z6827,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z3096 124),(R Z7704 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩,(R Z4913 u86 86)⟩,⟨⟨(R u117 Z1065 117),Z5741,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 Z2126 121),Z7200,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430,(R Z5052 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5080 u86 86) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1152,Z5830,Z1152,Z1152⟩,⟨(R u124 Z2276 124),Z7248,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3543⟩,⟨⟨Z323,(R Z5216 u91 91),Z323,Z323⟩,⟨Z1496,Z6322,Z1496,Z1496⟩,⟨Z2639,Z7436,Z2639,Z2639⟩,Z3837⟩,⟨⟨(R u78 (R u74 Z690 74) 78),(R Z5388 u90 90),(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨(R Z1736 u42 42),(R Z6638 u110 110),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u117 Z2845 117),(R Z7622 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4380⟩,⟨⟨Z922,Z5540,Z922,Z922⟩,⟨Z1963,Z6932,Z1963,Z1963⟩,⟨(R Z3182 u64 64),(R Z7759 u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z4948 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5106 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1191 32),Z5970,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u48 (R u47 Z2403 47) 48),Z7295,(R u48 (R u47 Z2403 47) 48),(R u48 (R u47 Z2403 47) 48)⟩,Z3596⟩,⟨⟨(R u4 Z352 4),(R Z5254 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z6398 u64 64),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u124 Z2707 124),Z7459,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3884⟩,⟨⟨(R u47 Z718 47),(R Z5422 u91 91),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1814,Z6725,Z1814,Z1814⟩,⟨(R u57 Z2928 57),Z7654,(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z4521⟩,⟨⟨(R u4 Z978 4),(R Z5583 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2010,Z6980,Z2010,Z2010⟩,⟨Z3319,(R Z7842 u64 64),Z3319,Z3319⟩,Z4971⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R Z5146 u86 86),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R (R (R Z1282 u73 73) u90 90) u91 91),Z6042,(R (R (R Z1282 u73 73) u90 90) u91 91),(R (R (R Z1282 u73 73) u90 90) u91 91)⟩,⟨(R u47 Z2420 47),(R Z7361 u64 64),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3649⟩,⟨⟨Z515,Z5301,Z515,Z515⟩,⟨Z1568,Z6474,Z1568,Z1568⟩,⟨(R u117 Z2745 117),(R Z7488 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z4136 u86 86)⟩,⟨⟨Z745,(R Z5462 u91 91),Z745,Z745⟩,⟨(R u68 Z1853 68),Z6791,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z3013 57),(R Z7677 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4704⟩,⟨⟨(R u68 Z1015 68),Z5700,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2078 u112 112),Z7176,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3378,(R Z5025 u120 120)⟩⟩,⟨⟨⟨(R Z249 u14 14),(R (R Z5188 u86 86) u120 120),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1399 32),Z6194,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7417,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3793⟩,⟨⟨(R Z623 u14 14),(R Z5334 u90 90),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u32 Z1617 32),Z6538,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u117 Z2785 117),(R Z7530 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4256 u90 90) u91 91)⟩,⟨⟨(R u65 Z840 65),(R (R Z5504 u91 91) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1907 117),Z6833,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 (R Z3100 u122 122) 124),Z7716,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩,(R Z4920 u86 86)⟩,⟨⟨Z1087,(R Z5748 u120 120),Z1087,Z1087⟩,⟨Z2189,Z7217,Z2189,Z2189⟩,Z3446,(R (R Z5058 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z5086 u86 86) u90 90),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1161,Z5837,Z1161,Z1161⟩,⟨(R u47 Z2299 47),(R Z7261 u110 110),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3568⟩,⟨⟨Z330,(R Z5221 u91 91),Z330,Z330⟩,⟨Z1500,Z6342,Z1500,Z1500⟩,⟨Z2663,(R Z7443 u64 64),Z2663,Z2663⟩,Z3866⟩,⟨⟨Z705,(R Z5395 u90 90),Z705,Z705⟩,⟨(R u106 Z1746 106),(R Z6658 u110 110),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2878,Z7635,Z2878,Z2878⟩,(R Z4408 u120 120)⟩,⟨⟨Z940,Z5557,Z940,Z940⟩,⟨Z1973,Z6936,Z1973,Z1973⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7778 u110 110),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩,(R Z4954 u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5113 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5986,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u48 (R u47 Z2407 47) 48),Z7301,(R u48 (R u47 Z2407 47) 48),(R u48 (R u47 Z2407 47) 48)⟩,Z3617⟩,⟨⟨(R u68 Z366 68),Z5260,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1556 32),Z6410,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u53 Z2724 53),(R Z7464 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z4080⟩,⟨⟨Z722,(R Z5429 u91 91),Z722,Z722⟩,⟨(R u4 Z1822 4),Z6753,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2938 121),(R Z7659 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4548⟩,⟨⟨(R u4 Z986 4),Z5661,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2026,Z6990,Z2026,Z2026⟩,Z3339,Z4978⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z5161 u86 86) u120 120),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1310,Z6058,Z1310,Z1310⟩,⟨(R u48 (R u47 Z2458 47) 48),Z7400,(R u48 (R u47 Z2458 47) 48),(R u48 (R u47 Z2458 47) 48)⟩,Z3677⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R (R Z5313 u90 90) u91 91),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1595,Z6493,Z1595,Z1595⟩,⟨(R u117 Z2752 117),Z7504,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z4165 u86 86)⟩,⟨⟨(R Z755 u111 111),(R Z5479 u91 91),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u68 Z1860 68),Z6800,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7684 u64 64) u110 110),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩,Z4732⟩,⟨⟨(R u53 Z1027 53),Z5717,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2082 u112 112) u120 120),Z7190,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3385,Z5034⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z5194 u90 90),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),Z6234,(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u90 90) u91 91) u96 96)⟩,⟨Z2560,Z7423,Z2560,Z2560⟩,Z3801⟩,⟨⟨(R u78 Z633 78),(R Z5352 u90 90),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6549,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2807 53),(R Z7556 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4268 u90 90)⟩,⟨⟨(R u65 Z854 65),Z5523,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),(R Z6862 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7722 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,Z4925⟩,⟨⟨Z1097,(R Z5792 u120 120),Z1097,Z1097⟩,⟨(R u47 Z2207 47),Z7229,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3493,(R Z5064 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5071 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1129,(R Z5807 u120 120),Z1129,Z1129⟩,⟨(R Z2238 u111 111),(R Z7237 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3527⟩,⟨⟨Z303,(R Z5206 u90 90),Z303,Z303⟩,⟨Z1471,Z6294,Z1471,Z1471⟩,⟨(R Z2607 u122 122),Z7428,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3827⟩,⟨⟨(R Z651 u73 73),(R Z5361 u90 90),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u1 Z1663 1),(R Z6565 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2818 53),Z7578,(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4311 u90 90)⟩,⟨⟨Z888,Z5530,Z888,Z888⟩,⟨Z1937,Z6906,Z1937,Z1937⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7742,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4936⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5093 u86 86) u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1178,(R Z5864 u120 120),Z1178,Z1178⟩,⟨(R Z2346 u110 110),(R Z7277 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3579⟩,⟨⟨(R u4 Z339 4),Z5230,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1507,Z6361,Z1507,Z1507⟩,⟨Z2678,(R Z7449 u110 110),Z2678,Z2678⟩,Z3876⟩,⟨⟨Z710,(R Z5410 u90 90),Z710,Z710⟩,⟨Z1787,(R Z6686 u64 64),Z1787,Z1787⟩,⟨(R u57 Z2914 57),Z7643,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z4479⟩,⟨⟨Z966,Z5565,Z966,Z966⟩,⟨Z1981,(R Z6945 u64 64),Z1981,Z1981⟩,⟨Z3259,(R (R Z7814 u64 64) u110 110),Z3259,Z3259⟩,(R Z4961 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5132 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1235,Z6002,Z1235,Z1235⟩,⟨(R u47 Z2412 47),Z7337,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3635⟩,⟨⟨(R u68 Z377 68),(R Z5281 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u32 Z1561 32),(R Z6446 u64 64),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u53 Z2736 53),(R Z7475 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z4113⟩,⟨⟨Z733,(R Z5449 u91 91),Z733,Z733⟩,⟨(R u4 Z1833 4),Z6782,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7666 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩,Z4632⟩,⟨⟨(R u68 Z1002 68),Z5681,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u48 Z2032 48),Z7016,(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3355,Z5001⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5170 u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1349,(R Z6086 u110 110),Z1349,Z1349⟩,⟨(R u48 Z2467 48),Z7405,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3776⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5323 u90 90) u91 91) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6514,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2757 53),Z7512,(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z4183 u86 86)⟩,⟨⟨(R u32 Z766 32),(R Z5486 u91 91),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u53 Z1874 53),Z6822,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u124 Z3084 124),Z7695,(R u124 Z3084 124),(R u124 Z3084 124)⟩,(R Z4909 u86 86)⟩,⟨⟨(R u53 Z1039 53),(R Z5728 u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7195,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3425,(R Z5047 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5076 u86 86) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1137,Z5826,Z1137,Z1137⟩,⟨Z2242,(R Z7244 u110 110),Z2242,Z2242⟩,Z3538⟩,⟨⟨Z316,(R Z5211 u91 91),Z316,Z316⟩,⟨Z1485,Z6309,Z1485,Z1485⟩,⟨Z2613,(R Z7433 u64 64),Z2613,Z2613⟩,Z3831⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R Z5371 u90 90),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1706,(R Z6626 u64 64),Z1706,Z1706⟩,⟨(R u53 Z2822 53),Z7595,(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R Z4345 u91 91)⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),Z5536,(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,⟨Z1951,(R Z6916 u64 64),Z1951,Z1951⟩,⟨(R Z3179 u64 64),(R Z7755 u110 110),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4943 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5100 u86 86) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1182,Z5954,Z1182,Z1182⟩,⟨Z2356,(R (R Z7289 u64 64) u110 110),Z2356,Z2356⟩,Z3591⟩,⟨⟨(R u4 Z346 4),Z5247,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u32 Z1515 32),Z6378,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u124 Z2694 124),Z7455,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3881⟩,⟨⟨(R u47 Z715 47),(R Z5417 u90 90),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1805,Z6716,Z1805,Z1805⟩,⟨(R u57 Z2922 57),(R Z7648 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z4507⟩,⟨⟨Z970,Z5579,Z970,Z970⟩,⟨(R u47 Z1995 47),Z6973,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u124 Z3291 124),(R Z7833 u110 110),(R u124 Z3291 124),(R u124 Z3291 124)⟩,Z4967⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5139 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1253 57),Z6022,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u47 Z2417 47),Z7347,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3644⟩,⟨⟨Z493,Z5291,Z493,Z493⟩,⟨Z1565,Z6458,Z1565,Z1565⟩,⟨(R u117 Z2741 117),(R Z7482 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4128 u86 86) u90 90)⟩,⟨⟨Z739,(R Z5458 u91 91),Z739,Z739⟩,⟨(R u4 Z1838 4),Z6786,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z3010 57),Z7673,(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4676⟩,⟨⟨(R u68 Z1010 68),(R Z5694 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2046,(R Z7026 u64 64),Z2046,Z2046⟩,Z3373,Z5010⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5182 u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1367,Z6186,Z1367,Z1367⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7412,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3787⟩,⟨⟨(R Z620 u14 14),(R Z5329 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u32 Z1611 32),Z6533,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u53 Z2762 53),Z7520,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z4245⟩,⟨⟨(R u78 Z786 78),(R Z5497 u91 91),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u53 Z1887 53),(R Z6828 u64 64),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u124 Z3097 124),Z7706,(R u124 Z3097 124),(R u124 Z3097 124)⟩,(R Z4915 u86 86)⟩,⟨⟨(R u117 Z1067 117),(R Z5743 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z7201 u64 64),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,Z3441,(R Z5053 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5082 u86 86) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1153,Z5831,Z1153,Z1153⟩,⟨(R u124 (R u106 Z2282 106) 124),Z7251,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,Z3563⟩,⟨⟨Z327,(R Z5217 u91 91),Z327,Z327⟩,⟨Z1497,Z6326,Z1497,Z1497⟩,⟨Z2649,Z7438,Z2649,Z2649⟩,Z3841⟩,⟨⟨(R u78 Z692 78),(R Z5389 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1738 u42 42),Z6646,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u117 Z2846 117),(R Z7632 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z4388⟩,⟨⟨Z928,Z5551,Z928,Z928⟩,⟨Z1966,Z6933,Z1966,Z1966⟩,⟨Z3183,(R Z7762 u64 64),Z3183,Z3183⟩,(R Z4950 u90 90)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5107 u86 86),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u32 Z1197 32),Z5974,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u48 (R u47 Z2404 47) 48),Z7296,(R u48 (R u47 Z2404 47) 48),(R u48 (R u47 Z2404 47) 48)⟩,Z3613⟩,⟨⟨(R u4 Z353 4),Z5256,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1553,Z6402,Z1553,Z1553⟩,⟨(R Z2715 u120 120),(R Z7460 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3886⟩,⟨⟨Z719,(R Z5423 u91 91),Z719,Z719⟩,⟨Z1815,(R Z6730 u64 64),Z1815,Z1815⟩,⟨(R u57 Z2929 57),Z7655,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4523⟩,⟨⟨(R u4 Z980 4),Z5654,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2013,(R Z6981 u64 64),Z2013,Z2013⟩,⟨Z3323,(R (R Z7845 u64 64) u110 110),Z3323,Z3323⟩,Z4974⟩⟩,⟨⟨⟨Z175,(R Z5147 u86 86),Z175,Z175⟩,⟨Z1299,Z6046,Z1299,Z1299⟩,⟨(R u47 Z2421 47),(R (R Z7394 u64 64) u110 110),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3651⟩,⟨⟨Z518,Z5302,Z518,Z518⟩,⟨Z1571,(R Z6478 u110 110),Z1571,Z1571⟩,⟨(R u117 Z2747 117),Z7490,(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z4148 u86 86)⟩,⟨⟨Z748,(R Z5473 u91 91),Z748,Z748⟩,⟨(R u68 Z1854 68),(R Z6792 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z3014 57),(R Z7678 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4708⟩,⟨⟨(R u68 Z1016 68),(R Z5703 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2079 u120 120),(R Z7187 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3380,Z5027⟩⟩,⟨⟨⟨(R Z250 u14 14),(R (R Z5189 u86 86) u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1400 32),Z6206,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7419 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3795⟩,⟨⟨(R u78 Z627 78),(R (R Z5336 u90 90) u120 120),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1618 32),Z6541,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u117 Z2787 117),Z7540,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4260 u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z5505 u91 91) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1909 117),Z6837,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7718,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩,(R Z4921 u90 90)⟩,⟨⟨Z1088,(R Z5749 u120 120),Z1088,Z1088⟩,⟨(R u47 Z2194 47),Z7221,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3488,(R Z5059 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5087 u86 86) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1163,Z5855,Z1163,Z1163⟩,⟨Z2320,(R Z7264 u64 64),Z2320,Z2320⟩,Z3570⟩,⟨⟨Z332,Z5223,Z332,Z332⟩,⟨(R u32 Z1501 32),(R Z6346 u64 64),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2665,Z7444,Z2665,Z2665⟩,Z3868⟩,⟨⟨Z706,(R Z5396 u90 90),Z706,Z706⟩,⟨(R u106 Z1755 106),Z6666,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2880 u64 64),Z7637,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z4420⟩,⟨⟨Z941,Z5558,Z941,Z941⟩,⟨(R Z1974 u110 110),Z6938,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3211,(R Z7786 u64 64),Z3211,Z3211⟩,(R Z4955 u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5114 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5989,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨(R u48 (R u47 Z2408 47) 48),Z7305,(R u48 (R u47 Z2408 47) 48),(R u48 (R u47 Z2408 47) 48)⟩,Z3619⟩,⟨⟨(R u68 Z367 68),Z5263,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1557 32),Z6414,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2725 53),Z7466,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z4088⟩,⟨⟨(R u47 Z723 47),(R Z5430 u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u4 Z1825 4),Z6764,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2939 121),Z7660,(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4552⟩,⟨⟨(R u4 Z987 4),Z5672,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2027 u111 111),(R Z6991 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3341,Z4991⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z5163 u86 86),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1311 u10 10),Z6061,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R u48 (R u47 Z2459 47) 48),Z7401,(R u48 (R u47 Z2459 47) 48),(R u48 (R u47 Z2459 47) 48)⟩,Z3729⟩,⟨⟨(R u4 Z551 4),(R (R Z5315 u90 90) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1599,Z6494,Z1599,Z1599⟩,⟨Z2753,Z7506,Z2753,Z2753⟩,(R Z4167 u86 86)⟩,⟨⟨(R Z756 u111 111),(R Z5480 u91 91),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1862 68),(R Z6805 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7687 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩,(R Z4904 u86 86)⟩,⟨⟨(R u53 Z1030 53),Z5720,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u57 Z2095 57),Z7191,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3386,Z5035⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R Z5196 u90 90),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨Z1447,Z6253,Z1447,Z1447⟩,⟨Z2576,Z7424,Z2576,Z2576⟩,Z3803⟩,⟨⟨(R u78 Z634 78),(R Z5354 u90 90),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z6553 u110 110),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2808 53),(R Z7562 u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R Z4284 u90 90)⟩,⟨⟨Z864,Z5524,Z864,Z864⟩,⟨(R u117 Z1917 117),(R Z6873 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7728 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,Z4926⟩,⟨⟨Z1098,Z5794,Z1098,Z1098⟩,⟨Z2224,Z7230,Z2224,Z2224⟩,Z3495,(R Z5065 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5072 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1130,(R Z5812 u120 120),Z1130,Z1130⟩,⟨Z2239,Z7238,Z2239,Z2239⟩,Z3528⟩,⟨⟨Z304,(R Z5207 u90 90),Z304,Z304⟩,⟨Z1472,Z6298,Z1472,Z1472⟩,⟨(R Z2608 u122 122),Z7429,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3828⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R Z5362 u90 90),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨(R u65 Z1689 65),(R Z6566 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2819 53),Z7582,(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4312 u90 90)⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),Z5531,(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,⟨Z1939,Z6909,Z1939,Z1939⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7747 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R (R Z4937 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5094 u86 86) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1179,(R Z5865 u120 120),Z1179,Z1179⟩,⟨(R Z2347 u111 111),(R Z7279 u110 110),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3585⟩,⟨⟨(R u4 Z340 4),(R Z5231 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1509,Z6362,Z1509,Z1509⟩,⟨Z2679,Z7451,Z2679,Z2679⟩,Z3877⟩,⟨⟨Z711,(R Z5411 u90 90),Z711,Z711⟩,⟨Z1788,(R Z6694 u110 110),Z1788,Z1788⟩,⟨(R u57 Z2916 57),Z7644,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z4484⟩,⟨⟨(R Z967 u91 91),(R Z5573 u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u47 Z1982 47),(R Z6958 u64 64),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R Z3260 u111 111),(R Z7819 u110 110),(R Z3260 u111 111),(R Z3260 u111 111)⟩,(R (R Z4962 u91 91) u120 120)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5134 u86 86) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u57 Z1239 57),Z6006,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2413 47),Z7341,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3639⟩,⟨⟨(R u68 Z378 68),Z5283,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u32 Z1562 32),Z6450,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u117 Z2737 117),Z7477,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z4115⟩,⟨⟨Z734,(R Z5452 u91 91),Z734,Z734⟩,⟨(R u4 Z1834 4),Z6783,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2951 57),Z7667,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4636 u120 120)⟩,⟨⟨(R u68 Z1004 68),(R Z5683 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2033,(R Z7021 u64 64),Z2033,Z2033⟩,Z3357,Z5003⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5171 u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1358,Z6094,Z1358,Z1358⟩,⟨(R u48 Z2469 48),(R Z7407 u110 110),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3778⟩,⟨⟨(R u4 Z566 4),(R (R Z5325 u90 90) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1607 32),(R Z6518 u110 110),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u53 Z2758 53),Z7515,(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z4184 u86 86)⟩,⟨⟨(R u48 (R u32 Z768 32) 48),(R Z5487 u91 91),(R u48 (R u32 Z768 32) 48),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u53 Z1879 53),Z6823,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z3085 124),(R Z7696 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩,(R Z4910 u86 86)⟩,⟨⟨(R u117 Z1062 117),Z5730,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7196,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3427,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5077 u86 86) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1146,Z5827,Z1146,Z1146⟩,⟨(R (R Z2266 u42 42) u60 60),Z7246,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3539⟩,⟨⟨Z321,(R Z5213 u91 91),Z321,Z321⟩,⟨Z1487,Z6310,Z1487,Z1487⟩,⟨Z2623,Z7434,Z2623,Z2623⟩,Z3832⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R Z5372 u90 90),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1712,Z6630,Z1712,Z1712⟩,⟨(R u117 Z2843 117),(R Z7596 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4347 u91 91)⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),Z5537,(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,⟨Z1954,Z6917,Z1954,Z1954⟩,⟨(R Z3180 u64 64),Z7757,(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5101 u86 86) u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1184 32),Z5962,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u48 Z2362 48),Z7293,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3593⟩,⟨⟨(R u4 Z347 4),Z5249,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1518,(R Z6386 u110 110),Z1518,Z1518⟩,⟨(R u124 Z2701 124),Z7456,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3882⟩,⟨⟨Z716,(R Z5419 u91 91),Z716,Z716⟩,⟨Z1808,Z6719,Z1808,Z1808⟩,⟨(R u57 Z2926 57),Z7650,(R u57 Z2926 57),(R u57 Z2926 57)⟩,Z4508⟩,⟨⟨(R u4 Z973 4),Z5580,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2007,Z6976,Z2007,Z2007⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7836 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,Z4968⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5142 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1254 57),(R Z6026 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u47 Z2418 47),Z7351,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3645⟩,⟨⟨Z512,Z5298,Z512,Z512⟩,⟨Z1566,Z6469,Z1566,Z1566⟩,⟨(R u117 Z2742 117),(R Z7484 u110 110),(R u117 Z2742 117),(R u117 Z2742 117)⟩,(R (R Z4129 u86 86) u91 91)⟩,⟨⟨Z742,(R Z5459 u91 91),Z742,Z742⟩,⟨(R u68 Z1848 68),Z6787,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z3011 57),(R Z7674 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4692⟩,⟨⟨(R u68 Z1012 68),Z5696,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u48 Z2050 48),(R (R Z7033 u64 64) u110 110),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3375,Z5011⟩⟩,⟨⟨⟨Z225,(R Z5185 u86 86),Z225,Z225⟩,⟨Z1394,Z6190,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7413,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3789⟩,⟨⟨(R Z621 u14 14),(R Z5331 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u32 Z1612 32),Z6534,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2763 53),Z7525,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z4247⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5498 u91 91),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u117 Z1900 117),Z6831,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z3098 124),Z7710,(R u124 Z3098 124),(R u124 Z3098 124)⟩,(R (R Z4917 u86 86) u120 120)⟩,⟨⟨(R u117 Z1069 117),Z5745,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u106 (R u74 Z2177 74) 106),Z7204,(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,Z3443,Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5083 u86 86) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,(R Z5833 u120 120),Z1158,Z1158⟩,⟨Z2295,(R Z7256 u64 64),Z2295,Z2295⟩,Z3564⟩,⟨⟨Z328,(R (R Z5218 u91 91) u120 120),Z328,Z328⟩,⟨Z1498,Z6330,Z1498,Z1498⟩,⟨Z2660,(R Z7440 u110 110),Z2660,Z2660⟩,Z3854⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R Z5391 u90 90),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R u106 Z1740 106),(R Z6650 u64 64),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u117 Z2847 117),Z7633,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4392⟩,⟨⟨Z935,Z5554,Z935,Z935⟩,⟨(R Z1971 u110 110),Z6934,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z3205 u110 110) u122 122),(R (R Z7765 u64 64) u110 110),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩,(R Z4951 u90 90)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5109 u86 86),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u32 Z1200 32),Z5978,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u48 (R u47 Z2405 47) 48),Z7297,(R u48 (R u47 Z2405 47) 48),(R u48 (R u47 Z2405 47) 48)⟩,Z3614⟩,⟨⟨(R u68 Z361 68),Z5257,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u32 Z1554 32),Z6406,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u53 Z2721 53),Z7461,(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4052 u86 86)⟩,⟨⟨(R u47 Z720 47),(R Z5425 u91 91),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1816,Z6749,Z1816,Z1816⟩,⟨(R u121 Z2936 121),(R Z7656 u110 110),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z4524⟩,⟨⟨(R u4 Z982 4),Z5655,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2024 u111 111),Z6984,(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3325,(R Z4975 u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5157 u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1301,Z6050,Z1301,Z1301⟩,⟨(R u48 (R u47 Z2455 47) 48),Z7398,(R u48 (R u47 Z2455 47) 48),(R u48 (R u47 Z2455 47) 48)⟩,Z3671⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),(R Z5308 u120 120),(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨Z1593,Z6486,Z1593,Z1593⟩,⟨(R u117 Z2748 117),Z7501,(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z4156 u86 86)⟩,⟨⟨Z752,(R Z5475 u91 91),Z752,Z752⟩,⟨(R u68 Z1857 68),Z6795,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u57 Z3015 57),(R Z7681 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4716 u120 120)⟩,⟨⟨Z1018,(R Z5704 u120 120),Z1018,Z1018⟩,⟨(R (R Z2080 u112 112) u120 120),Z7188,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3382,Z5028⟩⟩,⟨⟨⟨Z251,(R Z5192 u86 86),Z251,Z251⟩,⟨(R u32 Z1406 32),Z6210,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7421,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3799⟩,⟨⟨(R u78 Z628 78),(R Z5338 u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1620 32),Z6545,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7553 u110 110),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,(R Z4265 u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z5508 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1911 117),Z6842,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7719 u110 110),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩,(R Z4922 u91 91)⟩,⟨⟨Z1090,Z5752,Z1090,Z1090⟩,⟨(R u47 Z2196 47),Z7227,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3489,(R Z5061 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5088 u86 86) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1172,Z5856,Z1172,Z1172⟩,⟨(R (R Z2342 u110 110) u111 111),Z7266,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3574⟩,⟨⟨Z333,Z5224,Z333,Z333⟩,⟨(R u32 Z1502 32),Z6350,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2666,Z7445,Z2666,Z2666⟩,Z3873⟩,⟨⟨Z707,(R (R Z5404 u90 90) u120 120),Z707,Z707⟩,⟨(R Z1761 u66 66),(R Z6670 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2881 u64 64),(R Z7639 u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z4469⟩,⟨⟨Z950,Z5561,Z950,Z950⟩,⟨(R Z1975 u110 110),Z6940,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3233 u64 64),(R Z7790 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4957 u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5127 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z5990,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨(R u48 (R u47 Z2409 47) 48),(R Z7306 u64 64),(R u48 (R u47 Z2409 47) 48),(R u48 (R u47 Z2409 47) 48)⟩,Z3620⟩,⟨⟨(R u68 Z371 68),(R Z5264 u120 120),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u32 Z1558 32),Z6422,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u53 Z2729 53),Z7472,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z4092⟩,⟨⟨(R u47 Z724 47),(R Z5443 u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u4 Z1827 4),Z6779,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2942 121),Z7661,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z4592⟩,⟨⟨(R u4 Z989 4),(R Z5676 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2028 u111 111),Z6995,(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3351,Z4993⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5164 u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1313 u10 10),Z6074,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R u48 (R u47 Z2461 47) 48),Z7402,(R u48 (R u47 Z2461 47) 48),(R u48 (R u47 Z2461 47) 48)⟩,Z3733⟩,⟨⟨(R u4 Z554 4),(R (R Z5316 u90 90) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6498,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2754 53),(R Z7508 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4172 u86 86)⟩,⟨⟨(R Z757 u111 111),(R Z5482 u91 91),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1863 68),Z6818,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u121 Z3036 121),Z7688,(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R (R Z4905 u86 86) u90 90)⟩,⟨⟨(R u53 Z1032 53),(R Z5721 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u57 Z2100 57),Z7192,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3390,Z5042⟩⟩,⟨⟨⟨Z281,(R Z5200 u90 90),Z281,Z281⟩,⟨Z1450,Z6262,Z1450,Z1450⟩,⟨Z2581,Z7425,Z2581,Z2581⟩,Z3806⟩,⟨⟨(R u78 Z635 78),(R Z5355 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6554 u110 110),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2809 53),Z7567,(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4291 u90 90)⟩,⟨⟨Z882,Z5526,Z882,Z882⟩,⟨Z1924,(R (R Z6880 u64 64) u110 110),Z1924,Z1924⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7735,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,Z4928⟩,⟨⟨Z1099,Z5795,Z1099,Z1099⟩,⟨Z2225,Z7232,Z2225,Z2225⟩,Z3498,(R Z5067 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5073 u86 86) u90 90) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1134,(R Z5813 u120 120),Z1134,Z1134⟩,⟨(R Z2240 u111 111),Z7240,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3531⟩,⟨⟨Z306,(R Z5208 u91 91),Z306,Z306⟩,⟨Z1474,Z6302,Z1474,Z1474⟩,⟨(R Z2610 u122 122),(R Z7430 u110 110),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3829⟩,⟨⟨(R u78 Z680 78),(R Z5365 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),Z6578,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2820 53),Z7586,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4316 u91 91)⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z5533,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨Z1942,Z6911,Z1942,Z1942⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7753 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z4938 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5096 u86 86) u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1180,Z5868,Z1180,Z1180⟩,⟨(R u48 Z2350 48),(R Z7282 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3586⟩,⟨⟨(R u4 Z341 4),Z5233,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1511 32),Z6370,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2690 u60 60),(R Z7452 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3879⟩,⟨⟨(R u47 Z712 47),(R (R Z5413 u90 90) u120 120),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1789,(R (R Z6698 u64 64) u110 110),Z1789,Z1789⟩,⟨(R u57 Z2918 57),Z7646,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4500 u120 120)⟩,⟨⟨(R Z968 u91 91),Z5576,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1984,(R Z6970 u64 64),Z1984,Z1984⟩,⟨(R Z3261 u111 111),(R Z7822 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩,(R Z4964 u91 91)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5136 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),Z6010,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u47 Z2414 47),(R Z7342 u64 64),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3641⟩,⟨⟨(R u68 Z379 68),(R Z5288 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1563 32),Z6453,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u117 Z2738 117),(R Z7478 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z4120⟩,⟨⟨Z736,(R Z5453 u91 91),Z736,Z736⟩,⟨(R u4 Z1836 4),Z6784,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2953 57),Z7671,(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z4644⟩,⟨⟨(R u68 Z1006 68),Z5686,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u48 Z2038 48),Z7022,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3359,Z5004⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5179 u86 86) u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1363,(R Z6098 u64 64),Z1363,Z1363⟩,⟨(R u48 Z2472 48),Z7409,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3780⟩,⟨⟨Z599,(R (R Z5326 u90 90) u91 91),Z599,Z599⟩,⟨(R u32 Z1608 32),Z6526,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u53 Z2760 53),Z7516,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z4188 u86 86)⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5494 u91 91),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u53 Z1883 53),(R Z6825 u110 110),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u124 Z3095 124),Z7699,(R u124 Z3095 124),(R u124 Z3095 124)⟩,(R Z4912 u86 86)⟩,⟨⟨(R u117 Z1064 117),Z5731,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 Z2121 121),(R Z7198 u110 110),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3428,Z5050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5079 u86 86) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1151,(R Z5828 u120 120),Z1151,Z1151⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z7247 u64 64),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3540⟩,⟨⟨Z322,(R Z5214 u91 91),Z322,Z322⟩,⟨Z1495,Z6318,Z1495,Z1495⟩,⟨Z2635,Z7435,Z2635,Z2635⟩,Z3833⟩,⟨⟨(R u78 (R u74 Z689 74) 78),(R Z5382 u90 90),(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨(R Z1734 u42 42),Z6634,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u117 Z2844 117),Z7599,(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4368 u91 91)⟩,⟨⟨Z917,(R Z5538 u120 120),Z917,Z917⟩,⟨Z1962,(R Z6931 u64 64),Z1962,Z1962⟩,⟨(R Z3181 u64 64),(R Z7758 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5103 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1186,Z5966,Z1186,Z1186⟩,⟨(R u48 (R u47 Z2402 47) 48),Z7294,(R u48 (R u47 Z2402 47) 48),(R u48 (R u47 Z2402 47) 48)⟩,Z3594⟩,⟨⟨(R u4 Z351 4),Z5250,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u78 Z1536 78),Z6394,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u124 Z2706 124),(R Z7457 u110 110),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3883⟩,⟨⟨Z717,(R Z5420 u91 91),Z717,Z717⟩,⟨Z1813,Z6720,Z1813,Z1813⟩,⟨(R u57 Z2927 57),(R Z7651 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z4520⟩,⟨⟨(R u4 Z976 4),(R Z5582 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2009,(R Z6978 u110 110),Z2009,Z2009⟩,⟨Z3317,(R (R Z7839 u64 64) u110 110),Z3317,Z3317⟩,Z4970⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5144 u86 86) u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1279 121),Z6034,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u47 Z2419 47),Z7356,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3647⟩,⟨⟨Z514,(R Z5299 u120 120),Z514,Z514⟩,⟨Z1567,Z6470,Z1567,Z1567⟩,⟨(R u117 Z2744 117),(R (R Z7485 u64 64) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4131 u86 86) u91 91)⟩,⟨⟨Z743,(R (R Z5460 u91 91) u120 120),Z743,Z743⟩,⟨(R u68 Z1851 68),(R Z6789 u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 Z3012 57),Z7676,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R Z4696 u120 120)⟩,⟨⟨(R u68 Z1013 68),Z5697,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2077 u112 112) u120 120),Z7173,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3376,Z5021⟩⟩,⟨⟨⟨Z228,(R Z5186 u86 86),Z228,Z228⟩,⟨(R u32 Z1395 32),Z6193,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7415,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3792⟩,⟨⟨(R Z622 u14 14),(R Z5332 u90 90),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 Z1614 32),Z6537,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2784 117),(R Z7527 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z4252⟩,⟨⟨(R u1 Z814 1),(R Z5502 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1905 117),Z6832,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7712,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩,(R Z4919 u86 86)⟩,⟨⟨(R Z1070 u86 86),Z5746,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z7209,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3445,(R (R Z5057 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5084 u86 86) u90 90) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1160,(R Z5834 u120 120),Z1160,Z1160⟩,⟨(R u47 Z2296 47),Z7259,(R u47 Z2296 47),(R u47 Z2296 47)⟩,Z3566⟩,⟨⟨Z329,(R Z5220 u91 91),Z329,Z329⟩,⟨Z1499,(R Z6334 u110 110),Z1499,Z1499⟩,⟨Z2661,Z7442,Z2661,Z2661⟩,Z3861⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5393 u90 90) u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u106 Z1743 106),Z6654,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u117 Z2848 117),Z7634,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4400⟩,⟨⟨Z938,(R Z5555 u120 120),Z938,Z938⟩,⟨(R Z1972 u110 110),Z6935,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z3207 u110 110) u122 122),(R Z7768 u64 64),(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩,(R Z4952 u91 91)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z5110 u86 86),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u32 Z1202 32),Z5982,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u48 (R u47 Z2406 47) 48),Z7299,(R u48 (R u47 Z2406 47) 48),(R u48 (R u47 Z2406 47) 48)⟩,Z3615⟩,⟨⟨(R u68 Z365 68),Z5259,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u32 Z1555 32),Z6409,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2722 53),Z7462,(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R Z4064 u91 91)⟩,⟨⟨(R u47 Z721 47),(R (R Z5427 u91 91) u120 120),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1818,Z6752,Z1818,Z1818⟩,⟨(R u121 Z2937 121),Z7658,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4540 u120 120)⟩,⟨⟨(R u4 Z984 4),Z5657,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2025 u111 111),(R Z6988 u110 110),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3331,Z4977⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5159 u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1303,Z6054,Z1303,Z1303⟩,⟨(R u48 (R u47 Z2456 47) 48),Z7399,(R u48 (R u47 Z2456 47) 48),(R u48 (R u47 Z2456 47) 48)⟩,Z3675⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),(R Z5309 u120 120),(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨Z1594,(R Z6490 u64 64),Z1594,Z1594⟩,⟨(R u117 Z2751 117),Z7502,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4160 u86 86)⟩,⟨⟨(R Z753 u111 111),(R (R Z5477 u91 91) u120 120),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1859 68),Z6798,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7683 u110 110),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩,(R Z4720 u120 120)⟩,⟨⟨Z1023,Z5707,Z1023,Z1023⟩,⟨(R (R Z2081 u112 112) u120 120),Z7189,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3384,(R Z5032 u120 120)⟩⟩,⟨⟨⟨(R Z254 u14 14),(R (R Z5193 u90 90) u91 91),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1418 u60 60),Z6214,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7422 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3800⟩,⟨⟨(R u78 Z629 78),(R Z5339 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1623 32),Z6546,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2806,Z7555,Z2806,Z2806⟩,(R Z4267 u90 90)⟩,⟨⟨(R u65 Z851 65),Z5521,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1913 117),(R Z6847 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u124 (R Z3104 u122 122) 124),Z7721,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩,Z4923⟩,⟨⟨Z1093,Z5790,Z1093,Z1093⟩,⟨Z2198,Z7228,Z2198,Z2198⟩,Z3491,(R Z5062 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5090 u86 86) u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1176,(R Z5859 u120 120),Z1176,Z1176⟩,⟨(R (R Z2344 u110 110) u111 111),Z7270,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3575⟩,⟨⟨Z334,Z5226,Z334,Z334⟩,⟨(R u32 Z1504 32),Z6354,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2667,Z7447,Z2667,Z2667⟩,Z3874⟩,⟨⟨Z708,(R Z5406 u90 90),Z708,Z708⟩,⟨Z1765,(R Z6674 u110 110),Z1765,Z1765⟩,⟨(R Z2883 u64 64),Z7641,(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z4471⟩,⟨⟨Z956,(R Z5562 u120 120),Z956,Z956⟩,⟨(R Z1976 u110 110),(R Z6942 u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3246,(R (R Z7793 u64 64) u110 110),Z3246,Z3246⟩,(R Z4958 u91 91)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5129 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5994,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u48 (R u47 Z2410 47) 48),Z7334,(R u48 (R u47 Z2410 47) 48),(R u48 (R u47 Z2410 47) 48)⟩,Z3632⟩,⟨⟨(R u68 Z372 68),Z5266,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1559 32),Z6426,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u53 Z2732 53),(R Z7473 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z4104⟩,⟨⟨(R u47 Z725 47),(R Z5445 u91 91),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u4 Z1828 4),Z6780,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2943 121),(R Z7663 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4608 u120 120)⟩,⟨⟨(R u4 Z990 4),Z5678,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2029 u111 111),(R Z7000 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,Z3352,(R Z4998 u120 120)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R Z5166 u86 86),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1346,Z6078,Z1346,Z1346⟩,⟨(R u48 (R u47 Z2463 47) 48),Z7403,(R u48 (R u47 Z2463 47) 48),(R u48 (R u47 Z2463 47) 48)⟩,Z3756⟩,⟨⟨(R u4 Z555 4),(R (R Z5318 u90 90) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6506,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2755 53),Z7510,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R Z4173 u86 86) u120 120)⟩,⟨⟨Z758,(R Z5483 u91 91),Z758,Z758⟩,⟨(R u68 Z1864 68),Z6819,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z3037 121),Z7689,(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4906 u86 86) u91 91)⟩,⟨⟨(R u53 Z1033 53),Z5723,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u57 Z2102 57),Z7193,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3422,Z5045⟩⟩,⟨⟨⟨Z301,(R Z5202 u90 90),Z301,Z301⟩,⟨Z1469,Z6270,Z1469,Z1469⟩,⟨Z2582,Z7426,Z2582,Z2582⟩,Z3823⟩,⟨⟨Z639,(R Z5357 u90 90),Z639,Z639⟩,⟨(R (R u32 Z1631 32) u64 64),Z6561,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2810 53),Z7576,(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4308 u90 90)⟩,⟨⟨Z885,Z5527,Z885,Z885⟩,⟨Z1928,Z6902,Z1928,Z1928⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7736,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4929⟩,⟨⟨Z1100,Z5805,Z1100,Z1100⟩,⟨(R Z2236 u111 111),(R Z7234 u110 110),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3501,(R Z5068 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21833 ok21833)
