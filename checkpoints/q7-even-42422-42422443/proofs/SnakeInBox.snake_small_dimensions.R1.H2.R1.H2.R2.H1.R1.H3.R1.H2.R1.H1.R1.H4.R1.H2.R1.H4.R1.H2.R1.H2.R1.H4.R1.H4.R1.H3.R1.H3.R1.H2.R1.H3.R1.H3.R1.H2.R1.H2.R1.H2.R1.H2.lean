import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s37671 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359011) (lf 8117504222524730900500) (lf 90119)) (node (lf 15503532199) (lf 136348368306260) (lf 15503532199) (lf 15503532199)) (node (lf 125357748953220) (lf 1116994970223018042) (lf 125357748953220) (lf 125357748953220)) (node (lf 61029942616103) (lf 1022421580024102948) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1646761) (lf 3178841) (lf 7969786158045244817434) (lf 1646761)) (node (lf 8707655931444491223180) (lf 1144046255673950320) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920480632667160590) (lf 1026938369496236116) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941675) (lf 1022431477373730878) (lf 1941675) (lf 1941675))) (node (node (lf 10403111059) (lf 3383707) (lf 7010555471708161441828) (lf 10403111059)) (node (lf 12148170915) (lf 9371954890327439704108) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 9150621011627589025888) (lf 1777753) (lf 1777753)) (node (lf 2007267) (lf 7231952416195958210572) (lf 2007267) (lf 2007267))) (node (node (lf 14832279693) (lf 98965106884660) (lf 1044957171689521208) (lf 14832279693)) (node (lf 16711622837) (lf 9150666020136072118318) (lf 16711622837) (lf 16711622837)) (node (lf 123160269373654) (lf 1022421578950361108) (lf 123160269373654) (lf 123160269373654)) (node (lf 2056411) (lf 7010555459613533536270) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1204363) (lf 3359023) (lf 6789122477532624715798) (lf 1204363)) (node (lf 7046897705) (lf 1117010364258517078) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 8855446063959214129210) (lf 5436416071) (lf 5436416071)) (node (lf 57731273498697) (lf 1022435873809694758) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13624369291) (lf 3514795) (lf 1044957169676255258) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 9371729710346070769708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 1035953265466703956) (lf 5839167571) (lf 5839167571)) (node (lf 8523751535) (lf 1044959921408114758) (lf 8523751535) (lf 8523751535))) (node (node (lf 10256777027746147745798) (lf 94566926106668) (lf 999917875538624548) (lf 10256777027746147745798)) (node (lf 93091568025198314593337364) (lf 8855247898978539700270) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136904298930391) (lf 1022395190134030348) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121131093) (lf 999920072951300108) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228046863) (lf 102263641718842) (lf 122060286918716) (lf 4228046863)) (node (lf 4094124085) (lf 1144013269854961716) (lf 4094124085) (lf 4094124085)) (node (lf 15101321437) (lf 124804636573718) (lf 15101321437) (lf 15101321437)) (node (lf 17114587327) (lf 7969849201842958352398) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 122887) (lf 3309881) (lf 999900282412793878) (lf 122887)) (node (lf 3154468875) (lf 1026943867054456839) (lf 3154468875) (lf 3154468875)) (node (lf 14564335817) (lf 125351037141070) (lf 14564335817) (lf 14564335817)) (node (lf 108807751488355205353373736) (lf 138001057808440) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1140973581) (lf 3391851) (lf 7010591498306157215776) (lf 1140973581)) (node (lf 8781442908838841073806) (lf 8264979109117012951084) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076869) (lf 9150593984532266614870) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856913489) (lf 6789041407241773760524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10805780631) (lf 1116987274514333740) (lf 936845484885508144) (lf 10805780631)) (node (lf 12819308695) (lf 1035923578652573742) (lf 12819308695) (lf 12819308695)) (node (lf 122610379350227) (lf 1022438071088152588) (lf 122610379350227) (lf 122610379350227)) (node (lf 8523800679) (lf 5903651735997144842254) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013838499) (lf 9060384846) (lf 8117459212916736180292) (lf 12013838499)) (node (lf 17114325179) (lf 9150566944242804670516) (lf 17114325179) (lf 17114325179)) (node (lf 15101272225) (lf 1022435873004388378) (lf 15101272225) (lf 15101272225)) (node (lf 3260675) (lf 8560226076996030562318) (lf 3260675) (lf 3260675)))) (node (node (node (lf 598041) (lf 3293511) (lf 8117504223624242528278) (lf 598041)) (node (lf 24741897609229) (lf 1080989263955099748) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241738765) (lf 1035951066443415630) (lf 6241738765) (lf 6241738765)) (node (lf 9150666052579048063144) (lf 124807857881148) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14026940557) (lf 3375481) (lf 8560145022098342395936) (lf 14026940557)) (node (lf 132503030849709) (lf 1116987273641623596) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110882003) (lf 9371954915616207143002) (lf 122610110882003) (lf 122610110882003)) (node (lf 132506789224625) (lf 6493974566855176880140) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14698111123) (lf 981880385338818606) (lf 999920075367219248) (lf 14698111123)) (node (lf 1515577) (lf 8265123225404600696878) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 1022424877082640398) (lf 6510321755) (lf 6510321755)) (node (lf 13872496543863466164280) (lf 7674566188674247294990) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99517413531813) (lf 117656670355540) (lf 999917878491414608) (lf 99517413531813)) (node (lf 13624713411) (lf 9372062981116543303732) (lf 13624713411) (lf 13624713411)) (node (lf 13134604255219359170596) (lf 882793494539173920) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3260685) (lf 7010555462912068419604) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286731) (lf 3227941) (lf 5903651740395191353366) (lf 286731)) (node (lf 15503581351) (lf 139646903238740) (lf 15503581351) (lf 15503581351)) (node (lf 56630687948871) (lf 8486466146488078221370) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 1022431475628900388) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812045835) (lf 3342681) (lf 936833390257602586) (lf 1812045835)) (node (lf 1433647) (lf 1144050653720461432) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 1144031961552699476) (lf 62128917192783) (lf 62128917192783)) (node (lf 1958059) (lf 138003609010238) (lf 1958059) (lf 1958059))) (node (node (lf 14161240211) (lf 3506559) (lf 7010591500505180471332) (lf 14161240211)) (node (lf 1466515) (lf 9371972904725949218860) (lf 1466515) (lf 1466515)) (node (lf 53332287332425) (lf 9372063005305799114848) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023651) (lf 936825693676208140) (lf 2023651) (lf 2023651))) (node (node (lf 120957017735308) (lf 1008905281503756340) (lf 990896377800671292) (lf 120957017735308)) (node (lf 34638710399003) (lf 837768492375031860) (lf 34638710399003) (lf 34638710399003)) (node (lf 139652943790294) (lf 1022431474555158548) (lf 139652943790294) (lf 139652943790294)) (node (lf 208914994659388) (lf 999895883829346318) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 1597587) (lf 3211569) (lf 7674566193072293806102) (lf 1597587)) (node (lf 15637749927) (lf 1008926172358901850) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 8855464078357723643962) (lf 5973286981) (lf 5973286981)) (node (lf 62129454243881) (lf 96763667513392) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9887652990688889487364) (lf 3457381) (lf 7674593220167616217120) (lf 9887652990688889487364)) (node (lf 105015240155307) (lf 7896017206044386557996) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839151123) (lf 1080990361923141716) (lf 5839151123) (lf 5839151123)) (node (lf 7449927759) (lf 124809469624400) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 94563637493767) (lf 999895885439959078) (lf 1253401)) (node (lf 99517816152213) (lf 837765193840148526) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454570696) (lf 1022405085738827788) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 958517) (lf 5903633721598635327502) (lf 958517) (lf 958517))) (node (node (lf 1318945) (lf 981886979388424199) (lf 7674737351848366751806) (lf 1318945)) (node (lf 1564735) (lf 1026919677798547508) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 1022435872735952918) (lf 123710025179297) (lf 123710025179297)) (node (lf 2089209) (lf 7305793436785970806798) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1171591) (lf 3506491) (lf 990874387568099350) (lf 1171591)) (node (lf 11611234467) (lf 1080987064931844192) (lf 11611234467) (lf 11611234467)) (node (lf 1663051) (lf 1008923970718318670) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 936849884207251512) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214731789) (lf 3375473) (lf 999900283083882528) (lf 2214731789)) (node (lf 1450033) (lf 9371783753541599313964) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 9150611998930776129622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792661942320) (lf 7969633027961332547596) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12416393365) (lf 1144008872278605868) (lf 7674701315354766327856) (lf 12416393365)) (node (lf 12819259543) (lf 963865983540953134) (lf 12819259543) (lf 12819259543)) (node (lf 121510733439131) (lf 1022398488803180558) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130775) (lf 7231817309306648477710) (lf 16712130775) (lf 16712130775))) (node (node (lf 1351717) (lf 123154228576334) (lf 999913479639531588) (lf 1351717)) (node (lf 12819308705) (lf 8855446060660679245876) (lf 12819308705) (lf 12819308705)) (node (lf 827491) (lf 1044959918455324698) (lf 827491) (lf 827491)) (node (lf 3482023) (lf 8560280120191559106574) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1253511) (lf 3457357) (lf 999920073622388758) (lf 1253511)) (node (lf 33538124849165) (lf 1144039658134208517) (lf 33538124849165) (lf 33538124849165)) (node (lf 6241689613) (lf 1035953265466703950) (lf 6241689613) (lf 6241689613)) (node (lf 9150666052578913616040) (lf 124809065988156) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7674638256168252850316) (lf 3473785) (lf 999907979665391648) (lf 7674638256168252850316)) (node (lf 11879686313) (lf 8855401020266358947884) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881943) (lf 9371972930014716657754) (lf 122610110881943) (lf 122610110881943)) (node (lf 958563) (lf 8117288045344570212364) (lf 958563) (lf 958563))) (node (node (lf 120409073868947) (lf 1035923580733145134) (lf 972878680487854136) (lf 120409073868947)) (node (lf 11511308765289616048152) (lf 9150566940944269787182) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 761947) (lf 1022435872199081998) (lf 761947) (lf 761947)) (node (lf 16712130777) (lf 8560009904213916385294) (lf 16712130777) (lf 16712130777))) (node (node (lf 8412490009117514285188) (lf 123151745449989) (lf 1044957173300133968) (lf 8412490009117514285188)) (node (lf 14161633475) (lf 1008908577555464250) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644037) (lf 1022435873407041568) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227925) (lf 7674674278363839266836) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 7010456384819777716246) (lf 1138821)) (node (lf 3288670247) (lf 1008923973335646294) (lf 3288670247) (lf 3288670247)) (node (lf 127008023060679) (lf 8265123232001670463546) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394310) (lf 1044959919126413348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9597722763) (lf 3473755) (lf 7969849208440028119066) (lf 9597722763)) (node (lf 34637904994343) (lf 6862972516317008347180) (lf 34637904994343) (lf 34637904994343)) (node (lf 132506252353737) (lf 1080983764853276756) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056363) (lf 1022438074846249028) (lf 2056363) (lf 2056363))) (node (node (lf 10182836929063844724740) (lf 783720902088310828) (lf 855774093315112996) (lf 10182836929063844724740)) (node (lf 33538930286643) (lf 9150666019036560490540) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426865689) (lf 9150666049822886068324) (lf 66526426865689) (lf 66526426865689)) (node (lf 2056371) (lf 7674728317161321299980) (lf 2056371) (lf 2056371))) (node (node (lf 2214813711) (lf 1035926877187244039) (lf 990899676335603772) (lf 2214813711)) (node (lf 11584825526706189451290) (lf 8855274923874838855732) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 53332555735073) (lf 1044959918052671508) (lf 53332555735073) (lf 53332555735073)) (node (lf 2089087) (lf 7674674275065304383502) (lf 2089087) (lf 2089087)))) (node (node (node (lf 172037) (lf 3326257) (lf 8560009908611962896406) (lf 172037)) (node (lf 12416589993) (lf 1117012562409111557) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 9150620990736868098106) (lf 7047159881) (lf 7047159881)) (node (lf 62129454227529) (lf 936845486160740400) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1171471) (lf 3408231) (lf 792721499374354464) (lf 1171471)) (node (lf 105015240155279) (lf 8486313016404165951532) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134467) (lf 1144046255204073556) (lf 14430134467) (lf 14430134467)) (node (lf 7449731119) (lf 124809469689944) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 1008900880973791239) (lf 8117423167627042734118) (lf 5972893719)) (node (lf 828761849185206420) (lf 8486340039101441851438) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9150593986187843141784) (lf 1022418279878557708) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712114405) (lf 7010438366023221690382) (lf 16712114405) (lf 16712114405))) (node (node (lf 1319065) (lf 1080966172666970117) (lf 8117504245614475083838) (lf 1319065)) (node (lf 8523341871) (lf 1144013269855010868) (lf 8523341871) (lf 8523341871)) (node (lf 123709890961617) (lf 1044959918186889238) (lf 123709890961617) (lf 123709890961617)) (node (lf 16712081633) (lf 7674737325460087685134) (lf 16712081633) (lf 16712081633)))) (node (node (node (lf 139271) (lf 3350935) (lf 8117423158830949711894) (lf 139271)) (node (lf 12550791339) (lf 1144037459110920199) (lf 12550791339) (lf 12550791339)) (node (lf 6107521091) (lf 1117010363385823310) (lf 6107521091) (lf 6107521091)) (node (lf 136905372803301) (lf 124809469427768) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5436088337) (lf 3482023) (lf 972865486348320800) (lf 5436088337)) (node (lf 62125695672361) (lf 1116987273641574444) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400518164) (lf 9371981935014948159574) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16175194289) (lf 7674512144379207122956) (lf 16175194289) (lf 16175194289))) (node (node (lf 14564139161) (lf 837765197128482862) (lf 7674728336952530599984) (lf 14564139161)) (node (lf 16577454231) (lf 1080959575597416494) (lf 16577454231) (lf 16577454231)) (node (lf 120410684874907) (lf 1022405085873045518) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089207) (lf 999883789201260558) (lf 2089207) (lf 2089207))) (node (node (lf 55528894341157) (lf 126452763508814) (lf 8560262135479863541828) (lf 55528894341157)) (node (lf 1564833) (lf 8855464075059188760628) (lf 1564833) (lf 1564833)) (node (lf 1876195) (lf 1022408385615937568) (lf 1876195) (lf 1876195)) (node (lf 3211529) (lf 6493974571253223391252) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253509) (lf 3440975) (lf 720660606801412122) (lf 1253509)) (node (lf 11068316684945203691532) (lf 1080990363466727526) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1495245659191148556) (lf 1080990361923141710) (lf 1495245659191148556) (lf 1495245659191148556)) (node (lf 811083) (lf 14898978876) (lf 811083) (lf 811083))) (node (node (lf 3422724115) (lf 3375485) (lf 8560226086891635212320) (lf 3422724115)) (node (lf 16174686377) (lf 8412697176895033917484) (lf 16174686377) (lf 16174686377)) (node (lf 118211661586583) (lf 9150666044325327929434) (lf 118211661586583) (lf 118211661586583)) (node (lf 974931) (lf 7674584201973245181964) (lf 974931) (lf 974931))) (node (node (lf 10805797005) (lf 1144009971790233646) (lf 8117423177522647384120) (lf 10805797005)) (node (lf 12416622761) (lf 8855446057362144362542) (lf 12416622761) (lf 12416622761)) (node (lf 761941) (lf 1044959917650018318) (lf 761941) (lf 761941)) (node (lf 136905641238745) (lf 8117306060842591354894) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1368103) (lf 125353251864660) (lf 1368103) (lf 1368103)) (node (lf 6778593349) (lf 1116994970222968890) (lf 6778593349) (lf 6778593349)) (node (lf 134705543946405) (lf 138003608764448) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162391) (lf 936830091722719252) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1138823) (lf 3326247) (lf 8117261029244364079126) (lf 1138823)) (node (lf 3825541157) (lf 1035945571099918422) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 9150566947541339553850) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 1022424878693253158) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403045515) (lf 3375457) (lf 8117504225823265783834) (lf 10403045515)) (node (lf 61027123585063) (lf 8412499018511429255212) (lf 61027123585063) (lf 61027123585063)) (node (lf 131956429430928) (lf 1035951066443415636) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175177901) (lf 1022435875957178438) (lf 16175177901) (lf 16175177901))) (node (node (lf 12147925139) (lf 810742499986800684) (lf 122056797028388) (lf 12147925139)) (node (lf 31339638464533) (lf 810743595673223214) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048106303450790821912) (lf 9372026979807314968678) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 9224480056518695862450) (lf 8117504218126684389388) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228128783) (lf 1144013270325116980) (lf 990906273405468732) (lf 4228128783)) (node (lf 1126004372998013082) (lf 981883680853704756) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401323032608) (lf 1022408384944848918) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 210015244632126) (lf 990869989521588238) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 1220741) (lf 3522869) (lf 999895884366217238) (lf 1220741)) (node (lf 3154485291) (lf 1144034160575987717) (lf 3154485291) (lf 3154485291)) (node (lf 15638012103) (lf 9372062984415078187066) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642313) (lf 138003608895536) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79174434898054) (lf 3260777) (lf 7969786161343779700768) (lf 79174434898054)) (node (lf 105015105872015) (lf 837764093925867564) (lf 105015105872015) (lf 105015105872015)) (node (lf 981902380672499858) (lf 9371927891819419615318) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17114718439) (lf 1044959922884509788) (lf 17114718439) (lf 17114718439))) (node (node (lf 3825475609) (lf 1035922479140667399) (lf 8117504232420335550502) (lf 3825475609)) (node (lf 1098977826827436180) (lf 95663149400110) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558296054712647706) (lf 1022424876948422668) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 2023543) (lf 7969669057857863204878) (lf 2023543) (lf 2023543))) (node (node (lf 2885984291) (lf 1116994971229945914) (lf 999917877283455038) (lf 2885984291)) (node (lf 1564847) (lf 9371909858729212428340) (lf 1564847) (lf 1564847)) (node (lf 123709890896033) (lf 124804905009178) (lf 123709890896033) (lf 123709890896033)) (node (lf 139654621692128) (lf 8560181040999756775438) (lf 139654621692128) (lf 139654621692128)))) (node (node (node (lf 204817) (lf 3293509) (lf 999906879482658838) (lf 204817)) (node (lf 6862972516324592599178) (lf 1035953267681312868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6241787979) (lf 1035947767908483150) (lf 6241787979) (lf 6241787979)) (node (lf 136904835899561) (lf 124807320944700) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879456911) (lf 3391859) (lf 7674701306558673305632) (lf 11879456911)) (node (lf 11216124826914795094032) (lf 1008900880974118956) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12618104419557713788998) (lf 8412724223781565628506) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16175177905) (lf 7674521151578461880332) (lf 16175177905) (lf 16175177905))) (node (node (lf 6107389979) (lf 95666437783598) (lf 8117504237917893689392) (lf 6107389979)) (node (lf 1107989974287270038) (lf 8265105211006091182126) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224362949183415074970) (lf 1022418280012775438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2039929) (lf 6789122473134578204686) (lf 2039929) (lf 2039929))) (node (node (lf 95119098552483) (lf 136348368306254) (lf 999917877820325958) (lf 95119098552483)) (node (lf 1450145) (lf 9150620987438333214772) (lf 1450145) (lf 1450145)) (node (lf 1876069) (lf 1022418281220735008) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 8560009907512451268628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384593) (lf 3490133) (lf 7969714100451206758426) (lf 1384593)) (node (lf 130304007577765) (lf 1144040758250029158) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322785372643846045710) (lf 1144046255204073550) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1958125) (lf 127558583386172) (lf 1958125) (lf 1958125))) (node (node (lf 10134659219) (lf 3473789) (lf 8560280130087163756576) (lf 10134659219)) (node (lf 3959857203) (lf 8412724198492798189612) (lf 3959857203) (lf 3959857203)) (node (lf 9076798002144061571222) (lf 8855464099248444571744) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 679987) (lf 7231916387398939181068) (lf 679987) (lf 679987))) (node (node (lf 14832328845) (lf 98965106835508) (lf 8117504242315940200504) (lf 14832328845)) (node (lf 1515673) (lf 9150611976940543574062) (lf 1515673) (lf 1515673)) (node (lf 140202833862875) (lf 1022413882368851988) (lf 140202833862875) (lf 140202833862875)) (node (lf 16711884985) (lf 7674593210272011567118) (lf 16711884985) (lf 16711884985))) (node (node (lf 10847144904496058220550) (lf 131948912214021) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 109964384813188) (lf 1008908577555513402) (lf 109964384813188) (lf 109964384813188)) (node (lf 9003056068993060733092) (lf 1022413883442593828) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490079) (lf 7674728321559367811092) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 155655) (lf 3457315) (lf 999913476418306068) (lf 155655)) (node (lf 11745419427) (lf 136347495596039) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 1144016568389894202) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1022424878559035428) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7379454317793767374980) (lf 3211609) (lf 999895884634652698) (lf 7379454317793767374980)) (node (lf 1062946280693907596) (lf 1144046255204073479) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712209) (lf 1035945568885194836) (lf 1712209) (lf 1712209)) (node (lf 1958115) (lf 972881979761164350) (lf 1958115) (lf 1958115))) (node (node (lf 12013723795) (lf 3408255) (lf 7674638258362913259556) (lf 12013723795)) (node (lf 12148170899) (lf 8486529189186280128556) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 9371981940512506298464) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007251) (lf 7674674273965792755724) (lf 2007251) (lf 2007251))) (node (node (lf 87971266199692) (lf 963869285229969460) (lf 882809985133166652) (lf 87971266199692)) (node (lf 1531963) (lf 9372026949020989390894) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 1022424877485293588) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2056379) (lf 7305703364793423233038) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335435) (lf 3408175) (lf 720658407778156566) (lf 1335435)) (node (lf 11342766245) (lf 1117010364392734806) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 9150593969139103825978) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498665) (lf 1022438072832983078) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7453250302387237781643) (lf 3375461) (lf 6493992592248802672672) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 6862999537914772619308) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107603027) (lf 1080989262411497556) (lf 6107603027) (lf 6107603027)) (node (lf 7584211023) (lf 1022435876628267088) (lf 7584211023) (lf 7584211023))) (node (node (lf 14429659287) (lf 94567060324396) (lf 6789194543922755797030) (lf 14429659287)) (node (lf 93091568025196665124454420) (lf 9150395804158429397038) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622509721) (lf 1022398488668962828) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121131061) (lf 7674512145478718750734) (lf 8121131061) (lf 8121131061))) (node (node (lf 1288063580436119566) (lf 102263507550266) (lf 122060555386940) (lf 1288063580436119566)) (node (lf 4094124077) (lf 963869282075836468) (lf 4094124077) (lf 4094124077)) (node (lf 123710025212065) (lf 1022424877619511318) (lf 123710025212065) (lf 123710025212065)) (node (lf 140203773386943) (lf 8117423154432903200782) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 188423) (lf 3326265) (lf 855766396733718550) (lf 188423)) (node (lf 3959775267) (lf 1026943869403299936) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 131948912214094) (lf 15638077641) (lf 15638077641)) (node (lf 132506789404901) (lf 1022421581366280248) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 2214731791) (lf 3457387) (lf 7674674284960909033504) (lf 2214731791)) (node (lf 8781505959783715651726) (lf 8412553061706957799468) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51133264076821) (lf 9371954913417183887446) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129454063665) (lf 7010402336126691033100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12416393367) (lf 1116987273641295879) (lf 990888681219260464) (lf 12416393367)) (node (lf 12416508055) (lf 1080959575597367342) (lf 12416508055) (lf 12416508055)) (node (lf 122610379350219) (lf 124809469067276) (lf 122610379350219) (lf 122610379350219)) (node (lf 8523800663) (lf 6493947546356924235790) (lf 8523800663) (lf 8523800663))) (node (node (lf 11476983971) (lf 117656804573262) (lf 999907982081310788) (lf 11476983971)) (node (lf 140200551866543) (lf 9371927873127721943092) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101206689) (lf 1022438072027676698) (lf 15101206689) (lf 15101206689)) (node (lf 3293443) (lf 8117540248023215046670) (lf 3293443) (lf 3293443)))) (node (node (node (lf 598057) (lf 3342663) (lf 999913476552523798) (lf 598057)) (node (lf 33538393350181) (lf 1117018060839911524) (lf 33538393350181) (lf 33538393350181)) (node (lf 6241787973) (lf 1080987063388209230) (lf 6241787973) (lf 6241787973)) (node (lf 8855486620552901755048) (lf 114355853721660) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879587985) (lf 3408249) (lf 7674728328156437577760) (lf 11879587985)) (node (lf 11879702697) (lf 1144008871808499756) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748119) (lf 8486529214475047567450) (lf 119311441748119) (lf 119311441748119)) (node (lf 16174948529) (lf 7010483400919983849484) (lf 16174948529) (lf 16174948529))) (node (node (lf 12550627467) (lf 1008901982968873006) (lf 855785088431390776) (lf 12550627467)) (node (lf 66524279119913) (lf 8412697177994545545262) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510321755) (lf 1022425976594284558) (lf 6510321755) (lf 6510321755)) (node (lf 13872496543863466033208) (lf 7969714093854136991758) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125905692598437) (lf 117656804573268) (lf 8560262142076933308496) (lf 125905692598437)) (node (lf 14161584323) (lf 102260219166778) (lf 14161584323) (lf 14161584323)) (node (lf 13134604253569890156580) (lf 1022424878290599968) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293453) (lf 7231916391796985692180) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 6493947550754970746902) (lf 286739)) (node (lf 8486285992611741450374) (lf 139646433132551) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 8855401027962940342330) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777063) (lf 1022435873675477028) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2885787659) (lf 3359067) (lf 972862187813437466) (lf 2885787659)) (node (lf 26941189349415) (lf 1144050653250650119) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965257) (lf 1008926169741606996) (lf 7583965257) (lf 7583965257)) (node (lf 1859787) (lf 1022425980218163268) (lf 1859787) (lf 1859787))) (node (node (lf 7748434236364146507923) (lf 9060384773) (lf 7674674287159932289060) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8855473077860397006892) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769429) (lf 8855473108646722584676) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023635) (lf 122055186415628) (lf 2023635) (lf 2023635))) (node (node (lf 120956615032972) (lf 1008905279020367879) (lf 122058541875260) (lf 120956615032972)) (node (lf 11584834534455804051498) (lf 7896044232040197341236) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1843297) (lf 1022435872601735188) (lf 1843297) (lf 1843297)) (node (lf 25502122044) (lf 8560081961807954444302) (lf 25502122044) (lf 25502122044)))) (node (node (node (lf 1597603) (lf 3244337) (lf 7969714098252183502870) (lf 1597603)) (node (lf 11879653541) (lf 1035947767908483079) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 9150611983537613340730) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755017) (lf 124806381404208) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11610988683) (lf 3506533) (lf 7969741125347505913888) (lf 11610988683)) (node (lf 105015240155303) (lf 8043591158634331406380) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586627) (lf 1117019159478976596) (lf 6107586627) (lf 6107586627)) (node (lf 7449927727) (lf 1044959922079203408) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 94567060373548) (lf 8560081975002093977638) (lf 1677910037)) (node (lf 101716973625493) (lf 7896044228741662457902) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008925627905540248) (lf 1022407284762116108) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852564565) (lf 6493929531958414721038) (lf 7852564565) (lf 7852564565))) (node (node (lf 6509830169) (lf 1008908577555300357) (lf 8117459209618201296958) (lf 6509830169)) (node (lf 4228341807) (lf 1035926877187506228) (lf 4228341807) (lf 4228341807)) (node (lf 15101321425) (lf 1022438071759241238) (lf 15101321425) (lf 15101321425)) (node (lf 17114734817) (lf 7674728318260832927758) (lf 17114734817) (lf 17114734817)))) (node (node (node (lf 1237127) (lf 3522875) (lf 122055857504278) (lf 1237127)) (node (lf 12550774955) (lf 1117015861816655968) (lf 12550774955) (lf 12550774955)) (node (lf 647243) (lf 1026938369496236110) (lf 647243) (lf 647243)) (node (lf 132506789404873) (lf 1022431476971077688) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288473613) (lf 3408241) (lf 8560118000500578123808) (lf 3288473613)) (node (lf 62125695688749) (lf 94563637772332) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762089264516544363790356) (lf 9371972927815693402198) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792259289136) (lf 999877191997177868) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14563877013) (lf 1144008871808172039) (lf 7969849220534656024624) (lf 14563877013)) (node (lf 12013854871) (lf 981880382318870574) (lf 12013854871) (lf 12013854871)) (node (lf 121510733373595) (lf 1022399588314824718) (lf 121510733373595) (lf 121510733373595)) (node (lf 2040055) (lf 7674539167076483022862) (lf 2040055) (lf 2040055))) (node (node (lf 29140078338083) (lf 123154362794062) (lf 8560226106682844512324) (lf 29140078338083)) (node (lf 1564857) (lf 9150593965840568942644) (lf 1564857) (lf 1564857)) (node (lf 843875) (lf 738678306463055904) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 1044957168870948878) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384583) (lf 3490125) (lf 1044957169407819798) (lf 1384583)) (node (lf 11068316686594672508964) (lf 1144039658604183652) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1495245659191197764) (lf 1080989262411497550) (lf 1495245659191197764) (lf 1495245659191197764)) (node (lf 909411) (lf 120952923586620) (lf 909411) (lf 909411))) (node (node (lf 1204243) (lf 3506553) (lf 7969930276531855818784) (lf 1204243)) (node (lf 11879686289) (lf 9150548925446248644652) (lf 11879686289) (lf 11879686289)) (node (lf 119311441649815) (lf 8855473103149164445786) (lf 119311441649815) (lf 119311441649815)) (node (lf 958547) (lf 999887087601975308) (lf 958547) (lf 958547))) (node (node (lf 120409073868939) (lf 1080959577006932014) (lf 990893079265771576) (lf 120409073868939)) (node (lf 1405189058262794264) (lf 9371927869829187059758) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6510321749) (lf 1022438071222370318) (lf 6510321749) (lf 6510321749)) (node (lf 136905775456473) (lf 738668408241160206) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8412526037914533249156) (lf 123154228576340) (lf 999920078051573848) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 1026922976333381690) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 1022438072430329888) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277077) (lf 8117396136133673811988) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 7231817313704694988822) (lf 1204357)) (node (lf 3825541159) (lf 1026938371845161046) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 8412697184591615311930) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870068535266394278) (lf 1022413883576811558) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403029131) (lf 3490139) (lf 8117423161029972967450) (lf 10403029131)) (node (lf 26941189316623) (lf 783720898799976492) (lf 26941189316623) (lf 26941189316623)) (node (lf 131956429430984) (lf 1117012562409111636) (lf 131956429430984) (lf 131956429430984)) (node (lf 1663147) (lf 124809469526084) (lf 1663147) (lf 1663147))) (node (node (lf 10182981044251920580612) (lf 810742494416699397) (lf 882795691481989156) (lf 10182981044251920580612)) (node (lf 31339638579221) (lf 9372026947921477763116) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769417) (lf 9372026978707803340900) (lf 66526963769417) (lf 66526963769417)) (node (lf 1859795) (lf 999906878811570188) (lf 1859795) (lf 1859795))) (node (node (lf 4228128795) (lf 1080962875541815348) (lf 122058944577596) (lf 4228128795)) (node (lf 11584834533905444192282) (lf 9150422829054728552500) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332287299617) (lf 1022401787874983958) (lf 53332287299617) (lf 53332287299617)) (node (lf 210015244697710) (lf 999900281875922958) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 303109) (lf 3375413) (lf 999889287296352278) (lf 303109)) (node (lf 15637815465) (lf 1117012563281772634) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 9371981919621785370682) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227497) (lf 1022431476434206768) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 3154255887) (lf 3424615) (lf 7010555469509138186272) (lf 3154255887)) (node (lf 131403519221903) (lf 8855247897879028072492) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 1144050653250650196) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 1044959922616074328) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797333) (lf 1026915279751708679) (lf 999903582021468198) (lf 2214797333)) (node (lf 1098979476296319140) (lf 8855274920576303972398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1117015867454455960) (lf 76972458213388) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712114357) (lf 7231799294908138962958) (lf 16712114357) (lf 16712114357))) (node (node (lf 1319057) (lf 1080966174076698682) (lf 999913479236878398) (lf 1319057)) (node (lf 1564859) (lf 8265105214304626065460) (lf 1564859) (lf 1564859)) (node (lf 15101305049) (lf 1022405086678351898) (lf 15101305049) (lf 15101305049)) (node (lf 2040049) (lf 7969885230639977381902) (lf 2040049) (lf 2040049)))) (node (node (node (lf 204807) (lf 3547567) (lf 999903580947726358) (lf 204807)) (node (lf 11745452171) (lf 1144037459715145824) (lf 11745452171) (lf 11745452171)) (node (lf 14698504387) (lf 1144031961552699470) (lf 14698504387) (lf 14698504387)) (node (lf 132506789388489) (lf 138003608961080) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5436219409) (lf 3506545) (lf 990879885126238240) (lf 5436219409)) (node (lf 62125695672337) (lf 1144008871808450604) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 9150666042126304673878) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 6493929530858903093260) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269787) (lf 837765197262700590) (lf 7969876242132420296752) (lf 1269787)) (node (lf 16577257623) (lf 1116988373153251374) (lf 16577257623) (lf 16577257623)) (node (lf 9224371956933029675210) (lf 1022407284896333838) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 8559982882616152113166) (lf 16577781975) (lf 16577781975))) (node (node (lf 88253503491431971867082756) (lf 126452897726542) (lf 999920076709396548) (lf 88253503491431971867082756)) (node (lf 12416589985) (lf 9150611980239078457396) (lf 12416589985) (lf 12416589985)) (node (lf 1892579) (lf 792721501991600160) (lf 1892579) (lf 1892579)) (node (lf 3227913) (lf 7674566191972782178324) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384581) (lf 3457359) (lf 7010483408616565243930) (lf 1384581)) (node (lf 97318390292645) (lf 1117019160351539302) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523139655) (lf 1117019159478976590) (lf 44535523139655) (lf 44535523139655)) (node (lf 811051) (lf 15235530812) (lf 811051) (lf 811051))) (node (node (lf 5570207763) (lf 3391869) (lf 8117540257918819696672) (lf 5570207763)) (node (lf 16174686353) (lf 8855419034664868462636) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 9372026973210245202010) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 999889286625263628) (lf 974899) (lf 974899))) (node (node (lf 14832378011) (lf 837768495663366196) (lf 999903583229427768) (lf 14832378011)) (node (lf 12416622745) (lf 9150593962542034059310) (lf 12416622745) (lf 12416622745)) (node (lf 15101305051) (lf 1022399588717477908) (lf 15101305051) (lf 15101305051)) (node (lf 136905641107641) (lf 6494001589552452780046) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 56628003282983) (lf 125353386082388) (lf 56628003282983) (lf 56628003282983)) (node (lf 55531042054213) (lf 1144016568389845050) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 1044923081460310048) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211543) (lf 990873288056471572) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3440941) (lf 999883789738131478) (lf 1204359)) (node (lf 7046766629) (lf 1080981567239487574) (lf 7046766629) (lf 7046766629)) (node (lf 1035945575395639430) (lf 9371927876426256826426) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 1022425978204897318) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3408225) (lf 999913476820959258) (lf 11476787339)) (node (lf 61027123585039) (lf 8486285994806401679404) (lf 61027123585039) (lf 61027123585039)) (node (lf 1080987069898621072) (lf 1080987063388209236) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 15906676909) (lf 1022438074980466758) (lf 15906676909) (lf 15906676909))) (node (node (lf 12147957909) (lf 837764092583575557) (lf 8117423166527531106340) (lf 12147957909)) (node (lf 33538661720085) (lf 810743596075876398) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048137830297584074776) (lf 9372063008604333998182) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 999913475881435148) (lf 2007157) (lf 2007157))) (node (node (lf 1812127759) (lf 1144013270459334708) (lf 122059749982268) (lf 1812127759)) (node (lf 1126002723126591642) (lf 1008905279020580916) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401054597152) (lf 1022413882503069718) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1720444884563640382) (lf 122055320633358) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1351813) (lf 3211577) (lf 8560081966206000955414) (lf 1351813)) (node (lf 3959791659) (lf 1144034161046044762) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 117653516222542) (lf 14027399365) (lf 14027399365)) (node (lf 66528037642281) (lf 1044959919931719728) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95667176464518) (lf 3309929) (lf 8117360113933724549152) (lf 95667176464518)) (node (lf 131403384938639) (lf 837764094328520748) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076883) (lf 8412724221582542372950) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040911023) (lf 127558584352872) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972959257) (lf 1035922481355735084) (lf 999913477626265638) (lf 5972959257)) (node (lf 1098979476296204436) (lf 981880382318821422) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1558296054712582170) (lf 1022425976460066828) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 8523817079) (lf 8117243010447808053262) (lf 8523817079) (lf 8523817079))) (node (node (lf 87650737709102135901454371) (lf 1144016568860000314) (lf 999920076306743358) (lf 87650737709102135901454371)) (node (lf 2089151) (lf 8265123228703135580212) (lf 2089151) (lf 2089151)) (node (lf 15101304993) (lf 1022421579353014298) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 7969930266636251168782) (lf 3162371) (lf 3162371)))) (node (node (node (lf 335889) (lf 3342661) (lf 7674737329858134196246) (lf 335889)) (node (lf 1417261) (lf 1080989262411497477) (lf 1417261) (lf 1417261)) (node (lf 5436432397) (lf 1080983764853276750) (lf 5436432397) (lf 5436432397)) (node (lf 136905372803273) (lf 107758783856700) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14026940559) (lf 3424627) (lf 7969849211738563002400) (lf 14026940559)) (node (lf 11216124826914660876304) (lf 1026915279752036396) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12617969311018801217558) (lf 8486511200076538052698) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 132507057660081) (lf 999881590043754508) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 50031738707987) (lf 95666572001326) (lf 999913478297354288) (lf 50031738707987)) (node (lf 1107986675349635222) (lf 8855401021365870575662) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 9224371956382669815962) (lf 78071969841166) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528305946681) (lf 720654009731645454) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 99517413499043) (lf 136348502523982) (lf 999920076843614278) (lf 99517413499043)) (node (lf 104465954111648) (lf 9371981916323250487348) (lf 104465954111648) (lf 104465954111648)) (node (lf 64328477483077) (lf 87967574491168) (lf 64328477483077) (lf 64328477483077)) (node (lf 3178765) (lf 7010501419716539875348) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646737) (lf 3408215) (lf 8117288053041151606810) (lf 1646737)) (node (lf 130304007577741) (lf 1117024657909678192) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364581849158054887438) (lf 1144050653250650190) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941731) (lf 138004279394364) (lf 1941731) (lf 1941731))) (node (node (lf 10403094675) (lf 3506557) (lf 1044957170078908448) (lf 10403094675)) (node (lf 3959840787) (lf 8486511174787770613804) (lf 3959840787) (lf 3959840787)) (node (lf 9076770979996205891734) (lf 9150612004428334268512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13651122103079349665842) (lf 7674638245168773726220) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10805747853) (lf 98961684070405) (lf 999913478834225208) (lf 10805747853)) (node (lf 2039993) (lf 9371972905825460846638) (lf 2039993) (lf 2039993)) (node (lf 140202833862871) (lf 1022418280415428628) (lf 140202833862871) (lf 140202833862871)) (node (lf 136904835801273) (lf 8117315068041846112270) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10847144907794660253702) (lf 131950321729620) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1026930679425286276) (lf 1026922976333430842) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074083391570215076) (lf 1022418281489170468) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 999906879348441108) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286727) (lf 3178789) (lf 999917874464882708) (lf 286727)) (node (lf 127005338427555) (lf 136348502523988) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630151028807) (lf 8265105217603160948794) (lf 56630151028807) (lf 56630151028807)) (node (lf 108203214782563847118798918) (lf 1022425978070679588) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1138699) (lf 3227993) (lf 999900282681229338) (lf 1138699)) (node (lf 1062944631225090188) (lf 1144046255808168048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223439) (lf 1080981565829988436) (lf 6510223439) (lf 6510223439)) (node (lf 2056431) (lf 1022435875420307518) (lf 2056431) (lf 2056431))) (node (node (lf 14161207443) (lf 3441023) (lf 999895885305741348) (lf 14161207443)) (node (lf 1532083) (lf 8855464070661142249516) (lf 1532083) (lf 1532083)) (node (lf 66526426882133) (lf 9150666047623862812768) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007219) (lf 8117396131735627300876) (lf 2007219) (lf 2007219))) (node (node (lf 990879889287708812) (lf 981883683739484212) (lf 936853181466918972) (lf 990879889287708812)) (node (lf 34638710399027) (lf 9372062977818008420398) (lf 34638710399027) (lf 34638710399027)) (node (lf 139653010940122) (lf 1022425976996937748) (lf 139653010940122) (lf 139653010940122)) (node (lf 25502318684) (lf 7969786151448175050766) (lf 25502318684) (lf 25502318684)))) (node (node (node (lf 1597579) (lf 3457327) (lf 7010483406417541988374) (lf 1597579)) (node (lf 11879653543) (lf 1144031962157006934) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 9371954898024021098554) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 1044959919260631078) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1155085) (lf 3391845) (lf 8117306070738196004896) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 810742496161595436) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107619411) (lf 1117018059967332436) (lf 6107619411) (lf 6107619411)) (node (lf 7584210991) (lf 1022438075651555408) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429642899) (lf 94563637493765) (lf 792724797909237798) (lf 14429642899)) (node (lf 101716973740197) (lf 9371756733043346669614) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762043081) (lf 1022399588180606988) (lf 136903762043081) (lf 136903762043081)) (node (lf 958565) (lf 999880490666328078) (lf 958565) (lf 958565))) (node (node (lf 1288063580436086798) (lf 102263641767994) (lf 1044956066809086012) (lf 1288063580436086798)) (node (lf 4094074925) (lf 981883680853753908) (lf 4094074925) (lf 4094074925)) (node (lf 123710025179345) (lf 1022425977131155478) (lf 123710025179345) (lf 123710025179345)) (node (lf 9408965512754617893054) (lf 999903580410855438) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 319495) (lf 3359035) (lf 936831191234347030) (lf 319495)) (node (lf 3959775243) (lf 1035951068658057312) (lf 3959775243) (lf 3959775243)) (node (lf 15638143177) (lf 136347495596110) (lf 15638143177) (lf 15638143177)) (node (lf 136904835916005) (lf 1022424879901212728) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473615) (lf 3539307) (lf 7969822190140798730272) (lf 3288473615)) (node (lf 8781505959783715618958) (lf 8855274919476792344620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 8486529212276024311894) (lf 48933972254741) (lf 48933972254741)) (node (lf 1657386792662138960) (lf 7231763265011608305676) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14563877015) (lf 1116987274648551468) (lf 122057602334768) (lf 14563877015)) (node (lf 16577405095) (lf 1116988373153202222) (lf 16577405095) (lf 16577405095)) (node (lf 122610379350171) (lf 138003608600588) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986798679) (lf 6789095451536813932558) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013887651) (lf 119855693643854) (lf 7969930296323065118788) (lf 12013887651)) (node (lf 17114325167) (lf 8412724202890844700724) (lf 17114325167) (lf 17114325167)) (node (lf 8302034753247350751392) (lf 1130524463084568602) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3416479) (lf 999917874062229518) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014184452) (lf 3375437) (lf 8560226081394077073430) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 1117018059967332359) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436383245) (lf 1117015860944044110) (lf 5436383245) (lf 5436383245)) (node (lf 9150634525732254580904) (lf 124808529051708) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14027071633) (lf 3424633) (lf 999906880153747488) (lf 14027071633)) (node (lf 11879702673) (lf 8265105209906579554348) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 8855464095949909688410) (lf 122610110881991) (lf 122610110881991)) (node (lf 8892402629997261095088) (lf 7231844329804901122060) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14698111115) (lf 1008901983103090734) (lf 882806686598266936) (lf 14698111115)) (node (lf 66524279119897) (lf 8486484154289517969454) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241869909) (lf 936826794463068174) (lf 6241869909) (lf 6241869909)) (node (lf 13872496542763149099064) (lf 8117288046444081840142) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 125906229502117) (lf 119855693643860) (lf 999920077514702928) (lf 125906229502117)) (node (lf 13624729795) (lf 963872580610670650) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132933) (lf 1022425977802244128) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178773) (lf 7674638249566820237332) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548899) (lf 3309861) (lf 6789095455934860443670) (lf 548899)) (node (lf 1384489) (lf 139647037456468) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 9150548933142830039098) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 1022438072698765348) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5033271307) (lf 3391835) (lf 122056125939738) (lf 5033271307)) (node (lf 34637904994347) (lf 1144050653854679160) (lf 34637904994347) (lf 34637904994347)) (node (lf 7584096337) (lf 1026940568519524436) (lf 7584096337) (lf 7584096337)) (node (lf 1859755) (lf 1022431477776384068) (lf 1859755) (lf 1859755))) (node (node (lf 1220629) (lf 117656804573189) (lf 8117396144929766834212) (lf 1220629)) (node (lf 12550824083) (lf 9150620983040286703660) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332377) (lf 9150621013826612281444) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023603) (lf 7674701295563557027852) (lf 2023603) (lf 2023603))) (node (node (lf 120957017686156) (lf 1026919677798285319) (lf 936856480001851452) (lf 120957017686156)) (node (lf 11584834534455804051482) (lf 8264979113515059462196) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332555800657) (lf 1022438071625023508) (lf 53332555800657) (lf 53332555800657)) (node (lf 208914994659388) (lf 7010591488410552565774) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 7158066364012550996100) (lf 3260721) (lf 8117288050842128351254) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1080983766262743130) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 9371972912422530613306) (lf 5973352521) (lf 5973352521)) (node (lf 66527500754985) (lf 1022424879364341808) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11611021453) (lf 3539301) (lf 8560036935707285307424) (lf 11611021453)) (node (lf 97318524477583) (lf 8264952087519248678956) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107586579) (lf 1144040757645852756) (lf 6107586579) (lf 6107586579)) (node (lf 8523735119) (lf 1022438076188426328) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214797335) (lf 981879285692973100) (lf 8560118003799113007142) (lf 2214797335)) (node (lf 134702591025317) (lf 8264979110216524578862) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867454570648) (lf 1022408384273760268) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7852564533) (lf 6789077437138304417806) (lf 7852564533) (lf 7852564533))) (node (node (lf 6509830161) (lf 1008908580038639674) (lf 999907981678657598) (lf 6509830161)) (node (lf 69823216705583) (lf 1080962874132299828) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025113761) (lf 124809469149206) (lf 123710025113761) (lf 123710025113761)) (node (lf 2089201) (lf 8117450176030667472910) (lf 2089201) (lf 2089201)))) (node (node (node (lf 1368199) (lf 3244349) (lf 7674701301061115166742) (lf 1368199)) (node (lf 11611234443) (lf 1117015861950873696) (lf 11611234443) (lf 11611234443)) (node (lf 745547) (lf 1035945568885194830) (lf 745547) (lf 745547)) (node (lf 136904835915977) (lf 1022435875017654328) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435957261) (lf 3441009) (lf 855771894291857440) (lf 5435957261)) (node (lf 62125695688745) (lf 1008900880974069804) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632852) (lf 8855473100950141190230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 8559928838321111941132) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416458905) (lf 1144008872412823596) (lf 8117423173124600873008) (lf 12416458905)) (node (lf 12819161239) (lf 1008901980485746734) (lf 12819161239) (lf 12819161239)) (node (lf 122610245066907) (lf 1022401787338113038) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114783975) (lf 7969687072256372719630) (lf 17114783975) (lf 17114783975))) (node (node (lf 55528894275619) (lf 125353251864654) (lf 8117540277710028996676) (lf 55528894275619)) (node (lf 12819243169) (lf 9371954894725486215220) (lf 12819243169) (lf 12819243169)) (node (lf 811075) (lf 1022407286104293408) (lf 811075) (lf 811075)) (node (lf 3383707) (lf 999881590580625428) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646727) (lf 3359055) (lf 6493974574551758274586) (lf 1646727)) (node (lf 11068262641749675245580) (lf 1144039658134208519) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495245659191197708) (lf 1117018059967332430) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 909387) (lf 124809334456380) (lf 909387) (lf 909387))) (node (node (lf 1543675923) (lf 3187075) (lf 8117504229121800667168) (lf 1543675923)) (node (lf 16174686381) (lf 9371909854331165917228) (lf 16174686381) (lf 16174686381)) (node (lf 135804250415255) (lf 9150621008329054142554) (lf 135804250415255) (lf 135804250415255)) (node (lf 958515) (lf 8560009903114404757516) (lf 958515) (lf 958515))) (node (node (lf 981886983751221386) (lf 1116988374025961518) (lf 122058139205688) (lf 981886983751221386)) (node (lf 11511308765289616048152) (lf 8412724199592309817390) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321749) (lf 124809469083662) (lf 6510321749) (lf 6510321749)) (node (lf 16712114409) (lf 7305649321597894688782) (lf 16712114409) (lf 16712114409))) (node (node (lf 8412526040113556504708) (lf 123151745449991) (lf 1044957173837004888) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1035930175722340410) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 1130524463487221792) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293461) (lf 855765297222090772) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 7674539171474529533974) (lf 1335429)) (node (lf 7046766631) (lf 1035945568885194757) (lf 7046766631) (lf 7046766631)) (node (lf 963880284776317062) (lf 8486484160886587736122) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8781695141208057757862) (lf 1022418281623388198) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476770955) (lf 3539291) (lf 999903581216161818) (lf 11476770955)) (node (lf 34637904994319) (lf 8043564137036567134252) (lf 34637904994319) (lf 34637904994319)) (node (lf 123159329702032) (lf 1144034160575987796) (lf 123159329702032) (lf 123159329702032)) (node (lf 9224444023323630321834) (lf 1044959921273897028) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 83418980840614172431630340) (lf 810742499852582956) (lf 936838887815741476) (lf 83418980840614172431630340)) (node (lf 33538930286629) (lf 9372062976718496792620) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769369) (lf 9372063007504822370404) (lf 66526963769369) (lf 66526963769369)) (node (lf 1859763) (lf 8560172032700990390284) (lf 1859763) (lf 1859763))) (node (node (lf 2214780943) (lf 1116991672560844852) (lf 1044942872669356092) (lf 2214780943)) (node (lf 1126004372998078634) (lf 9371783757939645825076) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1585320401323098192) (lf 1022405086409916438) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1720444884563640382) (lf 855761998687207438) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 565253) (lf 3424565) (lf 999890386807996438) (lf 565253)) (node (lf 15637881001) (lf 1117012562409111559) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 9150666026733141884986) (lf 14027399367) (lf 14027399367)) (node (lf 66527500738633) (lf 1022435874480783408) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5301985295) (lf 3457383) (lf 7231916398394055458848) (lf 5301985295)) (node (lf 96218744414351) (lf 9150395803058917769260) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569923) (lf 8265123247394833252438) (lf 14698569923) (lf 14698569923)) (node (lf 17114734831) (lf 124809469722716) (lf 17114734831) (lf 17114734831))) (node (node (lf 3825410069) (lf 1026915282100977708) (lf 999907980068044838) (lf 3825410069)) (node (lf 1098979476296319124) (lf 9150422825756193669166) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 124803965485068) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 7305586271203111387150) (lf 16443547829) (lf 16443547829))) (node (node (lf 1843361) (lf 1080966172666970119) (lf 8560226103384309628990) (lf 1843361)) (node (lf 12819325103) (lf 8855401024664405458996) (lf 12819325103) (lf 12819325103)) (node (lf 123709890961569) (lf 1022408385213284378) (lf 123709890961569) (lf 123709890961569)) (node (lf 2040033) (lf 8117459183229922230286) (lf 2040033) (lf 2040033)))) (node (node (node (lf 335879) (lf 3178821) (lf 8560145016600784257046) (lf 335879)) (node (lf 12550758563) (lf 1035953267547095140) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 1008926169741606990) (lf 14698504331) (lf 14698504331)) (node (lf 132506789388457) (lf 1044959920468590648) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731956877) (lf 3539313) (lf 122056528592928) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 963864884029325356) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587207) (lf 9372026971011221946454) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507057856689) (lf 7010438364923710062604) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3959644179) (lf 95666437734446) (lf 8117450194722365145136) (lf 3959644179)) (node (lf 855785096216887446) (lf 1144009971320127534) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224371956933029675162) (lf 1022408384407977998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023655) (lf 6051252710184853962766) (lf 2023655) (lf 2023655))) (node (node (lf 88255274378863047984037892) (lf 131950321729614) (lf 8117504250012521594950) (lf 88255274378863047984037892)) (node (lf 1515697) (lf 9371972909123995729972) (lf 1515697) (lf 1515697)) (node (lf 1859779) (lf 1022413883174158368) (lf 1859779) (lf 1859779)) (node (lf 3260681) (lf 8117288049742616723476) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646725) (lf 3490127) (lf 7231844337501482516506) (lf 1646725)) (node (lf 97318390292621) (lf 1117019160485757030) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523106831) (lf 1144040757645852750) (lf 44535523106831) (lf 44535523106831)) (node (lf 614443) (lf 16846143548) (lf 614443) (lf 614443))) (node (node (lf 1812127763) (lf 3416479) (lf 999917875270189088) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 9150566939844758159404) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798002144061571270) (lf 9372063002007264231514) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 811091) (lf 7674593209172499939340) (lf 811091) (lf 811091))) (node (node (lf 10403094669) (lf 98964972617780) (lf 7674728341350577111096) (lf 10403094669)) (node (lf 16711622837) (lf 9371954891426951331886) (lf 16711622837) (lf 16711622837)) (node (lf 15034196186) (lf 1022405086275698708) (lf 15034196186) (lf 15034196186)) (node (lf 16712016089) (lf 747675607495917582) (lf 16712016089) (lf 16712016089))) (node (node (lf 10846892702916925472774) (lf 126452763508820) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6778691653) (lf 963872580610719802) (lf 6778691653) (lf 6778691653)) (node (lf 9003074085041039229092) (lf 1044959918857977888) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326231) (lf 122055723286548) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 8559982887014198624278) (lf 1335431)) (node (lf 3825606697) (lf 1080981565829988359) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 8412724206189379584058) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 936839988602601510) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624270987) (lf 3473761) (lf 999917874867535898) (lf 13624270987)) (node (lf 91277957943850287122169894) (lf 8855220876281263800364) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080987069898621072) (lf 1117015860944044116) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1957999) (lf 124809469542470) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 837764097616855084) (lf 999903581887250468) (lf 810731505810817156)) (node (lf 64324987297813) (lf 8043591159733843034158) (lf 64324987297813) (lf 64324987297813)) (node (lf 103972048137830297449857048) (lf 9372063014101892137072) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 991349) (lf 8117540246923703418892) (lf 991349) (lf 991349))) (node (node (lf 4228079639) (lf 102259816349701) (lf 1044949469739221052) (lf 4228079639)) (node (lf 9224227823600260169882) (lf 1080962874132250676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944727638820388896) (lf 1022418280549646358) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 17114783967) (lf 7231979438893234110478) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1613957) (lf 3227961) (lf 7010591492808599076886) (lf 1613957)) (node (lf 3154468899) (lf 1144034160575987719) (lf 3154468899) (lf 3154468899)) (node (lf 14564270277) (lf 119852807913550) (lf 14564270277) (lf 14564270277)) (node (lf 108807456308923179341512744) (lf 101161714024504) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95667109314694) (lf 3342697) (lf 999895885037305888) (lf 95667109314694)) (node (lf 7010555477762724118670) (lf 7896044227642150830124) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972369477) (lf 8486511197877514797142) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114718383) (lf 5903597691702104670220) (lf 17114718383) (lf 17114718383))) (node (node (lf 5973155865) (lf 1080958477495304236) (lf 8560118009296671146032) (lf 5973155865)) (node (lf 12416606359) (lf 1008901980485697582) (lf 12416606359) (lf 12416606359)) (node (lf 12765561280206010400794) (lf 1022431474018287628) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8121147495) (lf 999881590177972238) (lf 8121147495) (lf 8121147495))) (node (node (lf 11208532131) (lf 1144016568994218042) (lf 8560280146579838173246) (lf 11208532131)) (node (lf 17114325167) (lf 8486484157588052852788) (lf 17114325167) (lf 17114325167)) (node (lf 15101272273) (lf 1022424877887946778) (lf 15101272273) (lf 15101272273)) (node (lf 3195139) (lf 8117504219226196017166) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598033) (lf 3162439) (lf 8117459187627968741398) (lf 598033)) (node (lf 26941055131661) (lf 1080989263820882020) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241738821) (lf 1117012562409111630) (lf 6241738821) (lf 6241738821)) (node (lf 136905372803241) (lf 124807723647036) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10805715085) (lf 3506547) (lf 8117423164328507850784) (lf 10805715085)) (node (lf 11879702701) (lf 1035922479140995116) (lf 11879702701) (lf 11879702701)) (node (lf 12618104419557713788950) (lf 8855446081551400173658) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16175145169) (lf 8559964867118130970636) (lf 16175145169) (lf 16175145169))) (node (node (lf 50031738707979) (lf 981880385204600878) (lf 8117540266714912718896) (lf 50031738707979)) (node (lf 1107989974287171734) (lf 9150548926545760272430) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810525) (lf 124804099702798) (lf 1810525) (lf 1810525)) (node (lf 66527500640313) (lf 7010483402019495477262) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125905692565667) (lf 139646903238734) (lf 1044957172629045318) (lf 125905692565667)) (node (lf 4765294659) (lf 9150666023434607001652) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 124805307662368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195149) (lf 7674584206371291693076) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384601) (lf 3424599) (lf 999887088541499418) (lf 1384601)) (node (lf 792728653582860428) (lf 1117024658043895920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12322920481182758551566) (lf 981902372551442516) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 2056429) (lf 1022424880303865918) (lf 2056429) (lf 2056429))) (node (node (lf 12013707411) (lf 3539325) (lf 7674593222366639472676) (lf 12013707411)) (node (lf 1482931) (lf 8855446056262632734764) (lf 1482931) (lf 1482931)) (node (lf 9076798002144061472918) (lf 9371972933313251541088) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023669) (lf 8117360102938608271372) (lf 2023669) (lf 2023669))) (node (node (lf 14832378005) (lf 98964972666932) (lf 999917876880801848) (lf 14832378005)) (node (lf 16711622825) (lf 8855473078959908634670) (lf 16711622825) (lf 16711622825)) (node (lf 140202699612375) (lf 81370504724500) (lf 140202699612375) (lf 140202699612375)) (node (lf 9187586568371679461560) (lf 999890386271125518) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10847144907794593103878) (lf 131948912214023) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026930679425286276) (lf 1035930175722389562) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 90166597746724) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 8560172037099036901396) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155659) (lf 3195173) (lf 999920073488171028) (lf 155659)) (node (lf 15503515811) (lf 139646433132549) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 8412679170193105797178) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 936838889090973732) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1006739467) (lf 3277145) (lf 855768595756974106) (lf 1006739467)) (node (lf 1062946280693858444) (lf 1144050653250650117) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7583965263) (lf 1117010363385823316) (lf 7583965263) (lf 7583965263)) (node (lf 1958091) (lf 1022438074443595838) (lf 1958091) (lf 1958091))) (node (node (lf 12013756563) (lf 3473791) (lf 8560081973902582349860) (lf 12013756563)) (node (lf 1466531) (lf 9150611975841031946284) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 9372026976508780085344) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 855760899175579660) (lf 2056439) (lf 2056439))) (node (node (lf 120957017735316) (lf 981883680853491719) (lf 972881979022753852) (lf 120957017735316)) (node (lf 34638710399019) (lf 837768491972378676) (lf 34638710399019) (lf 34638710399019)) (node (lf 139653010940118) (lf 936830092997951508) (lf 139653010940118) (lf 139653010940118)) (node (lf 25502318652) (lf 8117360104038119899150) (lf 25502318652) (lf 25502318652)))) (node (node (node (lf 1335443) (lf 3506479) (lf 7231844335302459260950) (lf 1335443)) (node (lf 12416524455) (lf 1008926172224684122) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 8486529196882861523002) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 1022418282294476848) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3020038157) (lf 3424613) (lf 8560027928508030550048) (lf 3020038157)) (node (lf 97318524510375) (lf 810742496564248620) (lf 97318524510375) (lf 97318524510375)) (node (lf 5839151171) (lf 1144039658134208596) (lf 5839151171) (lf 5839151171)) (node (lf 8523735143) (lf 1130524466708447312) (lf 8523735143) (lf 8523735143))) (node (node (lf 963853893275631750) (lf 94566926155820) (lf 8117360117232259432486) (lf 963853893275631750)) (node (lf 101716973740181) (lf 837765193437495342) (lf 101716973740181) (lf 101716973740181)) (node (lf 136903762043033) (lf 1022401787203895308) (lf 136903762043033) (lf 136903762043033)) (node (lf 958549) (lf 5682272792713718054926) (lf 958549) (lf 958549))) (node (node (lf 1288063580033433614) (lf 981886979388424197) (lf 127558247841852) (lf 1288063580033433614)) (node (lf 1423171021246464044) (lf 1008905279020630068) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 15101321433) (lf 1022431474689376278) (lf 15101321433) (lf 15101321433)) (node (lf 17114800369) (lf 8560145012202737745934) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 581639) (lf 3391803) (lf 972859988790181910) (lf 581639)) (node (lf 11745468587) (lf 1080987064797626464) (lf 11745468587) (lf 11745468587)) (node (lf 8560262142083443769540) (lf 139646433132622) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608659625) (lf 1022425979412856888) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5435957263) (lf 3285391) (lf 8117396142730743578656) (lf 5435957263)) (node (lf 8781505959233624260750) (lf 9150422824656682041388) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 8855464093750886432854) (lf 51132995510293) (lf 51132995510293)) (node (lf 1657386792662138928) (lf 7674485122781442850828) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805780629) (lf 1144008871808172037) (lf 1044931877553012784) (lf 10805780629)) (node (lf 16577405079) (lf 1144009971320078382) (lf 16577405079) (lf 16577405079)) (node (lf 121510733439179) (lf 1044959917515800588) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130791) (lf 7010456380421731205134) (lf 16712130791) (lf 16712130791))) (node (node (lf 8338730055520019054755) (lf 119855827861582) (lf 8117504248913009967172) (lf 8338730055520019054755)) (node (lf 12819308721) (lf 8486511179185817124916) (lf 12819308721) (lf 12819308721)) (node (lf 1859683) (lf 138003608715290) (lf 1859683) (lf 1859683)) (node (lf 3449251) (lf 999920073085517838) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187975) (lf 3440973) (lf 999917874599100438) (lf 1187975)) (node (lf 33538393350157) (lf 1117018060974129252) (lf 33538393350157) (lf 33538393350157)) (node (lf 6241787917) (lf 1144037459110920270) (lf 6241787917) (lf 6241787917)) (node (lf 9150666052579047833768) (lf 118753900298300) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14027202705) (lf 3449251) (lf 8117459193125526880288) (lf 14027202705)) (node (lf 16174686383) (lf 8412679162496524402732) (lf 16174686383) (lf 16174686383)) (node (lf 135804653084887) (lf 9150612001129799385178) (lf 135804653084887) (lf 135804653084887)) (node (lf 974965) (lf 7674566187574735667212) (lf 974965) (lf 974965))) (node (node (lf 14698373275) (lf 1026916381478387758) (lf 936849882932019256) (lf 14698373275)) (node (lf 1405154423310975000) (lf 8855419035764380090414) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6241869909) (lf 1022431474152505358) (lf 6241869909) (lf 6241869909)) (node (lf 16712130793) (lf 999887087736193038) (lf 16712130793) (lf 16712130793))) (node (node (lf 6641602578041397330052) (lf 119855827861588) (lf 8560280156475442823248) (lf 6641602578041397330052)) (node (lf 14161600707) (lf 981886979388588090) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 1022431475360464928) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195157) (lf 7010591491709087449108) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 693636810013884438) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 981902375571374166) (lf 2751782949) (lf 2751782949)) (node (lf 118210990497987) (lf 9371909862027747311674) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143297191) (lf 124809469263908) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1812062219) (lf 3440987) (lf 7674701303260138422298) (lf 1812062219)) (node (lf 26941189349391) (lf 6641611587432091074604) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965201) (lf 1035947767908483156) (lf 7583965201) (lf 7583965201)) (node (lf 2056395) (lf 1022435875822960708) (lf 2056395) (lf 2056395))) (node (node (lf 46732801122323) (lf 119855827861509) (lf 8560118002699601379364) (lf 46732801122323)) (node (lf 1482805) (lf 9371981911925203976236) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 9371981942711529554020) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056419) (lf 999903580276637708) (lf 2056419) (lf 2056419))) (node (node (lf 2214813719) (lf 1035926879268028468) (lf 972885277557686332) (lf 2214813719)) (node (lf 11584834534455803985946) (lf 8412553066105004310580) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332555800609) (lf 124809469132820) (lf 53332555800609) (lf 53332555800609)) (node (lf 208914994659388) (lf 7305739393590442262542) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 106501) (lf 3309873) (lf 999887088273063958) (lf 106501)) (node (lf 15637749925) (lf 1080983766396960858) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 8855473085556978401338) (lf 7047094345) (lf 7047094345)) (node (lf 66528037642341) (lf 1022425978875985968) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 774698310208405636) (lf 3359079) (lf 6789194540624220913696) (lf 774698310208405636)) (node (lf 131403519221927) (lf 8412526040109193527340) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 1117024657037197396) (lf 14698602707) (lf 14698602707)) (node (lf 8523735087) (lf 1130524467245318232) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 1008900883457245228) (lf 855775192826740774) (lf 3825410071)) (node (lf 134702591025301) (lf 8412553062806469427246) (lf 134702591025301) (lf 134702591025301)) (node (lf 1117012018962432152) (lf 1022413881831981068) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7852433461) (lf 675618013457858574) (lf 7852433461) (lf 7852433461))) (node (node (lf 1297089471455625232) (lf 1026922978548154426) (lf 7969930293024530235454) (lf 1297089471455625232)) (node (lf 8523341883) (lf 1116991671688134708) (lf 8523341883) (lf 8523341883)) (node (lf 15101321377) (lf 138003608682518) (lf 15101321377) (lf 15101321377)) (node (lf 2089185) (lf 999906878945787918) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1630343) (lf 3309885) (lf 7969849206241004863510) (lf 1630343)) (node (lf 11745452195) (lf 1144037459580928096) (lf 11745452195) (lf 11745452195)) (node (lf 6107553867) (lf 1080981565829988430) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915945) (lf 1022438074040942648) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3288604689) (lf 3457393) (lf 936836688792485920) (lf 3288604689)) (node (lf 62125695688721) (lf 1026915279751987244) (lf 62125695688721) (lf 62125695688721)) (node (lf 102762974726246480931749908) (lf 9150621006130030886998) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175194321) (lf 666609714691473420) (lf 16175194321) (lf 16175194321))) (node (node (lf 14563942553) (lf 810743599364210734) (lf 999903582692556848) (lf 14563942553)) (node (lf 16577454247) (lf 1026916379263664174) (lf 16577454247) (lf 16577454247)) (node (lf 122610245001371) (lf 720654012348891150) (lf 122610245001371) (lf 122610245001371)) (node (lf 17114783959) (lf 8117261024846317568014) (lf 17114783959) (lf 17114783959))) (node (node (lf 55528894308389) (lf 125353386082382) (lf 999917877686108228) (lf 55528894308389)) (node (lf 1564849) (lf 8486529193584326639668) (lf 1564849) (lf 1564849)) (node (lf 811043) (lf 747685505717813280) (lf 811043) (lf 811043)) (node (lf 3178761) (lf 999883789603913748) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187973) (lf 3408207) (lf 6789122479731647971354) (lf 1187973)) (node (lf 11068316686594672508940) (lf 1144039658738401380) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1495245658788495372) (lf 1144039658134208590) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 909355) (lf 138003473989692) (lf 909355) (lf 909355))) (node (node (lf 1812111379) (lf 3219847) (lf 999913477223612448) (lf 1812111379)) (node (lf 132503030833297) (lf 8265123224305089069100) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631447) (lf 9371981937213971415130) (lf 122609976631447) (lf 122609976631447)) (node (lf 974947) (lf 7010501415318493364236) (lf 974947) (lf 974947))) (node (node (lf 10805797013) (lf 1116988374160179246) (lf 7969849224932702535736) (lf 10805797013)) (node (lf 1515701) (lf 8486511175887282241582) (lf 1515701) (lf 1515701)) (node (lf 794717) (lf 138003608616974) (lf 794717) (lf 794717)) (node (lf 16712114393) (lf 7674584203072756809742) (lf 16712114393) (lf 16712114393))) (node (node (lf 8412526040113757855876) (lf 123154362794068) (lf 1044957174105440348) (lf 8412526040113757855876)) (node (lf 6778560579) (lf 1080966172667134010) (lf 6778560579) (lf 6778560579)) (node (lf 130307497435301) (lf 124809469231136) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326229) (lf 882786895388966932) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 7969687076654419230742) (lf 1597573)) (node (lf 3288670245) (lf 1035945568885194759) (lf 3288670245) (lf 3288670245)) (node (lf 1035937878814244998) (lf 8855419042361449857082) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076843046387410583718) (lf 91266109374502) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13624254603) (lf 3318163) (lf 8560145018799807512602) (lf 13624254603)) (node (lf 34637770711055) (lf 8264925065921484406828) (lf 34637770711055) (lf 34637770711055)) (node (lf 131955422724240) (lf 1026943867054456916) (lf 131955422724240) (lf 131955422724240)) (node (lf 16175177957) (lf 1022431477910601798) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182981059645284720644) (lf 810742494416699399) (lf 990882084149493796) (lf 10182981059645284720644)) (node (lf 33538930286613) (lf 6862999539014284247086) (lf 33538930286613) (lf 33538930286613)) (node (lf 103971162662587912732344344) (lf 9150666050922397696102) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1728691) (lf 7969930265536739541004) (lf 1728691) (lf 1728691))) (node (node (lf 4228128791) (lf 1116991672695062580) (lf 972891874627551292) (lf 4228128791)) (node (lf 1126004372998078618) (lf 98961684283444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401323098144) (lf 1022407285433204758) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 210015244697662) (lf 936826793187835918) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 1155205) (lf 3473717) (lf 7010555464011580047382) (lf 1155205)) (node (lf 1400875) (lf 1117012563415990362) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 9372026955618059157562) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738601) (lf 1022438073504071728) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 783705509597364358) (lf 3506535) (lf 7674638256163890004000) (lf 783705509597364358)) (node (lf 105015105904783) (lf 9371756731943835041836) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698569875) (lf 8855419057754612645974) (lf 14698569875) (lf 14698569875)) (node (lf 16175194287) (lf 138003609256028) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893717) (lf 1035922481221517356) (lf 7969930279830390702118) (lf 5972893717)) (node (lf 9002839869819446395028) (lf 9371783754641110941742) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1558296054712647754) (lf 1022421578413490188) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 136355885383860) (lf 7674521152677973508110) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 2617548835) (lf 1116994971095728186) (lf 8117540274411494113342) (lf 2617548835)) (node (lf 17114325179) (lf 9150548929844295155764) (lf 17114325179) (lf 17114325179)) (node (lf 15101305041) (lf 84669039607834) (lf 15101305041) (lf 15101305041)) (node (lf 1974497) (lf 999907978457432078) (lf 1974497) (lf 1974497)))) (node (node (node (lf 204805) (lf 3195205) (lf 7674728322658879438870) (lf 204805)) (node (lf 12550758539) (lf 1035953265466703879) (lf 12550758539) (lf 12550758539)) (node (lf 119860392116362) (lf 1026940568519524430) (lf 119860392116362) (lf 119860392116362)) (node (lf 136904835899593) (lf 104460248924220) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10805715087) (lf 3359091) (lf 1044923081459990560) (lf 10805715087)) (node (lf 91882494582086001678942224) (lf 981879282807242796) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 9372062999808240975958) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175177937) (lf 7231799293808627335180) (lf 16175177937) (lf 16175177937))) (node (node (lf 3959644171) (lf 95666571952174) (lf 7969930285327948841008) (lf 3959644171)) (node (lf 1107989974287270054) (lf 8043744282121173909550) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224371956933029609626) (lf 1022413881966198798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023639) (lf 6493974567954688507918) (lf 2023639) (lf 2023639))) (node (node (lf 88255274414891845003001860) (lf 131950455947342) (lf 999913479773749318) (lf 88255274414891845003001860)) (node (lf 1515681) (lf 8855473082258443518004) (lf 1515681) (lf 1515681)) (node (lf 1859747) (lf 1130500274231050272) (lf 1859747) (lf 1859747)) (node (lf 3293449) (lf 999887088138846228) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253521) (lf 3424597) (lf 7674566195271317061658) (lf 1253521)) (node (lf 97318390243469) (lf 1144040758115811430) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920481182758551622) (lf 1117024657037197390) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1630363544824922154) (lf 127550328954940) (lf 1630363544824922154) (lf 1630363544824922154))) (node (node (lf 3422740499) (lf 3441021) (lf 999920074293477408) (lf 3422740499)) (node (lf 1466419) (lf 9371927868729675431980) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 8486529217773582450784) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 811059) (lf 7010555458514021908492) (lf 811059) (lf 811059))) (node (node (lf 14832328853) (lf 98961281417223) (lf 8117450199120411656248) (lf 14832328853)) (node (lf 1515689) (lf 8486529190285791756334) (lf 1515689) (lf 1515689)) (node (lf 123710025195735) (lf 1022407285298987028) (lf 123710025195735) (lf 123710025195735)) (node (lf 16712016057) (lf 7305658328797149446158) (lf 16712016057) (lf 16712016057))) (node (node (lf 88859811084653856798556166) (lf 126452897726548) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 981886979388637242) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8707908163813707907236) (lf 1022408385884373028) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408159) (lf 999903580813508628) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3522861) (lf 6493974572352735019030) (lf 1597575)) (node (lf 7046832169) (lf 1080981567373705302) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 8486511182484352008250) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 1022431475763118118) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476885643) (lf 3490145) (lf 999920073890824218) (lf 11476885643)) (node (lf 91277957880799342247591950) (lf 9150368781461153497132) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1728595) (lf 1144037459110920276) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 138003609075782) (lf 7584211047) (lf 7584211047))) (node (node (lf 1237015) (lf 837764092583575559) (lf 7674728330355460833316) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 8264952088618760306734) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709622509769) (lf 16845135932) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121131109) (lf 999917873928011788) (lf 8121131109) (lf 8121131109))) (node (node (lf 4228079631) (lf 102259816349703) (lf 990910671452045372) (lf 4228079631)) (node (lf 33539064504365) (lf 1116991671688085556) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212121) (lf 82470016352278) (lf 123710025212121) (lf 123710025212121)) (node (lf 17114718431) (lf 7674701296663068655630) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1105927) (lf 3277113) (lf 7969822184643240591382) (lf 1105927)) (node (lf 3959808043) (lf 1144034161180262490) (lf 3959808043) (lf 3959808043)) (node (lf 15638012101) (lf 123151745450062) (lf 15638012101) (lf 15638012101)) (node (lf 108807751456828358694338600) (lf 124806918275128) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1187857) (lf 3359083) (lf 8560081971703559094304) (lf 1187857)) (node (lf 8781505959783715651750) (lf 8043618180232095678508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369429) (lf 8855446079352376918102) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 6493893502061884063756) (lf 1974385) (lf 1974385))) (node (node (lf 10268893333) (lf 1080958476085460999) (lf 855780690384879664) (lf 10268893333)) (node (lf 12819308711) (lf 1026916379263615022) (lf 12819308711) (lf 12819308711)) (node (lf 1558295504352788506) (lf 1022435872064864268) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8121147479) (lf 8559964868217642598414) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476967587) (lf 8926167118) (lf 1044957172092174398) (lf 11476967587)) (node (lf 12819325103) (lf 8855419039062914973748) (lf 12819325103) (lf 12819325103)) (node (lf 123709622460577) (lf 1022431474957811738) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227907) (lf 999913476015652878) (lf 3227907) (lf 3227907)))) (node (node (node (lf 335897) (lf 3211591) (lf 999907978994302998) (lf 335897)) (node (lf 33538124898341) (lf 1080989262411497479) (lf 33538124898341) (lf 33538124898341)) (node (lf 5033730061) (lf 1144034160575987790) (lf 5033730061) (lf 5033730061)) (node (lf 9150666052579048063176) (lf 108858295500860) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879456909) (lf 3252619) (lf 999903581618815008) (lf 11879456909)) (node (lf 97318524526737) (lf 1080958476085788716) (lf 97318524526737) (lf 97318524526737)) (node (lf 12618104419007622332438) (lf 9150593986731289870426) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16175145137) (lf 7969687071156861091852) (lf 16175145137) (lf 16175145137))) (node (node (lf 12550627475) (lf 981880382318559239) (lf 999917876343930928) (lf 12550627475)) (node (lf 1107989973884518550) (lf 9371909855430677545006) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332555817045) (lf 1022421578547707918) (lf 53332555817045) (lf 53332555817045)) (node (lf 13872496543863466164312) (lf 7231844330904412749838) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 125906229436579) (lf 139647037456462) (lf 8117540284307098763344) (lf 125906229436579)) (node (lf 13356277955) (lf 9372026952319524274228) (lf 13356277955) (lf 13356277955)) (node (lf 13134604255219359170628) (lf 1022421579755667488) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3244301) (lf 8117306064141126238228) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646745) (lf 3490135) (lf 7010555466210603302938) (lf 1646745)) (node (lf 1062946280693907620) (lf 1144046255204073477) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12322920481182758518798) (lf 1008923970718318676) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1941707) (lf 936853182742134846) (lf 1941707) (lf 1941707))) (node (node (lf 14161191059) (lf 3359103) (lf 6789194542823244169252) (lf 14161191059)) (node (lf 12550840499) (lf 9150593961442522431532) (lf 12550840499) (lf 12550840499)) (node (lf 9076798001593970114710) (lf 8855473106447699329120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056437) (lf 999895883695128588) (lf 2056437) (lf 2056437))) (node (node (lf 14832377997) (lf 98961684070407) (lf 999920075904090168) (lf 14832377997)) (node (lf 12416622761) (lf 9371981913024715604014) (lf 12416622761) (lf 12416622761)) (node (lf 1144037465621479638) (lf 124804502355988) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089211) (lf 792711603769704462) (lf 2089211) (lf 2089211))) (node (node (lf 11745435815) (lf 131950455947348) (lf 11745435815) (lf 11745435815)) (node (lf 125357547602052) (lf 1080966172667183162) (lf 125357547602052) (lf 125357547602052)) (node (lf 65428391796839) (lf 124805576097828) (lf 65428391796839) (lf 65428391796839)) (node (lf 3277089) (lf 999907978860085268) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p37671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f845cf86a30f5a2f72990c90110d94a162e59284a63f1d043538792a63b1a2c3898558a5ff102430252bda43a4af227ec4fd1646488e3c18251244547ee06c80b88f8b13cc1af41a7823e069a27ed1fb09fa47ec0a9856926321f1444692ff0a714c661d886af26314c6e1d886af243a1e6298cc9030f314c0621f8082a5ff128c5d751fb87621abc3cc89030f8a22348fd92ff178147ee1d886af132e26541cd855d0f324c0447f439b8f0647dc1cd91fb06160c349625317a4f201928fbc7830d26095412b91f6a62b1ff441ec8df1079230646088f510dd210644b8840a627183433253038d424bda961c6a10f25230e4618676a3f31e0c38b830b061a4b0c2ad4395872a4c0c5e091f90f0615cc0b385570aaa1a4c38b839ca3f34c0c5e0816723f14c463938baea3f30ea41ca92fb23f215745d787270f0a23c43e688ff25e22e7a8fcd30317821e0c2ab85550d2647e2987c7c511e54c3624386c8a60715a4981530b8f9a23c43c353098f0609441da8398a60f1ab45cf530584a21a52981d2ff11164c065d787cd0e4e483297fcbaf25fb113490152fb8f5e2f8297cc6a10ad24bde90e92bd11161e4c3e686e724194bd6480888aa57b14ec29c866d25794bce44688f325d505ae3c1825702d60e6a978c6ad0f314bb61d9889e872b0ecc1ca889f8f060c141cb439582a62f2c97781671782487444f92ed132e058c1ca869d0f322f8435e8b9f017a2c8c94bc0b51f49487647f89030f9a1f14478888d25d50e5644f8bcb25de4bb48dd81791e1e462c3c18995060a47c41ca87b90496095455a826704d2453c88e82f103cd227e5e592ef25da48723e5c7cb113d48763c1921d16460ec45f08305252e47c290ec783243949ee032927b06d94bbe2b184fca5db0ea40a983b717c20ed459186af0f3223fc48187cd0f8a23c4446816717824bae29c92e98dd61e12973d2c9173d4b963c18398a5c7140c26e52e186c24b7e16483da8a5b4b5c3c945298a5201fc29652dd8f5e2f2a27ec167178113de27e870b09ed4b6e3c292a925b31d0435387948c13172c304478f8e4e1e3a96bd2a90f154b5611482230be94b4e2e985d704154b463e688bf0ced4b3e3c692cd8cee23c448088be91271f2c44952cb8f060e6a964c56923fb4b243c288f10f9a222c47f91fca593113c35686e70dd61e4c24cc4990a6d4b1e47a888ca58b1154961c45300594b06243846c8933126444652bfa542241295ec6f10f254aee2ea85d700594ae63a18792a56f23e495ac8d110d1488e1da9222a5671b1c958c8f311ea232a957d1ff11914ab622689030f8a223447f87cd11e215a43c286eb0a6d4aae3508794a5534a2447f52a7889e2e7a952c0b505494a8e1829296a543239c459529f847e0a7294ec23905960a7294dc6890cf209fa903d2070ced4a1620486088f371e6c942829ca53319dc44888d111854a5e344868507660e5294ac2ed04fd4a4e33a86c9051e11f2948c489054a19d423e528f89421362946c6890d0a488a945c88b25132404478482591a22092943c23f075a0a943cd9285904a23444835283817a02ec0108077024d4a0607c811ca4ff1d2c1bd877ca4fb0dac032927b907e49e646387d4a4ef0f7c20b42af809a182c157820a867700ec11181bd03d50cc61988705067549d6257855481fb03fc07e8718a4e70bfc1ca52718eae049a937c2fd06b147ce3aa91f2a4db10d424b526ba4d642bc11090bea4d7087410f90caa4d300e40a48082a4cf174c3078694a4cb06f40f481e70e6a0cd2931c1bd03d14976027925ca4c30e8c42343fb8ba217541fd525ba4b61a543c0816ca4bf0894111827ea4bb0f9420a525b8f06092c34a5259809a089c0415257843a0d9a92ac54f0d29494e4778828a4a31b7424e524f809e10e4041524d8ba61dfc3a68718a49705ec19c524987960f54859524788861ddc36e8666900f23bc403485d91da2172922c84510921f343e588f1112614e4375878ca487110c04152418f1a23c43e6884511ae0e2c33986faa47f01dc295523d9202211291dcc2f0b2912663e289028927124c03d8498a4731214225846ca3eb47d42ad520b8f06482a90cc5c90e5a486291bc2ff067148d605281c9050948ce2818594a46317442f9522f8eae1c6290fc3db03920b2413551fd8d5a113c3c986f10a6d31c60ac8392985f47fc44c4b0b9a322c2c6178c710f9a23c48fe4c71875e23fc6384b0ba43e2c2c8fe88f10f9a23fc3cc86af077e2df28fed1fd0ada32a290dc56f0f092c2e90b825104962df458586af0f3223fc3e688f124360bfc5eb922b8e520e943c3521b8f060e5c90d91fca4470c141ca521b8ac6486a90fc783243d211e91187cd11e248ac42387c5245b240c3cb86e70f0d48ae1c692298dda1e1a913c903244b23d44235223908a23fc1c686f30f2d31c66388798a4430be41c5521f87520ec45be921d860a09441ca521b82ce33aa90cc1d10bc5485e18292158f060e52909c71d0f09484621f8666a41f222c3e6920d91e21e12905c24b073148260ac823f0a721be41c9520791ea2302902c71d0f0d480e25185670a6d48060ac838ea3ff240447f51fd8f0a1c9c6544c718d5a31c28fdc55923f31c5c1cd51f78ab247d625a84b7005947ce2e986bb041218628f8c7510f491986225840908ed197e32f80810cc1) (ReplayFast.packedGroup 6 0x1f463eb80648f9f1f4403247c18f9e0192007c7c1001d1f0e3e1800e8f7f1efc00747bd8f7a003a446c3f50e5611bc05282850392178a1c7c3af02b20e3437c838f0cea1bcc3378795120623d4446853e8bc317242f045e38b92178a9c1c04f27054e060249380a35b17548d651fb809247ea919c5d324654c9e0279326a65b091c9965271809649c2157c225055d4b562e892d4a50300e49405277809e49da9cdc6ad257149d63c09274a4e71e0c93952638446498a923c235248d082e026820a8833013c20c441b809e106a20bc04f082d105602784148f4b1dfc3d251f18efe47c20f4c03b03d1155e3c085568aab1e042aa439d8f060e722adc7810ab5154e3c085528ab31e042ac41c78bae071a1f5c5d507d502f602480bc8c33174c30c41278096049a05dc049017502de02480b68173012405c40af806e02ba08ec039023917d62e885f48bf317442fc46178ba6185a30ac5d30c29184e2e986128c23174c30841e78076079a0f7c03b03dd07ae01d81ea83db00ec0f643f9807a0fe21ffc03d07fd0ff601e83fc880300f420043978f060e5a2fbc5d10bed17ee2e885faa70b01249c25075807641d22f9c6970be54da634c9368a63b1e0498e52d3809a4b4a1fdc03d07f54e661d193989183230433b539982b2491490047bb8f76003a9cbc0b701364e5604e8694a727019408887e70fa14e4620c85d507ce1c629c7c68d04ae095438c84b3896212cc016538d8d1a4e329a8c137006a4d429c6c68b01464aea9c5c3e908ae008425c5389831a061c04980aea70f1a9c303538581b64e029c1c3e5082d4e0604e80b885530aa41538356a6ff012402682c0a513174c1049288a6fb0744135537b809e13da9bcc5d70d1a07ac14053778896121423e51ad886e10f41f5507580d600740f54fffa0063c9423a8ffea04f3e948d9847523593d7e7af9027033641d283dd07b205a066c7b253758e4a23ce11f83ad26e91e8e3d188f2a6eb1abc47f5373826a49f2419c7250b92228c41988f10bc60c8c263878ca6e31c943c3481d91a22072901c44f24054dbe2048e9ca44308fc91052898c921d1c91948ff8f0e4a2447f487391a221ca9b6c039006e004c008818d03064c2e2a2816c908b4c2c4225351898a4d429b5c2ed050d4d9601c803b26c922a618f88379152234441b5369806e00ec170824705014d9e45388e710354d961c08330a6c7228c410c90110414d860e88dfea6bf083c7125349a69201929aec37b07660d5a919c6b30c2522ce2b592329117222c48088990b2917ce2e885f290e322cc47388708ca30c141ab45f38e6219442f9535b91a222a29acc6a70c091f4e46f87d300c94cd6032933503a54d5e45388e711ed4d560a1808285570aac10547f191da1fc246cc8f511b21bea9a9c56323f91f563ea8064a6a31474089925391061f9e47787e68fbb1f7492982daa69f0e84560534d956e0e84564451d885214729a5c06501524d2699e87d0910b221446f93478ffa06ba9a2c57119154d0e41e882aa683012c026835e91b7239c46d86faa67f237c442533d91de1f7299dc3a30742245299cc0e501054cde03281d5266b201c3e847d58faa044c46387eaa4f3019493c888685df0bbc041480991be2022537ca6b14de020a999c15101054cc617982f101054cbe11d83a3071d4cb6170932b8d6e0b0a994c7270f09212e1c7884b0a7d4c9e25783e708294c961af83570202050c0935323a63a156434a84b7096a0934124802c9097212c429889490fb239c43e4875914221d2977c0e701054b9e429884aa54f0b7415f48b585ba0b0a3e4c8d111690e561ca8be10f924b9c5e047c987320e545f084fd172619fc33e87c925de2ad434c8bdd0f721a849538bb7095e15dc2b98552a5df0e545f084fd17260e643e488f112020e8c11d92ef075e23fe47f8845260f1e54979c6f307154bbe1ca930717c14a9e478890111fe0e5495c8be0873315c45d7439587322f049538579179615bc1cc8bc1254e15e45e58b9f090a15f45db839517261f2447988f5113616542818baea5bb06648d852a78cfa19e41dd91f0a51b226c2cb48bfa47a23c2436c6c705920afa1ccc39517260e643e488f11202222c953854e8f931e143c5872507462f4c34d8ab48f8f129429b454f82b214ea1cac6810a9e2f041ca83998ac64b721cad2dd0d02153c5e08b9f089e0e543d0848507324bcc29d88f51116232c480886511e21e143c5872517a61eb434d8bdd156a1a8c91c82670d910e66340867d02a60e623d1c8f51135153e27e8be1072a15e45e593230f46153c3e3856d175d1f1e27e8be1072a15e45e58b9f090a19e43e387c917b91f360b393088f9313f45f083950afa2edc5cf844b117e1f3443684770cc2100c5ec874d0f9122fe27e8be1173e112c43288c911e211b4364878b04ce2ad41db886982ce482a3e4c6110c361b1446487cd10da11f405a91f316451f1e27e8be1072a15e45e58b9f090a19e42be8bb70d321a5c55a8bd308961724392878511e223dc47c87cd0f8e1f2443688bf114e21a423b86610cee11b42018bd904c21d342f0861b0c211e8e27e8be1072a15f45db8b9f0af22f2c3c189970ba6175438a8bd9083610243d0839d0a8a4bbc74d454f89fa2f841ca87830a9e1a543d1928c8a9f0e544cb89950a86153c1cd532389fa)) (q (ReplayFast.packedGroup 6 0x388674c8e210c063acaa7bc4c3022553d63938786a9e742ec8ae859322b153c63a092d9257e231aa77c71709f149262199248a9db225c48254eb836e074aa74c27703d1539e39292daa9cb1e646178598a90f521c2a292eca9c7100c26f522f8f060c1491754e1880611faa6fc4a10999528e06b80baa90f521ca5154dd8d5e1e52a6dc19b1eb9521e2d094870a8a50f2a6ac30506b1521ea438cdd18b6488ca6a8b6729b323e405a86b110e64ddaa6bc7430f2953562ae87a9242633c2a1ec3052879534e3f087eaa9a3113423754cda62e5332a67c73b0f2d53364438518a9975324642850b19a553262838503195d531e9c79214a98b08241af54c38202049aa60c23928ad4eee1ba93baa97f242447d8797297b1b9c3c254bb890a2fba900c23f240152e695e94b7912a224c973890929591e6e357879aa96b0c141d99214a967074439685e0a96314e42518cb0a95f0ec43cb54ad875e1e643cb866f0de60e4aa55c3b1294d52a61d09220a94f1abc3cc53bb85fa4eeaa52c76d0c21528e2d08584a9431cf446d549f860e082a638c3ab047e31c2a4ec3ab047e22549738c70a9370bf41ba8332a933091c1415497848e0b0aa4ac7350e31524e164949183520f6aa47c159072152360ed820aa9170e84590548983a20c7aa43c5a10a6a15d2a42c4a30a71520e1fa85e2a903079419c547f890a2e72a3ec2ff271e49caa3dc82b107a0db29e2c735278951e63c292a90f2d51de3a98718a8eb1cd491854678e52519aa39c091005950ce35e9432a8e31abc5be546f876a5172a36c50509b951ae17f92caa8d307942fa5467874a1e32a32c2ff072d518e90e8796a4cb1ac4932546184ae4b92a2fc61b0c2551761289272a8b71ca43c45459912e1d8aa2bc0b50d620a82a2ac18f0326413aa29c71d0e4e32baa28c7d911e1513e040807d0a65513605a86b126ed4b8e25092e2a8971c7490d54498d260a0aa22d4451885511e22780b50d6211f2a22c44f0a9d510e3358792a8834a2c29d543f84aa48529a1c36726860b6aa1ec3b7072d50ee0868182a87316f4a1a9437a0ce06547e254358b8616f487a5433877a1e929f2c4a127c9507635692f1090a50749bb54318fce1f3aa17c1e5285b1a6c2fd542b80ee14caa14c3b72825509e393921b284b4a2c97e542384760be41c8542189421322a0fc24b242950760cc8598a8371e8c2cb541990ee225c46d84cd06261d8aa04c73b0e3a5022a0bc7250f09505604d80bca827092c939541183b609fa9dec4a32779503e3938503280e165aa06c3e307f1502e1da93bea813483c29b866d0f0a500e9548792a77b1c9c2b393bd241e14dc4819402a80f226ca02d30f0f09500e3368792a803186c2018610a7ff4aa43c353fd8382079a9fdc16707354fe643c88faa7ef059c2ac53f585f20e849f753f387be10529f8c56f243612149d1d3a311f54fbe3c388bf07194fb635c874d0c3218441148668a7d723ec3c253e9820249c29f3c72724354f9628284d8a7c7235c3af93e1914223829efc36106651bee44986faa6d70fd49b553dd813202da9edd30f11c54f6611a8662a7af1c7c30f8760a7ab092c96553d3846a199a946d3bd25194f4638e85630a164ef44718762a79f205c3e853cda75a14ea9e5c2f907194f2604c80bc85b31f4440b82d8a78f187c97f536b8aca4dac97e53c583ca0cca9e1c90327834b1c97e53bf84a248529ded30f26514eee3998334a77304843f887c0a76f02648fd53b5813202e29d9c61f237d1f1e2b0844d0f8d4ec62b0939ea75f12148eb53ada5161e22330c4850cc14eae2b4920f27414ea606d80baa74f21cc44853a5832216629d1c7cb0b294e862528569273f113429b539d845607ba9ccc2330cc54e5e2519387889e14da9bcc2eb05d2020a9b5c4c910ee223a9aec7210a161d7a9acc44d0a754c963e8881705b54c8e2bb84af0aa54bfe1fa85dea53b141c3af5293847e0e4a943c2330ccd4a0e06c80baa4cb08e445d524987be1062904c5050ebd47d63c0932292031ac494948f587564822477c23b273123b6024939691cf17449bc48e5a6824c9246fc78123e9237601d926491af1d1497f48d18d5e4a1a330c6a90cc1233e2e59386918f172c9ac48c58d324daa155c04d0555230e182935c917b1a9494e48b980964a0a457c3d72491177e2e485de822300c408846058b9618120eac03303a9075e01981d683a700cc0e943f7806a0fda054c02f015104860218120822b00c408a41f7808a07da0fcc04503f107d602281f483fb01140fe41178062045a0fdc04503f5044e0188112881b011c206440b808e102a303c5cb0c0d229647a88a48fb324043ec47d792021f5a450c901115d003e463800e9017231c40547e1918e1f82429c8c7117120b6463882c8f7f237c3df481591be20523f4c8df0fd120e64298838903f214c40f487f914221fa43cc8a110f121ae450886a8ff322843fc48bb91a2230a0ddc8d10375229e46888ce912f239c472483591ce20d243bc8e710ed216e47388a690a3214442d488990a222f2431c8511111215e4288862909f225c45d482f912e213a40bc897105d204644b8816901b225c40647bd91de1ef2401c8ef10ad1eee47687ba900323b440846fb91ba1bea3ecc8d70df519de46286768377200c0dd47d7900206ea032c7d900c9) (q (ReplayFast.packedGroup 6 0x35eab2ec0c31acd596e142950b050559663618de6acaf35d409b8de8acab1b8c24956538c4a3282b28c317026a0442b0ec5d32ca20fd4b0e56518c5e187c1fa8ca897a317442e98bcf17a618945e85635879e56629afd6351d2a109c7554df79bee4d7c70854eb863653aab27c6df0cbd593609d81331b15592e34696470e261c542e88701009a0cec95d83350686042ab24c7eb022558ae06a962aac8f00ec01b8284ac8b4c5c3ae883f06d9590e0649641811202a2a85c5d10bae542ab1fc14b0a6558f606980c51acd5866b0c8bd8ac770c6c5d45639ac7235fc18a8d76ac730c5c18c8dfeac6f39942c98e689bef086c10a8df6ac6b10bc2158e8ca66b06dc99a56338192034469e55238fce548ab10d6211992189466356319906321ab17c32b2bcd58b602280411aa958ae04880b6ac031b0cb004e25ac5638ec1088e24ac57087c10a8e12ac0710dcb014eb19bde3aa42c98eb0ac53362c2c98d88ac4f054421b8532ac4b0fd46214d859b0a135c6b9535181de4d42b11cea50d8638dab10c5d10ba63314667862f1999587e6c084c51cf958762e885d3195e586e652861d1955586630e8bdcabcf17442eb95e6ac2f393c3ae8eac99ef585c67b862f19fd585e30f862519f158567258e4508ca34c2b09c5dd1bc5369602380431b4958460679324990717442e98c830c3e3202b07cdd90b1e393ab06c7090e26174c2ea841709f5582e2638ba8abf7582c6f595fb1bd1582eb0585930b223ab2b05cea50b1e3a8ab04c5d10bae08bc0f556079bc613146f448e780de01e407080e711cd581642787d0ac07174c2ea84e5083158061498816abff4cf405455fd88760ff2afdc58d1bcd577e01c95deabf31874afbce111b220c6472a5537887654daafac5d10ba6329c658861d195957ce2e885d300da01ac33155f19bf6177472255efa79e0b52af6c33b057d57ae0708494abd320043e0536f8e121c4c2e9804b009e291427f8a1126de272aaf3c22d03d557966ec8dcd063235d274ece9d1d62135c6d655e3844a082aaf0c3f508123a2aaefc0fb01264aeaaeec5d10ba601fc03e8662abb705940b0802cabb31a8439d8794a8d31cd4a3455d7820e05b2989c439262549e693c8516abab1f444209256908718fc444884306d5574e19d943f2ba31a6c91855cf81ca1252989c229262529963ae85dd14c957361ef83fcab9704fc940543f837a079a892c29722490c2e185943eab9317ec1179230aadf1c7cab754a58e8e529438c55c79e1644641329144985f142c39d8c2f0b2d571606b93dca3f31c5c8fc55c38d26095412b88dea8b3516448241ef845a07ba9efc61f27bd57062b1928d8a164a32adfc74b06b156f69ff879291af172c46b55bb83423d6aadcc141024d56de38b85410a9a47dc1ce55b5a51614f2ad9c78525164e1a445c88b270d56c63c293db0ebd4e96244844f0d46158c3c288f911e223ec43992f50f9611f49d2853aab5f18143af84030a0213d2313c21b0c4d56b62be87a4a7c71a8c2e5862527c556ae45088f0ab5323e445386c4a3f3156c22a91f8ab4f12bc27a55a5840e0d6a9a3c7d3268d568e2258476ab4318bc3af559f862a1782acec56723f9566e48288970ebd49d62bb9274ab33082c1ab559781960b54054933d105156563af93e10c0912fe3ca866f07150c8641a889711b60c8425f8762ab271d84ac8c8971199563e9ad8890ab1b08bc0f7558b887e1002ac4c6450ef9561e204939b120e21cc23b5585a51614e2ac1c77f0ea2560617e8718aaff1a8424686c4aafb08ec1c5557b8c360b2436355798eaa1c629efc907120a4d6c44b85e10ec207249ef55778e1a0ccaabac57709e955ce0f2869b04fd229645288ca91d723ac48255718886126aab7c62f0bbd55b6362858d0ebd55ae40f88d4aad30c0c08c8334aacf0a1c14181db049a00b2ab2c61d0bbd558e385877caac3047c937555f8e960dd4937555d8e520e843c34c2f985e1e4aa34c69b28d151f63c1947caab72c2c67f47718ee215b42b18ad68ee32b642b38aee8ed71dc43b58718aab30a5c0fa5557820a040c38c5555849e0814aa9c6bb057d54860a29520aaa30c2c12a92caaa9f0444aa6c3672a9721043f65549900207d4aa3c289016d551601780cd0f812216031805f00b6221428b554386560472aa0c7350bf51fd642b87f4aa7f011c021905eaa7b1ae43d248178fa2205c16b4627808a00cc0db862703ee200440287c10c620752a9dc0e7093954e603b8530aa6f038424d5535aa6a142c2838ad4aa6b2b842818aeaa66f053c29846278066189c30e9336aa67020403c849aaa6310943e9552f85fa541aa96c7550d760824309435d8cfe1a4c13f435586ba1c341aa54ff81aa53faa95c5ed07f954a60838718aa4f03b408941c1838207aaa92c5b10a5520362f581ea8fc7018402e806303a620343f687e32a47044400380a8aa4313ac093551f868e0cf438c551d90121f7c054551b81de044aa8cc7e70225545e0eb951583f220044025513836e07e2a88c09101aa02e2983d1ff247a4c1aa87c7150e120d6aa86d2270715542e11581eaa5674acc3c25509845a07a2a83c74b06ad54162b19462aa071c9c2b68788a60300f498055018bda1002a7fc091015d53f625784f891d7225c3b0487f90fe23aaa7dc21103f553e6357823f11fd) (ReplayFast.packedGroup 6 0x82abc2d2170d1247c29f0c73d0d3e189430393e10ec15e0e01284b8a7c71c849f15781ab8647e41ce55c98bf657240f3577f8e761d0c6434499a572129424c577d846a10e433455778dfa55daa08c24928215dee9ad88a70bc2098c363577984125d541af83570052050c093577784121d54a9683570c360d843b0557b8d760afcabd8612a64f186c36341c7849e080c0e3525daa5a47cc21c932724ba1562962c7250bc10c0e38b8303258a156abbac5732ee75db4aed85550aae12dcbb8c45500595dbe10381c6aedb12d42298552a88311342b49441282d5dae0ed81c6aed3174c4fb92baa7ab0bfc9ea57678c5e4d6c453956f08c61b12bb2c45308aa576c0168119030d5d86bb087170aa5518e0ac856928c55d8e198835d04fa05d42ac57618aae154c38184b50666076caed575f8d32092c13f575d91d65762436c6bb2a5a082430d886caeb71adc12382e10d320afc19d827eae674ffc478866f2e655d661259216aeaf091c34c8694909705643cc87970cde19b4378884aaeab47cc20a952caea715cc9fd5751a4564aa4a5553cd889a15a49e6574f8d4a1abc658574d87261be429e5593ab261b1aba5c3a504720b2c915937d2e93207c47e53ffa7fe1e52ba3c7290e7657643178907120a240c9ad8897261e17843b083150f0d5d16aae88bf295155f617c839f2af9594e317965281ef12b407b54c78f06531ab9cc68f2e71146609b8518acfb0854b3e432782920c9aa52c5d32949592e33d964aaa9f04d4aa754398b5650e29c7c783271d4e460279390a8431c9ca1056b9842a5ae2441d2d311055b4639d96d0ab0f1ab4ac3536b8e564daa46ec22311b95ca63a79728a673012c99c56f586de5bd2b44c1352d1152562e894948c1708a430554eb841e53aab3ac0d92ce950d62d59434a7af1cf49eb41bb8b9e06ea3ebc5cf0fad5d0e21e852eae2b08bcb8a480d845e2032ba0c13f2bfd5a4e2d29692ae7f10f41fc569b8b7e5a6a473c67b11cd596e33d965aaa870524aa1552f86ea54ba46bc6a911ad53a611594e8919f1d0446748c78e82231a155c2250555230e3a588c2ae7b10ccae643fb887a0feaa9ec74d2a7950be39a942eae7710d49c15277886649da931c03b24c55ce6a9480a102d93e4e0ca8f92ae0b0c0cb825253826e494ab9bc2e129315cd697388fd0f115cce91e838aae630bf4b97c36f27895cb63aa8618ae57111429957298d7254f427986188f8b47cc10487c4a66708c499957278456079ab92c42d01a61f02b91c7530c2d51d60f3947503d15c860db81d4ae3f1cc42fa571d84a60aec9ca571b809a081c016571981b64ed2b8bc52109ed540621f9500ae2b17b40f554f781de04dca7b57138d321b92b88c0d927b95c3e35f8496905b20b43ff570d8e9213fab85c0db016d5c2607080aea48708cc921409f8142027c34a570781ca1272b82c30100595c0e06d8494ae0311342b4846aa673050499c56ff82c6057c95d56fd81b223b2a10c57128415bee225846aadf3142c2b687630de21322b7bd2b10d915bd617e8332aa7310d420b42c580f654e215ec2c50d120af2150c6a505415bce35e86b916815bc62e5869f25a15bbe322952caddb2dd48f98d02ada71d2cb6956eb8aae15642578586add33f1426b8fb6adcf0c141d9941eadcb0eac8c356e391f24d6c2f156e1860a0eccb6956df81ae4ed2b6ec4af0afa154ab6dc2e726555b663858358adaf0dbc93756d58e0a0d629f1c7450a0a4f8ab69c37b06b15b4638e95bca3b33f148f0847523b15b3e3598610ad9b1c2c38183d70ef9549e0959526ad9749c4b3c8718ad9313cc09356c781a24d1ab62c5dd19015816b02863eaa530424a9456b9852e5ae2b61c1b703e95b0621b8082ad7f215c03256bd8d7e124ab5dc7a10b095ae630181faad6f1dbc3b4955689cb10dc0a784e50b5214aab5ac02101715ace06d80b8aaf310fc1fc42878b6a053c299427d84fa1a0414347f582421fd420655198eaa1992441c02704160c24abc460b8c16082c35b86668a331464a8c8882ad6310e420c56af83ce57440f556ad82a21dec222852e882b10e420a549585fa5252b55c3df08660fe2b54c43d0a555a9e210840aad4b08d404156a381ae02e2b50d557024d5a7e3fd81aeabff03e4093524f845e493aa98c0472a610cb6008801901050c9619683250e31548e99e9522800f0dacaa7883b000e57fab4ec135062e495caa5d54b022d5a6e22095cead330f841fe5697888616dc928432f846a1992193c11d064e0cbc38c40978266546a04ac095012e1a52b4ac4e92d215a4e220814509d214aaa95c43f2a5550fe111943e8fab00c43ea5691828a530ab47c03701ba020ab46c80310bd5a2e1f183fea68b15a42b79344ad1303bc18c8110ad0f01dc03f8494ad0b10e43069382ad0717ac19d5681828a13a4093567f8fa221041b3567d808a109430187d12cf720440fc52538226494c28b567989de0414093523f80f648fab3bc235045a17d207bc0f501ee1bec29e53f388664fca921c0e7248559d6156820b004602dab39c03508524c5ab38c4d71b6159be92f82ab06b159b669e85931a7d59ae74285931d0159a604c92baaccf0fd474a56659b82164c6df565b8d1a596ab31c3752bcd5986025804d2a1d222e251888aacbf392c2c98e4cac7358e46fd8e3f0636)))) (q (q (ReplayFast.packedGroup 6 0x54440c158b1ae7215d40c358af857e0af41ed82532d4562b63d6820903e21c84c53986d8ace483cc2d986cb14f2bbcc538bbb2b5648aac2bd85706de0bf43a883bb06ae57febf9811b2bfe5b5ac55c7010ba2498c199585786de0bf43a883bb06ae5fcc08c811b2dae1dfcc2b98ab0ba21cd4c3a96cb0cf247c2c55c7ad0e4262acc568c1115822fa460e8b2d30da113c2e49265112162b61d1877115de2bf45668af9152e1e14352844f0b9208fc96658ab8e421e1cc54c8f911e2209497a986d30b62bbc66e8c5516c208ec1d582cb28ad61d63bf873506665b2c0ef953d25a9615e3a883bb28660bf41b78357041207c43d698a909a60bf43a8872130ea0e8c5778afd30ae4f044589810b1531c84c3a878711f223c43e492f530b6629e66e981119b548061d59200a48315c492058a58ae21e12c51c57d2af1628619d82c0afdb0c1cbf6589faa220a0aac5d58b080210ec372589d8d26114c22a964700595e8e5e48487173522fe45f932e8beb5e8c2fa5891b0ee3082c42c7210ae21e1447c88f70f9221f444b988506c25e6cc488cbcb10b0d641ab811f03e2611c6248cbd310a32eac4dc4af0afa156ac4cc6930ab1625e01d80390671625635e95ad8e9e56b2c49c36107ea1c8442d887729064bfc0e4875d066204342685891a7ae32eabe9d0b3206e06547c0488da56a4d6c2e497d3111952de0ac94b70a71623e44992fcb11b225cbbb588ba3fe5762c44c2230415620e3579882b10f1a849ff58858e7a1aa430f8606b1071ab459e5881ae6a4882c3fcc11184a61f639d93bcaeaf1adcbab53058efe1af4982587b88066142c3cc16728c961de6028be927c6307ac3ad86918222fa4c39c567241e480ac38c6430dc961265d98b9b178e1284282873f30916036577980d182161be5b09203167961b6608920317d161ae05a8fc4af8b2b94be28cbaaac3225c43e85052f360d84ab084dcb0d30bfcc2a586782a65f3ac32c505233d618e7d19051032a4372c30c43b0801617e1fa8c1cb0bb029413e585b82b25f3a8abc59122ad61669f18bc6b0af2bec3e28ae4b0ab0f0c9df58538abe4e5a1b9c2fd02360dcc19a58518d721842c27c43d08015e8e01e803b0bf517d6bd185f4b09b09f4c25c18106614dae251936aafab1284bea584988121362c23c4a128d949a61649268b08b091ca4b97872a2206f414058438ebe13042ef58418eaa0d5ac1fc6432a5952862e594a0907320e447e538f8eae4e3ac1ec30106071a2c38c430186020c0ac1dc501305960e6b828718b06f195c1fc5835823657fac19c72709425f6a339c6730dee0e2a3edc7bb0fb546fe36191beb06314843a494fcb05f047c0f8835eaaf7008c0e3c307038e080c0df86872f0d0816102957ab05b1d2c39983750ef9061601b803903095e262b39788b057049c1ac55638e06558ab0fd61f1d0960a6584861d161d609e3a386108547011402082a2aff30fd4bfc57f7afee133ac12d57916cd608e22588bab0431ac445d581f809a013c30c581db01e259abd8c69f2f61606e040820ab0331134236581782a6482ac0ac1bd06b5604e0de820ab0231a7c312873d0c0d603e34d85f6b01b0c141e0941eb01715cc0b39274b01319b42365807806a00bc238580581de0442c01c031006a133ac00c6250e7a1d82bffc3c12f095ff6a628416afb7172cbed47c390221f0abfdc4872df55fe626794d12fef043405281828d830fd439585c9089a15949ad92b511764bfc360846aafeb11542299705005a076c199549b8e66526abf9c8dd06615fc62578718afdf15dcad356778d524b42a68c56529a149a639a942f28d20794a4093c52cee10fc13e80ad24d15fb6184802ca4131c8490457eb87525dda30bc7550c2d5e6e390979aafd31a8cbef57e787ea55babf2c73f0ec15f8e1048356aefb54b4bbe91f29e3b477c2328f1ca4131cfc9044f019e06118c78057e18c5e1b12befc4870d895f76351862f07ea121cab788a5914a1b12bedc74511b5517e36381f128bd5f660f8836106ad5dae30d9468a5330c04bb5489589461a9411f97cf25321bbc37b8894afaf07c41b093e0afab141426657d3846e22eabe8c0fb02392256447889511b64b9c339839286431c8419057cf8aca521294cc565089a4a62bb5c2492ed55f3633f869305095eae12385d10d3650bcbd597c0af9754440c45739ae7254a434a825302d95e0ebc1816caf9300ec01b827caf8f05b407d818caaf31af41e291f0aa83116c36445f5aa8255e42fa57c5a85e51a4a4a97c387c655e2a36c73f28d95f06a17957928d15efe014816ca9031cd4a404f05a2f2119478257bd8ea648cabddc0df015d4a6694c9484af7305d4142445782ea0cac13e43e187c2115abdbd04b032a3e6a7c9d0c91f264102bdac4a32f67113c29f530d8d464c32bd8c6250d8d570e1e1825125c947e6ae191f925955ebe29785c4af5b18bc2f057ab87c21a52bd4c3e107fd5e9e35286c6af4b063406f9388a0933e64869819520915e8e0ef802caf430f841fc579f8ae649d2bced14d1fc2130c8a5579b8e7e14143b15605885e5812bccc14b02395e5e317978aaf2b013c209802caf27089c1055791882613d2bc7c8a111915e360a28126aaa70824aa954c58eaa5312bc5c6251a1d5e26251853c87d30fa425c5787857e47ec16352d5a5aa) (q (ReplayFast.packedGroup 6 0x5254b6b8cfd282e23e49ad8cb5160232fcbf394831a0e0724c2588c4997f505c47b8897312645c48bf93d7075613ccb764cb599fa505c47b889711f217241d18c670896624c1fa926527ae4594b9e96ec89bb1cfc28284a10e42225cbed88db2412340c741861b075654b45ba429d89ba0ecc26e81a7053a0c143908cb50ace0e5c3c28153283223c265ac7590a52338465a850524462d842c183b123710a7626e81a7053918263538608853b1d5c390829d0946159ca0485670e421e1447892f52406319a14ec305283e3384577873b242e488c1cb823716c21abc1d893ff0f2a0e944838bbb104a0dbc1ab81f12fe60a7465ec16f25bd312616e83da89bb069cc3f8c490e4232f42b384a309b932f66708bbb0e7631561d783a105f25cccaae4c49834e1c849a28c4909460564a0497cf112623eca0b948d19fa5cc458044dd82b25024be784dd17993126670873b13570ebca3c41a7834e2d644d54b6fa4460c2c1054b5982ce4bb24d5c1a707821d443d689ab060a1c84a0f9223287a0c2c951815302be23940f88b5916de3124105878511ee23c426c92f52f9e32d2624c07d06ee60aa5b7c5670ee22eecc538cb52456136447b4b5986de57fa4d5c1a707820c141c187510e421d64a0f87ad254652d4976940b06165e14340868d04ae50540a9815f268a26ac5ac878511f223c445392f5290a61bc5b78a2718aa603435882cb2f2a4c9c3084b6fb1620d841ab81f1314d2d665e48c6315fa2dc41d280b5290e3e624d5c75106de5b5c1ab812309e65fccc3a816f07b6089410582f500f64fb23fbc4f92c4e13fa239c21d2ba9072e45c9856834f0eec0d387210fee4d8c0e58751053e1c8423986b916b226ac6024b598e422d644d5d7c509b31cfc28284a110fa225c26c9401241111ce3d698910f5a0a7c2398b59135623dcaae9859173526ae3ac852910fa61241d082f9306911ce3ac8529179232fc5b883a10a0a5b9214fc2470d7a0b7416182bf2a2207fc101828304fa1a6c0f541cb834e1fdc39093630ea21eb42398c49315a2dbc4d58ac1171a2fa45968c0504720e9491586a3059602d425085050e7e23e447b881d104a229c43e889704de09ac14f86c90d8e51b426c979b019a072c097967c96df32f447b887d112e2d6425085050e7e482426c861b30f52d665d9973916b111ce3d68c49315a61dc65e88f911ee23c43e488a710fa1d64294872108e6612425085050e7e0be446d94a11d060eac5b74c498ea21eb43ac86bd18920824bbc952d23e65d543828307061210e49f980252f0e1a04ae4977d0cd20d5403e812698936244ab08c49197b5574a468aac98931d6429488f911ee23c43e488a710fa61241d082f9306a11ce6248ae5197a1a8c11d873d0c4a5bc436284730c0960d639084a10a0a1cfc73388daaac32bf45e48cbf19fe523417c98b4a6c715f4c5195ad2a7a1eb433c86890d0e1a74b6e989b0aba05cc0bc815326c60a0c16495611842307c31292b2aac31e14c1a88f911ee229c44b86c928a25e8cab08b6eb06b2f245b8956187564db29b1d8ad0f0a23e447b88f1114e225c91e945126c6307aa28c62530024b84363536395f62dbc1d5932e8fef069c3a882fd28a20dbcb6b87ad06ae07c4c1a97f3066207240f081db0fee19c412d87510e424d8c250873f2ac25f1647b98a4a6c71d443bf8c05197e31245ac97c50d4a18bc11f83ab016a4b149b182a48fef51443fb820ab0af0eac05a8fa0a91b0e8ca7a545185fa1d442be98a32b5a54f41b786790d121a1c1ab96dd313605dcbf9833124be52320d3c3bb034d506697a9484a6db0e84c4053418b0254f2900c2f928a25572338c24705ba554a0d3c721034e1eb433885670f0a23c497a92032f9e05645f448b182b2491490046719822337462a8bbb07424d142ba8493090e466226ec3a12759069e3388751034e1eb4b9896d7023e13742518567278221eca368cbb3176505c43fd28b2f9d137666e8cb519b21284282873f0c5e137443f92088fef0bf43a8877f0d7a5eacc4241a785fa19c43a887210eb21eb40d386b92a7a1f141b797312dae0d5c27984e903e24fb4308807b087e02ecc368c1118aa2d8411f83ab0d6202d47ce82a51f421304223d4051045069e3ac86710f5a111c3a882fd0e42069c3fb8567278262c43c288b106c223c41ab92f503e262da3fbcc552e625f7466c41a799ba30846318b7127825b5c0ac83ab016a1fdc0d344478ea20bf49a0877f048e1af4abc97ab0cbe0b741b796d72f92525c15f83db024613cc274849301ae02e40ff8083004a0ffc22346718f5a615c1dd936d31721c84c5698af0946159c9e0878511c623dc478887725ea14dca4286713176141439f92092f361334a0c863b01de553ac5dc159180962dec0898b6b1730eec9b685812af162de9018c60b16b60cc47b58b3a47a523ac58c7210f0a23dc478889725ea600466d939718c162a60c3818d012605b29b6d36d30ae1eb439098a90ace62be6088b612e722eeab3ac2252ce962a6c548784b15b30845e48b712e730eacba2536db0ae1d443bf86bd2af262b4c5783d707aa4db415f82bd0d021a34129824f0092544425998b106be1c141849739064e060ac58d5cb024a05b40c158afb0ae62b435e87510efe0d5c1aa87050e2a572cc5783d931621a04bc382c70132) (ReplayFast.packedGroup 6 0x1cd43d6871b0ada1c141dd86fd06de0d5c0f895ab14b6297c39e850b061e641444d88e30b2e16549ae876302720344315862d2cfd641698798a4ab576044ad58784b1df5b9cbf958ed825e59fac70c44f31dd594e0da87050dfa589c1b796d7183e5d040c6833104ee5fca475c73b11d65e12b0dc6a30d4a2d1aac7cca3195e187c654528daca6586a619cb5130d22ffa618c7030dfa15e42a986870f49307e0da83da982b07445fe4c0984c211ba5fed2fd2b1e520a5f6c56d25192cc65fe98a511e24bd459898e118292cc65988bfd314a23c48ff8bed0f5e30cc96f873b0f6a30c2598cbfd314a23ec3e58c1f16623024c768bec9663307c5fe98a511f61f2c47891ff11f221cc2b88bed289a507459898a31865640e3a4877cb2034c3c90d58ff85da45c2c7ec2d9043a087c3b058fb8ac21bc4373920f276163e62b092ad297f52fc3cb88930de24ec2a82c72927494faea8893c903114af695e950511261b9c9f558f78042049ac7ac10131e702640b658f18f5a1612b52c4432d4963be3568498b1db121445958eb8e864b0ac74c489313d639e9879416b1cb1cec3c958e38c3652ca9e1d3c30f3163869018becb0571c842b3982b24114cd610793348ee71dcc2718718822b04dc07781148df71f1c25286fab1bf141c9f858dd91f21e12c04d8090d89636e9629357282d55ce9a4964285c3091c1709572871f0ebc1c758ab8e2a62aac38c69730e119c61dc8670a9071caca4146098e821822c52c727314960c62bb9830a5ff1cac97f576f860e5dba9efc72527bd489e16e9226b1b311342b0846c915352cc0e888a8b1af1c2c2a958d588821252c28c74d30a161ee3e5987ab1a7128c2508cb8b17f62fca0b58d1a7e22e72c67d3f11685538611f94e0b19b1aa4bed58cb87ea6322321c6430bed62fe30f98bea85701eca1558c9890a5beaad0d3f118dd564631795a12b22630ac63c1dd06b9631644d8594b1871a8c24486c4b1831a7c36248278d72184cc2881f108060a9423f8875104d62fe9ed935ca9c31a9424480b5317e16540f8889d0c3221cca7058bf816a16541528821113162f691e8390afc31a8c24497e0b177322c2838c7caf9b0cc493a932302ea5f32c5cc4830dc962de24486c8b16b123436458b18d421b12c57c43b07f162b63569822ab471214ad158a78b0a46eac38c6b330e1627ea038594b123054c0c444a989521eeac42c1bd2e29620e2e48862afef5fdc2375881889a15842a748638d5e08fc45d480f90c6203ac3fc23b1175568638f95a0b0f712342ca58778e3e1782913c24704fd212e2838594871f0e3c913884a822b50c408a48d78c4a235a139c27304f21a52b23c6c70d8a5c943af46158d661852325c64b0ea61acc2088610a6ff19fc34996470d0e0b741ae937f03b65d92a60c2cb298161d634882c2a8a31a7ca2848c78c4a231ac37c6970beb1cd42fa545f8596517c45e426d84720b2c13654778ba651dac2bc01b30ad0e6e0b3818503120e6c03380aeb0db0e8458f584dae6a0e2abb1d84d2ec55dee317977ab0b35e5430c57d58e425f5245ac6bd1169615e034811c861b01dc17a4169861a05a41cb584b8a6613eabafc2ed2ebd61260b3989925c9603616e980ca2cb091c8b25477895e51dab53c48717d1500642e96a6849f112c362940108ed08161278204b06b4c3c3c6582ba80a238ac10c23f18a960361239572afb708ecc1153c78e424f1abe2c8f70f095e1639d92c2a4430eac910577da4c60d6a9b3d36726f95dc61d695d8906f0744a59883706455cce1d88794ade30ebcabe56e58d661d5426c56dd875e5762b3ed26306a959de91e88a2ac4f0bf41b78356912b05641d58894abff56b434396dc98ab1ac422592d08f1f0e8c45f878e8903113cc10429d8d360cea0d3c481076612040d3829d2c4e1cec1d4872107723154aff8b2c98ab1cec3908c55163e57fe35795ff0f29589e6128bcd07725756b9c8b7499871a24141429d834e0a742408cc30e761c84aea95ff92064c3cc5255d587521e541dc988299870ea43908c2507722dd411f95d5314a330c28284a1061e1c8447b88f110ee225c91e979b241208842b884cd2a9e03bc0788392abab08fc39098a50f0212bc3ab949519fa172447c8c670d62608aab0c697246151b634c8280a87b080c1ab54198e2e5fb4229855aa80723dc43b84cca6c75db4bb8855289030a745ac8480a2d3059422a855a89bb080cbc3448189021cec39084dd22d14c9e5f492df8d5a1e4a8b4cbe9314a1ab4a014f998c3e233a26ec57109021cec39089aa89030a740d3848116b23092240c1a70902330c3ac85290ae21c847cc8bcd07420be43c484dd11ed3e6628284a10e420c3c1b78f9916025cc467e941711ee21dc44b84dd099a5e6c90482fb0c6e553a7ccc50509421c841d1948d22d223dc43b889709ba133490482fb196b0884aa744818e4215c40d38cb5179a0e843c488f910e64d6c47888f705f21d642408b011f325ce45ba824705ba19c468185cb0e7a0c841b083db0f7205fc8b8c6990505459616e82832a22525a7ccd18907561ee45ba8e8385da1a649968247313d120691e82f9074208ecabe83910756067c5ba8c67089632fc68196ed2a5a100c30d848129661a8c67e983f1a0d32fe2e59676996b1d5c14e84af0ae2069c3c0872106de))) (q (ReplayFast.packedGroup 6 0xe4c68a83bb0dfa0dbc1ab81f10f5a3444652845119ce2d645a78c2b11f223ec63688250f961a8c59f943316f20eac11f92a4967f15e42be8cfb19921224459445183e61cd43998ca50e36159c3c288f125ea4e5c63643938e6607cc39a839319ce2d3c47891ff16b230ac1d792d91a1a13645bc8b3f08a12d3e39981f30e6a629465244518e6607cc39a8ca50d5e114259fc73303e61cd465287411a1a13645bc83c5b20a4c621c9c1f30e661cd4652839316f24f0498c43938e661cd40f98ca50ace128ca3794b7185507ce39a81f3078a329c1c98c8d0e6a1c6c3d687af1946325c9d28c40878b07cc39a83c5169e0ec40f98735078a2d3c357873b0726323438d879512064c3c597c5690f090e4e0f9873507262d645fd439383e61cd41e28b4f13e627c438d87030726054c5978ca70e761abc1d6879529f2240c1d1930f15b61e142ae8159191a156433f944b192e49d40da96532eca0f3ca084b2f872607cc39a8b2f0726054c0f98735078a2d3c38d8703167e21bc9878785289615746098c96967f2d8c2bc8b3e96c715542b98b3f9882513464b439383e61cd459f8c8d078a2d3c11f871b07562d8c3c2944b0aba325c62086b11826329c39d92df120e240cc1192250dee0e4a609c3bb18612d8e478923d047e0e4c37b8c5518812cfe39a81f3078a2d3c11f871b0ad211343c288f1167e4bd491e974c91eb4bd491e88f4967f07cc39a83c507562d3a597c1591919181e47b889711f21f2439e871b0e0a1bf430397d90ec10f160f98735165e329c1e286fd0e661c6c26c96270f5e1eb465081f1192e328c39e869f251a56acc0892a10f922334474956c965f1cd40f9871b09b23284a378bfb06de0ee439d83af0d4e51bc5fd93ff25b60e8c56d82dd183e15bc64b4a6d8442142c2b68595085e648a223c61b2a5907ce223873b314a23c48ff94af314a23c48ff81f3088e1cec39a8b3f075229b45979879277a2d8a59fc73b0f2a1ab459f4a6d875e111a52dd7eb0f2d07ce26c81f28c5b054c36a44d986de0ee4316444789b2069c3d784468f8b056436a44d98e6a07cc2238a5b284e29b435c86fd0f8a15f46098c4b09b22dde47b93e68f8b15b42858b770b161ae438286fd18ae0eec2c087c50f5a2d8c67283ab29c1304e285871b27e12dde285871b324129b622381f3077654f2534d2f525f9296e52d88f127cd296e97a850b0ada07cc22386b90e6a1c6c38286fd076e0e5c0a98785290a23dc47d991f09b21f2c2ca848918ae56b46254447888e07cc39a87030dfa0ecc6168a6d02a6056467498a511ee296c0d385730ab249d43438a6894db1cd422383b307520ee45368b7a8de7142c47b88f110ee225c91e83930df21bcc17d84cd26ba32d43b14a6d8e6a30b411f98a511e248f41c986f718aa31ba36ad7cf25166292316c7050dfa5f8a223c73503e61bf431686d5185a0dbcb1381f104122decc93844694d313646654a5b8a161c6cad044478e6a1ccc38d8a5b0ae2111a52dcd130f721a945368c1e917f22fca4646d58c5a1cd40f9871b0dfa5174a09927330f22dec584868919d2159cc8e94051a26208c46586a528bd18b639a81f30e361bf4316987928ca33a40a984a30ace56143c2462d8c5a30b2355c6d50d2918b61d5962704122dea0f9ca5b16ee1cd4c9881f31a1e309c39d86af14d107ce39a8b7703e61edc0d3871b14b664b4355873d2e66142c2b6873d061e1c6c483890512121f2443b88970f964d743b1862d0c56154cc9799228aa7011c022860883e7296cc988b770e6a1c6c37e81f31826344cb1385710aa5304e39a871b0dfa304c2b883ad1852589c2a9c1f12b5507ce63483d10752296c39987b90e7a07cc5bb87350e361c0c37e8c131a2618943af92090a02332c2bb84f50ae6154cb9d85c498271aac39e845083e764c452d8b770e6a07cc6098ce319d21cf43558a69875a1146c8a879483e71c6c39a8b7714b664c494f81f327a21edc53481a683e71aac39e85cb0ace128c31295ab320e1e14959982b008a07cc28888f911ee0a2c3e488a7090222ec43b88970c0a1b1422898032802591a9e8cd1327a230a2c98c7050dfa0dbc1d992ed2c4e2dbcc77822502de0f6ac97c031006a1342c93c71b0f6e64b40d3591d8f6e509c0d3439b836a0e6a43fc87f27cd4f461d69926a53f343c613873b0d5e0eb4c8e879494d30c3c39e93bd14d129b6164929e94d329b453493d0b25b142cad0592b920664a6987944ab24f4b64c8ed91d1205296e52d99258f5e069a9e8c73d0a1615b49e893c11136238c9ae862d0c56648e2cb859502720344b3f5921a7e22faac8fc7350f5a4f6c6725913876e49cc34487a4a7b761e43d087050e06059c96586930ab531a69ed98a496ef1cd4c8981a716ee31a43d78b7a98d3644c0d387af07722ddcc8981a70e6a1c6c37e8d0f2c4e07c43db8d130ae256aa5bbcb770e6a645439d92d90f2a1ab4634591d8ace50125bbcb7732371cecc8cd91525bd2dde5bb8735075e51bc5f54b778e6a645c5bb59138e6a296cc898b7716f6645e98f9915b20a240ac89ca5b0b161ccc3dc83b906de2fb41739490b2231adc17386e4b21f23c48ff990d875e1e5ac85c78511e247fc9614a5b8a1615b439a871b14b61eb4685878511f61f2c2ca848918d164262748528b20f1cf431295b094b7) (q (ReplayFast.packedGroup 6 0x305a9e8c57102d54a960b3989928d54a7e38186fd2ae93e6644b92a1037207cc38286fd1f325f649eb4cbd827206bc98a836696ef112cc414a5b875e06e439d816b0e361e6e2b8947882d706e40f9871b0f3605ac52d8b7715be0ebc350929e96ef1c6c0f981b90e7605ac52d85c9075e1e5c4838b77197a4a7c5a8823f3046310a94fc73b0f2e241cbb3947896ef0b743c8873306de0ee41ed81b50f71296e0b5871b03721bfc52d8b770f361cec1d794790f6e2b640dc836f26b607cc2e4871b0e064d14bb181c9258a178c30f845d1932218c3388b4c96ef1cec5bb4a5b82d606e439d8a5b16ef241cc864a5b859205ac3cd882505da0ebc1738a93047e515c565416b837207cc0b58b7714b62ffa5bbd7850d4218bc483890326b6229c987956f0d8a118ca0b4a5b82d61bfc3db8bf88f3705ac37f879b17f205ac3cd81b903e61cec38d8b7714b61ab496f89072ef61edc5ff4b7782d62f8a52dc1b903e61cec38d870526e256f447b88f10d4e1abc44b91ff1662296c594479b837207cc39d83a3321e4dc20b5cb772dce51bc0b58a9307370ec43cd416ba8de06e40f986ff0b921c14381929f02d61574952839b16994a9639d86af04721e4c48388bb08924fda94fc56928de07cc2e48b4b295608e448398ad187932f635086af16a129b62408c428dff15bc37f8a6d16ed1e6e0dc873b0e0a1bf4b7383b325da0dbcb1394b503e25fcc11b8cbd0f352dde0dc873b03e61c6ca0b947911e20ec48ff92df28de2ce2536c56b0dfe06e4285873b061e1c6c38293e7277a51e4a0388f707520ec443b889730f24efcc97935d0ec6257c5364b0da37606647e346ff837264ac0dc873b263e1e5ca5592df075e2cc40dc86ff09b22ca237fcb771662225c9ae861b2a5a2c9a0dccb0d244606e494f81f30dfe4dc294fc1f3253e06e49b88c3191e2223691e91ff11192c360dc929f03e64dc447891ff247a1ccca558b5327a22cd4446c3af257106e60dc888d253e4a949f388f123fe51743998b0d075e1e6497886af16892c3644693e70dff23c48ff86fe8373223495293e711e247fca2e81b90dff30c494f41b987464a9444693e711e247fc0dc929f0e664c7c26c8b0c837306e417386b7111a07cc9f388f926b61c0437f86992eae0d740e492c50c361b949c283b926594a96a2e888d253e07cc0dc87330e021bfc60083a315c21a64176945f11f223c49ad92b523fe30245a986b72eae091c224835d050615bc0e480a5258a4a942364c098d5e3022a2fc88d0e36486aa2ec88d253e07cc399838327a22d3c5a994ab280b240c98794018ade505a9e8c88d253e4f9c47891ff25ea15b4399946f29562d649768b6902a652129cbd2a90f314a7e399929f03e62234659939711f24ad42b698cb18f54e5e94f8733111a4f9c65952f38a06537a446c73303724a7c44687b71a1130261d68798911b1ccc97993d119be1ccc97981b918121a640f98c9d0ae2319422686ad272e223444853d18e664bcc64e98a50e664bcc60481b905da32740f9870311f24d6ca4181c906de5d8a604c73325e63274c5292f30e662bfc64e81f307ea15c42e488f926b6520c63292b508963024c565319b14a3272979c7b703714ae63cc87970cde4bca26fd82f09bd4a9630d98b8a407480c2b393aca53f1eb40dc4c138942304a930c907295547f625183f50aca133a17dc0ef05f64a4a609c50309910986405883e837306e43998c13192609845ac8c0084c347f41308733182632bc350926107722d4c11f87990e6607cc2e489072517608c62252618dfa589c3998c1306de47f40dc8c9314022814130928b0ae6594c2bb92752ee6054c93081bd2f9a2b82945c7910f7147f6130873318260ebc1d88b4f16a5338e247847101961b2265ac2cf091e1b22650c7cb0b3130c698f8733166252ac26c8b349827098460981f31862203e2b883f5101e6292639c3f523a531b61d7926098af0f2c1ad4c31b22a07cc399931f18e6629447c935b25fe186ca9694ab1689304ec5288f123fe0984399931f295630c468b41b984c21ccc0dc8caf0ace47f463b41b99826098439981b9193a158c8fe8c449827098439986a12782240c3cc83a90ace4bdc0a9871b30e6128c3828c13072e2fc2625c743277930c626c8b808373098439981b925923112613c5c9074661fc47c9370982752dc13041b98ace07cc2c582610e660c3c38d959d18ee1a84a0b88f123fe4ae40dc4b798d421e625b1c23905430b2c1504b4fa8de300259fc57d28651b0624493e70f4622ca130cb3f04c21ccc6228b4f0ade1b025a7c44b0e6632bc24386a303e62d3c5a980b508fa639c4374b4f8e6632bc0f9871b051251bc60086c10896121c35185c9243623e495a88a730465f6c236930d3186022c31995968d831ebc64e4261967e07cc399871b04c21b043d78c650ae20fd43c2880fa56e5fea360c2610ada4f9c47c935b256a229c0f9873307ea1234a4198cb08e211ac0e480a50cda1b24164826504fa2b42130c57104c223e495a8733167e1ebc682873303e6632c63b42618ae2505c0f941b991ee21dc47c92b526b6159c25183f50d82520c97f94d1099e13240dc86330c62098409b81d3101e146a59fc1f30e663474659857107ea629447c92b52ff631ea228c61d31810e4e25197f883e71c140f987330e6a) (ReplayFast.packedGroup 6 0x3d8c0d0902a89b300140e94387808a4cd20b5c1b9039605ac8ce81a682d705ac3d684d90e66162c1c387350de614a40dc81cb0a1607cc187871b0e0a1bf42b693e711f223dc47d935b10ee1f2c31a992f06de589cb6b974131de52dc3178637143a2d6c6059923075645ba26cc3870e6a1bcc0e581b903e6334426c94df039606e40f9830f0e36333450b8a150b363132379c16b0372072c0f9830f0e361bf4379953d296e186cc2884f32dad1bce0f981b903964f9c47d87cb11f2229ca6f856d02d6142c187871b0dfa2ce453691f10d0e1ad4c898b31184e626c0a986f32de65f845be46f387561bca613cc592fc233aa536c57d0b2a31642448a6c9673628c62c97e114db1eb467546f3847e15b4379463587e618d42ef459b8a1618bc2cd4735877605aa1c3c1b9039607cc285936a8397072c1c3919d14da07cc6688c9b17fe158ca0b88f125ea51120e5c38702d6072c3d68c90839705ac3d68c27070e05ac0dc81f30e6a1ccc1dd81cb190a56b42be98a30d722d4432f8ca907564eca0e5c6fd02d60e1c1dd870506de0d646218c2703722ce48ce81f30e661c6c26985070a5230cc65484d903962d42613c38714da05ac3d68bfe967305ac8ce83870f5a326a1c3c1f314da06e438d862f070e4f5c0f99323070e06e40f9862f0e362ce461e937f31852ce6613838702d62ce435e81b903e618bc38d921b11f2229cc618c3b077a56b2613c387037207cc317919d0e361cfc28391472b22238c9878f988dff0564a4786f90a710e1e536919d17f22ce40dc86bf03e605ac2e494e1187e124c351848708961bfc6139767119a232c56c88f910b6481c12393712ade0e1c23483bd116a544478654e1a33a06e40f9941711f2229c37f8c3ea90b4c3c9edd345282d2ce60f981b9233a4f6c59c929d0dfe2d34c9488ca967306e40f9862f233a30fc59c8f99091a1a94ad4545da82e072447c935b25894f6e0dc81f30c5e4674536871b17f24f5e9bf98c317c54dfec8088caa6470564a20529d8b92608446486fea33b1ebc0b54c338e7e1024354945c94db29b49ed816a94db05ac3d7929d19a205acc3483830e360edc9399413046e29b46198b4d274a2ce2536c1f30b921c6c8ce8c9b0ac61e1453688f8a33b1c6c8ce8ad9274a2b2a8cec1b903e61c6c8ce529d99a205acc3481b903e61c6c6488b4b076e504c56b919da68a5212668c7ad02d5097e60183a315c505ae0b587b704bd05ae0b594e1193e33442428c46a28f1cfc94e4cd18e3605aca708c9f243623e495a856f19a248e46234cd183e605aca708cd10e36327c90d88f926b606e4c3b825f26fe467499191410dba451a991c0a5039209a4991519d84be05aca708c9f19a206e40f9871b243623e49ad98770dbe1b8c176919d04d22b8a9bfc0a5037233440f9871b02d6538464f921b11f24d6cc3b81c905924dfa12fc1f302d6538466881b90e3632c412f8c9f243615bc24688f926b64ad445398770d9660240e482c9014a4dfe132932384fa2b8a12fc1f302d653840dc8cb104be1574a0b88f9114e311c37fc6a327ad097e0b594e1037232c40f98cd10b921c6c3818c4708961a8c9eb88cd1196232442d8897261e481cc3b8785240a097c0e4856915c6325437f8c0330422d540da937f05ba4c8cbb18c8906c25f92469c6992e6d1d960a992ec8b37630c24488cd11a6216c44b87cb0bbe17843b2859b07e60864a7cc1ab035a59faa70c1f319a248caa6fc73d0ada62fa534d2ff14d2228aa35c1bf04b14f9639e95aea4674fdc97f4cd1837207cc317816b246632c4a688cf30ae2629447c92b518f2632c66881a6a46705ac0f9923329a215a422685c9282e23e447892f529be14ec0a9815918064f54a358ae304a24f92a6fc16b2466311ca68d425314948ce0f981b90c3e05ac9198cad0ae2534468193e711f24ad4c658c74a9a307cc0dc861f02d648cc63a81f30372187c0b59233195a334467752338f6e1bf430d923303e605ac0dc873529a2327c2b7944b11f24ad46238485319248e42ee94df0d321b5c36c8ae324c6440c1339114a9bf07cc0b58c9f0ade06e4a2588f9256a186c6239239014a23c42e494df05da538414154df988e112ca6f54e1846e091c62a8b54a9bf2b8c932952d16a953462b881b903e6069c9f388f70e36225c1fa887731265be29f2d26516a94f1e39f93e4a53f15cc9914cd18ae207cc0dc94172fba508447c935b25fe4f1c30d816b253e15dc66881f307ea15cc8e9529f8f6e3352668c16b0e6a1c0cb9e97a907fe10048d686fd253e3354b678cd0a96f15b428593e711ee21dcc9788fb0f96225c47c935b26ba177c96287650de20fcc10c84cd3246000caa754858c5e1a9416592b2a8431414a1054658ace505aa10c3f5314a4fe4a10545f90c6241aa2ec61f2b29501ebf393f7a6ae62929ebc62f2fbd4f4613880cb04d54a962de85c121dd3e66a258c3e94b7142c0d3439b8e76187c98f8907120a240c9ad8897261e610ca0b416b873605ac0dc873b03e6296c38d8f9928f21e5c483890526b6225cc21861f25493e661cd8a5b07524a9498f8f9912094a96c988b308dff15cc952439b82d615c426c839b16b206e40f98a5b0e76505c47891ff0f261ab43578b26873705ac0dc873b277a1bfc0d381f327a2505c47891ff2f0a1edc52d8b670736))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0e257875709fd3bd63a784af14f93476034806d0f4e14ca68bc4850ac6334cc624cf1a63e2cc2669d2c7261e4ec43758b2e995f112cac34c7780d201b42994c358d5a6392619c06900da14ba5eec6b90e9a607a5c0c19521ce11d487646498c92609a41cc83906452c4601d924e95ff3bd4786833f1e0529f6025804f09fd29ee4eb89d500592856ba093ba91df1d5c183871891cb013c25787810e3251dc2ea92bb00ea105a43ac04f2d8111e623c8c3511de33c453e8a7b10ea521c9fd487588f230d44778cf114fa29ec0b391f88c6f0874b084479995e629447891ff08f234741d78afe88f323bc6788c7708f22e0435e83bd2b5a334c31b94c928a64fc223cc8ef19e211e40a983bb116e0a241d580b510ea3e5405d88b901ae410c0c790cc916f626c34395ac90eb11e40a988ef19e229f453d83a118664dac5ee447991de33c423c8b8110ea22dc2be87a1279231dc1d580b518663e5245bc87508f20eec63b8b8127920eac94b4875916e11e45c088ef19e218dc2c5857d0f4231dc1d580b51e8e4ea405d908f01ae0b148398593212111e631b858b08f221d45888c7707462394249908891cb121431b487588f221d445bc6370b1631dc2498485213521d64778cf118ee15f466987a1048e285445a81f1016221d43388d1690eb18dc3548635116e21d49bb4479aaf2239423c8b1091cb0e8c11d863711de33c4abc857d195e1e843ce950319a631dc47c88f10f9248f41c882f711ca5de40f886351a2d11e63d0824708f222d264ec14329852ce60a9887e91df18dca138cae8c6f0c0464e8cf1228e32bc98c92f7186a0ebc926856711de2f7459c8b11114618da97bd319195e0c0464e8cf1228e488c5c086af0ace4bda98cc301193a33c40a9815925da30d2926d14706023274678919d87420e3a8a3c3010f5e3472688c3a304760eb4680c6af11e533ee97a86f5270d32762b98c9c8c6f05acb9896f50c6e344266fd76f0bd6184a666c4591175327664e87af1a3a059c61a83af15fe240c98798a5195d33060b581db2de932763d78d1d24ea334c6578c7718e71d0cc8c4c338ea20e845ee816b05fa06e41b79741066911e604c80b901b6035c03b93c918ee02c40a9844b18660ea43d78301090a15bc63984d3312a33c429d86d52882224495a887331924ddc23c841f07ba0fdc354968d081931ceabc858129861514830819721d930ce06d8c3318cb1ebc1804c338b1612142b783bd236646c4611c5450ae92f2e05b93dd28c12dce0c88fa495ff4bc463b4a6da5b24afc4674a4d886a1062435c2f90e52613231ac74514d90c066198c2306022f2caae88f1247a105498c8cdf233a21d4b9c8b730c6a55f46668afe86030c045258a4d2632337c0b08165257605ac20a8c3318461d4417e95830de6153464e9579314a2dcc47883ab247a451c1b98126860310540b583010f3a21ac1b99679037121ae20a816b10d61754ac1486ba632337c20a830118ca1e745258a4d26d633040b58781193a0bf4ac19495249a33ec1ff8d01083657822a3c16b0f021a2c22a9838860310543a88a4b149a4c6466f830102d60c0c632931919be292c5268415193a15c42a38557314a23c425a849f060230cc611919d089621ac67d97c115fe0e8c73898212af22dca435c5710e4e05ac43c886b19a20fd40e497f702fa0ce22a3d31919be327425a8a4d0a8e072c67d83ff18e50c0e3c083030ab54dae0b58781095e15f43a7983d3135451e3a88c33184652a40dc8bca999b10541878ccd228e0ef45b95335a63a1e042aa855908a611542c397ed0ea21c62991c2072e59072e25a84b70cfe072a98ccc9d311e467298ac2cb26194a9e2e492cd26e121164228390a50b1bd429f526981c25a5a8b7c5d30ba219928a3cc332e8a308a7ccc0ad04f933366668c649a134c540d74415882a30cc61183a315fe0e845e5816b2e625bd464e8cfb1a0b0724668d8a511ff4d5ca4148d385da234c1dc817b07b510566848f990829186647c935b296510566848619082a34146848c33184623cc11f823b16e62bfc47f88f123fe4b648a348ff9866308c11d8aff047e2dccaae8cd0882b342420a916f15fd23ce47f88f30dda54328b7cc3318460e8c9348903261e45ba934cc3318460e8c11d86a11f3223ce3ca86e711fd10566848c33184649a45e5955d07421ca447888f323fe10545b952699a121a8452682fd263223e445392850d3651a430d92690d8d4a1667d931911f24d6c0b596f50392520c64e519d91f64c628b7d4f51939451e3388d009f3330cc1d78c22897f0be425f4cd197960b849b88cfa8c331ab463244158ce234041d792d887cb186430983e5082933365e587ad1a0a333447c88731866308c1d088f10d46124c243844b1cc64b44c10823716e622d4058847c942b091c50a4ccd986655746114c3398664bb262cc22f03d130ce619816719bd31367ca90cd032a410a619c1530daa3272613c16b2b052ce697a91ff0a7614e433686f10f2929b63549284943b61449f685e907d5285e227853a942b1af495347358aba51e2399c09300591bce3c097f08c6f0724a4146358752625466087ad1a0a319422586a3090e11dc201840923e634022faca5b1a12140c66b41f382d600ec01c8336839711542fa41b987765b5a0b5c1f30372072ca10816a8b37) (ReplayFast.packedGroup 6 0x565220ac3210c360fec341867b0dca120c3db93610a02188c2ae941711f61f2c450861f0b2a1052450c5d30b2a340a311c6830cf6186c1fd86e50882188c03885328c47140430d867b07f61a0c37284832cc2228430f86230c422a1c54584152a1e505c7278e3711f61f2c93e859c9143120c2e98d0311424e8ca0b536187f6186c33d86830dca17442ea95fd26c122862e995751141543e2b1957519e94d861fd861b0cf61a0c3db86e509061a3433d85d3276657dc9f3856d11f24d6c95a83f5290611c47228e2d1d1e072405282650eba0a0458a525f8ba2543c92f833a86430f5419095e30cf61a342e885d30bae0ddc1b781eb26fe09fcb0983a526c1584e58a861f161d57e6915955d15910c861fd87b307aa174c2e88d0f1a2a1cf433d83610d1a171c2eb837706de07ac9bf94b504fe30b458483a105f248ac47b8321194d57de656861f1965578e3d983faabbb5bfc965556f8e121c542e985d706b20aaca8752bfac263732739d6371bb9363eb30871503e61a342e8867b0bae1c04199956918b24aec41dc0ab05050fee95f868d0ba219ec2e983fb06c20dec1b795e70cbe55bc41d8729296a39e41d083a5166230e4564869f0e7a09fc1649592907755bc2e985d10cbe579c1b0868d0cf62f545ed8be10e4a1a7cc0083d511d239e413f977b156d0fee95f85d70baa59841fd959d2bc657e46c78e551b2204d473995f71c2208641b3954f107603ac07787e72576372408b95db02c62f0c3e28b949ce717442eb85d52a1607ac71d80811cf25a7418b83fd2cce2f526c7d2bf07f65674af195f92cc21c2434687150ba219ec2eb85d52ade1ed4aee96352a1607b419d828306b602ac01681250b0e363c72883171ce557762e885d32bb958d61fd9638ac230be4abe823b03260e4293ec139019e49f2afcc5d10ba600ec4cc8a6b2bf229daafac3192a9d578e1fd959d2c12186cb1c85d117aa48cc5d8559d8e2a1c0419a43fbacc21c2434687150ba219ec2e985d70e0200e41fd959d01f2572c95d833318b208bc055828305ba58d2acac3cf06ad0fee1fd85d1194e1c9c380959524fe1ed428095a1ab4233f2acac3fb0ba2329c95f85d31a1e1a7c01c96610d1a1754380956f1a2a5844a5a8c2d07460e845848bd52ad24aec05583ff1a8e3a542b884650cb955ce2ae9575119951f60198219268d23362b4856f19c12286681856319dd0fee1fd92bf0e121a3438a85d10cf6174c2eb95cb06b2543cace83b905560cec105807900fa047401080fb016e09fc450861d2ae62f6cba58b7e914336c46e4819b1ae10fee95f87150ba2174c380830f066607241fd865f2ade1ee49628e550b1606d4451885b1bea228446688f7282e15c46598cad0d3e604436382132c450fee380871506660724ab4966107f61c9495f87b524be591caca95e328f9565601c87752b2a55d49a28eb91d220fd4afa55758bae1754aba55958e121c4c38a870102ee15d4b40830287f70fecaca56478ba6340c64f861d246557765ea861d17b55656b30870124fe5774aca9301045e526ab11c0cf1979497e1b787090d1a1c5433d85d30bae0d64a8783b93156497c10556118ba2174c3ac865f1cf15676384871506b2543c1dc959cabc74afc380861b24fe55baaf0c2f907420c7aad7cd79098a38b2acec22925a556562e885d32b2301ec03c8662ab0b03e401655838e4a4acaab7c5d32add55d6aed931caae717442e99828aadf55bc317861d1a3555be2e885d32f163452ab6c7090e2a0ac41568356aa1b08ac0f454e1ac463ae2a5bcdf52cb23752a30ce0d0bba3a42a22c5d10baa0ffaa10cde31a7236f406481332ae54afe2e88d130ba63464346867b0bae4afca5a8c37288a5184a70837706de52dc0f59420a9c317446898a7f1506174c68c94e11c7e37747158e79044204e4067861f0c4249f2a70d4e107422f7aa70ca8515021a3433d870107462c4c1419495aad202ac95d5461a8c20f3ca4a54618d1a52d461b85d11a26174c68c87150bae1c0417182dd03d22c4ca5b833328c1525634694b5186e174468985d31a321c2438a85d7292a2c4ca5b94c9abc60d5aa5bc36106f60dbc23c8bdf0e3e187c1cf82f911515256a22868d296a30dc2e88d130ba63464384871505d24b4c1ab962706f62f7c23c83a10c3e39e2a22c68d296a30dc95f87090e2a17442e9865f06f65114a4a835707b608a416e92d2a92b174c2e8865f06f61ed46838d130d1a52d461b94450e4a186c33d83cf04fe0724a3ed2c510b623dc90d54779c0a3a842ee8e8aa8a70404b3454458c36174468985d716263164a4d8bdf0e5a58e417c839f021a20da95fc1a9288a4afc23c868d296a30dc2e88d130e121c541e883d906ae514c5899263315651861d18dff03a22f7aa29c68d0ba219ec2eb827f0506497c0f5817b27754afe2e88d130ba634640da92bf29be32c2a22c5d11a26174c68c868d0cf60dec1b7865f08f2579c5ef861f1c2237d40e883d3284309fc58953ed862e0c6488b53d78882126a9d9d2bf06014ec6221916ea6ff2f845ea861f17b54dae0b5989728f94afe0d38c9e8c134c7c95f8608a633069c18042078056081c20b52f7834e27aa927ca5b0ec5493625294088cbb1c7431295a90f09196e32d865d0105451e37e870314f9439e8f28fc708ea476a786c71d320d)) (q (ReplayFast.packedGroup 6 0x380a3bbc1f5100e089c70c87f3267a1ddc6b095471a72021c054825b2a1a4f6470155478bae1744a748e03044e38640fa88070fce397418d94eb04b65eec0498dbd01de044409984e48eef07d440382271c321fcca098776a9f70c6c0885413809208c40fa933d0ba2175c01d95e703d253a4187825b1a72548cb20812b1b7a514c6d1477783ea201c1138e191c061ddc69c93d99cba09a4a754777a9fe1ddc72e47f39d1a17442eb80d3018e03347168d611a7253a4a7f8e5d1c061dde12d94ea879310741e44227867e39f41a18da3044e4b4c341868d2e661dda0fac6830d1a07d41138343067e5ccc9698da31cfa1dde1618197033a378cb6f8dbc89cb0f4c6f14407882e3a2a1e4c5d10ba63a34216935f1d1e1dec19743c78ba2174c35f86c31d2a1ddc32f41f59c320f1c0fa8e9285df0dbcaf341f5868239f440985d10ba607d402f8133026e378c74784e52d023a2c01082ef1d2a1dec222832e85df5ae43018d6103f6035caa341f5868239f440980310ba2175c17783c90fe63a54b0396ff03ea06dc701803b2bce08b40f494131cba4f646b080c50182101a9ecc04b0ba61754a298dbd07122cc43018e8b09e6106a0fad55903ea358414480ba8fe70bbc1a08e7d0286012c0228813046a1fcc70181b72ab207d46b08289052202dc716801101220cb469c841d2de61f3a3f9c2350ba2175c01d966301064ec420e8e8d0f9e033406984079a7253a471643c98422085471696f91d290bbe0a1804b0ba2174c03d83c9041e084410a8e031c5a3a5417793d8879302fc03d83411cfa011440985d10ba61f3cb038e95065e598c3bd8e031d1e06dc21695591d1a036c6b043c79c32011440987f300621c2438a870f0ba61c046d1835f025603b409084d3078e38b410883c900f602fcb7193910f9e35847458293080e53ea1e4d737079235840ca8de2adc71c2438a870f0ba61c0403d80bf01b64e44b7187ceae6f0f246f1818f276a36f2b99c231067e4b4c1a182ad1cfa368c0d08d60adff011410a87ceadf317442e987772c9d5bce06680c11d1a35840249242adc73a342108e8aac0f1074b0384250923124474556cf8e2a1c0419a950aa72703b49c956c18b823a3ab4ec41d2a1e4d7a119c2330dbe198ab4bc0c3019e355ab46c61f0c3a11e2b2cd659031e06446a556778d8e4ac43c3566b8ba2174c3da87b70cbd59a634f92b2accf59ac6ef56599b2a066c6a856538072175c2ea809901f600b2b23c23b3099525638a81f30e025252b1ad6351d2d584eb098de4ac6b3aac3018e1eac2737443018df4ac1f1c94b719416ac0f10ac2188e8eabfb174c2ea8416abef3a2c2ee8e04abc7099c1348df8abbb34e469f84c51a4556beb038d74a57f4afc6fa55a1ab5e38d2acac68d0e2a5772ac2c81f04e155cea5996772af9543e119916eaa1b17442eb950ca6c3382469584651c05188e69c84671d190fee6ea82631bb90c863118321046a0fec34685d10ba60dec1b786652762579c2229295296a4d34af38dff252a17443db83d71bba58dc67e8bcd03a22c02190c62306421a349b0836f1cf252d49a653618c460fec346867b06de0bb4af3827ea69b4d849a652958d1a19ec94a5361874a0e8c5ca527d9a6a39742328e64a4bf36c40c78dc89ca334a46ea82651b99391e14181e89c7f0a4c6e84d939b2635340ca8db29b1f37346ec83151bb92a1e222916e90770894969462387f6188c41d87090e2a2a1c1e683569077188c41d966107f61c2434687150ba2174c38081b51ca20d643d98333296a38fc7238d8e9c7f19ec346827f0e021c541998ab715922524b1c83a101f205ec6ff8e3f1c565ce495d8d3504320214acb4e5187a2188a723d639074a05ec6ff8e2b04ca34d270ace271bf609946984d0f843208746fc4a878ba6175c17882e70415188e38a870907f6188c34694b50e0220ec38a833307f6174433d85d304fe0f6c3d987b707520ee45438d0f1b1f2f545f08bcd17b6537c5d84d0f8ba248ac1d288f11bfe48f40e8957d18592a1e55b8aa12e8a2b2241dd66106420fec35f87090e2a17442eb85d5007620eca8581eb03da0cecb04820d04b60d5c1ad8e551c760f44b2d8e791bea29bc09c882b107a0d9c18b80ab2b0a364241dc3fb0ba2175c54387150e020cd401d96610642363c73c925f01f24aec41d966107f61edc0e498db007655ca41dc68d296a174433d8c2d074620ec5844a8b8e121c0436e877c94df087406782da86430fec3d98320914338543018e4685df17442eb803b04560bbc0f444918ba617542758418882b15bc3c543218c360fec34185d10cf6105468a871d11421b9419085010b7a5682190c61b0cf60fec34188a10dca174420a8d150e3a174c6878a6b06425984384871314de124421a8cfd18de55cc354921b2c2e23e495a8873247219840528ccb09f613d409285850a8a4ddc058938c94df2a2c30d867b07f61a0c45086e50ba2105468a8a6b064259843db8cfd24fa1d742838ccb2c1a4ce409281232c1e29bc07080db1ca24e342a28584a4fb0fec30d867b0d0617443db86e514d65984ab9848324f92a2e4508a8aa4fb17441fd87b719fa1c74c4f4a8b87f6186c33d86830f6e01e404084950dc9228619088a107f5105619083fb11421052543c22b05da07a2450c7090e2a188e17882e725a6) (q (ReplayFast.packedGroup 6 0x87c10b821d1c2258bc72a4e8d846a4c02745ca8b0cc51fc602587f0905b06bc41682d49cfb033c0648d2e9cbb04ec0968da89c9b063c6934e1b808e011470d48e791ce3a6a722c1391c9938b610692d31bed3866068965c9bc7326430f8c969b7b0c040d38ba69a733accb388ea097af0874aa74bd18ba62f4469c968d0c5e2f5a119c5d10ba608ca6c1cdcd122a37440db80eb012203546ba95491bba1f94a7d4d398ba658645e84aa587464dd21e6c19f079a34da370c5d10ba61b849cc48e79d5a135c6d5473387461e32004d4450011188e5c383a315490f1e35f866284630504a6141f5809604043994009801207d42d58e92801308c474880091b060f1c6de81750c450f1e4738de3078e054c47382310311239e0da81f4846307d42d08e9283eb00246c185d31d2638b426988e71d1e38642798e8b008e108c73e817702fa06046de8e5d1bc634e409d802f019207d4b2187df267e1f4c09085931d1a08c4722962f0686491c6fb4e7d8012360c71688e71c0600e474895752689386671688e71c32380e38487131b47012c02784fa91cf38b474984e91b46239c7168e9309d2368c7018e910012360c345871302de15649a24e199b46386470193451d211fce3f983009c5b00246c197411b46380c716931d02de239a716c5811d25336e2b48cda9c0700247018d829c3300246c180392aea380e0be88e791ce378a6b0c04928e533de371953a949b1104b1f49198296110429848e78012360c0c781951b7a10646b047f38ba2174c67b47f181f24aea3bbc0f92d01124636e865e88330124b2944078ba6175452641f584b609a41338e032a1a38b2090c51714b6146a004c00903ea3914086821d043238b4b678e028013002474681f51c8a04d42038da301da1ddc088812101a655bc716412181da010c74681f51c8a04d401885d30baa1f943f587f1262e10742108e8b0832134c090440780123a340fa8e45026a00c402584910fe61fac47384071ac201043e788071232380c18c9689022236f4075800b03a61ccc92c8d388e67175c2ea80370e6524660048e8d11ce12440fa84071ac2043438a8701066a07d408696cf1c5a01047228135006217442eb833b2c1207b470c8e9504b65802203c7f30fd6012c0fa8e45026a2464701803b28a636f40778407022124663f987eb123238b40048e8d11ce124402581f51c8a04d401883192d1204446de80030016514c3e78037100e34e413281d2923307d4722810d2d9e380cb448dbd2ada5c42473c0d301a238b41ec8de28fe70024746880b11ce034c06387f31c5a358470c8915844a0ab496948e780123a3424881f51c8a04d401887090d0619ec3809317008e01140208e8b1c3235844738081086e10e49698e8f1d2a1df4156875d1c5a1b94361847891cf00c40048e8d092207d47228135262e011cafe8e8a89231074216842109223a3a004c1f5001236f40778e450eee08c4aa747e38112032c054477783ea101c722400983ea391420380091bc607d408687150bae175438087771a721f8c70183371cba596c1348919122a05ccaed8e911556159455347e38eee07d4086868d0ba219ec2eb96cf28260a0c0f64777801205c46f140098012030c3bb400983ea39141188009080f0c5c72e42318ba2174c1068221043a3a5471686e10886198a004c1f51c8a04d411893d91cfa06bc20387df1056239c1e781f5021a1c5438083371c06391409a8e2d2842002469c81791d223974131856d154d002601882650152548c48b80090fc61f3aa10c68d0cf609fa473c1f5021a17442eb96cf1c5a504c0f6833b04b6239c70c82d505120a4c9ee8d60a82707d4086959c880f07d4a098e44846307d472287fd0462380c203830f2841101e0fa8e45021a5b3c716821d026a00c42e885d30bae1754b0481eb1d2a0204a988406a84307d4722810d0462380cb678e2d043a1ff4a09c83d026a0d9a118c7fd107a089e09a821906320d9a0fac227046207d46f183cb1cfa4f660cc877689cb021c05441f589ca38b4118822703ea4cf40b88e5d1a72099c06580a9010e1ddeb8c8d6089cb08c40fa87e70ba2175c2728d39006e024ca748e031cba0c6c0b88de30266044407580ed2576012c6d144e583ea4cf427287771ac2021c054825b2a1a4964701477789ca1ddc0fa94131c060f4c6f181332a4649661348e5c89cb03242724777861e579c3bb43c985624f72118c3c91bc607d499e8dbd046234e492c83d31c59496606593d92c810f266de8133284108c66de83c9046238b492c94219cba03bc0fa87e702220c3c18d95e71c0549660a6822701c200dc0fa8807026e04ac7478da30882496499c8e19045a380c72e826329d508c6113803701de07d43f382312842044409b812b1d1e368c2209338a843175c2e894e90eef380c18d8e5c8793378c6de83c7aa2206446b0422783ea201c01882271c3201143f987771c5a0844a7b8de302660f1c14482931ac258aca8494f7044e38643bb8e2d042201141e480311a724f64a1055098eee38b41138e19006201140fa88070fe60844a7b8de302660f1c1498d6105124f221e3ce8d078e0f2416c54f78eee38b40fa8807044e38643f987e7267a542469c81711b7a05fc748931d29ee5b049a25509814a4f64b208dbd0c4605cc74853d98ba2175c12d82652a12) (ReplayFast.packedGroup 6 0x3146d386e11b35016e71b80c51ad5016600582ab001201640bd81811bd6016c2318de680b70aac005805902f6016c0ba83d30bae1744a74800907da05ec37092bf0e2a05d434692cb1bba174c48a83cd2732584c08c8b3107422f3a02dc00b00b205d4155817b0e2a1a3496587130d1606042ac8deb00121c242e88dd5018a034c6a88de7079a046402e84c11bd2016c33d8deb0d1a09fc6e683fb0b4a1dc202ecddd0d1a19ec02e827f1b9a0fec053caa707422aea02ec7090e2a174402dd62f06760d6a02cc00b0556002402e817102f235d46f584c700b2375406295111aa101661558ddd1aea002c00483ed0e2a17442eb870129d201646e6833900b6354202ec00b05561c4c38a810b079a0f4c389871502160174005868b02fe156405380c7080e16fc9a2819b1b85029e389868b02fe15641e685d10bae35246b580a729d2355cb1e85bf2689029e00483cd02fe35ac2638d5d0e2a1c0492585191aa5017600580090d161c4c38a85d10bae1c0402e94e900b20ac420d817f249615640538d691a9235ac6ae8d53098a146618d85691749029e38a800b00ba0164158841b0e261a2c0bf85590e02175c2e894e92496002406384070dc2029c7598d8b1c1639a475685dd0636582a203c19b1b7d029e2eb800b0ba253a400480a50b5a101c37080a71b1a35dc6c28d9109825b12053c00907da174426280a71d42398470295f72c75029e07680a688370aac1e9d6591b650ac62eb85d129d200241f6870105561c540b88de91aea37346a88ddd0672131402dc31b018e2ea46f386e1257d01662eb800b0ba253a4155805900b61c4c38a83cd021605c46c1405d8e26002c05282ab0e2a01746ea8de91aea031406980ed1aa2379c9cc83cd0b5a37940858161014f135c158405d80161a2c389871502fe05c42ac810b079a01740538d6909ae106a053c4d3018e03147198e35080e135c717405d80ba0f4c20d80c7018a38cc2d680a68837355c6b18a552c790f4e389800b014a0174384840309f6029c0628d4901da35a406982b0879b00dc2eb85d51ac10ac602e80090ba2131464092530a3231f42b0871f0f0a4adcc0c40a780120fb471a8d792b4238dc07692530ac631f2005c2ab00120fb4346867b0562032c1e6841b0b5a101c0058e2f1baa366c71a84d707a605f4ad08283014e2b521e9c00908d238da005d56f05620304155800b122a0f4c6a8400baade106c37083cd0b5a101c155805900ba016c00485b907a637a46e896131bca0f7426b840d0fea2184005967a8b7355bc15583d31b2916b6384871311ca13ea20dc41b05610f3615883cd083703341558de701960f6471943cdad3611041e682b101960aac05f8dd50dc6126a1e6c2b105560f3420d85bf0b4b16946f7441b819a0aac2e08de6879b0ac406682ab0e121c4c1e684fb09f24e642d78de6879b0ac4155800908360f3440285ad1b2a16e42348daa900b00246f485b908d23ab22d6c58b01960304155805900ba00242e885d30b8635446ea8de50dc224541ee84d72c261034662885d07ea220428b43cd856203341558de7079a168c75443cd801211a475242b19a4a0f3469d88051a860aac69480bf0b5a34f40638d21276a0ac46934a55880e239621a960c8837174c2ea841a900b0f3469d85d30baa106c1e68d3b1a4a0aac69487090e2a1c041588d2702e635049a2816102ca2392158c0bf033a066c69b8d21273234f405d80d3056234ba1e6c8051a4a0f3469e80d31a5e348c07682ab1a52016c1e996cf1a6258e4aa743cd9a860aac69483cd1a42201402e85ad1a4a348c076840300120fb438487132e065a6c22195dd1a7e13ec6a384d7190614621e6c8051a4600241ee8d25055634a402e80c7018a34f469786e11a8e0f346a08a550bba34ac1e996ce94ab002426383f710a21fbca9343cd855634a40628d2f02e60f32402c8051a7a034c69782ab07b234a2402c2ab1a52201469080c51a5e05bc1e6c3cd1a4d20161558d29080602fc6a1804900721c2438985ad02fa1254aba84411d290aae06480c3055658cc69088051a4a5c64726480581920aac73e96330dc2351c0618d21122a34b49cc8d3b0c06295402494531009295600485d10ba600ec52a85dd1a55201606482ab1a4e0aac0648e7d01863484b198805032634da402c2b127510aae73e80d1017e0aac70c8049012224547328e1f100a29646df937503263a0252cc5d70ba253a470495df1b1253ac12d80ae900b034415585d71cfa1744a748e091c32245470f81b70122016c05f954910090aae2eb8e7d0186174ca888a590556357c6aa81f5032635326aacd5f032e352a52cc0c32a2229649cc8d63001239f43708d710bae1744a748d530bba355430183d51ad235c438485d10ba61c043be8d590eba343252cc0c32a224e646b180091cfa1b846b885d70ba253a46a985dd006e02fc2e984411ada504c6aa860314b24f626b6c0c32a225a4c6b65421836e016cb3d5413809a4f66999956ea733174c2ea9538a6eb0ac405b46e188861b82205c3dd081539f673e95112d2d391e106821f0436391a248c5d10ba61242969c1170fce5a7a92cc5d10bae3894a748df69c8f1a342e8867b0bae391c6fc43c981b20f22923c36f2b953a5627d85809d27386c1a18da49d2303bc3ea4e8b8ba2174c745916e9d1f)))) (q (q (ReplayFast.packedGroup 6 0x4d9404e87cd247a20cc47f88fb0f9623e443986a1263e1e641d78b3119a25074a968645139923fe4c4892f2de226b21cdc1f30f660e6a2efc91d0bbe2232472c57109790e6e3e6809d10660e6c25e87270026291c4c9893d136615b41cf82f904760ebcc264833807200dc0da8573031920161fa85710bc91fd639885f88e5f004c0f99365097a1c9c39788f123fe1fd44b981d1263e26bcb778b308feb004c04e81f326ca4cec44646db875e2de2369c907114e62c2307c6a10d8d169601d803d0b491796a3393572431177e04e933b123912f60f99365002625f425e8927245623e4478935b23fe4c7c4fa96ef2a5a638c4f844bd897a07cc9b2897d0e52004c123936913f61a843c395bd11f223c43a088a723fe27d44028798897b07cc9b2897d0742488c4d1439ba6ca07ce0f985e5002623fc47c88f126b647fc98f87f513e907ce2f2801310661c7447f839b11e247fc61a81f30c361b6a0f9c01310661cec47f88f123fe1e5c1d488f7112e23e49ad85e50e3a0e6c2e4860f04b6177c3b0875f06c212f426088db05ee5ddc0f986d28bcb004c47f88f123fe4c7c419801311fe23c48ff8c3511ca1794c1f89d08bcb20cc00988ff11e247fc2f248ff8c1e20cc38e922300aa1cba472c01310665e1461a89d48c1f183c04e89268c1f183c04e801310661cec9848167277a24b2307c60f013a247402a933a8c1f004c41996d10d421ab43074833906602744a0483394021c9c00983b910661e1c47c88f126b6229c8ff931f14e654b410487550c36589c4ca94b314c660fc23c86a1258621b4377823725a2112c4ec4833874a01544ca4805875221b23fac3b92a5a08243aa86710c36589c49394b312f91cbe9158787074625ca24cc44d0ad2126237fc04327711b6ea9689d08da724dc4c7866383a2636a307c9d526d224822f7c48d2b51179661a89cc8b73099c88245ad832606447cf454f8a9e19d437f441b833640ba038d07329b64092009c0130f5201c20c2c72730e501c650480711332004c20d85ad14d6179451d85b90ae617bc0da81848bdf07441d2815302ce26ec17c823b317a20ca2dcc1d1074a28243978a4f0ada16e22f2cc15083516e647f878c8b5b266420d83a50e5e00ec01e85f30e6217e4540861b0c8a29dc2b8869f0f1a23e445386c5090e27722d2c7312859106e04e894880e34d94009d223002626ec5048055083601c42ae809d129208ec4cc82f91512519c47888fb247a1f2c1c881530b5a06a40da85a480e300e401b818d141201c401e80750b7217bc8c891a3098a17948cf45ef80e200f403a84c3098e464c8c785e58b5214ca2dcc039006e00f47f78ecf08d23fca2d6c039006e060a2d2ca4f14b6165a20dc055013a26641cf89488027488c20d85a52af226fc500807100de00dc01e8075002615e42be85450a6627ac4f084950a0e12148ef8f1708d24712009c013002205b22d2d223083616b4009801102da01c403780752af2628c2bc85450a5e4bdc52d8495006e00f42b58f1d2399106e20d85a50b5b1eb423c87af14964f9c47892f513b21b04c298a21314628ca2d2c7ad08361c842d287af25ee296c0098011002a005c9f88a7a8b4b106cc92841b0a1614662b693e730f623ea20dca010f5e1eb44f589fb0e3a106c47c88a70a32186c312952d13e91466c6189be883700e401b87850aba062a203c61b0bf227c21e9c1b503190aeea59839f26cd0ad6634920883a70be4397857103a509e63ab816b05fa1bca0e9c3a12e6a0e3204ec2dd2f91026e1d783a127fd01560b582fd312d0146026804b0e2e1c2c1af4005809a01243498687058d0006028953f000a1a5c04d800104f2418a000c045206a0ad402880050d2e498c81980011db654fc21a86db0da6573481c906b20b209942ee8932800b010479e953f000a418c06d926c800b0154835800503a5015604e80011db601442f2805483a7027415a80011db6014449f846520b217bc81982692095027615a80011db6011481a953f24c6074c819906b000a297c2ee809d2b9a416215ac0011db654fc04e80510d361a640208f3d2a7e573482c827920c6036c24b42798002119476d400180020104b158f3c83a708a421c860d0cc5027621a843320c6015623290588003412c022903500823cf415690390002010479e825b04ce53fc76d400180823cf40229035055a40e4144800100aa565ca888eda81375cf482c405180823cf402290352a7e36bc6d6805100f6026c15a82bb0d2a5a14a9693828137010479e805100f201ec02290352a7e36bc04d8041282a3cf204dc2070416499c04e80bc80a3010479e8045206a54fc6d780510135001600286c32071026e05b80250046026c04e92673036105a028c0411e7a011481a8daf1b5a5c7405c4005808a40d40208f3d1b5a36bca9f83d30d7e011481a80411e7a0ab411280d905ea00141ea9040800b09ec76d80411e7a096c000805100aa547402290352a7e00146d78dad07a6096c13c904b20660c540e943d3855a59d430796fc85ab0a4c16a43cd8d8610bc16c42b1843a588a02ec62f0d421cec96189072da223ac9ad959e80b3472423a91c280170aac00487130e2a17442eb8701001601646ca817f02f605c46d58d730216368426383cd1a96031402e8d9b1b6253a46cb924b0bba58ea02ec059018e) (q (ReplayFast.packedGroup 6 0x4ad4453846d0d9209741328e0711750056009829b002225ac24386a3089601bc03a8497013a18b400a803b00e600e414588f910e6229c23b86c50806186c00b9851041625a430190fc807318b401c803b007a447c7fc831b23190a2e39487870f0a11a41e94017802600ec01e861b0bba6072008c28b013a0a6c0088487090a1ebc523401180de0a6c0098073002e0bd403a8497002202dc3168037063a169413284171d8d0c7611c806f0536004c039801705ea1ac403a84970c5a00e401d8fe5220638c418e831b304623e43c3428b802e0a6c145893c882f00e401b803b1da23bc477d8319052a0a4c57f4017813a18b414d847b0e5219dc2428a470e5e0ea405a80170af615e450d93ab1459005e03780750536125c04e8011002602dc01b8017007a54f420b805908ca3b2a397c47b053619dc3169745136602d404e801100de004c05b83b7006e00f47ce84651d8519de14d862d00de01d424b8011002602dc01c85a5016a3c8c18d8f968b4b0a6c0378075092e004400980b70076169223dc06f00ea0a6c24b8011002602dc01d848708f6169605a8f6e88f718b401c8037007611ec13e8ff107aa0c547f4447b8c5a0c6c18c9167006e00ec1ea827c8517121c03780750536125c3168039007600f4394828b0f0e1e141e98469223e0c6c7fc43d3807200dc01d8ed106363bc2145c4870d62112c03780750536125c04e8011002602dc316801500e623e44788873114e1b24362861b07a611ec6b2840318aa6144145820b1ef10f4e243803900760a54147829318aa387473f8d871c0e0cfc18c8e48813b18b414d809d002625c454089dd0d4a1ca41e98a4f0912486c47c88a70f9a1b221e9c09d141219dc04e862d05362a044ee83d311f22824453872f118a2a2404e801312e24c3440782cb14d616944a448c5813a004c4b8803b007a186c3178a6b0bee1a6c98682cb12911cbe04e8729002625c4352872f25650f4e3168039006e0f4c419c7290f091f3604e801312e21cbe16482cb2f922522321c1990342407a316c29b1326004c4a7809d133201bc00880750f521ebc3e68989016e126c4ba8489016a4e943168fbf130a15f44c1462d813a26643d789890f521f34c6f899488c31d441e086508537027414d862d007a17cc01b803b118a02743d6894914d62014504429b813a0a6c3d68a888537027431687ad0c8600dc01d88c5013a00f44a483a50e5e52d41d986810bf629ac0e89111006e00ec462809d12920744009897104720e940378011016e3dac14d84608e5f00dc01d88c5013a25241d2872313760be404e801312e208e4504872f013a19de2b68567149e20cc51d4643806e00ec462809d00721c6c32187ad12920e9433b89bb05f2282447f855d0ada06340da8a4e91ff0274009897104721cbe1d5984c8cef00dc01d88c50c861eb404e8949074a1c6c504809d16b228ec90189dc8c870274316c7ad1331177e396948880b301647d7440788ce45420f9c3a10c0d02760f983b1080e02742ef862d0c8627ac50095d912064c3c597883313c9190e04e98a511e247fc5bc462d8e3a1c9c50045dfa6ca18b42ef8903261e62944be8729165e2d644f245df96f202720f9c09d00262564c5288f123fe2de43168039007607cc00989590c5a253c32196e70bbe244440289668c87004c4ac98a511e247fc33b462d802618b44a88055129e0ebc321467792da1cec3974643813a004c4ac98a511e248f48ff957d2bb224444b685a512ce203c4aa462d880e00e401b80550c860eb4ba2897d131206d441981830c5a2612321c407135a0ec404e89a3314a23c48ff95d90f6a26da303c3ad11fd101e04e86a10c0e00ec01e89071206229c98793e7091a486ca0086c50e36101a303c013295625642b898a511f223ec43987cb002650744aa43d38aba0f4a04ec09d0c8627ea230c3a50b92074423092190c0e519c47c881d126e22ea303c45d08d2561433b4461874a228c456885b25a2207c47b827108c2519a04ec643002600ec01e891d00aa24b449985f30d2e17dc04e897d1402256449385fb0c3627d41d2922b0e761abc9ff83a90c0d24ce321801312b224743218927123a0154321892d126627c411c86af0b9225741d28973117623e4597894092e7112c4ba495d84721abc9b892a711f2112c9ad895d08be48644ba495da6e223e440e82390d5e4a9c226827103a225065ac8984926f117c13849338c86004c4ac892713e22a944d1492f8e761d8a496c72912f9247601b803b11891926359864891ff08fc68048f3874623ca472c8f10e7647fca5747cd8e3a1ca44ca46438c861ecc02a8013322a1f3439d874112da265453998a511e248f425e89b72dce25044028a630d2e02723e6c0130e5e53743ca86ad12a91cbe00994af075e4ef44a88b5912b9190e02a8993314a23c491e91ff002625ac25e89b32dce24f44028a5d0bbe11e42fcc73b295d177e0098015007600f403988c304161cc432285f8897b0eb4a5441f382d648da04ec03b007a190a009c01329a212f2009c01303e602743da8a2687374aa43c2409d897a15b42c580130e4e01bc01c803d00ea15d404e8495090a40048e384c527e1027600984bd284e2712009c4bd0e4e004c472878511e21f3404e81f326ca177c3e6872f097a1c9c009839b11ca1e1447891ff03e6) (ReplayFast.packedGroup 6 0xbf401e4d23806204cc06787c0879b087c1e64d2182965aa2614c61b17222b14a598c28985730ac5c994b3158d3406b9e968b309e13d267bc42d198b04f4b3f4c83889a2cbc2b495b4990304341b0833498fb077c96a4c6986b600f4618c2233025025604a80ae85ff4f5412582ff29021a6c0f297b897030b2cbd34affa5ae63aa540c02f006a2a02539c5690f1525ee2b8897a934729cc4d14ad581be0bd2418c0fd2f311906320888910612a963a497ee951300d40188a5b006d2a06246847094e74d5c5394a77a9b2512a539c033006a1c942f1426d805e00cc136447780660114af484768fe30c5caa7401180221fc2535c0112b29298e00895748cb7004432d45478022151a43ac01110e92976008978094b3004499a4a5580226162527c01123f1292e00897ec948f00449b14a3b80225062519c011271d28b60089774944f0044bfa4a2180225e5250dc0112f492826008977294030044bb449fb80225d4a4fac0112ec927c6008976093d7004499c49e580225c6a4f0c0112e092776008933293b300449fd49d58022576a4e8c0112485273e0089566939b0044a6344b3802212ca4e4c01127112716008938c937f00449bc49bb802247da4dbc01123e926ce0089330935f004495d48df8022237a016c0110059020e0088082880f26bc203915908ca4552203c469080d26be77e8efb08c63be24d6c26704c63bc24d1c7250f1926669cb8786932b1af435c820a932709dc1b7943e931f004422092ee8ee71d243b9498985fe4daa435c3a110d50e1e0198386813b121c04e498588863a2a4c1c7292bc10f9634383e491df175c477497d8e5647f24bcc71d2b5525d607796508817107c20541b98ea206e24b9c6a12c3522d61de88b486e705ac1b9497182d65bd24b6c16b2ad10ce60b58338866b05ac19a473782d61cda000c043000125ae2be8ef4901b05ac40648278e9a209a4b4c16b27bd0a7e1de829e92cf008cc224963875e518a4aec7552ef125660b5924a92ab296cc5d495187624a5a4a7c72926d9252633f989c92831cecbae493dac3a002249bc56d281d22d612388b48c1b18349c8493382d65a0a496d30f2ab9247600881672b6e5e02454c1911e7517ce2b1856d13cd0a6e2f989df0536294a3e1c199034240a22f9c5f305361f0a16ac211279e0b52451c04d0096228a3e1c7c30be6273ca02891c8f8717cc3e188a912f21ca448e8923b202240a48ec04f29564c7c4e991f312ad22a62f9829b8092012c2b7848520c23ef4027829a8f8717cc2b787c3009e012402588a9090a41847de829b85362e02454c9a11152248c1d18c310f1522a600f97c08537013c024804b115211d414d905c9153013c024804b20c20a6e0d083d105351f0e2f985d10f860124025856f04f2161c7e3906903420ecc8dd45f38f86272c45485870be627ba47fc13b02721d8a2f9c4af009e012c98c874909f6247400f8049009601b41fc857111fe0fd452185f31492121c7de819520c1249e2338ec492433b5c2339056923b15c498c804d003e012c03683f911fe0fd452185f31492121c876877907a20d5247fc04f0092471c7d68475238122a647f88a90fc523fe48e804900963cf40278fb700d201b44f793190f8e284429588c589ae47623e3c04f009612bcb8647c38b0a1f1c3e18a2913964dbc22788a90fc623149788903258e23fc48ec04f00960654488d05f08ea418a47fca2900360064024804b1e7a063c7a8853f02da127c2528a11228e48ba462c049009622b60cc81971e7922a6027804d00920f641e89027057a0ec44b247c3809a012c3e180490096271c2b18fc720d206540d090f707a246ea438c04d0092012c1dc835507aa0af23e1c7c310e21f8c451c3d107ae0d52438c0490096164441bcfbf032a418a3f1c04f009243bc7b3847521d11f362c690ee8f8f16145298a3f13be15843e1c04f0092439a330c7c7274e1982397d3e70cef4aa4c75462d86921c6219bc16b066d16960b595ca8af7099c3f144d180225a92265c0450f8607da23dc5dd098a2ea223bc21705225b0a236c3dd083e0fda192c22d0e320c9440685eb0cd20cbc359932286fb0df4a83445f8e961df220bc07b00f2199a1e9c60510e211da1cfc355293e0d62199c73b0e8233b218ec71d0e4e324a15dc71d0e524c4214dd1ab1f4611d48d8428b888233da127c6a3114e21cc243824e813b112c351847680eb0a54149913080e73e1c7bd82911f4501be11c82cb04d5015665381d10e5a0c3c12d8a0b05f208ec1cf805529660aec41b88a9114622b409a821d247a207c1c893d101de1f5420e83f10802444cac6919480ab329c12d8383141657e41cf823b05f2074439688f911ee23c49ad881d106a48f490c826b27a2578419183910856087409a8e90807b05ac199403b94b64c642818c0c80731234b53403789a21bac26540178022012c9aa40158e4e159c9d697888023015400840139ed20a4c8564011813a18b414d8013007600f4008895513aa1ca435287af0f5227244ec848d2436005447c8921114e1b1430d862f301e273200ac0130022255414d89d50d4a18b4394806f00ea125c01b803d00e6096c11c83a505960bd477d91511c6211a422f92ce80230044009829b12d61a8c3168487002a2444225806f00ea125c04e803b0f5e48ac4b188f90ade))) (q (ReplayFast.packedGroup 6 0x3f647e950fd831e065c84a482d819e20b279fcf370d863cfa82ed05d20713f960698fe49e2b087c10b821d215a443a788cf150d863c42854d0ad215143a604f802ca197175c38c50ad841a574c74a50a9843208848835073884e4d1a836c263077d3f667e886c31fb140de85786c321953fbe10c83191fdd3d6e40381d69eab3d5418a8f5aa02f01341128082a01701049a44f8d9f1a065c7964f279e4e41fc0d0900a9e4f067c0cd90369e2f088478b4ee1a02e065c8484ebf8046009c0b64d799af23b82686c42707ed18a631d86330c523432740ce7d1d0206640cb8f2681833afc7ab80c11dc13af68368ebd20e5417e82f8f609d7b03340638ebca0e73b9c0608f60a0db032406880c31d8d417e3e190d8a0bb06547c4504fa2c216448ad5035a86658aa819d03322ae4572819c5930b1e4562196c43b06593afe06480c31d7d40962228530a0231c74b3b432d81c20cb2510ca2107d5400610e8fee9feb1234b804fef826a552c1b64fed84a64e541604fe5818a3d827d6c66717ba020a7cec19520293de61c48ae69e8f01347a34f3580823cd257cc26515f13dbe06280cb1d793dae0ca906a9e8f278401681bd06713cc60ca8fcc9db7065476d4f29832e3cfa791c19503324152196c32d2e113c7609992d29e2f10c4b224efdad6e049a08bc1352a9a045a77dc69b1deb1cc49184ef3831e371a778c43709d605142984ed18b163bc43c08ed09de31e042ba4ed786ee020a768d3451d6d3b3e3bf87810b0518b6ae5816b0c593b160b583290e313a5674a8ec5043e08448964ec59d2a448c10a913c9d2b084c110821d22553a4618b831b221120be09c947c8fdb60141c487ed105e0e9a519c30514653a2e86d8fa1032a413a743c75309f53a068089073032a3d1a73ece7d033e064c0ce8f289cfb01c40c8818f1e6118b6271862c8837399420d818f1e79399683e841b1ecd393611c844f0d62393445d889111f2398697493869c9b1bd437495b29c930e6c61a4e318d5a0e8c11d852d0f161bbcc5688f89c5f0e8c11d9229071538760b585d30eaa56020a6c14d01ca134270cc2471c0f174434d869491e708ec4794e058e861e5a6f7c0e1087612526f2c44324a137460de82af087e17b4931969904e536b6aab95b89b43053c295441b8322106a186c07d0619365e41294c09b133d0c83681952015236620488d910f64a3a6c3c11f20f6063c0ca8f4e9b07438c2348ee69a133d848548293216d2b362468acc962f012c0268354961301341148082960f48ec5bc4adb935a2b6a2dcd5c70b72098c1348efe8b7316e47794b05844204e4684836c959b121c5664b0384d22be62ee83be95e301ec04082f495cf00e4a5d8c2095b744541328f0880ab2ec4571805518052b3e18d847a9587123461b4aaf8b62635254cd01b032a3d42548c08100fa14aa4ddc3f5115621e401b42b7856e4e1434a49ab87622a4225fc3b1162d0efe1df8ac3076612fa1dfc4bf07722a646d08b09097e0ea41df8af913562c145bc890710e6513456749ab9b422c2425f83a913762c1c4d594ce937726ec4d5c90313562b6a4ddcda1161212fc1d492d929562c0c9448a9893570efc57c930f27cd0efe3db8b05135624144818897077e2b9c3da8b07125a2abc17e836f06e625b46928adb024e498c904835b0c4a1d5458143bf960a26ac4828897120e21cc4128da116121a8425f83a9137614042908b0715b61cec390875f0c36365c3128a99160608fc56780b528ae0a9436181f1077e11fa4ddc757160a26ac483887313762bc42bb95a70806027456749bb960a26ac48192c702b22b6cbda8ace935712fc1d48da116f22c2249ad11122c60c647f644bf9b422c2449a89ab097e2b0c18289bb15e24bb4a05815315321ed4583873b1b0e52bc5738903094a4b1c6c449bb8ae6059c4dd839c897f36b45838adb0e4e360c25f8aaf05fa0dbc01e83350f0a498c08688f72c4e21dc3ab97d515cd12fe6d08b090e761c9c1d0878911e247fc91e83af097d36b63da89aa9b0715c456d49ab95f215bc4d54847875e211a4d5cd8315862be44d58da116120ebc7438d8515e236b4a678b79160e1ecc5824dad920a240c43b892d155e0bf41b7833504f22b6c0868ae70e4e4bca6c2c3af02b24af26c1cda116122be42b78b5925da2bc40a9921d1b0526ae6d08b091b5a2c1c4d58d85158526ae38e8da116121cec2ae89aa9b5b15746d68aaf2a5e498ca4d4dad9b422c24394878511e247fc6c18ac3074222326d0cda10f5e2be26d0c3bb0f5a1ea4583871d0ade1e1447c88a7160a36845738acf3186189458186b92b5a4e945784da18f5a1ea4583871d0ade2c1428398e9159d366e10e93468a8f114c2a34d978c361894a968b028f4716643d1878a9b1314fc2278ace9b0f1cecc058af1277a2b6a6c2d92b1b0752ac98f8a99058e2c0a302c61d2965135639f92a1112e528430284d50ebd35e676981951d7d35de390924e9ae73fd418c91189adb2a142468a528d97123436543bf88065c8a163c6bb04a20efc10493092f0e0264163400d801a07e26b0c1a90b31356624698c09aaf0e6cc754d558d4e1a84a384d5384ca590a1fec43f07c60ff26a5c0ef2be9352606096409a8f00bc06593169a7704c421184d7024134de4539541117534c62e887310e31349e34d971e9a4b) (q (ReplayFast.packedGroup 6 0x3a20ecc1d905da1a640b281610f02161c50483cb0d9e1b74a0882491d06496c13f82830aa2631c1168def2bd61cdc830843526461ce415d892321ba1e4c98f86ad0d5e2d0276bc3791dad07664d582ed0d3205940b086cf03b2161c5048249318e496a0ecc2ed0dba1b3c1ed83a90d3205940b087812b161cdc2c38a092822092415d925b04fe15440ec90610e72248c3cb90dd8bea15bc8f549ab8b0e1f3225fc3af097e0e944d550bba36e46c42c990dc85831a0416047cd8f9a42ea868d0d1233d47368e691a2a4535644ab84a15942a0dd290ed7412abd0dd617e837529361d2cbbe4ebfae823afc0c345f58bea32242838503196547f67a18d06a3ef240c717d225261e38ba8cfd19f21a6164c8cc50bba3fa43da852d0bb04c642928cbc6cf23ed4346868858f0b22465a901c249005947f68f2859323d547e62c385548f9b47e43e690f4a3f3163c2c891e0a3ef1b5c0708094a3eb140c8ec50d1a1a2163486751cda1aa163c8d051c99ece068481750198d9e40628e3c591237543a62428c789d2f0ebc74b506f8ad6158464950198dae1a52806c19f0342406275fcebf206204048744f45a01a3d140ca906ea387111422086e4a38308ec42251bfa37e065c0ca8fa2a37f41440cc8f3a9dff033c0648efea303087c10e91809d430024215841f1d4146ae4f783f5148546562a287c6a31f12146c3518d8ade12143d15175991e0b1c5a5488b8e522e9a2afc55f1115458e1d5894e9d2f0ec45994e1f87562dd26fbcc3707562e0a69ec5631921132e6fb8009006a36fc74b8e1f1a7a3824b1a808907ba06dc265515da4be37d2159c2b32505455eb7b878a9e8712347a14f2ba8361e2a793cf271e5545561ee841f0819454642e840c9ccb1afca994a9988362a647324dc79be2371c0c88d6ea1ff086c1108e95067643fa51dd16914753a267448df0a28f292c1ac51459c763b9289eca63268926663508998a25b5edc86a441b82a6106a895c5631b09440e10795129fcb1d448814f81819e3f92552c20f2e4119662908aa4851716f414541e38cb2078a4cac2231329209e358882685ab011416a4115806204524b4c73d12d10f4e35483d2879b034c1e6409b8e52026a02ec72300b9197634f865c944f05ac5134a558ea629527a1c48718cd3cae7c08f2b033a3d0a744ce890326371a794c7412779190ebe986431e56065c7ab4b0d961a43da4d7c9af1e463ca2856c6bf2159427e84f8b4d0ac62d2a7e8d0af026a3f42893c78b0e4e500a88cd40d2d5613fa87dc7752e5542b606d93d69e2342b4788509f8ada159c5b0507b96020b2c5ba48a58186033c7c345e1914a1782789cf1323ca3c8483bc46523a5417695592af0c1d410609c812d208141368d991bf229d3c06780846708d245d2789d04d1e26118c78d504d88ce11a48e4503b8cf21a0415f5037a87e4ff41ab4ee5a1f642f436190ee9b073b946c1502da06e430a814c0d101863efa7f9d145234e1b0c8cd4feb9f8e43dc0ca90689fbf3fcc7f583151fbd40560998fea9f3b1dbc3dc41e383c6349a7b7c03126e53dae2b48c109ebf40b487b4f4b81b64f722fdc1dd0bf523b67b590fa856f0adc4764f33a0ba42f2060cf3301813d2622680149e2b3c5485e4f37a17e40ec0ca8f8a95372cc4558974515353b9623384631dc93b1e76c81951d8d39f600493471cfa107c74b454d8a9a5e0a6c9d6591b2538fe71f8d509e67033c7b7427784ee603a6c3cd871e6606447ce4f339e96063c79b464f8c9e40547a581a1211d193e799864f1e6d3cce0cf819b209914c603680690a6139467af8f490322063c7994d899b1239440c8818f1e5539467ab819b203d361e8148f61033641da454ce511b0e22a483d464f833a3e7a03ac64f010501ce03a807322324532816d09f031e41a2797c19703323cba7b2d02d03423d92891d0d92052067483b511f812602ba86bd3810ab542c685890d6a2330a5c893410b8e2a1c4c085511593c20cd2889c7a90f5e14a2887c06d00d214aa79ac0431e69438e85a86c321c5442e21e97a0a073020481c508380f601dc2974ef9806a00bc77c503980fa14ba728cd87203138ee7288e3b1e2926560de89949e2b40e40c790829e233c4478a90ff043644f27eccfd921d901d603a8072850b04e493d427b8cf61a3414241c18456070419d950684eb09d413d8694a21319ec3468282a16342c436190cea20f19fca244cc38cf2330a882d0451f2e06848c25103878253527f8c3a1158d3fa67088d911b92352c72a4fdd9fba3fa47f8831922293f767f48317062a3f7287cc3a1074a2ae2865d5a921531ca43c34fe9a2163fa418d91669eef011c02280411eed4186b5781c12195415e8308ed908d2415a850c197032a3e7a79ac0471e6941ce839901503264132839c197031e423a838c6bf091a5e8a835c57d02d93dae7b58fca9e233c548544ef99e223be2831c6bf0ba6197ca5b5031804a5efa804c04331d93946850818f20d538ee36190089bf34afc72883be9a5f002413e8d2f1c5638ec5818df8935f3da44d790309d0305d403849af83424382038ce8100e1042e08589aea06b1d4481a5013833a41c2804d09b031e418a7ecd0bb0d8643e27a4cf49032a404a3e1cf370f8641327a0c0d1085e4d1a73ec03501a241ca038c0711cfa3d040d090089fa7) (ReplayFast.packedGroup 6 0x401e3129010a0071ca4900488b8e4e222a3a3c7470e6256227e1c77907b535ce6b9916c8edb0a5414b91288aaf1db42ab90de9ec730ec2858c509ebf2c5c8a34975806250c44ba4edf805e08741338ede9e9f087c87f4d3d8ada34f22a6c1090a993d368449185033a411279dc22d06a93ce6622850718753cc64db87849e4b08b40f34f219802141c5fa4f1fa0e6448a78dcf1b1f4641440cd90929e3740347a7819d1e753c5e6d98ee1833e35425d1cba30a16140c5db4ba39746141c5d743ff87fe41e486d819d205534ee69d8bd7033a3cf2636d15b2136466c78d900318da45ea70cce19048e57b276fc0d3091a4c9276dc21d2b2d3b2e38087090ef93ade065821d0fb9195632a865301050ed61da8eb721b53afe21d940c9d6f0ed483c819f1ec5349e693909c9a77067c5eb47dd84ce1f742bd4d27a2be3c7c80291a118da45f2423c0ef108d31b64ba94d30af5080e33f86870dc90246048962b040600b23b6c5570ed92f5e7d290950336414a5b9d1b920ce067484e4acd8e964372537c43f16110a9e17e83348387070c153825893e33c5c8db459b9e72166a423c31717ad1b3e367819316e51b3e84a81991ea1155e2ab86ce8fd30b9cb8846cfa1fa406a2fdc6810d121b922abc193031e414a2aacedf2116099c84043ffa8aa3b821dac3b5212206447d043b5832606647a641619e623c9207fc2ab0832577c6b584e51a81000607f80010b064d1475a40ff94c600060b092ed02c227642c3800107fe47ac87b813b02c603fc0ba97411e4241a406481af0ffa4cfc69d91db076a40cc3dc43b5ae8241a479090f714de065c8dd83b52e225c2c367907723c9092e12598fe81ff488c0c6962b1fd603fc58643ff82c20f964ec934483bb3bac76d8eca83b33e94829819521bd05862c381d921aa058484685fb030d07660b081870b0e0ffc2c381610312077400090011f860e043d981d90ee20e8c7b541d98aae15540ec84550396558c057926307ca56422fdd741031e412a0eec58702c207740c3934507ff5d047af41dd8312061c5048cc12b961fa20b0c1610b0e00041ff934523d617ec1c0896d03ba62a22fdc30127664c646f6924d18fd0ffe0b0858700024d148d191eb1d6e17ec0ee98a9200e0404262906923a6135cb5591da83bb03ecc798a6e82c30774000815302c2161c6368381226e5db40b28a0913c2445401e817503be5db41ff84931e250776000913702c2161c0a990010926466c57397a3159a0be439491c082c3161c0a980011d7e07741c08161144e27c22fdcc0507422eca0eed13702a600042c38ebf2eda2824423873103ba17ecc1b8d26908f5db41ff88471d6e40fc24991d323ca4584c2f4847a326211c8d184c1234145861d097a2a26f054c2c38001226e1ecc636c3012766069c5fc8c6d15b144de3d98ebf9d7e33045044ebf86024ecc0d38ebf17f13d968df8f6530c52b365668afca2430dbc1ed45fb8d3617ea879c1db1a4942ee1b7967d1a4942ae1ed837b0f7140fe2b88eb6a0671d2cb705001a0020e949a75001971a0e8c556484797f2211c64f4fc3a6322fe41d18ad8908b1ca417c88449d7f211c75bcbf907422e9a757d73916613a9e84e90f5031e419a684c1311a1137b64aa8c929a1304f48104641827204b481f40018c820004ba081868e2337b43888ea68fd3544454c464180020624a8886408edb41f40ce902e8c8300043208a988e23164c75747078e0e1c441ac45918eda34242c8858d1ec60a4c85540ff82020eccc544001800219043e68b49031a1fa407f81632d6629ba07fc64100021f345a4818d01f603fcc79864100021f345a487e9031a29beba08fea8fd303fc9a246cfae7a61c4924400181fe42ec000849280070c5c2629000800303fc85d82ed01fe000432086cf268a37bc00146cf831a03ec7e140038dba0bb435f825b02ea47bc8b090f723d6474c803821f0276033c2188035098a0b6c992882b00061fa4089464181fe15fa000d6e701fe160c36e934505da1afc12d80010bb240cc8bf91ef22c243dc8f58a6f043a10c4320400181fe160c36786dd268a0bb434c86bf04b661848bf8eb723de458487b91eb23a604e410e8ebf019e10c401a8001264942ee2bf87cca06745fc8f7875d23d53eee95493e68edb40cca79876d216d342668490330b1e44dc1498fba8edb163485c47678eda1d9c38c46d38da62de24d5cf4321d10f963a383e481ff03fc4d54b91958a0e945c84e978c4a2cc26fbc7290e4e2ec20dfce971bed02360df90bb0b1a163c86c408b811a022c45d50dd82d6560279cc19703323ce207fc0ff092540661658b549f870634aa1827c9e2f3f0c0cc90f2975304f478b4b4981c2447a5a0c12f205527d64fa850b0a062d724facb530a0e2d224dbc7270e4a1ca45d446d784a20ed4b6d41c5a8d609640e2803c8aa3142cc4f454787460e945c440ff81fe26aa0ecc03d2aee1c5c2a38558837f42ec8d7859121b503fe0df81890f02465cb43869905da1b3c4db80ff282227d207fc187023a03fc8fc41bf8f6626ac0ec816502c21e040df85872d0e5db48e686e30dae1b3c36e9197031a550c08e85b930de54d4ac58f1f239e448458191ec837f07640b281610f02161cb43976d1412049c8cb818d023a278401e81bf20324e142b78fea83b307644d54249815a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0a405c26304ce34aa1fdc5d70baa15d44ea818285031c5419b89ec846704cc09c8d7a80fb00242e885d70baa1ed41bd8ecb04660a0403e898507f657ec8d5817513aa4d14752851b88ca350203ec71500fa08bc01e97d087f70a040bb823285030dec76587b505020fec1bd87b521760a0411987b518463ac21fdd0b92bf50a061bd8ecb0f6a002438a85d1066a5824b1c8bc507ea2e9a119c2330f6a0dec85d423385024c741bd8ecb0f6a17442eb90cd2bf60fec11984390a3a06249a294e91bd6393c70682ab105d0fee3da80090ba20a04afd91ab263a0dec722875921624d147568deb1d4a1ea40d780010ffa134c99f851a85030dec76587b50ba2174c1408a8b24510a061fd82811016359c0048a412cca064c1e796668a3b358c48a8e1a85030fec346871525960dec76587b50ba2175c1408c59007a0f3c8008ddd1b72064c72c428186f60a041fd81811d961b7caf9965b0232271448a8715079e541a1fdd0cd0d1a1c54140837b1c8a3b2c2e8867b0bae1474739880b0506359c62c803d110e379c6ec8d8f1b9a0fec6ea89171dbd221eb32818f2b961362405c18105011fae10982111c4d14761bd90b1219a0a047228ecb0f6a00241f6868d0e2a174433d85d703020a0c62c803d1a1e37ec498898b1c2a4d8418a927c89b3369c2c98da8850315741bd8ecb050249a40c1428186f63b2c38a83352c12136428e828089b30dec7658715066a5824b1c868d25961ed43ac84d9079e221cb338e730fc236cc8628389171113661bd8ecb0dbe0b2438a83352c1258e430d8e450f6a1d6412d8d53022235d48628dd91fde3732088d0cd001200d415596292cca34d407781110fd61f9c40584d90432597a26cc4d90f9d354e2e885d3178a2f1c5d38bc90e5659a228ed0cd06f63b2c38a83352c1258e43da868d0cf642c413f8d0f022a354c4c5851c822b37a46ba8db3218a04526a9d66529fe06446a848878d1a1c549659001110d04564bf811493db379caf289fc8fc3064cb32428186f61c5419b80090d1a19ec1408d0f13da359c3f08a4188ca379a3f0c00907da58a4b328d352c2a1194b448e330fd61f846a949eda16243343da85d10a3a27b44988a41100a262a894cdcd257e0fec1df50f18f66124a734c04b1cd142fe6f58dc3031e36aa705c27b0012174485f4d359c16164c7044af98012174469a8dff15f239e2875c06d00ce12526dfc2ab1baa032c6944d8b8982131c6c54d69801259042328dbe9acf59b46944d519aa2359c2c98d68a1c300241f6867b0bae08b4a3a50b18556379c0698dd4a10f00242e889e307ea284a734c0491b252d065a080089cbb00241f6927c9bf7002401a93471bce11946944d7f9bba04ec7344887801239a46bf93511b7114768638759001200d498b9347110e37a4862851c9a1f421c68782171bf5365672e8d949c8b42c47228de89ac7011c0208d62a19b002421384291d45431eb269656a18b00241f695aea17f37346ee8d29160637d285dcecb21732a2ca998984a16304f409d8dd8a10f343c7134d959bd204c46ca4d99808a010c6cc449d80da019c24e4de38602069c6f150438a520002815d26f1a4a0d543aa9888a02b180c50c5013a50601c263ed0bb06de1a5c0b590bb1a4a5b5c1aa875518f9290e1808a430c3e2912807c06d00d645ba6cecd9d1bb204bc6ca4d9d825a04e46ce4f638eae4374277926e8d9b1c7489b46ab8d9a1aaa7a2c1391e893ce679c8f629fa71e0492a4f45825e04f48154f2d9e8a3cb47ac819b20413cb60c8818f1e590d7e1af83589f733ee47e99013204539464548e5108c6361a791cfa71e4643822c8c59100e53f5618081a7228e30fc5fc8c9b253a325a7e9c1970326403a7dcd0cd2086063c8434e998282040a684c7a107b52d0620f84291d31190668486411682431235ac6b50b090d6e3ab835a8207049c01381032b313dfe70c943e852b0a547bf4fb395ea0b2c5b44e3f9c7e37527d4cfa9027240527d4d0c7026a3f5214ac29105293e56897913f05263e527c7c757073d3dd689491a093d30c040d389e913da44927b6d0b1205a0c5c7e94ef59eea3bd48f1842b2389299602380411f1e3ecc7b68fa914ca3ee27bac42d1ee93fee875875d21e13f9e85c875d217d342609d8d089fb712245f14f579eae1b0c7b44f75884e10bc8e84ef5885210c48e5464d806200d47fd45258a4e149404146458c8a3bd203ac64d00e93a467488fdb062a3f9a14ac2951ee926ae4d591fca28f0c040d38b4c9f1f011c0208f8ea24b10b493c451b885a146a4fec9fd2f450b5606282d49eff44947bf49fd8b1641c4a3f4477842211da4fcc9fd13f2205a627c485091a313a425c48910953ce62818f38a26f18943c292b1318544a68cd859321a9448e2ca875f0906186cc8850ff8596455a87eccb1203340645714efb86f6140422f477d8e62195c77d843d0ef9137e20488f909be23da87bc6bb304d426e43b97d4a1271d54ad2426f859608e413750918e3a1d7a840c73b0e86303283cc7270e3a300281fd1f3207e531283bc73b29b941ce2509002a0a7121c32e4bfb88964b02429c8530c7d18d6393872517f5137e3e4887d09be18d2253c5cd094e236a828c729279940fe08f94e286bf5e4c1af500d8c5e52ca002c45508a600140164caf890e32ba1e9c40907a5) (ReplayFast.packedGroup 6 0x4384af3825b01560c3cb2595111c4a025c6ee8d750b8636ca08ac68d0cf609fca7f932b1c5a025c6d98ee11bbd025e8638009006a0fb415587cf05721f9c6c08dbb2c3e025a088c36f002219ec34180a30dca29ac0c183cb0d1a579c13f80030d061a342e894ff05860cdc7ea40a3a18e0044001800907da1c5424890cd2162308c1be83352c1258e468781151b7a0444b1b8d350146599413180ef2b4225fc3ea437d86de060c001801114d60f2c248868d0cf6582413f94ff0d1a19ec13f851b20020cdeb3382b99e2e064c0cc8d4c814758a46ba40118b6e16cc0da80a3066e05dc15c83d5002255ba15cc33714d605dc051858b00061744b35870f057234a46ee8db320c6375475b8dd885733914346867b050642c486681af0ff64cf472e82b931563a546fd80451a5a384c2bd8db48573391433d86830dca1a3414190b1219a000c00483ed0ba2175c38095cb03da3c448ae837d1bf62f4415c83a1123d1c3e33d966b0d1a0a0c2c5800907da1744b178d2f1bf23a3c2d0870f12e2572a387c67b0d061b948588e3b06fb433400185d11b2a45746fd893d14bd0cde051871506fa126c1ea83352d9e596c19b449b800617442e9964e86fb1a3438a85d10cf6175c141966b06fa0cd40f6833686fb19ecb35868d0506438419bce5d0b420a0208ac715066e579408a4285800617442e9928d0935028e2c5800300121c542e885d30bae0604051964f29d20ce43db83d52c722f447598df51b220aac2628f1c814706040bc85a114d6162c00187150ba2175cb3587af0f6e0c8405194ff050a0cd40f6963917a23aea142c51b0d061a3438a83cb21c20b0c1428339097d028e8588181218e05e48668009006a1a3433d825b015609fcb25925906fa58ac14480a3268e20b40228e128b871fb46ef437da162431c8668009006a0df4b1693468b6b438419a451b9bba36e40c88d5c8997002401a82ab268d126e00185d10ba6563a1bece3f0147431c86680030ba2418c86289f91ba90046345868d0022028c06c956d0175000e1be80030ef2598220cc3a32c8d0df620c87b5000603fe701804f009600242e89087235615bc473407d9d3a421a001c0ff00fa000c07284410b7e1ecc24d40ff80fa000c07284cb01fe0df2265c0030b8601f21becde51d9503fe1eb807c800701f41ec80ff0996298c00483ed0cf6000c03e868d0e2a17442eb851b0eea0f442da870f02f60a0ca3a926306f91c3e00483ed0e121c4c38a870f0ba21c0419a906106760df22dad3450215146e3bc8002899729ac03e800307b201f40bf817d0b6a1574280868d0e2a174433d85d705061de419a81ed2c72397403e81a90ba2174c80087a90642165c44d8899261e47fc98f9417179d000e03e837b0832298c1ec800900fa1d643da93451d5a39b47528e4f1c6e000c6c6817b0a35106638a837b00fa05f419a8ecb2c1258e430d855d0ba21ea41908f3111f223c49ad91ff263e17442e98bab25fe2f3a1c3c0090e2a17442eb94e902f625647068acf1b190a0600485d11d76350c5818e0e81ff06d403e40fb9b16002203ec37b2cc201f43ba837b01f6002401a83ed0e2a17442eb87b50502052c2658387007a53a4115950d131e096c9af8a6303124d1420c8deb1d72393c6b580ff1d7a04e4110900a899701f4140837b01f61c540bb8181070e00f44b6822b138a036429297412add0e1e14095cb01f60decab7428180fa03ec145837b01f65b3cb1c87150f6a01f43ba800907da1c24346867b0ba6175c9af828114c6061c50d818d268a07d412d966f1c1a3ea4711800b070d0a166ef8d5f032236ea140c07d0eea00241f6935f06f603ecb6796390f6a1d6438487130e2a175c2ea87010aea275418196030a3a1ecc38a8337001200d44fe82811c963824155821905090f362e885d3131a539c4c8410b8d1a19ec13f800907da17447368e371d723834a30906c81f71ed4878867b021601f43bc87b50eea1d64004803507da1c542eb90b126be0f3407d830f007a132cc5594751c4a01ac3bb8a6303124d1420c8deb1c9e58b41424777801200d4a7f8a632c5a4d146f582851c9d132e858825b221205d498e93451bd638dc72794e11d1e0b6c09c947a81f70f3403e810b0f6a572cbcc985714c603ec9a290be879b01f43ba810b0ef21ed438a85d10bae0cd41e681ed03d641d4111825b221200241f687010e2a0cd4788935f216200d40c38a6303ea4d146ce8d991c6e538499243cd8cf6042c3da868d0bae175413f89c90f52061c03389d5268a161475a410b8f6a43c408542b98e2a174401e8d2f2b962be44d686c322b9042e03e877500120fb49af90b10ef21ed43ac80350e121c4c34687150ba219ec2eb8701021605dc0c0857505060c0cb0182b903da498ca3a830f0232389470d806b00f21ddc4e28d9d22ba02ec98b8289107e0db472583cd1c4d0ae638a87010e261c241819603001200d42e8803d1a5e572cbcc8d9d1b4a457401080eb07b6364c05e828905720f34265482f824e364a085c71500fa1de419a87b50e121c4c2e885d70baa1c042ba882f03da07ac83a910901562a444ea810b09d20c0a417c07d0f6a15d433d868d04fe1ea441789150aea0fec8ca8182922b1c2438987150e0253fc0bc830309d2364a417c5750e121c4c38a85d70baa1c0488789d50b0e)) (q (ReplayFast.packedGroup 6 0x3ae20fac0030922004404b913d012e000c00895fb0ba617442ea8deb1d5a3a94155813b03ea5ac421c931309a6543c1978e230fd627a20fac0110012025c0018301034e37ac2328d410e121c4c10b8c7f09f607d46e181912a2235aa10bc09700060c040d380110012174464b84651a821c7c47381f5263a4eac64541118036006400185d11402281430f89f281f7380c001900f009e013402580110ba63ae47118e9b11ce405204bc0fb2cd6025c75d87b7042d025e2d3809681f7025c2d38110812f1edc04b85ab01f6000c2e985d10cbe085c75d409781f6000c2e985d10cbe025c10bc571050904460088eb481f7004400185d30ba2197c75c87af064237ac756813b001210a407d858b127a085c6d581110086100c2658629042a182468542178022572c18782ab0b16491c72796171609044600880030ba6174432f8eb90e121c4c27d88e72c4103ee00185d30ba2197c03e80fb050a04442d58eba8223000c2e985d10cbe01f407d8285012f00242318eaa80fb000c2e985d10cbe00440048ead1d72363426282848023000c008806d012e0a1c0088e03012e000c807804f009a01ac34687150ba219ec2e985d700fa05f40bf817325960f6414181e9067234bc57c880b200224eca9a8e20812f000c008807d18ee004403e809702221eb424e411180fa004410b8e03022215142bf41119cd2004204bc67b0d06000c008900f012e1b941ea9660812f004403e821700060124025868d0e2a1ee404b87a1242a08cc1ea811102ee364a119c04b1b2a000c807804f0016013401f8049001200d42e88e2520c639f426c81951aa1085e001900f009e012c38487130ba2174c53e85311d3a288c5098a190c3e3aea03ec011009e012c00187090e26168453e8c3300f9025e7018003201e013c02585d10ba6287c5308a712d1a34e2008c7150e021c4c04b8709002205dc10b401180220f6404b868d0ba219ec119828304f60454697828115f109ee11980970006124413d423382fe0046119801107f509ee0048ea908ca350a119c7150e021c4c04b870902f2085e18180110ae9025e04b80112caa025c1ec8a6b012e004410b8111030205dc119950b2a1a25b417582dd01762712119c011012e29ac10b811102ee060424d80030e2a00f411985292c7e052c274807b023a008405c8d92846709ec7058715007a397444390008223126c19b96cf2b3a58e41e7800300120fb4b4e87090e2a05e408896030a3a08cc5e882e710760d5a119ce791bea39547088d911b920aac119821912e90446b67963900120fb42e882b9022239ccb3383890fc24afc5c742b980061c54b6783352c7236f210bc3d5012d0446b328db2815f039c22089dc812f025c0be80970022000c341868b0cf605dc05785292c7e470c2ba989b0f7102be04b81811b7e1a3433d828302ee29ac008855d000617442eb821705724e645a080af1c8a044435f82db03da07a408c80812e06271216dc68d0cf60a0c004803507da17446978d0f15f2202c1df9325008e51da057c55d0022025c0c08a6b02ee085c15c9399168236fc346867b0506002401a85d12c5e3a4c0578d2f1d1e2be440582ef0d7e0b6c992882902764cf46e0857b1a7d0bbe00884928573000c341867b0dca044433d86830dca1a3414180030ba258bc0578d2f1cba3a3c40587b90f420bbc15c813b1b823a8c7bc8e8485df000c2e98045127e24e44bc8942842f000c2e885d30cbe1b74346867b03020a0c2eb85d118b2000c2e9865f0c3605dc2ae8715042e391401e8d0f057201141ed87ad07520c8453683cd166224e4ab98a56842f1a0c00185d30ba2197c33d868d03020a0c2eb8c5902ee0cbc21c8e9307961eb41908217057236546bf8343057e0dbc25f90010356377a10bc5d70ba231641b782ef1baa085c6e642ef85de085c7158e351c66164c80042ef9bfe34d480042b9a19a36fc00480350f9e37ec99e8e731ace578c6b440af8d1a19ec13f800907da17448944097812e004400186830cf602bc53582b923860a1a15cc68d0cf605fc14181a90a02157400187150ba2174c32f8115067234bc57c90011016165c1eb889d2c72229c5e88ab31ab22ac208ac7150ba2175c2da81ec815f025c00880af0cf61a0c15c86e5238657ac08a8182815f0044001811105de004405783379846060a057c1790d1a19ec13f8097000600440888151066e13a416294ff015e0084417433782f253fc6c942b9812e0044051c003088a513c8b74097802229ac04b817302fe1a3433d82830352157400187150ba2175c1eb833503da58e46de80a307a20ae4241859911364c3c2e88f308573000c6de86830cf61b943dc8bd10aea56b45d18eb28147175c346867b0506174438a833503da343cb1c80030ba6197c1e887ad0642028c1d78b3117122e4ca6f8b8e814736047008dbb1a96390a04bc0110006025c08880a3022b1514c7840a38cf61a0c05180030022025c08886e527322d0400483ed0e021c5419a8f11218e17442eb818307b60454a7f81ed14ca58e415c8de91aea37d423d8dcc85730aac6c98009006a0fb42e885d3069a3fa4b3f95f111422f3a08ac0110006025c08881830cf61a0c05186e50e2a0cd42e885d7252a07ac04095ea822334243dc40978022308c05190c70022060c1e5811127322d047498493022a) (q (ReplayFast.packedGroup 6 0x1e561b7902a8eef1ca41d0955d05f220e23b9c24d24051dae0bb8a988ecf1c74ad8471f9b5e3bcc6f84719ae82060a38ad6b52f191c4ebdd81828e1f1b5465947098f6216cc1774701a3fe1b6a37dc7270e4a328a379c15328751b86a978c3129351b3e38283568a231d2c0b585d52abd143ea068d30814f151c05343938a364e1499642fb97ee2d2c8b18ba485df1ebc177857305f60e4c64898a511e247fc3da84790e764b7c62d439385f60bbc2d085730f6a157418e878511e247fc287855d063a1e1447891ff31d623dc44b9223296a4bb412a825702be00b428883b116ae1d5c1c984b32f2114463c288f123fe57649788c5c8a1f5e145bc83af18310bee17785730aba325451c8a3d19e6629447c88a70d9e306c2d087b519ea501c67482fb19721d5c2878cef18be4c34bf4861b2a5a2dac8b182cb17865cc457b450fb14a23dc44b88f90f921c9c2e5869f0e7a18944bc8f0d0cba60049f282130a1e1444247849f200659fa17dd8a511e248f447b889710ee0ad4bea979b0c3618ec3128cef2a5a2dac1d5916305f6553a367c2ef0ae63254c5288f9114e33cc91196e716d62bdc98a8c5e85df0bbc36794d10f6a00449568bff08f20ebca6746cf85de534400892ad244652ac5a842ef85de15743da94d10712300c3c281590d190bbe2c587b505de1aae3b286d485df1574177401582b21c9c17c83a10f1a0054478867531651a5635290fe8d1b23c497a935885df32c45038cb307121e1447c88f110e64bd49d08c8905de32b43a98c47090e093ca2386bb16a91a2e35093c28d070dbc316467bb11623221e9c74507a5194639387251949000e0018fd28c5b000c7b1462980061aaa304c0031d8917d60018acc8bb7000c3b34275800609d22ebc00321b9175600196a0856f000c15b45d3800618b22e8c0031df9171e0018fec8b87000c6d645b58006374204ac003012915fe001883084e7000c139432580060c922bdc0032a3d09e600182788a6f000c379453180061dca04fc003013d147600193048a37000cbab44d980065c72265c0032df912760019528864f000c193449b80065b2a248c003184d11ee001876a81fb000c07e440b80061a521fdc0030e310f3647f9346876b0ed445c83fe87270ccca578d5516ce2da45b28795300225e41d4836103e21d5c32843898e3a1c9c659438781a244921bec0250056114c46f433982024fa4ad38126866f000c9f496a084c30984113432f833240f2190c8e531490bbe38e878511ee225c47c88a71e1a25e432e97b130020114108848f05dd0c0e35093970f150bbe09e912485b73d1c94c416182c23f5a15cd43721e90aaea968b30850f0aec3c242858c5e636a140c68708aa2794309427b843e57ba119c41313c9085e95897e883eb4f4c94383da82a3121c5f84115890e2fca088c73b0ec1042e08586cf20fa067c7b3410b8d9e437a07fc36f054d03ee1d78be481e30e8442240918092024205bc1531a75028e2c585f4812f1c5c51d407d8c363d3a02dc5b1149900462b492ad25861b9c22686f1241e14da005c72b072500262b78e308007000c004806d00d2025c29980090022025c07f40098012004453180972689002604b800900b6002c0a780030d0619ec29983d92385016e051800300223ae43f9800b029e174429984411d4a24f4246848518d500260088a631d5a025c00581111d7200240b7817b1b86016c35f83d9002235047368e371c8e07d202dc0030ba20a1449e8a5b29a2339a004c0970006174c00885d114c6044475c8de300123ab421480350b8e363403e84c5026e016c6a084651d4a1b8c71b8e47019602dcb0b8a031956329464994cd0faa176c3a280f10df502de1eb800a80b700447568d8d026e0024262807d1d7210a400580350ba205c406e80fb1b86042c0778115022602ac3f3964b1c465bfc02d83d7016e52541e8975a822300440058009022205bc0bd8dc31a8205440088e6d0006174c2e8865f0d7e1b849d88e37041a07d606587dc82230044001800902223504248815188ca3a92088c0111b1a000c2e985d1001605c46e18e6d2c9e38dc1eb88471c9d03ee0058011070e39b204bc1b50017004400185d3012e0544026804f201e002c6f596130ade2912005c15103ea002c00185d3012e1744521856b0221002e0a88097000603ec00584d30a6107d60018151201e012c0248db1032a35c2005c003201e013c750804b0016013401f8011001200d46d58e231d363ae4096821507ba180c8a887c082a3025c10b80111bd60aac0fa8097000617442e985292856513c26982331d72378c0a8808310ea110474d8ea51d6a64246d5812d008e00240088eb9085600d424284650816350442e87c10442087c10d92591c9e38dc4c98e0c82a3002400882331d7210ac01a8129029605440a28d8d1c9e36ac07682210dfd08ce0018a8683eb025c0fa8217802244f20fac011012e000c2e88ead001207d452d83f529a2298c67341f58012004404b80030ba617440fa8de32bf637ac75693991d360f74023813b055610ac01a82850dc638dc10f806510ae21441fb821709a6533430f840c842f07d40048011012e000c2e985d11bc657ec6f58ead27323a6c1ee842b008e0aac09d8035050a1b8c71b821f00ca21441fb85db2c624eac5318dec83eb07d40088097227a) (ReplayFast.packedGroup 6 0x14ac8fa435b809a012c22e87490ef229f438b835a8c93162c034801f00da0fe4324845d0f8e14ca324c06d00d2162c295804f0092012c450817d0ed512e624c84b92632294c51487c718e6284225cc4990c9228fc024804f00d2006c00f804b122227142e085bb09ee47648738a0f0972130c28284d71ffe28dc74f85f502392716024804f009624443f18197322a4bc2324c573138a1924034806d0f6a14ba4e2c04f00963c0a324c04f0092439c00f806d23b213041fc8058893319244e58499138a271a4eec7b714f527164e2857300d201b40da87b52f5d27162b98049009611742e089c10ae23faa24cc04f13be013402587b713ae12644e1971708ba276c280873b1382159c3b38f0d0c365c8c4e944998d421262324c9df138a27042c580690092012c03686490a56270c49b8503286d19262c58069009e01b422e85330c921f1c4e98f29138d27164ef89d713821a8439393e70ada355c478990b138647fc39c879914fa0ea402849ad809a01243018f7d08ea44ea4cbc04f009247747e5847523d1254650f896b145d2126027804b00d201b429984f7009247644248a050a0e278a424ca5b0a06288a418c3a12da11dce9d1878a8ecb1a8cc5b470d8e76566caec403b80763c8233bc16b13c20fea28ec16b049a1dcc07e911486ff51a4a1793c506fe484227ec6af29ad1126a2683ab10de489494943e1886209ea1e1c6a30896121c23e43b78d5a02d441843998ade486c47c88f111f621cc8ff87cb28390e5605e8950871f24cc1fd40a1871e2e4c27e8be10f5e028455a838f172619dc5e08301076e482c0a9887f175d028605084790cee2f043db87ad06022f849a98b9e81431afc3b287b90eca0e6412d838f172619dc5e0839510921af428e83c330aa570c22480a106161c14386815320e20f8429d8b9f2b9222443518bd3114e093c362861d17b12126591867717820e647268b9e8ecb1ebc1cc8be1071e2e4c33b8bc10eca4c0a1c7c67717820e641c7884925ce224c47e815925d50e3e33b8bc102b20e3ca5c8be0871f0e3c1d18ab50cee2f041ca8997164631c447a86ed2419265e35e83bd22c90e3e1c7867717820c044c9c5630f1623c497a923d0a9d0e3e33b8bc10f5e0e3c5f0467793260c0497d899713260c044d68a2d0ae60e543db89d908f22e4c3508677176e4a7c22486930d0e2e7c1d792f1090e23cc4838ab510e6229c23e930d016202d41648b2304fe631cc50467793260c043db8479175e19dcc5249ad93260c042bc8be1173e15dc5db939b12064c3cc528bae9327264c2b78baf0576629447c88f111f621cc8ff87cb173e4fc4a0e8ba30afa2f824c9c56f13262f845d798a511f223c447d887323fe1f2ca0e8b9e93272ebcc5288f910e6264c5db874f28662c8ca268b9e9327629447d87cb116612344c8c7ad08f1174e8728faf032a4162006c4250c060034206435186a2174cba0498f827226260678d9a8f87417c85087c28d8f087411086c6930b41540cd8fa692ff15f4889497582fe441a436c7a9060108163ab886d041247cc35d820504a6104c52a8a4b024a53121fec5ed07fa182237fc2130dfd2566216813d0fa1250e0a5974101f2572c93884e30bad24fe13e8cc3220e386249ec30f2b9524ee2218b08927318ec1b19592926354ac01597149223244479e4915a2f21d748f348e7a5fa223c43b8bfd063625f2472c9b70f19228602c8fff098a476228bc4c30a2d226605a8ab8908b0c040d3c1a707c918ae202862b29e120e622085bd0a6509ae3c3974904d5202e0b58a3329691176025937a87cb0f944728ad887cb0f944058ba687cb11745fc83e5193e20a61db92730d1222648f8480b88ba2fe4450816707ca327c91588f9114e20a464d87a9101520a61f2883890170c0422e8bf907ca327c1db8829169a0b2cbd8880b268232621f2c45d17f227bc422855d07c921164228c9b08ba2fe49768b5902a64c0c64548e588ba5b9c5fc484588ba2fe442288d396b215d2422c84502a6228622e92ed17f121164f7845d17f22764645884512064b1c9a29358908b20a45a683b120ee1ecc180483188fa21cc930482988ba488c5fc445d9062326c4148ba7108a327c1d78b79120e240c9ad930f1142186c4698ad92e6225c464b81c90b92187464c952d169a1c94a0b886308ba178a469c845193e0ebc4188c9b0d4223ca450c845193e0ebc4148ba71062326c5bc890726b61a8445088f315b12286b988971192e0724962489d89c2444a422c84510522e9c44cc77f07760dbc0dc862d110f5d0407f48458ea220a45d383bb23e2589c41dc99512e120c641888398f5a327a418c7b310522e9c180871d0e7625c40e48831169a0eb468894dd15b2241c481973126b64c3c64b85e3282e172422e8862906320a45d380ff06de0bf4180873b0e3a0ee44698ad9075e23cc1d187870d4e23dcc468c989053557447891ff1062327c1d7882890631eb43d48c9b187e0c0439184870d460e8486587872e72189447c8b4d19321af43a6824e905f1d2429b4829a5e230fa405c301034e0edc4f7874f131230fc6de86a32dce2b6491588f911e24bd45ac94b525da322c11b8153089e4a1445d47f38d3e401a3f6c2ef0b891fae1d787e18742223449688f12459153e2b1854e8fbb0dbc46980fe8fab1ceca6794ed26b9)))) (q (q (ReplayFast.packedGroup 6 0x2d2c3388c8e8b773bfc85e80cb1dd516de0a285d08b4316842db85bb0b66185a004c0090ced1476004851c840b0024102462b8012202a30bc0090fd90bbe00482ee8bfb0024384437d80120df2057c009015d0536004814c8be700248214075801201d2292c0090a491706004865480030024000455f80123b5a04bc009012d15460048e8c8a7f002448e44d18012134227bc0090cb5072e00481ca8973002452e44b380122962252c009149d12660048a4a892f00244a444758012291a22ec0091465106e0048a2c881300245134405801228221fcc00913f50d6e004968e85c300244ec429b801227520d3c00913a103de00489ce81070024980406d80122732035c009096501a600489be80cf00244d940598012237a016c009005901460048082809f46e42c991b2809b12243d1404bab524812024c1a1203500fe393856d0aa1007e91d879280130024033806d092e1edc8758008803b365c483401b8ae225e200cc57107c9002601f8059009a002400c801b0f421ea4180801d146e276c0c28a04803b2f7453a804f0092012c2be89db1446122420491a920b606847d8401b80b200fc004801b0b0a0a6c024804b0a8a35b46c383d10c9d006e01f80090f7201640268019003600745bc94ab075e21c44a9401d87f2240c987801f0f0a20cca0b878b0e4e27cc4c089a52f820e8c495401b809640ca004c04d007e01243d687b3151a0c044ed844b090a00244dc86d7076e25ba004c44b0d5a0c04004894507321b9c37487250e521e4c53380a1120e0b84431896e803311e43d48a490036006400e801f0092012c53d829b0b0a0d6c2a283d1231d013601f805901ee01a4033806b00da1d643dc8fad0f422f74027804d0036006400e801f080a069c0288a7114f612142b791e723aa180c89c40518eb21ee40d38bdd0f421014034806700d601b47d68c77091a01442be841b13a615bc32e441b8e3a106cc6f8a18883701240258625236a3f040d09064880b15742028a49148a414c4e544058aba1c74024804b06b612343c288fb0f9616640d487c286b7006c00c801d003e01240258a7b290e1214202864e80a31604033806b0eb21ee43ce87a10e3a013400d8019009201446d1849f0be60d6c3c2815320d623c49df941f25ea0bd429c807312c10d6e024804b06b601c2202c01b00324c2a07bc03f00b21eb43ac829b00d2013c025806d0b0a161c2a08757309501463ab87171b4500fe02880f70f6a117401f8405195e276a202c6bf263e241c3e4874111ae106a01fc0f708ba004403580510bfa016407b87b500da117435f8667263e241444b8907114e1f243a085af0b4e162c01f80490096126438e88c730021894bd88f450ebe62c41648f81080a108c2bb89c3121a11d46cd8f56880b00fc024890f138e10146cd84751ed1117622e801b0032007400f89dc88bb016402880f725921ed43db845c893328dc2bb8a2288bb4c7c482887d08f228bc2bb8a1f08124f1c4ff40f78f6a1ebc02c845d144a15dc07b89de88bb014454687b7150a28349f189de80a31edc3da805113a62f744ef89db0e76106e4eb92c3120664144e0405180a227dc02887af14f21ed4c8d8a7480a301645ee805108361ed43db804f009a01ac03691f30c2e5cb44b786690d1252d44dc8d1103e62514b9880a088371ed4546405197ba169c027804d00d601b43ac87b70c2e5cb430d86690d12014454294b5137a1c74bf488cb261e55743c3899b07465cc44a640518f6e013402786170c361d54025841b1d0e1c5c62b8050883730d448288970836287c90489fe883730d448388a72fd103de2528a3e80b301643d7805901ee228c20d97ff1341106e025804908360eec0ec441b875655e44ab435b87ae2c5a07bc05901ee0d6c5ee804f0092106c7db8fbf09121eb44a8840914e1106e024804f009624440ca81a10fc60f44813435b97ba013c0248a29148a25ac50884091f6e02d4abc896481ef01645ee8069009e01241ad80f723b2106c24491d70abe43ec4fb89ad132d106e68e818513fd03de02c841b06b60124027804b1222113c5ee804d0a0204c427b890d1432158c2e5845d143e1e9c511871d0a261cf407b8cd3090a226c471913b23ae16644d690290dfe1d8222ec04f0096140427b856300b22f7450c86cd0f52288a20dc35b0092013c025891109a6106c2449113118a475a20dc35b17ba106c3308a7088372f7402780490f4e34748ec85070cc229d21adc18507c9016624c805906b6117420d8a5309a601a4027804900da14ac8fa8a0c88bb0d6c02c84990972294c512845d0a02345a25cc059259212621adc0590932113c027804d0092012c1ad84b908ba5c5c28085b30b82439c2b38a0d1216281438e873b186a24443f18905120640a4096818f112e4b1c3b1875f0a7e186c2569723032e27dc31589ad0dfe44d225cd2c914490d6e02c84990092013c025891106b612960c28a0c883763841fcc55d05350d6e227804f0092012c9cd84a512064b1c29f841b03361704b744059809e012c1ad80591e06279a02cc35b093212e4027801f009201b41f28a0d13ce278c2b990e707f2016422584632b0e0edc4fb91f312b512e624c858b00d2013c024804b00da278c29591d91222135c9d7435b893201a4027804900da12e42c5856d21ce1924424835b141e) (q (ReplayFast.packedGroup 6 0x1540078c03001608dc07981130f6632c2089c055001e300c3e3872d165e23e4478887325ea15a46238a17090e054ca23930916a903ce30d85d9196618bc30f8cb1195a1accbaf824b05da0cecb8987b70c2a10d4af540a9ad1a346a02ac7c70946159497e83f50e5a1764448888f11264d6c43b88fb2906133c18d88e4801f07b411b800f0bba1f1c0e680330016096c2ec92f5089a01545058569074206ec828939f11f2056c0ae84ab256a1efc235846f0fbe03340544055a5ea616a007c1ed25ea015412182450cea1f1c17c872d0bb22ff45058a070ad20e840dd88f911ee4d6c41a85e306460c7c1f78135001e03cc077853c801f003cb2440558f8e17640e78055094611345038a0b095a12ac3e382f9046e1cb42e4923d25a215a41d0886b0f1a0e4447b815d106a260c1918221026a044c3f288010f761f5c300829903f501563e382f90e5a17240f680550fb107b63e385d9039f23c40ddc5690742239202ac739046e172422692d10bfe172422692d10d3a1f1c97a82f9046e186c39685d90ad20e84472853d134623e447b815b02ba4d6c41a94830bc60c8c18f8a0b195a0fbc09a81130c261f940f881bb0f75002e2ec800b00aa1f1c60a85d9001601542b283f5089a08dc3e3872d128e252c9a681ce80171f1c2ec8535001615842ba81ef03a20e9488b81ed2aa2054c82841ef95c6509c580400b8f8e1cb40da81ef15c6239c2b2878d1e9223e447b8153256a21dc00541ef8f8e0e943e381d1036a162c11b85d90ad2268c40285e514160fc40f785fd196618bc3db8cb083df445c869939d03de450c4c7916a839f1e347a488f911ee4d6c95a8877290611bcb8084c9039e022421780cd269500562b38014846f29a411b87c70e5a09fa331c1872b961e6213fc5690f0a23e445397e9188d08de3e38a69196215a43318ae3046e0e84601945d2ebd08de2b4866315c60bb434c872d0b921e3447c88f126b64b140e4827f244e08dc5aa8c55188d1326251856507ea25f409b84c88f8f2ec497e889311f651923cec43129991e561aa85ada7d20d5a28ac25702c64b92249c7af0f3a124c602874f0d7a0ef43d487ad312a0c045f48c211ed61c743ca98dc89271eb42b7879d0d7a145424684930f523034a25865d11f22cc43a6879517c9124e3a78b3f0f52124c29dcbf1183213ce0c28c0089271d3ca1987af09260ef428a848d0ade1af4a25865d11f223c447d8b310f2a4bd43e58be70b3211340d4853b02a63c7c27991f28a2b15bc3ce87af0512302c4da89b1077a1ea4c4a847915ce124c5f78c170e3a512c68b98fb19a623c4289851510de226c47192f50b32285c0d481ad02a616b40c9819131fa3c7c9bb91490d520ab4b948b308f3b1ebc3ce886d0f3a1ea43d6847918021b045f8479d8f5a1d643d7884515ce1e723d5d3ab18211e76283944b0ade4e8a3ccd7cb115115862b0856507c91e56453824f1d2e5fa23b5c795166d1d4e3d38b2d0ade1dac3d38b2d0f2a2cdc3a98b2b0f3a23ec3e587ad1666212c59347958f4e1e5459647538f4e2cb43b587991666512c2b7848d11f223c432e91ff16621d4c5938c35166e1ae412747a796521e9c3b5873b314a23c48ff92df164d1e9e3d78b368f331dac3cc8b2d0f562cdc39d8b2725be240c987879db14a2ca23ccc7950f5a2cda3cac76b32561dac61a8b268ed72cd43da8b29166a1dac59987a9166e1a8459693e70ada23e447888fb114e47fc3e5879906f60ea459384890eca524c2cc476b8f662cd23b1c4a10b961d1446c47618dfa5b5207bc025004202ac07b435d84fa0d740b885588ebf5f1c0c44709a366471c86f466584463cea19ac2fd02d65d042ea834706690dc6b96866483c30dc40f08d248dff1d5c2eb403b8b1600ea36bc3f526b64ad4a41923508e103f607e811c856f036c15b466186de589c1aa87572e81196e3a0809a8bf30ebc47945d183620d6a2a3c27904a90bee1d1823b04d509562a38c950f52151c64a85d1268a1d441dd82550bf20bec32ac0ff12e206e42488649023659e44ca87a48bf30f943d68c91063a1e1447c88a71926196c33045d18a8e1ebc64a454784aa2fdc2e885470ca90bfe3db85a084ab5b9c9118b4b15ae08e417f8c93063a17e464886a5059619a45d283a52e9640441359007191a186c0e48c8f296a4bb495187550d02095c12a815f0c2217dc1ef802c8cd3488c19bc16b0f0652d497683b30c560dcc12a83370f2917e656b82ff19260c7491187830bf20e945d2816b25da0ecc3158373066e31f22fcc78711e247fc9118b4b0f5a17e464a42ff8f661ed433482ff19211b36a88893e85ff0bfc4148c948cef221c0dc46498ea2589a17fc2ff15ae51bc5a582cb047219241d88907104a515c61e4669974a1ca43d48c950c92240c98793450f091986c618c3c8a8f06d41dc87b719221ed4649865b0cd21a841c18661191e19c43aa820915ae589c2a396d08cd323a447188a7261e183caae82c922422e92330c71d28a223248ff96dc8cb7186c312952d191d19565a583ad0f6e1ed46888c9119260c7456b95d903e6241c5d2935b12e25cc40e497ad19190bfea148c9505fe32343249485120519262e894ab17ee4c7c8ba45d18ba2223447893450f1517463f58ba507462b5c2e88903261e5cc49ed8c8c8ba30e8c56b8c09263e) (ReplayFast.packedGroup 6 0x14c2e785cb03f2200440880bf045a03e471480171cc610b4aa287d11a66031ca888d5a802f10ec073801681f3023c05f822d0b9e172c0238e1703f220040648d7d0062018472d83411cae011402b8e6700a65c94731843b13d6005c6ed80db01df06646ad40bf8b9e172c0238e1703f2204c40380611cb6023c0a180571cce17246fe8aa504b602fc21684311cc639dc0d382351c520cb41328d32817f173c2e580471c2e07e440988070b9237f4552808f0192206444488111afa00c40308e5b0286011402987d1017e154473b863d05a608da064c08f008e385c2e785cb0b9203e4ae59543061e37f4107951680c3023c0238e1700c235f407c80c9041e550c6fe406180ae399c214808f0682395c0238e1700a6173c2e584c500c2216442888110fde07e40fe821105120a5c7148d5b01b24f740fd408f808e385c02b8e670b9e172c71e821303f2204c40180ef1afa023c72d81bd88520182047ce3d008e385c10985cf0b9607e4409880701de35f40828dfd054e015c73388191112023c4988e76820b173c2e4831903ad03be02b8e671c7a173c2e580471c2e084c0fc88191112023c73b8d1f0192396cae5843f1a4a0ff411785ed0e965462064c5cf0b96011c70b81f91026200c400804500ae399c02985cd0b9200d421487c107ee1304735817d0302376c0648d32818705f40bd80919cd611a4699408f8b9617243ae8221086218fa023c3431c7a015c73380530b9617240238e770eba0884218884280c317342e484c507ed011e1a18e3d06a60d2c68f85cf0b9201840e583530696347c38180c3020a0244714806104520d0c71e80571cce014c023842301de398c069808f1cb60f8ca958d251bfa572c0198d7d063211ca077c44313d6376c067808f2f86396a061c0911c52018411483431c7a015c73380530b9a172c26984f11cbe011c211840d10c221744209257061e572c6be80311a465c946ed8e63088627aa048c0c3024a048c0d38e63037a13c42588e5f01de031c0668d5b012234ca0dec0c300c20d0c71e83530696347c2e785c90dfe06f41fd40c380c20d0c71e83530696347c2e785c90186072e1fd85d7037b24ccae58dfd1afa0c6413081d681870d4c1a58d1f0e06030c07781059cbe10e430640c386a6347c0618e6301a2170c6ed40c38452110c4f58ddb0192030c6998d5b055a58aa077c0571cce108c0238061068638f40298d1f0b9e17240478e5b0b6a34946fe95cb006635f43e783191eb5023e02b8e670846011c02985cd0b96172401a967300ca20fc42b8851081a0fdc28284c506d224f46be406184520d0c71e8353069a0d2c68f8245043208740828dfd1c5206f42da82af1cb603bc04788dd206e07a409f85e700c201ec32982f50552102c0e5938a821f1afc17740ef89de39c2047c273092e0fa2030c1a700a2018473140579a3e051402b808f01de385c1a18e3d054e09141108219043a1c0c2718e771bfa38a42228b09067650fc0de85b50a5e0b7c2f3864525a903be0478d1f0426083c10a80ef1c7a37f473b875709c613ac19e8531088a0c92077c213042a38f4b568e76811f092c07785cf0b96023c70b81f91002011402b96911bb635f4018814500a65e3401481872e7e396c0878e6301a2109c3e0410f88825492077c24b0b9e172c0478e1703f2204c3f3804500ae35f401885cd046236dc07787bd011234cc0bf978d1cd6085c01484c72e7e396a047c34306960d4c71e827f1bb6023c68f810f0e06170a087c10f026316a4738410f80a6347c2e585c90a5236843ac847b083a0dac73b8853107d023e13f8ddb068638f41a9834b00ae35f401880531a3e173c2e685cb09a6138c27583fb1cbe011c0988e5b083e103442f88611006210404784c71cd605cc0bf83671b6e34cc08780890f7904c621e81311cee17a4c27413180620514098829910c202fc4208051044e088c6fe429989d6397c023805302621094b5f427f828a0d3472b824b0326530c6db424b89d239c2122cd1f0426088410c8e171cee37f41a58353071d08de1ea8e28842f014ca8d41fbaa3636da098c5cd0b96134c2758e5f084a1032047c1450b9a17241fb8d0d08da10742158e631cbe39dc2df80e52e0e13ac27b933680c3037c02fc4651a65015e68f894280a7173c2e5805f00a6376c0998139025a35f471e8d9f0686572c70b95150b9e1724030405380a6399c09b8131027a35f46cf8e3d01f20d1c02b4061861e0cac04740579a3e05f40bd8e6b1a6611a42338e5b1cc63afc193405380ae014c02f85cf0b9a172c0308d9f025635f410b8e1703f2204c0b781fa842f01846cf812f1c7a04ac6be833f1cae05bc0ce8db683f736dc07a87bd011207be0bd8d3281d705bc6db408f83ae37f2030c05700a6017c2e785cd0b9607bc6ad806101d6040407c8db71afa023c09a87bd1c7a204c1a1812983f2385a030c06100be04a468f85cf0b9a172cadc952124e2134c2718e5f0bae1034430881103f207ea0f7c06100be04a468f85cd0b96035cb5a95b92a4249c426984e31cbe175c2068861102207bc0fdce17068638f4ae581351af907be2e785cb03f107b67fb8fcf033a3f320e7c7a90b0d07360058ca6837701bcab58b8082bb08fcacb415b91f2241ca5e92c28227085cc5240f38a42185a02ac69f2b25003e348851c8017))) (q (ReplayFast.packedGroup 6 0xb40358a2081af035cb6f90d684631d5c29b422f9ff6430a116c6a5196908ae14a8f9483f31a943518b1881db07e40764049816e2f5c0248f50844f111422186168447453c7c481992179086e7c68195065d08663db861680a70a4c029400b877e002c57b4217816a2fba107c2790669083684b908f0d8641fa0fec68530e907de002855a825704ac0fb41fb82de05220fcc76d1efa0a447c4414b829600020fbc04300624e4a0f7c153075222fa0f4c8772f89075e12985c709b20b0a0eac3072879072e3ab94ef06b106f62878400836f19e416041a7aa220af20cdc247050619f449f414da7da443418d916a829305dc00041318eb61d742f0406782925f42004c1310f6e052c03382f105ce1ecc1ea83cf0f5a14a4325884500121a3c0a640098c960024768814d92863e3a004c14b09ce13842c291ad0f025bac0b280092fa104c63db817707b215d43c08943079e01c2027c04f21bd04a67618ed5032a3b8a090c13505b1041611d80f081f308ec1d18159248a153c1c888930dda23ec39940f5a48a23c497a854e81e716c417740efae82530c0c140eda266453c1498fa481d7112c11f944d0d622302072c0ed0fe1038e4dd9482801b085400640dd8f6203ca06cc53f3091033e1dd8648819b1d1426f40c782c600b2062c18318460632061c587153102fea1f877d067502be7dd8b7881233304815408f875e0ec43a94083964a0e9455040659d2224d2031c6fd0d9d0186825908d033a462a02fc3bb23e1016e0a5974280af5d0437f95ca80a706dc0198211008a031402986271056205c4048815154a18840fb405384360314149862705ad011e2b480358ae2095200bc017006a396c21d8047011e573c6ed4047802e16ac7384017802e367c0298ddb1ce2015c02d8e6b0a8a011c733859f032e5aec72b405b80b6017c699405baa22014c6ed801701ba367a02bc0531bb6005c02d8d9e80a700d472d80471cce10f473180171b3e010c02985cf0b9a053c02b8db701ea0184699802f019a02243de80631ab6035c028820d0f9e10840484063802e066c6cf4061806a396c0238e6702fe39ac21e8057221650342ac81312689017e2338e6280af00d472d80471cce05bc6be8031029e10f473180171b3e010c02985cb0b9239c42d481710a6634cc3ac80cd0ef243ec0328e3c808f005c6cf805f1bb6011c07680f501d635f2023c05f1bb602bc731842d002e367c02185cf0b9a011c02b8d7d00c236dc0618d5b1ce202fc03188810f76021c04140bf8b1a02fa061c05f1bb60184b6f8db6817f05cc7354061802e367c0ce83d11cad015e02b80af085a014c2c68e7100c222042d78120815f00c401781ef1af9020e0b88d3280c7014c09085170b4639aa02fce63085a018c6be8031010600d472d80171b3e215c02f8091ad56397a031ce63002e367c0c78db702ee39ac0ba84671a65011e01a8e5b002e011c6cf405f8b9a172c26b840c808f134c26b8046806b017c01a8e67037a35f407180351cce17242e6805f08520fdc2608e6b037a35f40be808f1bb500d602f85cd0b9200d46be80631cc602446ed80e5015e0fdc2638aaf1cd502be0318e63088202446ed814f01ca014410680351afa10ac20f80bf1cee397c409814d1622201c71e81051bf90246031808f1cc5019673b82212c09018e2e685c900be119469980351afa34342638e6b00c605fc6ed40638b9a172402f84651a6600d46be8d0d098e39ac00b8d9f02f2016e0c78db6806b00d40a5805b1cee10ac0618ddb00c638f407180171b3e010c02985cb0b9202bc714821f019e0194444863f0eb220e2031c0c31bb617342e4805f00b639dc21583f7006a024471480d90516398a02dc14b00be00d42e685c9088a018c1fb80d91cc6069c714805b1c7a02446ed80e50b7e031cb834091802e367c0218053019e366c2b5818f1cd605dc6db405b81b2398c0a5877b09a2016c070809081c7398c06cc46508c634cc0c08e6a818f13dc29940638296173c2e48063084e107c7318e5f034e38a40478ddb017e03944098b11100e37f40ea826503dd023e00b8d9f031e06546db97191ab5017e01a80171b3e216442a881100be376c047841d00c610a4213842b1cce398c73b80d91afa031c06d80dd832a356a06cc0171b3e010c2e785cd01da1eec0ca80852d66356a063c5cf0b96052c5848128811f017c6ed8851006a020e00b8d9f0086014c0c78195032e36dc6ad8e57079238a40678065043a084471e833f1c2d017e42a80350106017c73384c500c235f202fc08f1cc6031c06e805e818f023c731814f10b2204405f885510ba00d42e580c71cbe455473884d30b52161c064c7a90a51031e4288859002e367c02180530b9610dc43a820d00ca034c71490170456385ca108dfc811f053c42c8811017e215442e884f0b96172407284410b7e01442998da1041a1d64269863f22aa39dc72f8b09011d02fe2e58429084e10ac20f8e671cc639dc72f814f01ca24ec047cb111c2e440c6fe408390a21fbc00b8d9f0106549c6be408390aa00d4030c0171b3e010c2e785cd02f605bc6998db7011203d43dd405782fa39aa023d3f31cbd005e0238e17011e050c1a08e5700c2396c00b820d042a084473b8e290106038c06c80ef1bb5005e0648d7d0062018472d808f008e385c02280571cce) (q (ReplayFast.packedGroup 6 0x28485488f9114e1d940298bf0865b1ebc180832701421a94165955d065723e445398b4864f1d441dd831fac4e30c44b841efa3fe4bd45a2876b25be1bc49768b5902a65ecc5b441418d4217e209dc1410276335c18f8c0d0bf204ec66b86ad18a10506575813b19ae050418f8c0d03de0284aae860711e22d748ff8671263e333a150d56508a2118c8d24273875e4fba138c6770141050618f8c0d07420e8c138413b98ca04ec0a0427183de02820a0cb5d04e2264418f8c0d075608fcb9c80a103de0e8c1508141104504ee3d68479091a15bc1de877f063e3034628827315d607bc09d42738d46112c1d1878b04e623e437b987e863f19a418f8cd7064b1eb4029431f81425b9c9118aeb2ea22d7218cc23f075a1abc983420b809a11e20f7caeb03de082a112c3f519a211c40e4985c841711e46438c51101e044cbb58cc883df2bac10581ef19921c943db87ad0602089466b420b95d6082c643422587323142105c2ed0d325cc466492330c361b9466881c9253507be36e946882834c3c20a413b916a0b743664053a4460f04182941f0efe1ea4a5a92ed2546017c185869304ae057c016813b00a60f541868af11fca118424d96792d92089450e820a82770f0418281ee80a71ebc5ac85750f5252d412b92ed02be0f043d7830b005a1a4c951805f060a2d64334941f0ea2014c7f2846107b65a54a1f814102de06ccb3c96c907d629bc3088b6f2a664d140a689fd014224548ef405380a61ea4a5a825725da057c1e087af061600b434992a300be0c145ac8669283e0ddc1bc83d71e4a04ecb4a8c9d068659e4b64972907d6484442297d1031a54dc9a2859121a23f648528a9c82771ea41eb83c10f5e2d647b2864302760c64422413b860a0f043d78b59283e1dc2029c7a9296a095c976815f07821ebc185802d0d264a8c02f830516b219a4a0f81a907b60ddc1bc8f2500a60c7c3219695024e0d0cb3c96c92e520fac908813b1f0a3e0c7b98f8b0b1e180c66d413b8782066409d914a863f0c143d48b5907821ebca0f88450ee20c6684f82cb1a7904ee3d487af0b1e2112029c1a9237e0c644529695024e0d0cb3c96c913e25ca41f5813b2422014c7d18fc91ee23ed47bd842508ed014e0cc9189223646f40299130863345340cc8f8685b7059c2ba427196ba02d462841ef84c64f241ce41c78d0219fc33e952d0c52554a092c61d1ab24ac4a0040358772071a014c66918360dbc69281c904aa1c9c01a8af7291a0bec1d1823b11f223dc164881d10ee4f4413880a5024a07bc670856d1cde00a20f7c1b5183e07bc0c440298e4e0dbc153810d00520c3c51c8a3d0ada4bcc8b591911972087437f849f224e10a4662412585fe15d201ac25506de34940e482fd278a33446744029806a19a460d82550e4e0dbc69281c901fe04341f6830f147228f43c2960f11f223dc674881d10ee5cc42f68037099e2bdc24f98d3074608ec37f93d11cf62ea47204021805200840928f5e8567413415942b7a68a629a0e7c1b3036a073a159d14f212a45cc75b8f0e839f14a43d9817b02fa34849eb81ce803315bc00c41cf839e3c4a156c5871e2504ce2b180f88113099c0448eda806304cc018838684c70944a0a424d88263a1a0a4cd21029108367ae8f9f0b263e820fbc64f1e4e1b0c0fb820d1ea6067479f420d8342067c80e41f79e4e193c3618985041907d6011802705b5076e1ec835c8197032c9a5405384c6014a0a5d0d10a8a3dd20a1c1432a7a042c2ab9579206a02ec05e818300f201dc011820b0cc2076a0a3c125095e156cabd81f68287042ca888557028e052c1ed814306de076e940818282970b9c9414147828e052c08595110aae47ec1568021030604fc330811c828f042ca8881468297042ca889283028f42ac2d08188818354441598cc280b3110c0fa400f81fe003c35b87ad0d12161c02c82ed2e82330cb158175153101660bd83d922e1003e0ed888706de1f7481583d105da03fc3d687b3029645c4883800f0bf601640a390250001016612681db02ee15d42c38058801f0bb40a591710d220dbc0ed88870fba40ac07f87ad0f661a6412d86dd056e2464060800102ee0c641a78c31001e175c1f3861086332464320830f0d7e3a546c493431e59052e3ee80ff110e1eb40ba962b0185051e0a3814a860f0c1cc0a42f589d216da178c8b92792155a0a6c14d1fbd027e36886d9013d0bbe227946711f223c467d926485bf158c3c288f9114e21cc24495b312021bd424042d988960eda132c26505b23bdc1318eee85b309a4133910084cb444489f82651e0d0b5e76c8edd0d863b4a169c17d02de156214cc6930d0e115422984dd0932001425b83fa828b051414c42c38ac6056447a88f10f0a1bac376949d0a710b0611c881d1a6e09ba157c1d126b62074a59806f0c3654b43a942ab8c36187c15542a9a3fe510c3ec421b843640847ac81a12181015639e805485331d2c2ea42978d4219ec36242959e023c148bb40558c4a0152149d2750aee0914118428b8c36189414542918c361894a968ab085170aac3d342839e2a4f2479941c78aee12bc94f841b22d2071a00ec3b1003a13f213fc44b259a53d2139c23b089623e447888732fb648f423e8673033e0e42130c59f05dd092e1b782fd0eaa0ee4bf142458e2e0c1c0838474846f) (ReplayFast.packedGroup 6 0x344457e81c903ca334467c42ed85ce2f2442282fd04960ee4b698cff0e82083c9de8cdc85cf096461085710742516c478923d05ce5bc457e42e784b230841d0857128b623c418c8b710ce2645c67f4259908a1ea433496e72446341c5e48afd2ea22dc20fbc7a91089070e5c883a107462aca0a5d7fd09f5027e1dc82dd013e066a06cc1a70335027e0b890aa804b4fcc012802b0e0a57243409786812b528c178408d8e9e1e9435e8143279201c686a8f9b0332462a027c1790f99002608081090e0e0d543b0888280070f3c02786e30f661edc42280030f220bb417382f307b22f2c0388a1b01b200242c287cc80e3013c3db88d2809f1b8c3d987b7108a000c3c882ed05ce0bcc1e783d900e2447cb88804f184603142f98009011a434425f82790b09013e1738003011e01c437187b30f6e2114768809f0db21b441ea82ed05ce0f3c1ec8709009e15d429485490a96102c12c81c300c623ba038c3cf07b2050c37187b30f6e211417682f307b201c42ba93450d6a286c0fb818900121b640a540718f6e0bb417382f3079e0f643c086d10db2132c04a80c50312150402b807087131d5c3fb8f8f09fe104c7af41c58aea17ca001c2e70f660f3c1ec83890f6e21142b780030aea63c40a78b0c82971c4404a40038db20bb436882f30f02025425783cf05ce0f64001838f0305000e36c82f305ce1e0405d86d1079e1ecc422856f07b2052c20580030a962c320a5c16502ce1b6417686d105e61e0404a86df0dc60f543d988450f5a0b9c1ec81c504b2070ca35934d00565ef40a5973f001203142fb8d7326fe469a1c7c05704dd07de17683d929fe07da1c4c7ad0f661edc294884505ce0f3c1ec85f3014615d43c086e30da21b642658587009e3f140cc90f4870f1cec3a1813a83ef1fa40c441bb837607da18bd12d1f260c5c0b042b3a9161daa156c2e102ce521c25241fd8d7e2b520fbcff10141045e18b84c3022d07b62778056839f1afc3dc418b827204f487a414fa792050a0a2d04b2316065c86a41418d7e0502090cb79299e11e2064d833166102de0a780b7036a14aa05bc0c9036a110421e80b702e205cc15640b7829e0f640da81b3088214a421b843d088a107406483d1039e0f5c3b7818b05660a240a295111e6a161c32681f70c9e3c9c0f680b701a646040909084828b051419381fc8567062c0bf81b50a520f5c1e8876f0ed210dc2228081019258ac15981451d321a14c1342b381023c6c1cf98270d0e5bac9a2418b836a03242c383d707a206d429483d9039e03242228441087a1ecc0c584b918da0e1c15989ab075e2b9a1c3cf0b08ca464a0c5c575031503260da80c886fb2af41d08aa886f32d6c5be8b430ec62d421bbc08f26990dae22e92168543248423484631db102a63aa8610802f0dac61c87b7028206d41c48cb30542629447c88f726b6229c41a8017162a0b741dc867107b60d841b780a10742260c05481c90d36489a00bccb3314a23e43db847906d630e411d83a318f61a8c00b982285431edc23c801d162a0a8405083770b925cc468a437799666294478836b170a30e4c108c7a85430dac5c29739187102a668a84791a36197c05482a086d71edc0a092ed02a60b843878cf486d31284920435d8746470209fc5a72549033e1dd877f06de033c316813e869f5554bbb955304120c241298a54867349dc8858338869b1a4c013802b2ede17ac14042078d0e1a4c3ab84ff09f2147c9c1820719bd0d2ec57837d0ae90d1e2b78f2a867f22dc0b995fe867b62945978254841f1e041b9820e866f15b42b18254866b158c963930f1cc10cbe47f8f40865b2c7c5c68bcd1a222ab2193d8f701710b063d9872512e2072466882c10732310a160c32707520b02193c6a10d7e162c3c887b90e4a0dbc2b7848d2802084c47c88fb0c36229c3e5982d316a140416494910b390b06392856f31f20e646ab825504f230ea137c3d92025007e350957f091a186c77d801e801f003c4b841e98ada1c9c0f484cc842717bc90d4211afaa3204bcd41ef8e7a189434f87232bb229b496d905d052e250438681ef120a08442c680d306ca0c4426a912483df189439195d925b62504386890509760c44a5041b9a642208435280b52521061600e81b91f662b840c28ad08373007454f8b59158e0eacb9c80a115c21c9c13c813b110e06e458a87430f35050617f87b880df084c8044031910a00c200ec06f028208e435282cb003a07bc05083a5215223e440e826f002e34da0f7c66912e230e41c481c905f500760f7813b003a3444ba880a10cd22fc20f7c3b11a220b0405083a503dd0b0613c862b18321a2c60041ef8d4a0b2c915872911f24ffc37782c0828301bc5c2832711e207bc037814117090cae1b7921f12e10c9e91580a1066e2d4ca46875280df1afc1dd87af060201bc19380a1074a42a447892f5247a014c3a9823b01e2054c2a78b69116e2d1409d86c116a50c9e3a88654827f20ec02f406f8ea20eec3bf806f03760dbcb6b85d72c4e349407f8c31027e59e4a9e41bb874a0282037c6a505960eec3d78301064e01bc050832b215101bea9e83010efe0dbc316813b0ea25b5c08f953d0efe0dbc3168e1d00de07244b8406f893e0b2c0dd806f0c36206c40f985110fa235420187651e72136a193c327065a0b2c3d783010d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x52c2090c121019a15a40668159012a1e2c47892f5247a285c2a787af18c5025609083a3074203340ac8095175a2b7ca2097311945048609080530926048402987af0f5230843a9847914ee2fba090c10b012a32c2085c0cd012a04845ff912b02160f92090c0950cd25b9c9118bad15be5d445a8410b8f6a11e439d89630199031e18583df113e057c06340f994e6033606680f9012a09e45d68b5917fe042c3f58cb107760cfa085c09504f22eb45ac8bff0242042c1dd83b9196207cc5a84121812a15f43f58cb0821702545ac8bff04f22eb4257916902aa04840a98147017a042a090c3a105f21ca404a8121012a1ebcabc83e5188611245a84155812a09e45d68757095e155ca7e815302aa1ebcabc87a9289e0e220aac3a105f21ca404a812184e632c207cc09504a9033604a8255012a03343da84790f5e03e45ac8cb116a22ffc1d794cf0fc2240c5d68e2f05fa092c56f8ca906fe25a465140f98f5e1ed423c871d012a321465883b10e7e53744838903244a03e45ff86692dce2eb4ba88ade81f34d6c04a87af19620ec4ba784bd11e62eb456f82fd06de25c49e281c91946178c5bb9624819b033404a83e4819b02540668bad01f232c43f582ad17fd03e604a80cd175a1ca43d494cb27e2310a066c095190a19a433b809517fe0dbc17e8cb1075e1d0c3cb8903261e38bc56f93c50df6486a04ac2170ada0254066812102aa03e466a84a10a0603fc0ab810d16260e8c89340f9812a048406680f902b233cc13c815481f305540908095042e03342b6858b06de0bf40ab8b1301f21e3c3dc8cf30752083cadf4157812a05541b78d2503920484b988cd11a2505560908095042e15b40668bdf22c62e0c00a8cf30f020be41d0858b0e4e05541d480bf162608ec39988f1247a0e440c980cd0742085c2b687270e6623e4090809522c62e0c4028d1302ae5bbc58585cb319a31e20abc2170b1611e452d8346817f0b743dc90ab127e1d2c1bd81b102f605fc0d3814d03fe02fc1ad41558242025410b856d019a0be41d08a8314fe1c9cc1a841910de53d40e9886b11f205540ab866f04864ad463c90e92b464ddc91c96fb07ba1f6c6a44121819a085c89583af070602542c598a511ee23c443b91ff111a52ac98f81210746556c0e182c1037d070e0e18671056506fe10b856d0e4e0dbc153810d25e606fcb988af304f22ba20dfccc704f23392066c217012a15b406696e70cd206fc5ef8b1328ce23c497a82ad25da619c67941bf812a085c2b68727037e2c2c1cd931e837f06fc1d88217058e0ab49768b3916cd06fe10b80950b1606fc47891ff29564c7c97883192ab506fe9f38216819b085c04a8c37019a08340df876b1f76529a106cc37042e0834562867116163eec98f420d986e085c2c5856d0e4e096c3c288f911e24d6c8ff931f2ab65bbc1258c292a59033610b858b0f71025604a87a908f102563bf82170b16296c04a80cd077609641068683042e1c9cc6882170e4e0054128420d84b2025406683bb0e9e085c2b69433019e0aa410694a3029d0aa6c1280151641096604a80cd0776085c2c58a5b0ada1c9c2be8279314622dc9e498cf041b458c1d592971739033602982170b16296c39393f117dd02563ac82170b1614a40298a5b0ea20eec10694332a7a46e4066875317de0254c3540cd842e162c52d856d0e4e0eac5ad8b4316fa0de425082f7070a03343c4420d8eb2085c2c5852914b615b410682591136313c2ca420d8ea2014c10b856d32521cfc2c58a5b10f6226c47192e30b2a165cbcd811f032a120c0d4819706c20ffc10691b706b202642a295d684b364a410b4251a7e2316a10bc25905ce0bbc10b82a918962efc12887eb182d0946b7394b515e60944178425985fa0b9c17782170e860aa4334825908f24ef460b83af0f2e241443b88970ae2084212cc7b504b1085e173821705520bbc12c8cb70ace128c17942a9855a0b9c177821706ba302c3a184a106aa1d4c39383b9314a23dc478887d23fe0aa498f82f7207e2cc21aec2e705de0d743a182e705de0ebcc8a879686bb0d5410b825916b60da42b8835c86d30e841d18bb515d206d41dc836f18910d7617382ef075e1c9c3c488f123fe48f495c435585ce0f14177c2ef29a233ca177c2ad042e335412c82ef01fe04342b898a50f6a23dc84d847885df096461b8bdf05f215cc10b8cd50e4e31e41aa81bf05de3464338925d1626054c1ae42ef8e4e1d8c28282ee804b19c4baa91f30412257435d802486ab09642b982f90742085c66a87270ae20da40e9894f0e8a054c5c1925d1a310c661638b42842f0b9c12c821712e21ed413c866905fa072418c8029182e0d54579972f19a233921aacd110bf22d9c353824b19d50c6623c866930fa1f1461b421784b20b9c10b856709460c641798bde8633128c2b3825905ce005417682f3a8120bbe3da847885db30dcb73922316262e0c1778c78842f0b9c12c821719e62f7c1568035186e06fc1764217842e0ab4b739223177e2bcc178d75116cd085e1798217075e0bc210bc259182e15cc01a85772f3e15c43d393c9042e3f1a179c259177e15cc01a85772f3e2c849e48b9d016a15c47e342f184b20bb61d0857103a6253c0a9979f16ce0ee42d0918885cf1ebc12cc8450f52341c1738bc905da2dc44b882591842) (q (ReplayFast.packedGroup 6 0x44c15a8c5281b7186c6238c892fd2121c22583d3119232b499083c3013a02d420191f316a901fe30d80350aee036c03f92c30f6a5dfa03fc0350aee1a8413089071206229cbf482e10f6a2f8c03f8c45075e24b47179767172e2b2cb988c4081b700d4130861b0aee629408988f123fe2de4c7582e101f501fe350977f0f26241c48188a7261e5fa49098c44807b5ea4b458558806b06d401e857304f20374ae580db02ae01fc50d979f253e106c3ab82930e6e0d34c05803527921c6c0a987af1392063417680e10b8a140408b834100e20ddc085411787b60ea47f9810ba69a06ecaec870d120618949128b31265e2a6a06ec57305264a7c20d84af3062081a06dc157007a15cc149929f2f3e106c3ab82790246572c03f8737031a631c1a680690672089c13b407f807a048c20d80270ae6051cbb6929f095e1e0406e85db0cb2042ca9c403d82ae01fc06d841b00460944b8581d907522a640b385731fd6120c17f82b90f5e25cc1e787b50796051c141912d1f26087408b816102ea0774133803d026209f488398d7060d04c60c2934d0eba0a5a01ec03d21e607240ef818502620efa17fc5bd04a315cc2e280db0836009c011807f0b1602f40ec83cf0f6a055c1e5814705060bfc47682272072424c12842ff9f261b0c87782b1061e5e6418b40db8ae60bfc20d80230172036c2e287b521050bfe03f83b903b101fe20d8027024e5e3403b857300fe1714b87815684f715bc3d142718ada013204bc14702e6025a105c7af108906e63d781b9001a21140ac85630d1a484a0dcc7af001a095452d88450a320952006cc6500a6003429d40f589e62fc2006c77f001a158c1cf815910fe03d41d080a1075a1af4bd58c4507364e92006cc5d20de28d451882710e9e134c351848904f61e2c10591570ee60c7c47c88f1035606b443988a7318650cc10f843116d21f041d580b510ba20040dc800d08fd09ee2448a3514620e841d180a115ea095418e82ff27ce63a447c88fb0a12143445387cb3186166430d81ad28d209ec67383ab047e02d4228882719d90c7e24486a304e21d3c3c5820b22ae1dcc47c88f1035206ac0d6881d114e48f4c618431063e2bd40c2823b077a0cac050957d032603c218fc61b146a28c412d827b05120eac11f9739016a1e840508827063d09c6138813b0cee0aec9d543ad82b20b0c43f8b5284e31ebc180848d20de014c60c813b04e21dcc281825484e30e84138439f82b2158c43f80f5073b0e8c570439b8e3a19421cbc59b1d150e4e16e971086d31da41b483fa83b30e4c0ec43958be21cda097c12f20824322162cfc305890e3e2c3838f072722b48e4438f8b0e0762119d55f077208ca01bc03726510a7639382fa806f23dc43b803683175444740404b8d3e18940254139af32063209acc4d1e5e0e3a097c139025e062c09a8df1205e0d447eb41b7a93209f414e81b6834346ec7e381a120d10e468c5904b03423e6a1c7d5bb204507ae13e8e0703d50dfe12d817103ce16e207ac0f50f1503e600183b901f1081e103873686b72f3458085e519f90cd67639057032a3eac2348fbc85ff1d94465930f066a4f9c12a429987da3fd2140c72727ce4fe4979424783c61a6c3be82dd07b61744a4c40f9848e1e04140822305fe085c1ad80f92a22259c14c880d06fd08ce17e8c68834f40ec0d39498817f1afc11940538d7e014a04fc6bf017d025635f809e8007000c04a400f801e02520e3c1c701290e26741809484171afc10540598d7e01621c2c6bf1585089e35f822684c31afc13040f38d7e03ca1bfd46d01290de635f85a086d31afc7ce435dadca02521adc39301290d5635a80948643448c04a43198b820252101c20301290c362fd809485ff4cac04a42f78d7e42aa179c6bf27ad0bc635f830c85df1afc57842ed8d7e105a173c64b01290b1eab0809485675d6c04a42adb0e20252154c7ad01290a9ec1f80948503146c04a4273ae26025212cd2890129094635f8666849b1ecc04a42458dba0252111c6b70129085e34c809482d31a5c04a41578f6e025207cc6e50129020e041825525f22b8a041c6d515ee0c8454a4073803a2bd436a8ae080cf1edc04a806706c205a40ab818d2c56286ca5a869300f6057c28a830b064a420c2d3836b0eae1c6c11180730106085c00e80f915a1088ebc98343223208da041c50100e61ceca2c824480e7088c03890fd010615c40394245af0a02520b4c9c902af0bfc16d411d86f62d6408e87b50f6602543d4909f25da054c0b9816f048a0534182975911ba230a08ec7b30a2a0f6c126816710d205a40ab830d023909361ed87b50f6602543d4830b060a507c1cb9727061a054c0af909f023a091416d814c848b2c949818b1c8487158ca5f4233846623c48ff809500a6090c122978516a9091611988f123fe02541218245284a08ca122c05316d61cec96f8b3a84872da45a98217302e1b52119d32924262d4a10bc01d153d08367fe8fe30d863fe20e9c0bd23f654440cd41c39f7a4b7487641bf935e3c8a0abc3d924161c4a0a4c16f029100863ab802082ab12c41264147848a025a090c1390c6d042e938828081f30a241ca40cd8466049a04ac0950cd204840858bdf012a042c09080f907060bb406640f98ad2033204ac0950216033409080f9186e23c40ac92f50ad2) (ReplayFast.packedGroup 6 0x2ef2080c2bb0186014c049829f0ade0a1c47c88fb0f9623c497a848d001a19742c5874f0b2a296c07d808b0ea503eec4083a1177a093c5cc40f381260a7c02982c9316a03a635281f907421d4a061c7a9041502de05a80a7b0da1d4a04cd0f90c45024e02987a90376014c3d790010062029c00c944b0a164e8a02dc37d074a0e8c5c54007a22602e400385a70b05001e05b80c301d20f2c1e7812f000e394c73a8e391be236bc38f821d032a35bca8893c91a8a0a2476882671059001e05b80e9079602e488980c3025e0f3c2808099000e073c0a094390126063402d8f128127162c7c98f33225a2a640ba831702c20ac410e80e5205d001e05b8a990eb21ed43b4876f093a001c0798093001605b2079cfeb153207740c6814908d2174a003cf931e6608748968a9902f205dc2dd81dd062e058413380068133544404c818902820de43ba90ad22890266a888099001605b43af8109020e05041bc836881d3030c05c80b70016155c0ec93b5276e0264a8882c50b661d7a061c0b722265a44ba080c30b6e05040c340c39d12371c1dc88b88173039c05b91130f0203a405c80f30b6e030a079c0b901ce48fc07480b722261c543ba8587215a155c1e791448173039c91f816501725a44073923f01d202dc88987750b0e0e3c17988ed079e3ccc77286c3106d03ae18381e681d314a4073c5a70069037e217806c819b48749dd40bf8e62640a045c25507ca0b7c5f1408388961a8cc3f982301160572039d8eb2da204ea038c3ab1cfe03aa012c3b9004901b611094f880cf000c13940598f020dec1a482f5012e0f6a02ad08b208e06748c3404f88860f1a015c02b03e900c60fb848d0551002e976800b076600c418581b502be145401694b5060a502c5ac8325009e169c0aa8588809f50540ec403180620c9400583b3296a2d642c2826303b1002e0058031836a2d640b983b300120c9415b400b8cd2013c0ab800b2b960de40c6400badce05d40bc89c90016013ca5a825702020eccb7383052816051c0709415061600b41b584d30d0219a403692a302ae015406f83db06862954176836102f205d438d858b02a619a41d996e700120c9439b807300ce17dc04183df1eee016485991492f3a3f84018914a80b30b2c02c818511d501665b586ab2031015602783b3060a5b9c3c1940b0616055ca5a814701e6095c035805500ae063202ad6e71691013eb73804f16920ecc18594b504ae5b9c911814700d60472027c04f0aba488c0a9866907665b9c004832516b252d40bc8177061601b4098941500e244747878ff704d20c6c5558ab726362a3a027c00b064a2d642c283b300121c24422400badce19a4461943f049a0dec3da83b3060a0024192878328160c2ca5a92a304ae572c032804f07b205c41328aa7155a02bc55b40098f060ea4911800b2dce0c1418592ed296a4a8c12b80092066230c027c74b06f604040a380bf024601ac06694a480130ea40058009064a039c027805503b1013ea5a82570d264bb41d4830b060a5b9c00592230202051c3ab8059046e013c1ea80be80b30ea418594b504ae4bb4080802d07be03ea027c3a92446002cb7392ed028e0c2c08094b504ae0f6c02c80e700120c9417b806b06d600b4334806d0d261a041f58ef1081e157c02782450271013e074804f1089051e0a38c9d02c503eea5a83a90616095c9768101005a4a8c0058009064a0f8c0a780fb039e000c18683db046a17a421f834306e103ee97696e70016488c1d4878301f615ec0a3816380060f6a0a7c3a9061652d412b92ed020200b41f1800b001237bc08ec783023904c61928054823b015c16d818c81cf4bb491193c8818f3d5c7b0406d9e4a5c9c1ed400b80120164976817303622d6433496e72446571418283a906160f5c1ec806d00161dc40d0400b87520f5c18292ed03621e5419280090016073ca5a81b307b2530c063805105ce2dba063c08104521254186406d82de05c41bf85b911ba16b4332400b80b206c45ac86692dce4bb40b8830507b2488c1d483252066230c3a5811d298650fc03683b10e6216e4005405996b20024098405596b21612004c1b502ae002402a92230752050c07382191e961ed40ec96e70616058c02c8147060a19a4a5a80fb0eae01ac05f8f250d0213d406381398bee1cda073c0e7075201540ec9223029d039e3da96e7075201540a1800924465a4418284ed0cd20c2c03380be80130ea4185800900aa488c1eb814302c6039c0ec8c9d02020d0c9518a5481cf0ea40a74009836a0ea40048305308100261d481572dce488c1ed82ef05e20de402a8201202e4bb40fe800901ce19a409c85c480ab488c1d48783036a055c1bc85a72dce0c14976851502be0c2c951802d02ce01ac0aa8057031a015452a97bb06860f6a02ac1670eae0ea41858305036a488c02a80bfa9920f6a02ac3a92446169c182830b0a2a4bb40af802d02ce055407d871b064a055c9e4815306f20b8433487b52dce0d841ea834300e6020c0e18055017e0ec411583a517b5070e17082cb017d06163618047038502fe91183a9008e02fa0aac75702aa0d7a0b3c15706f20b841928588828f3274a6182f107b504c61928584822f0dec1ed410b8e4624e207dc3b306d503862bb803481b715c4c32407f8c3600d42bb857900fe036c3da801701bb))) (q (ReplayFast.packedGroup 6 0x45c7ee83b9163d0196422824d04f20f9401c805905ba02144078064810b00341c1808f1c3d01969fb82eb05d214941e780590bb20dec0e092ff0c36117c3b085a500ca2e6a02ec8fd314901560068586807301640058039171a25c40e48cd107c900e6422800d00160174612830f00b20934047875300aa03cc01c82d880bb0214006830f00b2002c3928c2506020aac02e90010f0e1864560405d86020ee418780590bb20174159408587720c3c00580590bb209341bd807715820b740cd81a707b60cec0bf817b0032053203bc3a5245623e49ad82af0c0a2cc202cc00b108a01dc046830f0e520164800878711e247fc04280931582027cb778b310e824c9a04fc24d0e521e1c47c88a70d42002c3a982cb00721b22049c08d0e5201dc187800b00b240043c388f1247a07cc04996f1152d024e4228085049a023403b80590d425bbc049865b15f5024e046872900ee0c3c005805920021e1c478923d2de10216046872900ee0c3c005805920021e1c478923d183a5bc41df4059811a211403b800b00b2024c0458085182207cc5b0409380b2023403b800b183a467466c4059801a02341878845049a01dc005878100b230740f98b6d0772006404f4059908a022c1bd8731011a0c3c12683e500b2117c3a3861b0226024a045c74b06f6022a049c07700320234394800b011e4b6c63040598e960dec3be87310f0209342bf805900d2149c05c40598e621dd4ae8874b06f61df40f18781049a06f4a0696ab000e016427f8525036602b4062408d908a093403b86a10e960dec0058085011a2f145c68bbb0e6217e455681e30efa029c118830901261dd4bcc85270a4a574403481b3015a01640629118812702345e28845111601dc0058b8d075e0dec3a38093178d029e0468077108a09340058b8d075e2f140428bbb06f602e43a38bc71116024e00c92da811b00340428845049a01dc005837307ca1c9c0469731183a33641d7878104f2144405c8cbb07a200043a18734811b2114046806184f2083c0308374811b0214422824d00ee1a840058aef0bf23042042c845049a004403bc00d001630940428bcd00ee5752042c00d108a0934042807720f62c040058c2512e20f940e4829c80ef0034422824d19fa5bbc681869f0b96002c612808516020e8c11d8076810b003467e88450e960dec0428b7501170ee41234085801a002c6128cfd2e625ce45e64081a5922fa203bc3e504fe319a038c00d1199018e164811680a30e040f2946903c60cc432b811b00a201a47cc40618e96093407f811906e60dbc00381270e8e08ca02fc24d108901569b888f123fe4bc45f440538df2523a018c56f0ecd003600682a8804f55f40cf9422801b0eec3d487af108a00c4013800d00e2014c868855d091a1e8c8c281991f2d014e3d796bc8063015401880d5276900c602a87af004e014c9e493b52e3201ec03b803131ea40c4c798109020e017c3a7814a80bf1ebc00680710b020512018c00d00e200c4c4a9185219e03bc0cb904480ab0034038814300aa15f4a8887191f71015600681430f5e01c43bf95110b023ee40f68182804f444c0068071004e0eec04640278f5e1ea4a159113001a01c427487a11f724ed409a400d804e1e8403881b1036a003402a80312d7a3e5c8c29105033e530c84440558f5201840da81a900e209ec422400d804e1e7c03887a907ae0f640d981b50efe528c9c096a30512094c04282bf00be01542488f7f001a5444b5e914122ce3c2410e8adb2b2d01863d4800d804e15f400681b50352014c42281b90912024cae08be280ab1ea4013805f0afa00340d993b5036a06a40388053113a13bc42281b900aa09ec2858fda80bf06cc9da8071036206d419380312d7a3d32013c3d100e20f5ca9e87a907b206c40da877f00c21d44abc805f01161754adc810300c6009c0408e650c163fca045d5792a7a0cfc045406180e20e44b6f806080e301c4053867680930f4402440a7819e01c2049c3370e3a09545f3850b31d1022e3d787a9001a014c04981b914b61d4c38e808a8127014c00681b9108a2cc419b8f0c80f30e5c9db83fe80e3014c04980c30f5e00c4053829f00f202dc0bf81792d7a02ec2be897f0a86361c05e83410f520ed44228f3913ea01c401d40bd8efe1e7c3d0827507b502ee05380b702f205fc1dd8142816f029c06180b70a8a15f43d796bd00f2157401887a90f420a1c422864f11f65d043e58d61030502de0298093014e0a7c07487af0aba00c43d4828711f2229c36482c91986017a03cc09301860a7c3bf962b004702ec05e9283282a030403c802308aa07aa053c093053e029ca5193ea814f03ec3d780532d7a00c405b80a70f520aea05bc7a123623e7c2b780b701e5029e053856f24363ef447d81991941029e07480f30896029c05a847d1aca21bc990920711920a3498640fb8f5e5af4018801923c903ce5f483a11735030e06187a90019030e38e80f30186014c3d780fb07421eac60240fb8e3a2ecc9d58bba81e71234061858b0b02444c02987a9001a5af4a25856f0cba478447c88f10a0e4bd408e86b90e9a03ec1278be48187024c029829f018603cc052856f02024ad447c87a9050d04062b7848d17f6636459d8be72e722e62079c0c3012615bc3d4828711f2229c0798cc30201047659898810742) (q (ReplayFast.packedGroup 6 0x341c24171801a40620b3c00d2f2d059600682f682c700340e74161801a097a0afc00d23f1057600681c4802f003400b415b801a1c3a014c00d0051055600681fa829f00340e64115801a04520a5c00d0be5028e00680a2829300347a14147801a4d320a2c00d12e5050e00696ea828300344a34139801a2b2209bc00d16fd04c60068c0e825f0034629411d801a2d7a08dc00d1771044e0068c74821300345a34107801a2fca082c00d1709040e0068c388203003467a40fb801a160a079c00d0b0903c60068b2481df003460d40e9801a2f0a06ac00d16d5033e0068c5e818b00345d040c3801a2f6a060c00d172902f60068ab68177003458a40b9801a2a8205bc00d15a502ae0068aec814f003458740a5801a252a04fc00d185902760068cca812b00346374093801a2dea046c00d17a902160068cb2810700345d84081801a329a03bc00d15c501960068c0280b700346444059801a2d52019c7810e061c2c25785d480430934000800b0d420164010801902b64ad44538033301a0b74abf98b5043e016c1cc92390dd2020c31a405b80b60b04620405b891a056c95a80af044a0ebc5f54033801600cc55c8acb075e02ba019c15b114e002c144848931861d9402d93e7015e0ea41d7803280b71a8455d8929124a0ebca728b07035606b41f04021800215bc00080650db624243e58907114e21cc95a802d00b2016c55386a100020a2416e9071300e55fcc5a80210b32165410f8977035606b421895ee80cb0004016805900b6002c5c4405b801602bc2b68727075e642c55187410ce22cc202cc6a10002002c12d85f900b201949f380af0ada1c9c39788f90752642c45387411662092c102805a80cb016400086a10bf2002c5f1801902b64ad4453876504ce2fea02fc00d07720bda02cc0010d4217e4005802d00b22cc43a0856f0a59016635085f9001601644838903114e4c3ca7a8be3088e630a02cc6a10bf2002cc758b7925860ea4373878711f2229c1258205171500b6000802d00be15bc00587eb245623c48ff931f166223e4453935b074a0164032807384b60c3ca9682a70c3652cc6158c3517d5019698f8b3106061a8403983a90409016600587eb245623c48ff931f166223e445383a500b22bfc18186a1075201dc10296ef180d0166005805880bf0034005802d074a000491588f1247a017c5f996110ade0d1c3d1848d049a31ec52d8c4680bf0034000802d245623e4478923d256a002c1d287290ade121491c93f1231a584402f8c3914b6300a02fc44b245623e4453887311e2002c1d2824d013a1a8c865930d0806186c12e90f7197e2cc202cc7eb263e096459840338d5a002c47c88f1114e47fc61a939b263e2b1c55e8b31040a0932016c00d00020054005802d0e520c3c2b78399269a2b243c688f910e600cc02c93770d520824587405980b206648c640598ade1ca43c688f1247a4f2c0c8918c806700340008015001600b4394830f07324d3456483b9000215bc394878d11f2229c019803985921d9400140338ade1ca43c688f910e6121415e80b126ee19bc43580f103261e8a016c00d15721fac5694015801a00042b7872905ba00543c2848d11f61f2c1dc8d6105ed008691c83c3014a02c40db401587720e22002c38b071a19bc8c6819126ed0006005800d000200140408c2480030004002800b182100161f287c5000a01640008bbb1a0a25c2002c00d000200543f58ce08003017c4228005000e008402c85d9000a28540068005005a00041f2805907ea157401085d906b61a8401080390706400402c872b000a0ebcc4385f90e862b92016c00d0eb20164010800500720e0c1e880cd20020f94395878711f223dc478935b103a20d48ff923d00660be4016823b26fa48640e896f10bbe4f4416883f3064629447b7402d801a008401c87eb16010086002878100b2008442283e507021cac1fa896d21e617d43a58d2501fe127c25a81c9021a0a6c01685e3015622ac43c84cf0aba0624ba083d12dad017602a84048043017c00681cf003201641f283f500ba19d42ec80212e7a003402c8005007248ccc52861d11e247fc019973910d60ebcb764033801a2f34c758bb280430f94336867500b20fd401c98a511f24ad44538ce300660f3c16e80850042460a019c00d000a0f94c5288f9256a01641fa960f0066072491986330c62186c05c8065000200e408b827d044a0ea40c084830d8621ac10690e322a6262c09b934680cb00141f280b900b20fd41ec92332c1e186c0e496cd04fa05fc0ed405d80b200e41f2880f314a583c47c81c9256a11bc052827d05ba024a010c00d314a0e84478870117990016006803900b2176442283e504f209340328021000a15741fa835b075e00e41c1900100b21cac4cc4021801a00e41c19001065a0214010957d24422a5a010d2e700b9001613c8039070601948008059108a09341bd83e50e561d2425783b900420754002855902a602341d78998811b0034580810517990196006884506f6093413c8749095e019404683b9012a00840ea84970ab102361f2803900b2203c049406584f22114032808d0772066c0bf8116811b21141f2827900ca023401c8093801a319c5cd81f31679023602c83f50aba09341bd80390b925fec24396bd10ce219442d98212906072413e817f0302) (ReplayFast.packedGroup 6 0x10e1fc833c806b005c35087530bf200d4c528a92806b00ac0234013802e1a840b183b10036241c4828903104a229c44b930f0f0e1e1401a873b00a6004cb73804331621b2416c861b00de01fc03c4043802e0ec400d8907114e240c98787870f0a00d404786a100a6004cb738825090e01bc03f8042811f1a84363863b128101fe0228041054a08fc4cf406f80565b9c4ce83a112f5010e00b83b10036240c987878500a6004c245845908c6120c48388a7045a629401596e70f0e00d439d855d12121fe448288970d42058c0da858b079a01bc3e987c1109a010c36189410e1a49e40478cc506220c5403f80931a9e372c6f098850121024e25388bb11b6090411e84a880ff37cc063828f1175010e00b873b0762006c48388a702c606d482e97b1216a42cc6e98dd70796186c02190af16620e9c18a8fe70eaa3db485180070a460e5407e406f890e0ec403f86c300dd01fe4a0813d0e1901be6e9804317c5014e00b83b10036240c98787870f0a00d439d8905112e241c4538825103a1a840b181b50b1648ac13682cb117a2d8c5c082a30d920854059861b0c720cbc8598dd7079642bcb3f8fe700de3f441a8901e8027005c1d8801b12064c3c3c38785006a157448487f9120a225c48388a702c606d42c5800b00a60c3cb9c9747123e246c1df81ef153601fc16680130c36191cc5889410e1a0d9421687552d8e023c44c8361061e06947aa811f01d5024616a828f1b9e3332047c0b12c5662440d14013876201fc166830f0e7606d42c58079316225043868365062a10b4b6390a7287e119c009962b1dd901e616682cf0b1618e436183cd027e023c1e58078811f06d411785ab286a1d74864407f8e761a840da858b20ba1b24085861b09060cbc85983cb00fd014e00b83b10036240c98787870f0a00d448388a700a6023cc52930d1595023e36180170762006c481930f314a0b6456540538762183cc5889410e1a0b3c166813d06ce2104c5289251252256201ac01d0069009eb73802b004d00d600580170762006c481930f004e00ac56398a50739009e00b80a12e722fc40a882d880372de400bc163002e006c00581630e3a009c4b882fd039200d4015973124260a1404988f7013e020444a8877112e00a410880e1013900d64b881c906f21c7400581b500a6023c3e280290f0200d4070820f0ae203743cc8625279215348248e1d0746029a047c07702e20bea029c00b00ca629447c88a700a50176b9c83ab017a5304062405382721d4c98a81068097024c0469739013d009e00d800b004e012c023c16300ba011a025d739018a02d41e1886f261e6294041402780161d4c08380b5078621bc98798a500c9009609b8eaf0185006e0058163036a0ee400b871d003619c416e81a707b607c41b0836f06864f840cd80c316620e84048401b82c6002c00b871d0512006c0a3878711f223dc4538897004a050405280bd004e029c39e862500961fccc009091091e122c09e83632bdd009ea96861b2fd202da012c01b0e3a002c0a3878711f221cc478923d114e023c04a80272a5a186cbf481070476014c06780e10049014e0ac80531905025638e800b028e1e1c47c88730f9223c491e809511ee225c1dc81b50b16172c39e869f0c4a012c3f9980121220b241688501057a043ca7f8115091e61fc22c845b1dd2584465e40958016051c0f882093022029c013c0c31662009c1e1811280371c741dc800b01fe0dbc4b8824b0cc2307c0e481f10592025417d806500362cc204ac0770036029a047c3b90016032c04a80ff011e25c204ac71d028e1e1c47c88a72fd202dc38e878711f2229cbf4935b018a403404a40cb8c3654b40b34091aa2204d2047d2630cc1021e01580a080ff3b9481685a71fcd01ee86d875d218101e631d81b50b160b3c36183cd21b216ac86f405d836a03842b98007028a1d4c02e8b53163620c402c405d8ae2629433188f102a647fc91e94ad020a03c408e83a101b5011e15d833d11e247fc97a8753008e0044c2d8058808f2da406a808f2bb1010ea2f9770807b2cec5f39745173100be2b680648057011c0158157005601fc02e803d005615740da818d031201e4017804307aa0242021c457205900be03c855d005651a40708887036a063402184010866062403d93b51e6a1074073825b06c23d1404880c724d604b4017808708ce032c85b412d9dda35e43618ee6812300ac0708887079e0b740484079805615740da818928d20384443818d0086100403d93b51d7a039c2c5830f025a0f3c1ea8079037e050c10d412d8aba00aca3480e1110e06d40c68043080210cc0c4807b276a3cd475e841d01ce162c187825b08ae19040d787fb267a05540968ec108ce3e420aac19509ca0b5a096c1af0ffa20f43ff812d1e6e3e140a1c75d160904b610e8d4706da3b243ae8ecc808700ac2ae81b50312039c2c58ef51b060a84021812d02864edc22b8ef9080e262414a4143854206542ae833508c6249a01ec55d00560174070807f28d2221c0da951101fe05d401e8e5080bb16ac01a402b84f215740a1802b00b9050e0c1855d04f214a40a5815502f60f648838142830715749dd824d070243cc202805502320e0420480010f0205ac41784af00ae050c19482d32d7a5d8c24683cf07261f0a006c00d1bed037600680dc82f3)))) (q (q (ReplayFast.packedGroup 6 0x1a9400c856709464f9c47892f5270e23e445398b5000e004400b40238026006414c87f4803f006400987b50002158c00a80070022002c00f816100b222c4032401f81fe0434005801900261ed40008563002a001c0088727094621fc9e093e702b2232c47b81390ea62e0443b861b3076133200cc0070022004c3da80010016007c0128023003202f2012c0610025008e00a8007002200340a3878711f22094012802300ba03c2012c0070022051c00a802f0ea605e434a4023800e00440a3800d0f0e23c491e80152c22488402c856d009a00aa00fc00b002a004406a802901de5ce40744019802a001c00880b92e7204e200bc2cb016d0056009801b00220054006800b000e051c3c388f9114e162c00c801f002e017a00fc58b005900760a3807700ca584404140198016001c0088015028e06a40da8001005a03141388082802b004c3da8019003a0f3c00a80130f6a000400580070022007c03b80650266151a00fc16b00260e0400e82e505c61494c81861b05921ed400093e711f2229c365401d877203fc009838107b605bc0be817b00261ed4000838105121234b5e919922b245e484c80891e3100560668012800f004c00580070022007c0988015023a5ce408d80510039005600f80130f6a001c00883b9002a033408d401f80261ed4008801f00460ee4338805f002a069c04581b303fe149401280c3004e0232012d6bd002609e407f89710aea60b4a8080f302f63c4a011c0130f6a1d2c01280ad004609e402880f30aea5af46808f128047007c01280ad04fa072400987b5036605941d480010016004401580230072541401a80ee8073004c3da80010016004406080f1058603a2011c0ad03661e0401196bd049100d639487770de64fd2012c0130f6a00042b7800b00220094280852503c20034c74802b818a041cb9c8108804b007c00987b5000215bc1bd800b002200943a3802b0096505c47c92b500420524112402b86e601d4c16402580261ed4000802504f201440f086e1305a03cc1e8804f0aea1f32012c14500261ed4000837b001600440128027009602fc30d800d0425009e00987b5024a000200fc0130f6a00042b7874b06f6002c00882c9079e0b7417582e9028a149400f812300d2009c3be86e1004a012c30e9582804f004c1bd87b5000215bc16e82eb05d2149400f812300d2002c008874700ea1044c1680a9136e012c01086790d121e140a486d711f1007e94183d9079e072c1378c231ec90076008805b013a203c09740078026001c2b7801b8f6a0002003c4d3002600743da800101fe25c408681c90502006cc6d861b000e60b200ec01d003e004c3da800100161e1447d87cb0022008424688b28043020c032916300b1007e008801305ba0dec3da808b0772017c00080d9033606a419d817b02fe24dc0a68082803b1c940088727001a006e008801300a20202008c01b0b16004c008802100110046008801b091a15bc3508013003a007c03198b4803f006c46588c9261e47fc90d86e72555004600d848d0022004c1d4800716f21b4c481861b261e486c38d927e8023009c1d4801b002202bc12a80270752006c5bc8903261e241c453801300561cc42b7921b0dce007a015c01304f20dec01383a900362de4481930f120e229c95a80af079e134c35080130eb215bc2468a812afe500441994e5160e01f44c681ab035a1e72013c01b004e162c0108012804f006c350800916f2241c453802b004e0b24c5a402b803612340d4801b00121a842b794e480130ec40044027822e004a00ec1a929c9006e00087b50025005e01c80c48027002c0098017006a300200bc013004e007400b83af0036240c987892d010e1e12009c0170026009c00e86a102c61cec01e83af0136006c48389051206229c44b930f0f0a629401581b5077219c4a288baa807b0b7400581b5077219c462481a72fae2cc2013c01702c6004c013803d0086002c144828b01fe0dbc1dc824b0cc2307c59881f10592233cbc7860e808700f4013801d0026005c3508163036a17e41d7801b0772092c48389051206229c44b930f28a2629456e403d802e009c39d801d00261a84bc28907120a229c44b803d0bf20ebc04d808f1226245c14886c50c1e044484880d319ed00f600e8163002e004c0139785120a225c48388a700160a240da828b0772183c9708110804f0074009800b002e1a8401385f9007a06ec3c388f911e2229c8ff98eb003604ec1d4820519e100f600b86a1004e17e40098b4f006b002c00b86a102c60044c528c1911e203848ff90810f25009e0058017158e0ebc00d8903261e6294570401d8026002c00b86a10e4e1c741cd82bb20f260342fc8ae08027005c35080130dce1ba4393871d003a2d4c57094af2dce241c83c823f2515004e00b86a102c606d42c580350762004c00d82c9079e241c4828903001620944538897261e0a8c364860f0f0e1e14021802b004e1cec0478011090e00f403780e1065e001c457807a8087058c01a8013079e010c0da80170762006c481930f0d420b2448388a70d921e14178855d1436119c19e811901c24a0c093818b0251010e00b80350762006c481930f0f0e1a8400982c9120e229c364800b090e026201ac01702c6002400d8903261e1e1402180170012006c481930f0069002600483af0ea5) (q (ReplayFast.packedGroup 5 0xccb6c400d800e0014126800101461fac01d4005801a005438e800b000a005c00c8083075e2e2200cc0010ada142c00c83af27e2031200ccb871c92030200bc005002a1c740058001005a002400b850b00360004016800907564fc4084401780b20eac0324005801600340008017003200b4002856f0041001600c802d002e00042b6801f05f20e84496894f2a0621bc08488f1247a001200fc001002a142c00b871d0016006e9f881068033005c00680150e3a000404180c50a164fc200bc0150e3a000449194ce802b001c005800d049a028401680150ea61fac0824015800e003412682bb0142005c3f58014802f001c1268001020602142b69162801b09e40064015800e0004126856f243623e447888fb10e647fc3e5941d17e10036000800d002a1cec9a28019002e0ebc3cb89090f96006c2898595085e1f5412a401b8036003400a801700324d1400f873b075e1e5c4828877004624243e58897120e1f2401282550002142c9ae8d7700da165a012c95f130e154c1258a2a803f00349a28019002a1cec00b83af0f2e241443b8023003e011402088d080472a2412a401f802a1abc00d800d0e76000400b83af0f2e241444b8019268a09549ae8d7700da30ba00dc0150fd6005e00c9345001a005400589a713521c74be288970036005c55f80070e760004001825517da00fc9ae8d77090610bc30d812100ce15d41aa904e8037002c4d489a70e76000412a8bed007e4d7406f8d7680334d1400a80011b0a003439d800b277a4d4c5f14017a68a003439180150e765f1442d800b074a5d4429687530d4e2cc400383b90446003439180150e76002c1268003069e23848ff8072802b01c4005801501de00a40749163005a035200ac00b002a534403240158002264c1d0801529a2020a00ac001132605642b1800b06de25b400a887f02c1005600380ff12e21d5c0058003042e330407b816d00d615d46e28608801b001c005824d001a004c080810302b2056a009c0070016093400080131832095418e8337075e00545b48fbb29550056003824d04960ccca3c4013800e002c1268001225630049de80130e8200241258b30801b001c005824d0142005400687eb01e90056003800d049a1fac60c400d800e09340008101020600344c9401380024f044818242802300042b7878b11e247fc4468e0517e900361d083a502065b9c05d40078022006400b801f029e005c00a801100b2004c00d80070022007c00b8083074a003416582390d4a00642b192b30f0e09ac30d88f903924ad40114007802e001c0088076802f004c00d80190ace128c9f388f125ea4e1c00a80110212) (ReplayFast.packedGroup 4 0xc00a83b901f231241a280d8802b001c000800d049a0aec9f8800b00550026000856f000e093415d80012436001c12682bb001a002c0028003000223e447b88f111f64d6c44b91ff0f9616542418015070e1e5c98f83a900120ebc59882ad2a5a071c30d832118550056003800d000223ec3e585970b2a0344478923d11ee225c43e8877049a0aec0058147003a005400b92f32f36304c904984706ba109c1108197031e04ac9e583130191005e003800b028e093405081032c2202ea00ac00b028e0014098811b2c2202aa006c007000a093400080a3070e002c01d800d075e003c3cb91f72a69004e003800b000a09340008015002e028c01d800d225625540094017800e005c002801501f60f5c1e8824d0a52000c8d0917d22be419c5b9821d01ca05bc8024017800e001400a80fb07ae06c412685290006221ca6195cb001a42748d0917d22be211c8024015800a015400a400d800e002c002824d000200345d1401587ae0f440d88001012e005406b8017009205cc2b781a0802f001c00b86fd03620f441eb8097002a035c3c0824d000a14a400180012986015c1a984b3057a03b40bf89f51a4d005e00381b107a20f5c04b80150f0206cc002824d00060d5c1ac83fb2986015c39b855b02be05a418c8975040623741a585f6802b))) (q (ReplayFast.packedGroup 3 0x604007800b0006000403b81610aaa0d1c0c79046802b001c004800501fe5d040068013049a14a40a581771d4e3b3c07d85410bae1ce42ae810d12e207240b580010e42038c00a80370f0a00c41f688f70c360b1c43b97d5013900560038721000600241b7801307b6001407f9741001a0934294814b02ee3a9c76780fb0a82175c39c83a90002248c3cb4009800e00340098005049a000c00082bb0012085c2b780170f0200541c397c50f0a225ca3c88f1075247fc1ed879306c219ac34e86af125e028400c81d703a6525a00cc007000a093409d800b0ea641cc5a94017800e004c126800502b9005600380090026) (q (ReplayFast.packedGroup 2 0x128400480ff001a04340f480008007001c00a8013049a0014004800306de0f6c1d4800f00162b840428c010746004200ac0070012001407f9741001a004c1268529029605dc7538ecf01f615042eb873906de000c1ed83a90002005400b992b0f2d005e0038013049a0014004814b01fe5d04006852902ee) (ReplayFast.packedGroup 0 0x1c0ab8007000a093400a813b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37671 : (runProg 6 (evenMask 217) (s37671,get4 s37671 0) p37671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h38 h47 h62 h64 h78 h91 h94 h96 h102 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u54 := (R u62 (R u53 (R u38 Z2761 38) 53) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37671 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3477,Z7159,(R u1 Z8 1)⟩,⟨(R u91 Z952 91),(R Z4578 u106 106),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5548 u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2620,Z6366,Z2620,Z2620⟩⟩,⟨⟨(R u68 Z173 68),Z3725,Z7338,(R u68 Z173 68)⟩,⟨Z1125,Z4718,Z1125,Z1125⟩,⟨(R Z2003 u47 47),(R Z5755 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2741 117),Z6578,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3881,Z7503,(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5177,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z5844,Z2242,Z2242⟩,⟨(R u121 Z2932 121),Z6831,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4276 u106 106),(R Z7730 u47 47),(R u78 Z696 78)⟩,⟨(R u96 Z1433 96),Z5307,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6134,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6973,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,Z7191,(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z4610,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),Z5568,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2669,Z6430,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z219 65),Z3763,(R Z7395 u47 47),(R u65 Z219 65)⟩,⟨Z1153,Z5072,Z1153,Z1153⟩,⟨(R u57 Z2086 57),(R Z5774 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u53 Z2808 53),Z6646,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4146 u103 103),(R Z7558 u47 47),(R Z517 u27 27)⟩,⟨Z1311,Z5204,Z1311,Z1311⟩,⟨Z2274,Z5954,Z2274,Z2274⟩,⟨(R u57 Z2949 57),(R Z6878 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4380 u103 103),(R (R Z7760 u47 47) u94 94),(R u15 Z722 15)⟩,⟨(R u62 Z1507 62),(R Z5372 u103 103),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u128 Z2483 128),(R Z6194 u94 94),(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨(R u128 Z3247 128),Z7004,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3586,(R Z7245 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1039 53),Z4651,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1862 68),(R (R Z5711 u103 103) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2692,(R Z6496 u94 94),Z2692,Z2692⟩⟩,⟨⟨(R u4 Z335 4),Z3803,Z7435,(R u4 Z335 4)⟩,⟨Z1178,Z5108,Z1178,Z1178⟩,⟨Z2147,Z5799,Z2147,Z2147⟩,⟨Z2865,Z6720,Z2865,Z2865⟩⟩,⟨⟨(R u68 Z577 68),Z4178,(R Z7646 u94 94),(R u68 Z577 68)⟩,⟨(R u91 Z1373 91),(R Z5263 u103 103),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2322,Z6014,Z2322,Z2322⟩,⟨(R u57 Z3010 57),Z6917,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4516 u103 103) u106 106),Z7799,(R u65 Z845 65)⟩,⟨(R u91 Z1592 91),Z5394,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u128 Z2499 128),Z6274,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3323,Z7025,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3649,Z7279,(R u4 Z156 4)⟩,⟨Z1082,Z4680,Z1082,Z1082⟩,⟨(R u38 Z1933 38),(R Z5733 u103 103),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2714,(R Z6542 u94 94),Z2714,Z2714⟩⟩,⟨⟨(R u68 Z373 68),Z3858,Z7459,(R u68 Z373 68)⟩,⟨Z1212,(R Z5154 u106 106),Z1212,Z1212⟩,⟨Z2216,Z5822,Z2216,Z2216⟩,⟨Z2904,Z6781,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z632 78),Z4224,(R Z7682 u47 47),(R u78 Z632 78)⟩,⟨Z1394,Z5285,Z1394,Z1394⟩,⟨(R u38 Z2350 38),Z6070,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3074 u64 64),Z6940,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z901,(R Z4554 u106 106),(R Z7834 u47 47),Z901⟩,⟨(R u65 Z1692 65),Z5416,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2582 u54 54),Z6317,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3376,Z7109,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,Z7173,(R u1 Z13 1)⟩,⟨(R u91 Z961 91),(R Z4586 u106 106),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1782,Z5554,Z1782,Z1782⟩,⟨Z2639,Z6378,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z180 1),Z3732,(R Z7356 u94 94),(R u1 Z180 1)⟩,⟨Z1129,Z4726,Z1129,Z1129⟩,⟨Z2038,(R Z5760 u106 106),Z2038,Z2038⟩,⟨(R u117 Z2745 117),(R Z6592 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3885,Z7513,(R u65 Z431 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5182,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2253,Z5851,Z2253,Z2253⟩,⟨(R u121 Z2936 121),(R Z6842 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4286,(R Z7737 u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1450,(R Z5330 u106 106),Z1450,Z1450⟩,⟨(R (R Z2453 u79 79) u103 103),Z6146,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6979 u47 47),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3546,Z7196,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z4624,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),Z5573,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2673,(R Z6453 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R Z249 u14 14),Z3780,Z7417,(R Z249 u14 14)⟩,⟨Z1157,Z5079,Z1157,Z1157⟩,⟨(R u57 Z2099 57),(R Z5779 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u53 Z2818 53),(R Z6662 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,(R Z4151 u106 106),(R Z7575 u47 47),Z546⟩,⟨Z1322,(R Z5225 u106 106),Z1322,Z1322⟩,⟨(R Z2289 u106 106),Z5970,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6902,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z758,Z4391,Z7776,Z758⟩,⟨Z1553,(R Z5376 u106 106),Z1553,Z1553⟩,⟨Z2487,Z6214,Z2487,Z2487⟩,⟨(R u128 (R u96 Z3297 96) 128),Z7009,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3595,(R Z7253 u94 94),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z4660,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1871,(R Z5718 u103 103),Z1871,Z1871⟩,⟨Z2697,Z6509,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z345 4),Z3826,(R Z7441 u47 47),(R u4 Z345 4)⟩,⟨Z1182,Z5114,Z1182,Z1182⟩,⟨Z2157,Z5804,Z2157,Z2157⟩,⟨(R (R Z2883 u54 54) u64 64),Z6726,(R (R Z2883 u54 54) u64 64),(R (R Z2883 u54 54) u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4186,Z7654,(R u68 Z586 68)⟩,⟨(R u91 Z1379 91),(R Z5268 u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2328,Z6030,Z2328,Z2328⟩,⟨(R u121 Z3028 121),Z6924,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z864,(R Z4526 u103 103),(R Z7805 u47 47),Z864⟩,⟨(R u96 Z1638 96),Z5399,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6286,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3335,Z7032,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3675,(R Z7287 u47 47),(R u68 Z161 68)⟩,⟨Z1093,Z4689,Z1093,Z1093⟩,⟨(R u38 Z1942 38),(R Z5738 u103 103),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2718,(R Z6550 u94 94),Z2718,Z2718⟩⟩,⟨⟨Z384,Z3862,(R Z7471 u47 47),Z384⟩,⟨(R u96 Z1219 96),Z5161,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2222,Z5827,Z2222,Z2222⟩,⟨(R u57 Z2916 57),Z6789,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z644,Z4234,(R Z7692 u94 94),Z644⟩,⟨(R Z1418 u27 27),Z5289,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z6082,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨(R u128 Z3084 128),Z6944,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨Z913,(R Z4561 u106 106),(R Z7840 u47 47),Z913⟩,⟨(R u65 Z1703 65),(R Z5535 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2600,Z6330,Z2600,Z2600⟩,⟨Z3415,Z7122,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,Z7179,(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z4596,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1799,Z5559,Z1799,Z1799⟩,⟨Z2660,Z6394,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z202 65),Z3738,Z7365,(R u65 Z202 65)⟩,⟨Z1134,Z5059,Z1134,Z1134⟩,⟨Z2073,(R Z5764 u106 106),Z2073,Z2073⟩,⟨(R u117 Z2750 117),Z6614,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4122,(R Z7522 u94 94),(R Z461 u14 14)⟩,⟨Z1289,Z5187,Z1289,Z1289⟩,⟨Z2258,Z5857,Z2258,Z2258⟩,⟨(R u121 Z2941 121),Z6857,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z707 15),Z4295,(R Z7744 u94 94),(R u15 Z707 15)⟩,⟨(R Z1472 u61 61),Z5336,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2469,Z6162,Z2469,Z2469⟩,⟨Z3211,Z6986,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3551,Z7200,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4637,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),Z5578,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2678,Z6469,Z2678,Z2678⟩⟩,⟨⟨Z281,Z3786,(R Z7424 u94 94),Z281⟩,⟨Z1163,Z5083,Z1163,Z1163⟩,⟨(R u121 Z2123 121),(R Z5785 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2822 53),(R Z6678 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4163,Z7601,(R u4 Z555 4)⟩,⟨(R Z1335 u94 94),Z5230,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2293,Z5986,Z2293,Z2293⟩,⟨(R u121 Z2974 121),Z6908,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4405,Z7783,(R u96 (R u78 Z796 78) 96)⟩,⟨(R u15 Z1573 15),(R Z5381 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2491,Z6226,Z2491,Z2491⟩,⟨(R u128 Z3307 128),Z7016,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3613,Z7261,(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),Z4671,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1888 53),(R Z5722 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2703,(R Z6522 u47 47),Z2703,Z2703⟩⟩,⟨⟨(R u4 Z352 4),Z3830,(R Z7448 u94 94),(R u4 Z352 4)⟩,⟨Z1195,(R Z5145 u103 103),Z1195,Z1195⟩,⟨Z2162,Z5810,Z2162,Z2162⟩,⟨(R u128 Z2894 128),Z6742,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4198,Z7661,(R u68 Z592 68)⟩,⟨(R u91 Z1386 91),(R Z5273 u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2339,Z6042,Z2339,Z2339⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6929 u47 47),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z882,(R Z4534 u103 103),Z7810,Z882⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5404,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6298,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3352,Z7070,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3683,(R Z7297 u94 94),(R u68 Z165 68)⟩,⟨(R Z1101 u54 54),Z4696,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R (R u38 Z1950 38) u54 54),(R Z5743 u103 103),(R (R u38 Z1950 38) u54 54),(R (R u38 Z1950 38) u54 54)⟩,⟨(R u53 Z2731 53),(R (R Z6557 u47 47) u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3873,Z7477,(R u1 Z395 1)⟩,⟨(R u96 Z1226 96),Z5166,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2230,Z5832,Z2230,Z2230⟩,⟨(R u57 Z2921 57),Z6800,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4250,Z7701,(R u78 Z680 78)⟩,⟨(R u91 Z1422 91),Z5294,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6094,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3092,Z6955,Z3092,Z3092⟩⟩,⟨⟨Z917,(R Z4566 u106 106),Z917,Z917⟩,⟨(R u38 Z1724 38),(R Z5539 u103 103),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2606,(R Z6340 u47 47),Z2606,Z2606⟩,⟨Z3422,(R Z7131 u94 94),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3506,Z7184,(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z4604,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z5563,Z1815,Z1815⟩,⟨Z2665,Z6418,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z212 65),Z3758,Z7384,(R u65 Z212 65)⟩,⟨Z1147,Z5067,Z1147,Z1147⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5769 u106 106),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u117 Z2783 117),Z6634,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4128,(R (R Z7528 u47 47) u94 94),(R u78 Z472 78)⟩,⟨Z1302,(R Z5197 u103 103),Z1302,Z1302⟩,⟨Z2266,Z5865,Z2266,Z2266⟩,⟨(R u121 Z2945 121),Z6870,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z713 15),Z4310,(R Z7755 u94 94),(R u15 Z713 15)⟩,⟨(R Z1497 u94 94),(R Z5365 u103 103),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6182,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6997 u94 94),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3570,(R Z7235 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z4645,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1854 68),Z5585,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2683,(R Z6484 u47 47),Z2683,Z2683⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3797,Z7429,(R (R Z329 u79 79) u103 103)⟩,⟨Z1172,(R Z5104 u103 103),Z1172,Z1172⟩,⟨(R Z2131 u106 106),Z5795,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2843 117),Z6694,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4171,Z7619,(R u4 Z563 4)⟩,⟨(R Z1339 u94 94),(R (R Z5258 u103 103) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2318 u47 47) u61 61),Z5998,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z2999,Z6912,Z2999,Z2999⟩⟩,⟨⟨(R u1 Z817 1),Z4412,(R Z7788 u47 47),(R u1 Z817 1)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5389,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2495,(R Z6254 u94 94),Z2495,Z2495⟩,⟨(R u128 (R Z3311 u126 126) 128),Z7020,(R u128 (R Z3311 u126 126) 128),(R u128 (R Z3311 u126 126) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3639,(R Z7269 u47 47),(R u4 Z152 4)⟩,⟨Z1070,Z4676,Z1070,Z1070⟩,⟨(R u38 Z1926 38),(R Z5727 u103 103),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2707,(R Z6534 u94 94),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z366 68),Z3835,Z7455,(R u68 Z366 68)⟩,⟨(R Z1207 u32 32),(R Z5150 u106 106),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2210 u47 47),Z5817,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u128 Z2900 128),Z6758,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4214 u106 106),Z7674,(R u15 Z615 15)⟩,⟨(R u91 Z1390 91),Z5278,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2346,Z6058,Z2346,Z2346⟩,⟨Z3052,Z6935,Z3052,Z3052⟩⟩,⟨⟨Z891,(R Z4542 u103 103),(R Z7824 u47 47),Z891⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5409,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2560,Z6306,Z2560,Z2560⟩,⟨Z3359,Z7080,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3713,Z7302,(R u68 Z169 68)⟩,⟨Z1115,Z4708,Z1115,Z1115⟩,⟨(R Z1999 u47 47),(R Z5749 u103 103),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u117 Z2737 117),(R Z6562 u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3877,Z7484,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),Z5172,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2238,Z5839,Z2238,Z2238⟩,⟨(R u57 Z2928 57),Z6821,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4272 u103 103),Z7719,(R u78 Z687 78)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5300,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2430,Z6122,Z2430,Z2430⟩,⟨(R u128 Z3097 128),Z6965,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4573 u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5544 u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2610,Z6354,Z2610,Z2610⟩,⟨Z3465,Z7146,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3483,(R Z7160 u47 47),(R u1 Z9 1)⟩,⟨(R u91 Z954 91),(R Z4579 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1765,(R Z5550 u106 106),Z1765,Z1765⟩,⟨Z2623,Z6370,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z174 68),Z3726,(R Z7340 u47 47),(R u68 Z174 68)⟩,⟨(R Z1126 u94 94),Z4719,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2030,(R Z5756 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2742 117),Z6581,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,Z7506,(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5178,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z5846,Z2243,Z2243⟩,⟨(R u121 Z2933 121),Z6833,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4278,(R Z7733 u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1447,Z5309,Z1447,Z1447⟩,⟨(R Z2450 u79 79),Z6138,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6975,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3538,(R Z7192 u94 94),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4612,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z5569,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2670,Z6434,Z2670,Z2670⟩⟩,⟨⟨Z225,Z3775,Z7399,Z225⟩,⟨Z1154,Z5074,Z1154,Z1154⟩,⟨(R u57 Z2089 57),(R Z5775 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u53 Z2809 53),Z6654,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4148 u103 103),Z7567,(R u91 Z529 91)⟩,⟨Z1313,Z5205,Z1313,Z1313⟩,⟨Z2275,Z5958,Z2275,Z2275⟩,⟨(R u57 Z2950 57),Z6895,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4382 u106 106),(R (R Z7763 u47 47) u94 94),(R (R u15 Z729 15) u47 47)⟩,⟨(R u62 Z1509 62),(R Z5373 u106 106),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2484,Z6202,Z2484,Z2484⟩,⟨Z3257,Z7005,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3587,(R Z7248 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z4652,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),(R (R Z5713 u103 103) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2693,Z6498,Z2693,Z2693⟩⟩,⟨⟨(R u4 Z339 4),Z3806,Z7438,(R u4 Z339 4)⟩,⟨Z1179,Z5109,Z1179,Z1179⟩,⟨Z2149,Z5801,Z2149,Z2149⟩,⟨Z2878,Z6722,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z580 68),Z4179,(R Z7648 u94 94),(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),(R Z5264 u103 103),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2323,(R Z6018 u47 47),Z2323,Z2323⟩,⟨(R u57 Z3011 57),Z6920,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4520 u103 103),(R Z7800 u47 47),(R u65 Z849 65)⟩,⟨Z1594,Z5396,Z1594,Z1594⟩,⟨(R u128 Z2500 128),Z6278,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3325,Z7027,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3651,(R Z7280 u47 47),(R u4 Z157 4)⟩,⟨Z1087,Z4682,Z1087,Z1087⟩,⟨(R u38 Z1935 38),(R Z5734 u103 103),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2715,(R Z6545 u94 94),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z377 68),Z3859,Z7462,(R u68 Z377 68)⟩,⟨(R u96 Z1213 96),(R Z5156 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2219,Z5823,Z2219,Z2219⟩,⟨(R u128 Z2905 128),Z6784,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u78 Z633 78),Z4226,(R Z7688 u94 94),(R u78 Z633 78)⟩,⟨Z1409,Z5286,Z1409,Z1409⟩,⟨(R u62 Z2351 62),Z6074,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R Z3075 u64 64),Z6941,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z903,(R Z4556 u106 106),Z7835,Z903⟩,⟨(R u65 Z1694 65),(R (R Z5532 u103 103) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2585 u54 54),Z6318,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3378,Z7110,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,Z7176,(R u1 Z15 1)⟩,⟨Z966,(R Z4587 u106 106),Z966,Z966⟩,⟨Z1787,Z5555,Z1787,Z1787⟩,⟨Z2646,Z6382,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z181 1),Z3733,(R Z7357 u94 94),(R u1 Z181 1)⟩,⟨Z1130,Z4727,Z1130,Z1130⟩,⟨(R u38 Z2042 38),(R Z5761 u106 106),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u117 Z2747 117),Z6602,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z436,(R Z3934 u106 106),Z7516,Z436⟩,⟨(R u121 Z1279 121),Z5183,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2254,Z5853,Z2254,Z2254⟩,⟨(R u121 Z2937 121),(R (R Z6845 u47 47) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4287,(R (R Z7738 u47 47) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1469 u61 61),Z5331,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2454,Z6150,Z2454,Z2454⟩,⟨(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),Z6980,(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3547,Z7197,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4631,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z5574,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2674,(R Z6454 u94 94),Z2674,Z2674⟩⟩,⟨⟨(R u78 Z262 78),Z3782,Z7418,(R u78 Z262 78)⟩,⟨Z1160,Z5080,Z1160,Z1160⟩,⟨(R u57 Z2100 57),(R Z5780 u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2819 53),Z6666,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4152 u106 106),Z7576,(R u4 Z548 4)⟩,⟨Z1328,Z5226,Z1328,Z1328⟩,⟨(R Z2290 u106 106),Z5974,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2954 57),Z6905,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z765 15),Z4393,Z7778,(R u15 Z765 15)⟩,⟨(R u15 Z1567 15),(R Z5377 u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u128 Z2488 128),Z6218,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨(R u128 Z3298 128),Z7010,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3596,(R (R Z7254 u47 47) u94 94),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z4662,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 (R u38 Z1874 38) 53),(R Z5719 u103 103),(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨Z2698,Z6510,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z346 4),Z3827,Z7442,(R u4 Z346 4)⟩,⟨Z1186,(R (R Z5138 u103 103) u106 106),Z1186,Z1186⟩,⟨Z2158,Z5806,Z2158,Z2158⟩,⟨(R (R Z2885 u54 54) u64 64),(R Z6728 u47 47),(R (R Z2885 u54 54) u64 64),(R (R Z2885 u54 54) u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4187,Z7655,(R u68 Z587 68)⟩,⟨(R u91 Z1381 91),(R Z5269 u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2330,Z6034,Z2330,Z2330⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6926,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z869,(R Z4528 u103 103),Z7806,Z869⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5400,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6293,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,(R Z7034 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3677,(R Z7290 u47 47),(R u68 Z162 68)⟩,⟨(R Z1098 u54 54),Z4690,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R (R u38 Z1945 38) u54 54),(R Z5739 u103 103),(R (R u38 Z1945 38) u54 54),(R (R u38 Z1945 38) u54 54)⟩,⟨(R u53 Z2726 53),(R Z6553 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z387,Z3863,Z7474,Z387⟩,⟨(R u96 Z1222 96),Z5162,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2224,Z5828,Z2224,Z2224⟩,⟨(R u57 Z2917 57),(R Z6790 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z645,Z4238,(R Z7693 u94 94),Z645⟩,⟨(R (R Z1419 u27 27) u32 32),Z5291,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u38 Z2359 38),Z6086,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3086,(R Z6949 u94 94),Z3086,Z3086⟩⟩,⟨⟨Z914,(R Z4562 u106 106),(R Z7843 u47 47),Z914⟩,⟨Z1706,(R Z5536 u103 103),Z1706,Z1706⟩,⟨Z2601,Z6334,Z2601,Z2601⟩,⟨Z3417,Z7124,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,Z7180,(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z4600,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,Z5560,Z1805,Z1805⟩,⟨Z2661,Z6402,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z206 65),Z3739,Z7366,(R u65 Z206 65)⟩,⟨Z1135,(R Z5063 u106 106),Z1135,Z1135⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5765 u106 106),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u117 Z2751 117),(R Z6618 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z462 u14 14),Z4125,(R Z7523 u94 94),(R Z462 u14 14)⟩,⟨Z1291,Z5189,Z1291,Z1291⟩,⟨Z2259,Z5859,Z2259,Z2259⟩,⟨(R u121 Z2942 121),(R Z6860 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z708 15),Z4298,(R (R Z7745 u47 47) u94 94),(R u15 Z708 15)⟩,⟨(R Z1473 u61 61),Z5337,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2472,Z6170,Z2472,Z2472⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6989 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3563,(R Z7212 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z4638,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),Z5580,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2679,Z6470,Z2679,Z2679⟩⟩,⟨⟨(R u15 Z289 15),Z3787,Z7425,(R u15 Z289 15)⟩,⟨Z1165,Z5084,Z1165,Z1165⟩,⟨(R u121 Z2125 121),(R Z5787 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2833 117),Z6682,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4167,(R Z7602 u47 47),(R u4 Z557 4)⟩,⟨(R Z1336 u94 94),Z5231,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2294 u106 106),(R Z5989 u94 94),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2976 121),Z6909,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4406,(R Z7784 u47 47),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5383,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u128 Z2492 128),Z6234,(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7017,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3620,(R Z7262 u47 47),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),Z4672,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1914 117),(R Z5724 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2704,(R Z6524 u47 47),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z353 4),Z3831,(R Z7449 u94 94),(R u4 Z353 4)⟩,⟨Z1198,(R Z5147 u103 103),Z1198,Z1198⟩,⟨Z2189,Z5811,Z2189,Z2189⟩,⟨Z2897,Z6752,Z2897,Z2897⟩⟩,⟨⟨Z599,Z4200,Z7662,Z599⟩,⟨(R u91 Z1387 91),(R Z5274 u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2342,Z6046,Z2342,Z2342⟩,⟨(R u121 Z3039 121),Z6930,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z885,(R Z4536 u103 103),(R Z7812 u47 47),Z885⟩,⟨(R u96 Z1649 96),Z5405,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6301,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3353,Z7076,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3684,Z7298,(R u68 Z166 68)⟩,⟨Z1103,Z4698,Z1103,Z1103⟩,⟨Z1978,(R Z5744 u103 103),Z1978,Z1978⟩,⟨(R u53 Z2732 53),(R (R Z6558 u47 47) u94 94),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3874,Z7479,(R u1 Z396 1)⟩,⟨(R u96 Z1228 96),Z5168,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2233,Z5834,Z2233,Z2233⟩,⟨(R u57 Z2922 57),(R Z6803 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4258,(R Z7702 u47 47),(R u78 Z682 78)⟩,⟨(R u91 Z1423 91),Z5295,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u78 Z2378 78),Z6102,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3094,Z6959,Z3094,Z3094⟩⟩,⟨⟨Z924,(R Z4568 u106 106),Z924,Z924⟩,⟨Z1726,(R Z5541 u103 103),Z1726,Z1726⟩,⟨Z2607,Z6341,Z2607,Z2607⟩,⟨Z3424,(R Z7133 u94 94),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3530,(R Z7185 u47 47),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4606,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1817 u103 103),Z5565,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2666,Z6422,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z213 65),Z3759,(R Z7385 u47 47),(R u65 Z213 65)⟩,⟨Z1149,Z5068,Z1149,Z1149⟩,⟨(R Z2081 u103 103),(R Z5770 u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u117 Z2786 117),Z6638,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z478 78),Z4133,Z7535,(R u78 Z478 78)⟩,⟨Z1305,(R Z5198 u106 106),Z1305,Z1305⟩,⟨Z2267,Z5867,Z2267,Z2267⟩,⟨Z2946,(R Z6871 u47 47),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z716 15),Z4312,(R (R Z7756 u47 47) u94 94),(R u15 Z716 15)⟩,⟨(R Z1498 u94 94),(R Z5366 u103 103),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6186,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z6998 u47 47) u94 94),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3582,Z7236,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z4646,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),(R (R Z5708 u103 103) u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2684,Z6486,Z2684,Z2684⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3799,Z7430,(R (R Z332 u79 79) u103 103)⟩,⟨Z1174,(R Z5105 u106 106),Z1174,Z1174⟩,⟨Z2137,Z5796,Z2137,Z2137⟩,⟨(R u117 Z2845 117),(R Z6702 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4172,(R Z7620 u47 47),(R u4 Z564 4)⟩,⟨(R Z1340 u94 94),(R Z5260 u103 103),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6002,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R u57 Z3000 57),Z6913,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z833,Z4418,(R Z7791 u47 47),Z833⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5390,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u128 Z2496 128),Z6258,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3317,Z7022,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3641,Z7272,(R u4 Z153 4)⟩,⟨Z1076,Z4677,Z1076,Z1076⟩,⟨(R u38 Z1928 38),(R Z5728 u103 103),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2709,(R Z6537 u94 94),Z2709,Z2709⟩⟩,⟨⟨(R u68 Z367 68),Z3837,Z7456,(R u68 Z367 68)⟩,⟨(R Z1208 u32 32),(R Z5151 u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2211 u47 47),Z5818,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2901,(R Z6761 u47 47),Z2901,Z2901⟩⟩,⟨⟨Z618,(R Z4216 u106 106),(R Z7675 u47 47),Z618⟩,⟨(R u91 Z1391 91),Z5281,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2347,(R Z6061 u94 94),Z2347,Z2347⟩,⟨Z3068,(R Z6936 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z895,(R Z4544 u103 103),(R Z7827 u47 47),Z895⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5411,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2574,(R Z6309 u94 94),Z2574,Z2574⟩,⟨Z3372,Z7086,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3718,Z7303,(R u68 Z170 68)⟩,⟨Z1118,Z4710,Z1118,Z1118⟩,⟨Z2000,(R Z5751 u103 103),Z2000,Z2000⟩,⟨(R u117 Z2738 117),(R Z6564 u94 94),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3878,(R Z7486 u47 47),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),Z5173,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2239,Z5840,Z2239,Z2239⟩,⟨(R (R u57 Z2929 57) u61 61),Z6823,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4273 u106 106),(R Z7720 u47 47),(R u78 Z689 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5302,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2433,Z6126,Z2433,Z2433⟩,⟨Z3098,Z6967,Z3098,Z3098⟩⟩,⟨⟨(R Z942 u27 27),(R Z4574 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1761 u102 102),(R Z5545 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2611,Z6358,Z2611,Z2611⟩,⟨Z3470,(R Z7149 u47 47),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R Z7164 u47 47),(R u1 Z10 1)⟩,⟨Z956,(R Z4580 u106 106),Z956,Z956⟩,⟨Z1771,Z5552,Z1771,Z1771⟩,⟨Z2634,Z6374,Z2634,Z2634⟩⟩,⟨⟨Z175,Z3727,(R Z7350 u47 47),Z175⟩,⟨(R Z1127 u94 94),Z4720,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u38 Z2032 38),(R Z5757 u106 106),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u117 Z2743 117),Z6582,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R Z7509 u47 47),(R u65 Z428 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5179,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2245,Z5847,Z2245,Z2245⟩,⟨(R u121 Z2934 121),Z6835,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4282,(R Z7735 u94 94),(R u78 Z700 78)⟩,⟨Z1448,Z5311,Z1448,Z1448⟩,⟨(R (R Z2451 u79 79) u103 103),Z6142,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),Z6977,(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3540,Z7193,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z4620,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),Z5571,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,Z6442,Z2671,Z2671⟩⟩,⟨⟨Z228,Z3776,Z7407,Z228⟩,⟨Z1155,(R Z5077 u103 103),Z1155,Z1155⟩,⟨(R u57 Z2095 57),(R Z5776 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2810 53),Z6658,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4149 u106 106),(R Z7568 u94 94),(R u91 Z535 91)⟩,⟨Z1316,Z5207,Z1316,Z1316⟩,⟨Z2276,Z5962,Z2276,Z2276⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z6898 u47 47),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4384 u106 106),(R Z7764 u94 94),(R (R u15 Z730 15) u47 47)⟩,⟨(R u62 Z1518 62),(R Z5374 u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2485,Z6206,Z2485,Z2485⟩,⟨Z3263,(R Z7006 u47 47),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3589,(R Z7251 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z4656,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1864 68),(R (R Z5714 u103 103) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2694,Z6502,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z340 4),Z3809,Z7439,(R u4 Z340 4)⟩,⟨Z1180,Z5111,Z1180,Z1180⟩,⟨Z2151,Z5802,Z2151,Z2151⟩,⟨(R (R Z2880 u54 54) u64 64),Z6723,(R (R Z2880 u54 54) u64 64),(R (R Z2880 u54 54) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4180,(R (R Z7649 u47 47) u94 94),(R u68 Z581 68)⟩,⟨(R u91 Z1376 91),(R Z5265 u103 103),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2325,(R Z6020 u47 47),Z2325,Z2325⟩,⟨(R u57 Z3013 57),Z6921,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4522 u103 103),Z7803,(R u65 Z854 65)⟩,⟨(R u91 Z1597 91),Z5397,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2502,Z6280,Z2502,Z2502⟩,⟨Z3331,(R Z7028 u47 47),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3671,Z7281,(R u4 Z158 4)⟩,⟨Z1088,Z4683,Z1088,Z1088⟩,⟨(R u38 Z1937 38),(R Z5735 u103 103),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2716,(R Z6546 u94 94),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z378 68),Z3860,(R Z7465 u47 47),(R u68 Z378 68)⟩,⟨(R u96 Z1216 96),Z5158,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2220,Z5824,Z2220,Z2220⟩,⟨Z2908,Z6785,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z634 78),Z4228,(R Z7689 u94 94),(R u78 Z634 78)⟩,⟨Z1410,Z5287,Z1410,Z1410⟩,⟨(R u38 Z2353 38),Z6077,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3078 u64 64),Z6942,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z908,(R Z4558 u106 106),(R Z7837 u47 47),Z908⟩,⟨(R u65 Z1698 65),(R Z5533 u103 103),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2598,Z6322,Z2598,Z2598⟩,⟨Z3412,Z7112,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3495,Z7177,(R u1 Z17 1)⟩,⟨Z970,(R Z4588 u106 106),Z970,Z970⟩,⟨Z1789,Z5556,Z1789,Z1789⟩,⟨Z2649,Z6386,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z182 1),Z3735,(R (R Z7359 u47 47) u94 94),(R u1 Z182 1)⟩,⟨Z1131,Z4728,Z1131,Z1131⟩,⟨(R u38 Z2044 38),(R Z5762 u106 106),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u117 Z2748 117),Z6606,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z440,Z3938,Z7518,Z440⟩,⟨(R u121 Z1280 121),Z5184,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2255,Z5854,Z2255,Z2255⟩,⟨(R u121 Z2938 121),Z6850,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4291,(R Z7742 u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1470 u61 61),Z5333,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2465,Z6154,Z2465,Z2465⟩,⟨(R u62 (R (R Z3183 u54 54) u61 61) 62),Z6983,(R u62 (R (R Z3183 u54 54) u61 61) 62),(R u62 (R (R Z3183 u54 54) u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3548,Z7198,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4634,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),Z5576,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2675,Z6462,Z2675,Z2675⟩⟩,⟨⟨(R u78 Z268 78),Z3783,Z7421,(R u78 Z268 78)⟩,⟨Z1161,Z5081,Z1161,Z1161⟩,⟨(R u57 Z2102 57),(R Z5782 u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2820 53),Z6674,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4158,Z7586,(R u4 Z551 4)⟩,⟨Z1329,Z5228,Z1329,Z1329⟩,⟨(R Z2291 u106 106),Z5978,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2955 57),Z6906,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u15 Z767 15),Z4394,(R Z7779 u47 47),(R u15 Z767 15)⟩,⟨Z1568,(R Z5378 u106 106),Z1568,Z1568⟩,⟨Z2489,(R Z6222 u47 47),Z2489,Z2489⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7012,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3601,Z7259,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z4664,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 (R u38 Z1879 38) 53),(R Z5720 u103 103),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨Z2700,Z6514,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z347 4),Z3828,(R Z7444 u94 94),(R u4 Z347 4)⟩,⟨Z1189,(R Z5141 u103 103),Z1189,Z1189⟩,⟨Z2159,Z5807,Z2159,Z2159⟩,⟨Z2892,Z6729,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z589 68),Z4188,Z7656,(R u68 Z589 68)⟩,⟨(R u91 Z1384 91),(R Z5270 u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2334,Z6038,Z2334,Z2334⟩,⟨(R u121 Z3036 121),Z6927,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z873,(R Z4530 u103 103),Z7808,Z873⟩,⟨(R u96 Z1640 96),Z5402,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6294,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3341,(R Z7050 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3680,Z7295,(R u68 Z163 68)⟩,⟨(R Z1099 u54 54),Z4691,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R u38 Z1948 38) u54 54),(R Z5740 u103 103),(R (R u38 Z1948 38) u54 54),(R (R u38 Z1948 38) u54 54)⟩,⟨(R u53 Z2728 53),(R Z6554 u94 94),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,Z7475,(R u1 Z389 1)⟩,⟨(R u96 Z1223 96),Z5164,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2225,Z5829,Z2225,Z2225⟩,⟨(R u57 Z2918 57),Z6791,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4242,(R (R Z7694 u47 47) u94 94),(R Z651 u79 79)⟩,⟨(R Z1420 u32 32),Z5292,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u62 Z2360 62),(R Z6090 u47 47),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u128 Z3089 128),Z6952,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z915,(R Z4563 u106 106),(R Z7846 u47 47),Z915⟩,⟨Z1712,(R Z5537 u103 103),Z1712,Z1712⟩,⟨Z2602,Z6336,Z2602,Z2602⟩,⟨Z3418,(R Z7128 u94 94),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,Z7182,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z4601,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1813 u103 103),Z5561,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2662,Z6406,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z207 65),Z3741,(R Z7367 u47 47),(R u65 Z207 65)⟩,⟨Z1137,Z5065,Z1137,Z1137⟩,⟨(R (R Z2078 u102 102) u103 103),(R Z5767 u106 106),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u117 Z2752 117),Z6622,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z464,Z4126,(R Z7525 u94 94),Z464⟩,⟨Z1299,Z5191,Z1299,Z1299⟩,⟨Z2261,Z5861,Z2261,Z2261⟩,⟨(R u121 Z2943 121),Z6861,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4302,(R Z7746 u94 94),(R u15 Z710 15)⟩,⟨(R Z1495 u94 94),Z5339,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6174,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6992 u94 94),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3566,(R Z7224 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z4639,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),Z5581,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2680,Z6474,Z2680,Z2680⟩⟩,⟨⟨(R u15 Z301 15),Z3789,Z7426,(R u15 Z301 15)⟩,⟨Z1167,Z5085,Z1167,Z1167⟩,⟨(R u121 Z2126 121),Z5789,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2834 117),(R Z6690 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4168,(R Z7615 u47 47),(R u4 Z560 4)⟩,⟨(R Z1337 u94 94),Z5232,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2295,(R Z5990 u94 94),Z2295,Z2295⟩,⟨(R u121 Z2981 121),Z6910,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4407,Z7785,(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1581 96),Z5386,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2493,Z6242,Z2493,Z2493⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7018,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3632,Z7263,(R u4 Z146 4)⟩,⟨(R u117 Z1067 117),Z4674,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),(R Z5725 u103 103),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2705,Z6526,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z361 68),Z3832,(R (R Z7450 u47 47) u94 94),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z5148 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2191,Z5813,Z2191,Z2191⟩,⟨Z2898,Z6755,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z611 15),(R Z4210 u103 103),Z7663,(R u15 Z611 15)⟩,⟨(R u91 Z1388 91),(R Z5276 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2344,Z6050,Z2344,Z2344⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6932,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z887,(R Z4538 u103 103),Z7819,Z887⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5407,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6302,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3355,Z7078,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3686,Z7299,(R u68 Z167 68)⟩,⟨Z1105,Z4700,Z1105,Z1105⟩,⟨Z1984,(R Z5746 u103 103),Z1984,Z1984⟩,⟨(R u53 Z2735 53),(R (R Z6560 u47 47) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3875,(R Z7480 u47 47),(R u1 Z398 1)⟩,⟨Z1231,Z5169,Z1231,Z1231⟩,⟨Z2236,Z5836,Z2236,Z2236⟩,⟨(R u57 Z2926 57),Z6812,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4270 u103 103),Z7706,(R u78 Z683 78)⟩,⟨(R u91 Z1424 91),Z5297,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),Z6110,(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨(R u128 Z3095 128),(R Z6961 u94 94),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4570 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u38 Z1729 38),(R Z5542 u106 106),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2608,Z6342,Z2608,Z2608⟩,⟨Z3430,(R (R Z7134 u47 47) u94 94),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,Z7186,(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4607,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z5566,Z1818,Z1818⟩,⟨Z2667,Z6425,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z214 65),Z3761,(R Z7389 u47 47),(R u65 Z214 65)⟩,⟨Z1151,Z5069,Z1151,Z1151⟩,⟨(R Z2082 u102 102),(R Z5771 u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2806,(R Z6642 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R Z490 u106 106),Z4134,(R Z7536 u47 47),(R Z490 u106 106)⟩,⟨Z1308,Z5200,Z1308,Z1308⟩,⟨Z2268,Z5870,Z2268,Z2268⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6874,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4377 u103 103),(R Z7757 u94 94),(R u15 Z717 15)⟩,⟨Z1499,(R Z5369 u103 103),Z1499,Z1499⟩,⟨(R Z2480 u64 64),Z6190,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R u128 Z3243 128),Z7001,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3583,Z7239,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1036 53),Z4647,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1859 68),(R (R Z5709 u103 103) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2689,(R Z6493 u94 94),Z2689,Z2689⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3800,(R Z7431 u47 47),(R (R Z333 u79 79) u103 103)⟩,⟨Z1176,Z5106,Z1176,Z1176⟩,⟨Z2138,Z5797,Z2138,Z2138⟩,⟨(R u117 Z2847 117),Z6716,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4174,Z7641,(R u4 Z566 4)⟩,⟨(R u91 Z1370 91),(R Z5261 u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2320 u61 61),Z6006,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u57 Z3001 57),(R Z6914 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4420,Z7792,(R u65 Z840 65)⟩,⟨(R u96 Z1588 96),Z5392,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u128 Z2497 128),Z6262,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3319,Z7023,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3642,Z7274,(R u4 Z154 4)⟩,⟨Z1079,Z4678,Z1079,Z1079⟩,⟨(R u38 Z1929 38),(R Z5729 u103 103),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2710,(R Z6538 u94 94),Z2710,Z2710⟩⟩,⟨⟨(R u68 Z371 68),Z3840,Z7457,(R u68 Z371 68)⟩,⟨(R u96 Z1210 96),(R Z5152 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2212 u47 47),Z5819,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u128 Z2902 128),Z6762,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z619,Z4222,Z7678,Z619⟩,⟨(R u91 Z1392 91),Z5282,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,(R Z6062 u94 94),Z2348,Z2348⟩,⟨Z3072,Z6937,Z3072,Z3072⟩⟩,⟨⟨Z897,(R Z4550 u103 103),(R Z7830 u47 47),Z897⟩,⟨(R u1 Z1663 1),Z5412,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6310 u94 94),Z2576,Z2576⟩,⟨Z3373,Z7089,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3719,(R Z7304 u47 47),(R u68 Z171 68)⟩,⟨(R Z1123 u94 94),Z4712,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2001 u47 47),(R Z5753 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2739 117),Z6570,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3879,Z7495,(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5174,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2240,Z5842,Z2240,Z2240⟩,⟨(R u121 Z2930 121),Z6825,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4274 u106 106),(R Z7724 u47 47),(R u78 Z691 78)⟩,⟨(R u91 Z1429 91),Z5303,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2439,(R Z6129 u94 94),Z2439,Z2439⟩,⟨Z3102,(R Z6968 u47 47),Z3102,Z3102⟩⟩,⟨⟨(R Z943 u27 27),(R Z4575 u106 106),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1762 u106 106),(R Z5546 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,(R Z6361 u94 94),Z2613,Z2613⟩,⟨Z3471,Z7150,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R Z7167 u47 47),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),(R Z4585 u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1773,Z5553,Z1773,Z1773⟩,⟨Z2635,Z6377,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z176 1),Z3729,(R Z7353 u94 94),(R u1 Z176 1)⟩,⟨(R Z1128 u94 94),Z4725,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u38 Z2033 38),(R Z5758 u106 106),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2744 117),Z6586,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,Z7510,(R u65 Z430 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5180,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2248,Z5849,Z2248,Z2248⟩,⟨(R u121 Z2935 121),(R Z6839 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4283,(R Z7736 u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1449,(R Z5329 u103 103),Z1449,Z1449⟩,⟨(R (R Z2452 u79 79) u103 103),Z6145,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),Z6978,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3542,Z7194,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z4622,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),Z5572,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,Z6450,Z2672,Z2672⟩⟩,⟨⟨(R u38 Z244 38),Z3778,Z7409,(R u38 Z244 38)⟩,⟨Z1156,(R Z5078 u106 106),Z1156,Z1156⟩,⟨(R u57 Z2097 57),(R Z5778 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2817 53),Z6660,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4150 u106 106),Z7574,(R Z541 u79 79)⟩,⟨Z1317,(R Z5224 u103 103),Z1317,Z1317⟩,⟨Z2278,Z5966,Z2278,Z2278⟩,⟨(R u62 (R u57 Z2952 57) 62),Z6901,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4389,(R (R Z7766 u47 47) u94 94),(R (R u15 Z731 15) u47 47)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5375 u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u128 Z2486 128),Z6210,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨(R u128 Z3295 128),Z7007,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3591,(R Z7252 u94 94),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),Z4658,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1865,(R (R Z5716 u103 103) u106 106),Z1865,Z1865⟩,⟨Z2696,Z6506,Z2696,Z2696⟩⟩,⟨⟨(R u4 Z341 4),Z3823,Z7440,(R u4 Z341 4)⟩,⟨Z1181,Z5112,Z1181,Z1181⟩,⟨Z2154,Z5803,Z2154,Z2154⟩,⟨(R (R Z2881 u54 54) u64 64),Z6725,(R (R Z2881 u54 54) u64 64),(R (R Z2881 u54 54) u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4185,(R Z7650 u94 94),(R u68 Z583 68)⟩,⟨(R u91 Z1377 91),(R Z5267 u103 103),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2326,Z6022,Z2326,Z2326⟩,⟨(R u121 Z3027 121),Z6923,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z859,(R Z4524 u103 103),Z7804,Z859⟩,⟨(R u96 Z1637 96),Z5398,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2507,(R Z6284 u47 47),Z2507,Z2507⟩,⟨Z3333,(R Z7031 u47 47),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3674,(R Z7284 u47 47),(R u68 Z160 68)⟩,⟨Z1090,Z4684,Z1090,Z1090⟩,⟨(R u38 Z1939 38),(R Z5737 u103 103),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2717,(R Z6549 u94 94),Z2717,Z2717⟩⟩,⟨⟨(R u68 Z379 68),Z3861,Z7470,(R u68 Z379 68)⟩,⟨(R u96 Z1217 96),Z5159,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2221,Z5825,Z2221,Z2221⟩,⟨(R u57 Z2914 57),Z6787,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4230,(R Z7691 u94 94),(R u78 Z635 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5288,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u62 Z2354 62),Z6078,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u128 Z3083 128),(R Z6943 u47 47),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z911,(R Z4560 u106 106),Z7838,Z911⟩,⟨(R u65 Z1700 65),(R Z5534 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,Z6326,Z2599,Z2599⟩,⟨Z3413,Z7119,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7178 u94 94),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z4592,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1793,Z5558,Z1793,Z1793⟩,⟨Z2658,(R Z6390 u47 47),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z186 1),Z3737,Z7364,(R u1 Z186 1)⟩,⟨Z1132,Z5057,Z1132,Z1132⟩,⟨(R u38 Z2046 38),(R Z5763 u106 106),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u117 Z2749 117),Z6610,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z450,Z3942,Z7520,Z450⟩,⟨Z1288,Z5186,Z1288,Z1288⟩,⟨Z2256,Z5856,Z2256,Z2256⟩,⟨(R u121 Z2939 121),(R Z6853 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u15 Z706 15),Z4294,(R Z7743 u94 94),(R u15 Z706 15)⟩,⟨(R Z1471 u61 61),Z5334,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2467,(R Z6158 u47 47),Z2467,Z2467⟩,⟨(R (R u62 (R Z3184 u54 54) 62) u64 64),Z6985,(R (R u62 (R Z3184 u54 54) 62) u64 64),(R (R u62 (R Z3184 u54 54) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3550,(R Z7199 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4636,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),Z5577,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2677,Z6466,Z2677,Z2677⟩⟩,⟨⟨(R Z277 u102 102),Z3784,Z7423,(R Z277 u102 102)⟩,⟨Z1162,Z5082,Z1162,Z1162⟩,⟨(R u121 Z2121 121),(R Z5783 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2821 53),Z6676,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4162,(R Z7588 u94 94),(R u4 Z554 4)⟩,⟨Z1330,Z5229,Z1330,Z1330⟩,⟨(R Z2292 u106 106),Z5982,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2956 57),(R Z6907 u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4398,Z7782,(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1569 15),(R Z5379 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u128 Z2490 128),(R Z6224 u47 47),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7013 u47 47),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3603,Z7260,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z4670,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1885 53),(R Z5721 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2701,Z6518,Z2701,Z2701⟩⟩,⟨⟨(R u4 Z351 4),Z3829,(R Z7447 u94 94),(R u4 Z351 4)⟩,⟨Z1192,(R Z5142 u103 103),Z1192,Z1192⟩,⟨Z2161,Z5808,Z2161,Z2161⟩,⟨(R u128 Z2893 128),(R Z6738 u94 94),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4190,(R Z7657 u47 47),(R u68 Z590 68)⟩,⟨(R u91 Z1385 91),(R Z5271 u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2336,Z6041,Z2336,Z2336⟩,⟨(R u121 Z3037 121),Z6928,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z879,(R Z4532 u103 103),(R Z7809 u47 47),Z879⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5403,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6297,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3351,(R Z7065 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3682,Z7296,(R u68 Z164 68)⟩,⟨(R Z1100 u54 54),Z4692,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R (R u38 Z1949 38) u54 54),(R Z5742 u103 103),(R (R u38 Z1949 38) u54 54),(R (R u38 Z1949 38) u54 54)⟩,⟨(R u53 Z2729 53),(R Z6556 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3868,(R Z7476 u47 47),(R u1 Z392 1)⟩,⟨Z1224,Z5165,Z1224,Z1224⟩,⟨Z2228,Z5831,Z2228,Z2228⟩,⟨(R u57 Z2920 57),Z6797,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4244,Z7700,(R u78 Z679 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5293,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R Z6092 u47 47),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨(R u128 Z3090 128),Z6953,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z916,(R Z4564 u106 106),(R Z7849 u47 47),Z916⟩,⟨(R u38 Z1718 38),(R Z5538 u103 103),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2605,(R Z6338 u47 47),Z2605,Z2605⟩,⟨Z3420,(R Z7129 u94 94),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7183,(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z4603,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1814 u103 103),Z5562,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2663,(R Z6409 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z208 65),Z3756,Z7368,(R u65 Z208 65)⟩,⟨Z1146,Z5066,Z1146,Z1146⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z5768 u106 106),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u117 Z2780 117),Z6630,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z466 u14 14),Z4127,(R Z7527 u94 94),(R Z466 u14 14)⟩,⟨Z1300,Z5194,Z1300,Z1300⟩,⟨Z2264,Z5863,Z2264,Z2264⟩,⟨(R u121 Z2944 121),Z6869,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z711 15),Z4304,(R Z7754 u94 94),(R u15 Z711 15)⟩,⟨(R Z1496 u94 94),(R (R Z5363 u103 103) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6178,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6995 u94 94),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3568,Z7229,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4640,Z1023,Z1023⟩,⟨(R u68 Z1853 68),Z5583,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2681,Z6478,Z2681,Z2681⟩⟩,⟨⟨(R Z328 u79 79),Z3791,Z7428,(R Z328 u79 79)⟩,⟨Z1169,Z5087,Z1169,Z1169⟩,⟨(R u121 Z2128 121),Z5792,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2836 117),(R Z6692 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4170,Z7618,(R u4 Z561 4)⟩,⟨Z1338,Z5234,Z1338,Z1338⟩,⟨(R (R Z2316 u47 47) u61 61),Z5994,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R (R Z2998 u106 106) u126 126),Z6911,(R (R Z2998 u106 106) u126 126),(R (R Z2998 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4410,Z7787,(R u1 Z814 1)⟩,⟨(R u96 Z1583 96),Z5387,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u128 Z2494 128),(R Z6253 u94 94),(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7019 u47 47),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3633,Z7266,(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),Z4675,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5726 u103 103),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2706,(R Z6533 u94 94),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z365 68),Z3833,(R Z7451 u94 94),(R u68 Z365 68)⟩,⟨Z1205,(R Z5149 u106 106),Z1205,Z1205⟩,⟨Z2198,Z5815,Z2198,Z2198⟩,⟨(R u128 Z2899 128),Z6756,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4212 u103 103),Z7673,(R u15 Z613 15)⟩,⟨(R u91 Z1389 91),Z5277,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2345,Z6054,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6934,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z888,(R Z4540 u103 103),(R Z7820 u47 47),Z888⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5408,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6304,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3357,(R Z7079 u47 47),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3710,Z7301,(R u68 Z168 68)⟩,⟨Z1114,Z4706,Z1114,Z1114⟩,⟨(R Z1998 u47 47),(R Z5747 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R (R u53 Z2736 53) u54 54) u61 61),(R Z6561 u94 94),(R (R (R u53 Z2736 53) u54 54) u61 61),(R (R (R u53 Z2736 53) u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),Z3876,(R Z7483 u47 47),(R u1 Z401 1)⟩,⟨Z1235,Z5171,Z1235,Z1235⟩,⟨Z2237,Z5838,Z2237,Z2237⟩,⟨(R u57 Z2927 57),Z6820,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4271 u103 103),Z7708,(R u78 Z685 78)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5298,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2428,Z6114,Z2428,Z2428⟩,⟨(R u128 Z3096 128),Z6964,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z940,(R Z4572 u106 106),Z940,Z940⟩,⟨Z1736,(R Z5543 u106 106),Z1736,Z1736⟩,⟨Z2609,Z6350,Z2609,Z2609⟩,⟨Z3462,(R Z7142 u47 47),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3534,Z7190,(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z4608,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),Z5567,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2668,Z6426,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z218 65),Z3762,(R Z7392 u47 47),(R u65 Z218 65)⟩,⟨Z1152,Z5070,Z1152,Z1152⟩,⟨Z2083,(R Z5773 u106 106),Z2083,Z2083⟩,⟨(R u53 Z2807 53),(R Z6644 u47 47),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z493,Z4135,Z7540,Z493⟩,⟨Z1310,Z5201,Z1310,Z1310⟩,⟨Z2273,(R Z5914 u94 94),Z2273,Z2273⟩,⟨(R u57 Z2948 57),(R Z6875 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4379 u103 103),(R Z7759 u94 94),(R u15 Z719 15)⟩,⟨Z1505,(R Z5370 u103 103),Z1505,Z1505⟩,⟨Z2481,(R Z6193 u94 94),Z2481,Z2481⟩,⟨(R u128 Z3245 128),Z7003,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z7243,Z88⟩,⟨(R u53 Z1038 53),Z4648,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1860 68),(R (R Z5710 u103 103) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2690,(R Z6494 u94 94),Z2690,Z2690⟩⟩,⟨⟨Z334,Z3801,Z7432,Z334⟩,⟨Z1177,Z5107,Z1177,Z1177⟩,⟨Z2140,Z5798,Z2140,Z2140⟩,⟨Z2859,Z6719,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z574 68),Z4175,(R Z7643 u94 94),(R u68 Z574 68)⟩,⟨(R u91 Z1372 91),(R Z5262 u103 103),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6010,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u57 Z3002 57),Z6915,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4514 u103 103) u106 106),(R Z7794 u47 47),(R u65 Z843 65)⟩,⟨(R u91 Z1590 91),Z5393,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2498,Z6270,Z2498,Z2498⟩,⟨Z3321,(R Z7024 u47 47),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3644,(R Z7275 u47 47),(R u4 Z155 4)⟩,⟨Z1081,Z4679,Z1081,Z1081⟩,⟨(R u38 Z1931 38),(R Z5731 u103 103),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2713,(R Z6541 u94 94),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z372 68),Z3854,(R Z7458 u47 47),(R u68 Z372 68)⟩,⟨Z1211,(R Z5153 u106 106),Z1211,Z1211⟩,⟨(R Z2215 u47 47),Z5820,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u128 Z2903 128),Z6774,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u78 Z631 78),Z4223,(R Z7679 u47 47),(R u78 Z631 78)⟩,⟨(R u91 Z1393 91),Z5284,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2349,Z6066,Z2349,Z2349⟩,⟨(R Z3073 u64 64),Z6938,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z899,(R Z4552 u103 103),Z7833,Z899⟩,⟨(R u65 Z1689 65),Z5414,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2581 u54 54),Z6314,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3375,Z7091,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3722,Z7334,(R u68 Z172 68)⟩,⟨(R Z1124 u94 94),Z4717,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2002 u47 47),(R Z5754 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2740 117),Z6577,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3880,Z7501,(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5175,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2241,Z5843,Z2241,Z2241⟩,⟨(R u121 Z2931 121),(R Z6826 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4275 u106 106),(R Z7727 u47 47),(R u78 Z693 78)⟩,⟨(R u96 Z1431 96),Z5306,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2448 u103 103),(R Z6130 u94 94),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6972 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z948 91),(R Z4576 u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5547 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2618,(R Z6362 u94 94),Z2618,Z2618⟩,⟨Z3472,(R Z7155 u47 47),Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37671 ok37671)
