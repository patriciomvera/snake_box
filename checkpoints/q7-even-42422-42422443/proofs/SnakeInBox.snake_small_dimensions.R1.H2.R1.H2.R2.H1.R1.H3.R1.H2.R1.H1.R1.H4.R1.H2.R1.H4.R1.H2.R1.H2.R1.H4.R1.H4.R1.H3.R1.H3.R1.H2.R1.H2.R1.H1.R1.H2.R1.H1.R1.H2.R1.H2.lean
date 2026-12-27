import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35140 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506491) (lf 6493974567954688507918) (lf 90117)) (node (lf 1026919682161262724) (lf 138546787287045) (lf 990906280384790596) (lf 1026919682161262724)) (node (lf 14027399365) (lf 7896125296833490157620) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 1135024762163953750) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3457383) (lf 8560009908611962896406) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 5234868268) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62127843418129) (lf 963870381587415094) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 1022435872199081998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 119855827861548) (lf 990893083829141536) (lf 1220629)) (node (lf 101717107957927) (lf 123151745450028) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348809) (lf 102262098264122) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248985273) (lf 1022425978070679588) (lf 17248985273) (lf 17248985273))) (node (node (lf 14832378005) (lf 100064618512438) (lf 1153022671488221232) (lf 14832378005)) (node (lf 139650796044470) (lf 1135019264605519918) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332689952801) (lf 9298194953222417596492) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211529) (lf 124809335406672) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3375437) (lf 7305793436785970806798) (lf 1204363)) (node (lf 2751782949) (lf 1026940570734198874) (lf 1153043563685855302) (lf 2751782949)) (node (lf 14698504331) (lf 1026919677798547508) (lf 14698504331) (lf 14698504331)) (node (lf 893003) (lf 9372081016405773746266) (lf 893003) (lf 893003))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 8560117995003019984918) (lf 81000834017446539126980612)) (node (lf 11879645328) (lf 1008905279020367916) (lf 11879645328) (lf 11879645328)) (node (lf 6107619411) (lf 8412679167994082541622) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 1022431474555158548) (lf 2056437) (lf 2056437))) (node (node (lf 14429905047) (lf 98964972404782) (lf 990910676015448096) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1144034160575987756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12765696389844703002650) (lf 8412724206189379584058) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1007707) (lf 140752723427366) (lf 1007707) (lf 1007707))) (node (node (lf 12819112079) (lf 102263641767994) (lf 8191246178216592326704) (lf 12819112079)) (node (lf 14161584323) (lf 138546787287086) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 119854284357710) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178773) (lf 140753059471464) (lf 3178773) (lf 3178773)))) (node (node (node (lf 122887) (lf 3424597) (lf 5903633724897170210836) (lf 122887)) (node (lf 15637749925) (lf 123154362925152) (lf 1153049062854688862) (lf 15637749925)) (node (lf 121510062301381) (lf 9371954894725486215220) (lf 121510062301381) (lf 121510062301381)) (node (lf 1859787) (lf 9372081023002843512934) (lf 1859787) (lf 1859787))) (node (node (lf 3288473615) (lf 3383707) (lf 1153043560464629782) (lf 3288473615)) (node (lf 12550824083) (lf 1144014369366392876) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1026920778115612726) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566517) (lf 1044959918186889238) (lf 8389566517) (lf 8389566517))) (node (node (lf 14563877015) (lf 138547525812270) (lf 7674701308757696561188) (lf 14563877015)) (node (lf 3959775259) (lf 98961281417262) (lf 3959775259) (lf 3959775259)) (node (lf 16980353243) (lf 963882476215320652) (lf 16980353243) (lf 16980353243)) (node (lf 14093884496544902529086) (lf 140749300523056) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999903581619536014) (lf 112159246368844) (lf 8191210153817619808312) (lf 999903581619536014)) (node (lf 8412634141899923931268) (lf 1135030259721961518) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827491) (lf 117655261069396) (lf 827491) (lf 827491)) (node (lf 3178785) (lf 6051252709085342334988) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187975) (lf 3162463) (lf 7674674278363839266836) (lf 1187975)) (node (lf 24741897609229) (lf 1135033558995271782) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 8412553067204515938358) (lf 44535523106831) (lf 44535523106831)) (node (lf 15906676941) (lf 124809334849548) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027071633) (lf 100064484048940) (lf 6494001599448057430048) (lf 14027071633)) (node (lf 1098979476296319140) (lf 1008918473160097836) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804250415255) (lf 918836586081779770) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1022418281220735008) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 1026919680147488820) (lf 990896382766727206) (lf 12550627475)) (node (lf 8389042221) (lf 102259816349742) (lf 8389042221) (lf 8389042221)) (node (lf 69825364418639) (lf 963882477960216652) (lf 69825364418639) (lf 69825364418639)) (node (lf 17249067261) (lf 1022425980218163268) (lf 17249067261) (lf 17249067261))) (node (node (lf 12013854883) (lf 126450682937349) (lf 7969930293024530235454) (lf 12013854883)) (node (lf 1035945575395639430) (lf 8486322028001467220020) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041039229124) (lf 1144052852273938516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457325) (lf 990896381021896716) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 7305658328797149446158) (lf 155659)) (node (lf 56628540153895) (lf 981902375571374166) (lf 999920076709412932) (lf 56628540153895)) (node (lf 15638077641) (lf 8486421107193269551156) (lf 15638077641) (lf 15638077641)) (node (lf 62129454227497) (lf 8486511200076538052698) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2885902347) (lf 3359083) (lf 7674593214670058078230) (lf 2885902347)) (node (lf 3288719405) (lf 123151745138732) (lf 3288719405) (lf 3288719405)) (node (lf 101553901283135817486237712) (lf 100063074959414) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510795824) (lf 140752723230734) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 83418980840614172431630340) (lf 125353386082348) (lf 7674701306558673305632) (lf 83418980840614172431630340)) (node (lf 135802505339063) (lf 138546787287084) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691760790363645214744) (lf 8265105217603160948794) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248887001) (lf 1022439172210409508) (lf 17248887001) (lf 17248887001))) (node (node (lf 990879889287708812) (lf 1035927978913873974) (lf 990896383437815856) (lf 990879889287708812)) (node (lf 4228325425) (lf 119852807864366) (lf 4228325425) (lf 4228325425)) (node (lf 1585320401457250336) (lf 9372081008709192351820) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326217) (lf 1044959922079203408) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3490125) (lf 990900779202691086) (lf 1597587)) (node (lf 3288670245) (lf 119855828041818) (lf 1153040265822011472) (lf 3288670245)) (node (lf 42336231399437) (lf 8043744285419708792884) (lf 42336231399437) (lf 42336231399437)) (node (lf 909355) (lf 1035951067114553440) (lf 909355) (lf 909355))) (node (node (lf 13758505101) (lf 3252619) (lf 8191210135125922136086) (lf 13758505101)) (node (lf 3959857203) (lf 1135006070465789996) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 9371909859828724056118) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 1044959918052671508) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 100064618266670) (lf 140752253616160) (lf 2214797335)) (node (lf 3825655849) (lf 1135030259721961516) (lf 3825655849) (lf 3825655849)) (node (lf 122610379350227) (lf 9371954898024021098554) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056411) (lf 1022425978875985968) (lf 2056411) (lf 2056411))) (node (node (lf 14966546583) (lf 1026922978548154426) (lf 8191291214212866113584) (lf 14966546583)) (node (lf 1613893) (lf 117655261069358) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 1035951066443415630) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293461) (lf 1152999579327774732) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3473751) (lf 7674566191972782178324) (lf 1171591)) (node (lf 1400875) (lf 1035953265466703877) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 1035926877858742324) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1022399588180606988) (lf 1941613) (lf 1941613))) (node (node (lf 5435957261) (lf 3506559) (lf 7231916395095520575514) (lf 5435957261)) (node (lf 29140480991253) (lf 963872580610506796) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470487) (lf 9298194941127789690934) (lf 52232641470487) (lf 52232641470487)) (node (lf 2072821) (lf 1022421579353014298) (lf 2072821) (lf 2072821))) (node (node (lf 12416458905) (lf 819754097288069172) (lf 1153043561404153892) (lf 12416458905)) (node (lf 1126004372998013082) (lf 1144013269854748718) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353229) (lf 112157702864972) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953183) (lf 124809335210040) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 6509830161) (lf 963882479503720524) (lf 990906279579484216) (lf 6509830161)) (node (lf 1630279) (lf 1135032458745249838) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 1135026961187029076) (lf 1876195) (lf 1876195)) (node (lf 3326241) (lf 7674566187574735667212) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1187973) (lf 3440993) (lf 990906277163565076) (lf 1187973)) (node (lf 3288702989) (lf 138547391594608) (lf 3288702989) (lf 3288702989)) (node (lf 52232104501263) (lf 9371783759039157452854) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211047) (lf 1022398488803180558) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 102263641554988) (lf 7231916398394055458848) (lf 1543675923)) (node (lf 1098979476296204436) (lf 1135019264605519916) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804653068487) (lf 963872580610670650) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023607) (lf 1022425977802244128) (lf 2023607) (lf 2023607))) (node (node (lf 14698111123) (lf 98963563118599) (lf 1153030367398641702) (lf 14698111123)) (node (lf 8523341883) (lf 1008908577555300398) (lf 8523341883) (lf 8523341883)) (node (lf 15101321435) (lf 8412697194487219961932) (lf 15101321435) (lf 15101321435)) (node (lf 141304291885280) (lf 1022439174357893188) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 55528894308389) (lf 138546787237893) (lf 1153035866567475262) (lf 55528894308389)) (node (lf 5973286983) (lf 7527109350565335220276) (lf 5973286983) (lf 5973286983)) (node (lf 1892455) (lf 9298140915524447191126) (lf 1892455) (lf 1892455)) (node (lf 3408175) (lf 990906276626694156) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 7674638246268285353998) (lf 548883)) (node (lf 88859811120685952419553286) (lf 117656670568534) (lf 8191291226307494019142) (lf 88859811120685952419553286)) (node (lf 6107537483) (lf 98961684283444) (lf 6107537483) (lf 6107537483)) (node (lf 15638257893) (lf 1026940569324912730) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476770955) (lf 3285391) (lf 7231916392896497319958) (lf 11476770955)) (node (lf 62125695672361) (lf 139646432821292) (lf 62125695672361) (lf 62125695672361)) (node (lf 1008921229187940496) (lf 1008906378532257846) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958563) (lf 1022405086275698708) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 7516553223) (lf 8560172043696106668064) (lf 1237015)) (node (lf 105015642742935) (lf 1026938369496236076) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384969) (lf 9298122885732774887482) (lf 14564384969) (lf 14564384969)) (node (lf 1153056760913527000) (lf 1022421580158320678) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 120957017686156) (lf 1144014369836744758) (lf 7674728336952530599984) (lf 120957017686156)) (node (lf 466977) (lf 7516831790) (lf 466977) (lf 466977)) (node (lf 141302345490653) (lf 139646433132622) (lf 141302345490653) (lf 141302345490653)) (node (lf 3260685) (lf 1022439175700070488) (lf 3260685) (lf 3260685)))) (node (node (node (lf 172037) (lf 3457359) (lf 1153035863346249742) (lf 172037)) (node (lf 7046832169) (lf 1144034161180262490) (lf 1153043564356943952) (lf 7046832169)) (node (lf 12248998395249496195084) (lf 8265123228703135580212) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 109412288176133264657432618) (lf 1144037459111051360) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9961593089371192508422) (lf 3375485) (lf 1153030366324899862) (lf 9961593089371192508422)) (node (lf 3691405331) (lf 100060793061420) (lf 3691405331) (lf 3691405331)) (node (lf 981902380672499858) (lf 981884781841825846) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056371) (lf 1022408384944848918) (lf 2056371) (lf 2056371))) (node (node (lf 3825410069) (lf 9060335662) (lf 7010555471708161441828) (lf 3825410069)) (node (lf 12416639145) (lf 1144039658134208556) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029609626) (lf 9371972912422530613306) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 972874283179769904) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12819030159) (lf 1135009369605242938) (lf 8191327243009885143088) (lf 12819030159)) (node (lf 97926090784102505085681668) (lf 1026940568519524398) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345441441) (lf 1135032458745249870) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227927) (lf 7674512144379207122956) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204807) (lf 3227993) (lf 7231862348601457147924) (lf 204807)) (node (lf 3154468899) (lf 1135032458745249797) (lf 3154468899) (lf 3154468899)) (node (lf 8117504253868195217548) (lf 1144013269855240244) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194605) (lf 1022408384273760268) (lf 7584194605) (lf 7584194605))) (node (node (lf 9731956877) (lf 100064618266629) (lf 1153025968546758682) (lf 9731956877)) (node (lf 3557072917) (lf 1035930175722176556) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 9372080996614564446262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 1022435873004388378) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738707987) (lf 98965106835508) (lf 990888686185218086) (lf 50031738707987)) (node (lf 483373) (lf 100061195714606) (lf 483373) (lf 483373)) (node (lf 53332690034767) (lf 981896874993287244) (lf 53332690034767) (lf 53332690034767)) (node (lf 141304358756543) (lf 1022424880303865918) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1843361) (lf 112159246647372) (lf 140752253812792) (lf 1843361)) (node (lf 98531217785703672605851654) (lf 138546787516462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 1135030259721961556) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 6789194529629104635916) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384593) (lf 3375461) (lf 140752253517844) (lf 1384593)) (node (lf 26941189349391) (lf 1144052852273938437) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 8043699250522946633782) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 1022407284896333838) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403094675) (lf 9060335660) (lf 990888685782564896) (lf 10403094675)) (node (lf 34638441930775) (lf 123151745400876) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571270) (lf 1035930175722340410) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1022439171941974048) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073868939) (lf 1135006071204577332) (lf 1153043561538371622) (lf 120409073868939)) (node (lf 34638576148527) (lf 1135009369000722478) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699612375) (lf 8412724216084984234060) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227907) (lf 1022435875957178438) (lf 3227907) (lf 3227907))) (node (node (lf 88255274414891845003001860) (lf 119855827861588) (lf 1044956072580546622) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 8043618184630142189620) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563297027211302) (lf 9298167937122211463254) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359031) (lf 1153043559793541132) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1153018271159943182) (lf 1138823)) (node (lf 8486322021408760414342) (lf 1144031961552699397) (lf 1153040265150922822) (lf 8486322021408760414342)) (node (lf 13758980291) (lf 1135006070466002996) (lf 13758980291) (lf 13758980291)) (node (lf 15638241449) (lf 9298194960918998990938) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 3457393) (lf 1153018271696814102) (lf 1155085)) (node (lf 11879645328) (lf 98961281417260) (lf 11879645328) (lf 11879645328)) (node (lf 1008921229187940496) (lf 1135007169977679926) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974899) (lf 1022418280415428628) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 139646432804869) (lf 990906277968871456) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 1008926169741606956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905540248) (lf 8486484160886587736122) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1153056760108089528) (lf 1022435873809694758) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14966595739) (lf 918836587625283642) (lf 8560172052492199690288) (lf 14966595739)) (node (lf 1597507) (lf 123151745450030) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 117655261069390) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211535) (lf 127558584336488) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1220741) (lf 3244369) (lf 140752253468686) (lf 1220741)) (node (lf 12416524455) (lf 1035951066443415559) (lf 1153043564893814872) (lf 12416524455)) (node (lf 12249124497688531337228) (lf 8412724202890844700724) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941675) (lf 1144039658134306916) (lf 1941675) (lf 1941675))) (node (node (lf 79174434898054) (lf 3473789) (lf 1153040261929697302) (lf 79174434898054)) (node (lf 12148170899) (lf 1008906378532012076) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623764) (lf 1008906379606097974) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224480056518695862450) (lf 1022431474689376278) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5973155865) (lf 8926396462) (lf 8560081973902582349860) (lf 5973155865)) (node (lf 833265998702641304) (lf 138546787516460) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 139103322218715) (lf 1135009369001164858) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606910172) (lf 1022439173015715888) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 855771900466610318) (lf 1144016568860000314) (lf 1153043562209460272) (lf 855771900466610318)) (node (lf 125907571876035) (lf 1144034160575987758) (lf 125907571876035) (lf 125907571876035)) (node (lf 9445746397716005191840) (lf 139646433361998) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162395) (lf 7674521151578461880332) (lf 3162395) (lf 3162395)))) (node (node (node (lf 335889) (lf 3391835) (lf 7231916391796985692180) (lf 335889)) (node (lf 12550758563) (lf 1144039658738401380) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898083468) (lf 837769591886659638) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501005) (lf 1022424876948422668) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805715085) (lf 138547525812229) (lf 1153049058291286042) (lf 10805715085)) (node (lf 101716973625493) (lf 112155421147180) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 8043699252721969889338) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 1022407286104293408) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269907) (lf 981883683873701940) (lf 990893084231794726) (lf 1269907)) (node (lf 8389091373) (lf 100063074762798) (lf 8389091373) (lf 8389091373)) (node (lf 69825498701903) (lf 1144026463994544204) (lf 69825498701903) (lf 69825498701903)) (node (lf 9445881521099734106302) (lf 1022435875420307518) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2885984291) (lf 9060384846) (lf 990899682912272446) (lf 2885984291)) (node (lf 963880284776317062) (lf 7527091336166825705524) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 107598382910851810972958756) (lf 1135033558256894036) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260711) (lf 990888684440387596) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1646761) (lf 3506533) (lf 1153006177068728342) (lf 1646761)) (node (lf 25841409253391) (lf 98959536537644) (lf 25841409253391) (lf 25841409253391)) (node (lf 62128917192783) (lf 918834387058524214) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735087) (lf 1022421578547707918) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 117653515894789) (lf 7010591498306157215776) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 138546787237932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 963872580610719802) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249001657) (lf 1022413883442593828) (lf 17249001657) (lf 17249001657))) (node (node (lf 10403094669) (lf 1144013270459334708) (lf 7674674293757002055728) (lf 10403094669)) (node (lf 12819325111) (lf 963882476215304238) (lf 12819325111) (lf 12819325111)) (node (lf 1144037465621479638) (lf 9371954907919625748556) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3514795) (lf 140752723689542) (lf 3514795) (lf 3514795))) (node (node (lf 125906229469349) (lf 125353386082388) (lf 7674737355146901635140) (lf 125906229469349)) (node (lf 13490512069) (lf 837768494254080052) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266394310) (lf 9371972927815693402198) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522871) (lf 7305586271203111387150) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 7674566188674247294990) (lf 90119)) (node (lf 1026919682362613892) (lf 138547391594580) (lf 8191291225207982391364) (lf 1026919682362613892)) (node (lf 14564270277) (lf 8043699249423435006004) (lf 14564270277) (lf 14564270277)) (node (lf 62129454243941) (lf 1144031961552912470) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2885787659) (lf 3539303) (lf 1153009475603660822) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 5637521452) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192777) (lf 981884780365332534) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 124809334865934) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801122323) (lf 123154228576300) (lf 8191183119025716002848) (lf 46732801122323)) (node (lf 101717107957911) (lf 125351037141036) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348761) (lf 1135009369000935482) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443580633) (lf 1022431475628900388) (lf 16443580633) (lf 16443580633))) (node (node (lf 14832377997) (lf 963870384875814966) (lf 7231979457584931782704) (lf 14832377997)) (node (lf 516153) (lf 1144026463994478638) (lf 516153) (lf 516153)) (node (lf 53332287299617) (lf 9371981929517390020684) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 120960238706768) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3391821) (lf 7674728318260832927758) (lf 1335435)) (node (lf 3288670247) (lf 1026940570868416602) (lf 1153049061244076102) (lf 3288670247)) (node (lf 1679437) (lf 98963563380788) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 1026943867859796064) (lf 892971) (lf 892971))) (node (node (lf 9887797121270128132100) (lf 3391859) (lf 1153022669743390742) (lf 9887797121270128132100)) (node (lf 11879645328) (lf 1026919677798285356) (lf 11879645328) (lf 11879645328)) (node (lf 6107586627) (lf 8486466144289054965814) (lf 6107586627) (lf 6107586627)) (node (lf 2007267) (lf 1022435872601735188) (lf 2007267) (lf 2007267))) (node (node (lf 7896026202252887867526) (lf 98965106622510) (lf 1153040262600785952) (lf 7896026202252887867526)) (node (lf 1515577) (lf 1026943867054456876) (lf 1515577) (lf 1515577)) (node (lf 12765696389844702937114) (lf 8486511182484352008250) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1007675) (lf 1022418282294476848) (lf 1007675) (lf 1007675))) (node (node (lf 14966595727) (lf 963872583899070522) (lf 1153030368069730352) (lf 14966595727)) (node (lf 14161600707) (lf 139646433132590) (lf 14161600707) (lf 14161600707)) (node (lf 141302345474265) (lf 1135026961187029070) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195157) (lf 5903597691702104670220) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3473749) (lf 6789077440436839301140) (lf 188423)) (node (lf 12416589993) (lf 1135030260460388448) (lf 12416589993) (lf 12416589993)) (node (lf 114912724033677) (lf 1026919678603984948) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859755) (lf 1144052852273938544) (lf 1859755) (lf 1859755))) (node (node (lf 5435957263) (lf 3408255) (lf 6493974574551758274586) (lf 5435957263)) (node (lf 6863008549520194945170) (lf 918836583665713196) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 65427317923927) (lf 9298185933928534933558) (lf 65427317923927) (lf 65427317923927)) (node (lf 7852564565) (lf 1022405086678351898) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 139646903238702) (lf 990896382632509476) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 1008905279020367918) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218701) (lf 981896874993238092) (lf 139103322218701) (lf 139103322218701)) (node (lf 14093884496544902398014) (lf 140754334122032) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581216882830) (lf 112155823800325) (lf 8560145035292481929272) (lf 999903581216882830)) (node (lf 1026930679425286276) (lf 1144037459110920238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843875) (lf 1144031961552699476) (lf 843875) (lf 843875)) (node (lf 3211553) (lf 6125039685380314759180) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253511) (lf 3318163) (lf 8560117993903508357140) (lf 1253511)) (node (lf 3020251149) (lf 1144040758115811430) (lf 3020251149) (lf 3020251149)) (node (lf 61029271347279) (lf 8486340043499488362550) (lf 61029271347279) (lf 61029271347279)) (node (lf 16980484301) (lf 1022439170599796748) (lf 16980484301) (lf 16980484301))) (node (node (lf 14027202705) (lf 100064618266668) (lf 7674593220167616217120) (lf 14027202705)) (node (lf 1098979476296319124) (lf 1026932871938015276) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122609976631495) (lf 9298077849736501100602) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 855771896774901792) (lf 2089207) (lf 2089207))) (node (node (lf 12550627467) (lf 1035926877187244037) (lf 8191210143922015158310) (lf 12550627467)) (node (lf 1564735) (lf 102260219002926) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668993614) (lf 9298122895628379537484) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 141304359002337) (lf 1022431477776384068) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12013887651) (lf 126452897726542) (lf 990906279982137406) (lf 12013887651)) (node (lf 1646665) (lf 819754095744565300) (lf 1646665) (lf 1646665)) (node (lf 9003074085041039229092) (lf 8265123247394833252438) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506477) (lf 1153025967607234572) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286731) (lf 3490115) (lf 990883187016384526) (lf 286731)) (node (lf 30239724199971) (lf 1008923973335646294) (lf 140752253911108) (lf 30239724199971)) (node (lf 15638143177) (lf 918833287546896436) (lf 15638143177) (lf 15638143177)) (node (lf 13282128667113555558440) (lf 1008926170815397978) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5033385995) (lf 3391851) (lf 990883187553255446) (lf 5033385995)) (node (lf 62125695688749) (lf 125351036829740) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461298454544) (lf 1135007169977630774) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488242360368) (lf 140754333843470) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12147925139) (lf 126450682658821) (lf 990896382364074016) (lf 12147925139)) (node (lf 101717107859607) (lf 139646433132588) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438467608) (lf 8412679170193105797178) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248886969) (lf 1044959919126413348) (lf 17248886969) (lf 17248886969))) (node (node (lf 120957017735316) (lf 100064618741814) (lf 8191210149419573297200) (lf 120957017735316)) (node (lf 4228325409) (lf 123151745400878) (lf 4228325409) (lf 4228325409)) (node (lf 1585320401054597152) (lf 123151745450062) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178765) (lf 140751447810128) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3359055) (lf 1153030365788028942) (lf 1597603)) (node (lf 3825541157) (lf 1135026961187028997) (lf 999920077514719312) (lf 3825541157)) (node (lf 44535388872717) (lf 8265105214304626065460) (lf 44535388872717) (lf 44535388872717)) (node (lf 811083) (lf 9298194964217533874272) (lf 811083) (lf 811083))) (node (node (lf 918813498284261508) (lf 3449251) (lf 1153025968278323222) (lf 918813498284261508)) (node (lf 3557187619) (lf 1144013269854748716) (lf 3557187619) (lf 3557187619)) (node (lf 14430134419) (lf 8265123229802647207990) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 140752723279892) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 102263507337262) (lf 1153043561135718432) (lf 3825410071)) (node (lf 3825655833) (lf 1144037459110920236) (lf 3825655833) (lf 3825655833)) (node (lf 122610245066907) (lf 8486529196882861523002) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056379) (lf 936845486160740400) (lf 2056379) (lf 2056379))) (node (node (lf 12819062927) (lf 102263507779642) (lf 8560226095687728234544) (lf 12819062927)) (node (lf 46734412128323) (lf 1135024762163740718) (lf 46734412128323) (lf 46734412128323)) (node (lf 141302345474209) (lf 123152819290190) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326229) (lf 5903624713299868942348) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3490135) (lf 8191075026037589147668) (lf 1237127)) (node (lf 3154485291) (lf 1035953267547095140) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 9298194940028278063156) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584194661) (lf 1022401787203895308) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288604689) (lf 3539327) (lf 990888685379911706) (lf 3288604689)) (node (lf 3825639461) (lf 981886979388424236) (lf 3825639461) (lf 3825639461)) (node (lf 52232641372183) (lf 9371981917422762115126) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007269) (lf 1022424877887946778) (lf 2007269) (lf 2007269))) (node (node (lf 14563942553) (lf 837768495663366196) (lf 6789194543922755797030) (lf 14563942553)) (node (lf 1126002723126591642) (lf 837769590141796398) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1135030266232520908) (lf 1135019264605536332) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304358953151) (lf 1022439173552586808) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1297089471455625232) (lf 981896878013235276) (lf 8191291218610912624696) (lf 1297089471455625232)) (node (lf 47834058006599) (lf 1144039658134208558) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892579) (lf 1144034160575987796) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 1153009474932572172) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384581) (lf 3473761) (lf 8191291198819703324692) (lf 1384581)) (node (lf 3020201997) (lf 138547525812336) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929465414) (lf 918834384776822838) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523751535) (lf 1022399588314824718) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 112159112134700) (lf 7305703374689027883040) (lf 1812111379)) (node (lf 1499191) (lf 1144026463994478636) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 981886979388588090) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 1022431475360464928) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 98965107114036) (lf 990906278371524646) (lf 12550627467)) (node (lf 4228309039) (lf 1026922976333217838) (lf 4228309039) (lf 4228309039)) (node (lf 140202833862871) (lf 981896876469731404) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162371) (lf 1044959921273897028) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 138547525812302) (lf 990910678028714046) (lf 55528894341157)) (node (lf 7047028807) (lf 837768491972378676) (lf 7047028807) (lf 7047028807)) (node (lf 57731273252903) (lf 9371927891819419615318) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440943) (lf 1153035863212032012) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 7969786151448175050766) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 117656804786262) (lf 8560226107782356140102) (lf 127005875298467)) (node (lf 6107553867) (lf 1008905279020580916) (lf 6107553867) (lf 6107553867)) (node (lf 15638257865) (lf 9298185953719744233562) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 3375473) (lf 7674638250666331865110) (lf 13624254603)) (node (lf 7583703085) (lf 819754091852234796) (lf 7583703085) (lf 7583703085)) (node (lf 114912656949392) (lf 1026920777310175286) (lf 114912656949392) (lf 114912656949392)) (node (lf 958547) (lf 1022407285298987028) (lf 958547) (lf 958547))) (node (node (lf 47832447000599) (lf 9060614188) (lf 7674737335355692335136) (lf 47832447000599)) (node (lf 135802505322647) (lf 117655261069356) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384921) (lf 9371909862027747311674) (lf 14564384921) (lf 14564384921)) (node (lf 1153056760913526968) (lf 1022424878693253158) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10805797015) (lf 1144014369970962486) (lf 7969876242132420296752) (lf 10805797015)) (node (lf 401441) (lf 138546787237934) (lf 401441) (lf 401441)) (node (lf 123710025212065) (lf 981902372551442510) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293453) (lf 1044959922616074328) (lf 3293453) (lf 3293453)))) (node (node (node (lf 303109) (lf 3490127) (lf 8191327224318187470862) (lf 303109)) (node (lf 7046897705) (lf 1026943867054456839) (lf 1153049061915164752) (lf 7046897705)) (node (lf 100344827885064449117683724) (lf 981883682330198068) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958125) (lf 9298194966416557129828) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723237347941498886) (lf 3391869) (lf 990906277297782806) (lf 81605370723237347941498886)) (node (lf 12282405043) (lf 100061195714604) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 9298140897932261146678) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 1022413882503069718) (lf 1859795) (lf 1859795))) (node (node (lf 5972893717) (lf 8926167086) (lf 7231916400593078714404) (lf 5972893717)) (node (lf 12416639129) (lf 126451354222636) (lf 12416639129) (lf 12416639129)) (node (lf 9224362949183415074970) (lf 1035930176393625658) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345131228) (lf 1022435874480783408) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14966513807) (lf 1135009369000722439) (lf 1153040263674527792) (lf 14966513807)) (node (lf 97926681079912863791333380) (lf 1035947767908483118) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345375905) (lf 126451354222670) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277079) (lf 1153002877862707212) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335879) (lf 3277145) (lf 7674584206371291693076) (lf 335879)) (node (lf 3959808043) (lf 1135032459349426276) (lf 3959808043) (lf 3959808043)) (node (lf 8707800064226900869260) (lf 9372080995515052818484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389501029) (lf 1022413881831981068) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715087) (lf 8926167047) (lf 8191291202118238208026) (lf 10805715087)) (node (lf 101716973740197) (lf 102262098051116) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511405016791359471638) (lf 918836583800078394) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443547829) (lf 124809334964250) (lf 16443547829) (lf 16443547829))) (node (node (lf 50031738707979) (lf 98964972666932) (lf 8560081975002093977638) (lf 50031738707979)) (node (lf 1024059) (lf 981884780365135918) (lf 1024059) (lf 1024059)) (node (lf 69825498701915) (lf 1008918473160163404) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310257855) (lf 936853182742134846) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 15100813457) (lf 1135019264605519877) (lf 8560289150480558047288) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 139646433361966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 1144037459110920276) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326245) (lf 7231916387398939181068) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1646737) (lf 3391845) (lf 1153043560330412052) (lf 1646737)) (node (lf 34637904994343) (lf 1144052852743716988) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523156041) (lf 8265060179407863906358) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449927759) (lf 1022408384407977998) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013707411) (lf 5637505029) (lf 8191147090228696973344) (lf 12013707411)) (node (lf 31339772698647) (lf 125351037091884) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 102262098214970) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 1044959918857977888) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805797013) (lf 1144013269854748677) (lf 1153049059096592422) (lf 10805797013)) (node (lf 69823216705591) (lf 1144016568389681198) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070935) (lf 8486511192379956658252) (lf 14967070935) (lf 14967070935)) (node (lf 3260675) (lf 124809335324742) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044026257412) (lf 123154362794068) (lf 140752253861950) (lf 88255274414894044026257412)) (node (lf 5973352521) (lf 8264979113515059462196) (lf 5973352521) (lf 5973352521)) (node (lf 128108608413863) (lf 9371954913417183887446) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408183) (lf 1153049057351761932) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1153022669206519822) (lf 1204359)) (node (lf 1035927981128999046) (lf 1144031961552699399) (lf 999920076843630662) (lf 1035927981128999046)) (node (lf 14698520779) (lf 1144013269854961716) (lf 14698520779) (lf 14698520779)) (node (lf 1049465172316979368) (lf 9371981937213971415130) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217707533) (lf 3482023) (lf 7674674279463350894614) (lf 42334217707533)) (node (lf 1450152) (lf 98961684070444) (lf 1450152) (lf 1450152)) (node (lf 1728595) (lf 1144014369366638646) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1022421578950361108) (lf 811091) (lf 811091))) (node (node (lf 10256777044238889312262) (lf 139646903238700) (lf 8191291205416773091360) (lf 10256777044238889312262)) (node (lf 9076653869361651925142) (lf 1026940568519524396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 981886980865081402) (lf 1794139) (lf 1794139)) (node (lf 1153055660596461752) (lf 124809335062566) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 10805764239) (lf 102263507501114) (lf 1153029268558086192) (lf 10805764239)) (node (lf 4765294659) (lf 125351037141038) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 1135024762163740750) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244303) (lf 17181728988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1351813) (lf 3260753) (lf 8560289127390813863950) (lf 1351813)) (node (lf 15637749927) (lf 1035951068658057312) (lf 1044957174105440350) (lf 15637749927)) (node (lf 114912724082829) (lf 8486511179185817124916) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 9372081021903331885156) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 3506557) (lf 999920073622405142) (lf 1187857)) (node (lf 12550856883) (lf 1026920777309929516) (lf 12550856883) (lf 12550856883)) (node (lf 12544308434414017740820) (lf 9298167919530025418806) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007157) (lf 1022435872735952918) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 7516569607) (lf 1153018272636338212) (lf 10268893333)) (node (lf 1531963) (lf 139646433361964) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1144016568390123578) (lf 15101305051) (lf 15101305051)) (node (lf 1139548161054703836) (lf 1044959919931719728) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 999887088542466190) (lf 1144016568389681159) (lf 1153049059767681072) (lf 999887088542466190)) (node (lf 125907840311491) (lf 1026943867054456878) (lf 125907840311491) (lf 125907840311491)) (node (lf 9445746397716005126304) (lf 1144052852273938510) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195163) (lf 1153003977374351372) (lf 3195163) (lf 3195163)))) (node (node (node (lf 598033) (lf 3440987) (lf 7674638249566820237332) (lf 598033)) (node (lf 12550758539) (lf 126451354222597) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784587) (lf 7896044233139708969014) (lf 52232238784587) (lf 52232238784587)) (node (lf 8389500973) (lf 1022425976460066828) (lf 8389500973) (lf 8389500973))) (node (node (lf 11879456909) (lf 8925855788) (lf 6493992592248802672672) (lf 11879456909)) (node (lf 134702591025317) (lf 112155823800364) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 8265060181606887161914) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800631) (lf 1022408385615937568) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 1008905281503756340) (lf 8560118003799113007142) (lf 1269899)) (node (lf 434221) (lf 1135007169977434158) (lf 434221) (lf 434221)) (node (lf 52232909938767) (lf 8043744298613848326220) (lf 52232909938767) (lf 52232909938767)) (node (lf 9445881521099733975230) (lf 1022439173955239998) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11208532131) (lf 117656804573262) (lf 7674737351848366751806) (lf 11208532131)) (node (lf 1035937878814244998) (lf 819754093462863924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 107598678058756990325784612) (lf 1144040757645852756) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309863) (lf 8191147079233580695564) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7379454317793767374980) (lf 3359079) (lf 6493974572352735019030) (lf 7379454317793767374980)) (node (lf 34637770743823) (lf 100059182383148) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412305) (lf 9298077847537477845046) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 1022424877082640398) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 117653515894791) (lf 7231952427191074488352) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 139646433083436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 981886979388637242) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798361) (lf 1022418281489170468) (lf 16577798361) (lf 16577798361))) (node (node (lf 14832328853) (lf 837769595174993974) (lf 990893084902883376) (lf 14832328853)) (node (lf 140200551866551) (lf 1008918473160097838) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 9298185946023162839116) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 972891875365814352) (lf 3547567) (lf 3547567))) (node (node (lf 810740302977712260) (lf 126450682986501) (lf 8191246189211708604484) (lf 810740302977712260)) (node (lf 14027399367) (lf 9297996781644673400884) (lf 14027399367) (lf 14027399367)) (node (lf 9076870068535266394278) (lf 1035945569556414550) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277113) (lf 8191029986742780477454) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 1153009475066789902) (lf 155655)) (node (lf 1368103) (lf 138547525812308) (lf 8560226106682844512324) (lf 1368103)) (node (lf 15638012101) (lf 8265060178308352278580) (lf 15638012101) (lf 15638012101)) (node (lf 62129454243881) (lf 9372081014206750490710) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812062219) (lf 3211625) (lf 990882088041611286) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 117653515911212) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62128917192721) (lf 1008906378532208694) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488510992432) (lf 1022439170734014478) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182836929063844724740) (lf 123154362794028) (lf 8560118000500578123808) (lf 10182836929063844724740)) (node (lf 105015777091751) (lf 126450682986540) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332425) (lf 1144016568389894202) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443580601) (lf 1022435873675477028) (lf 16443580601) (lf 16443580601))) (node (node (lf 14832279693) (lf 981884783385329718) (lf 7305766433879904206896) (lf 14832279693)) (node (lf 516145) (lf 5637783598) (lf 516145) (lf 516145)) (node (lf 1585320401457315920) (lf 1135019264605814860) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260681) (lf 999913473130086480) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3440973) (lf 8191237152325639897102) (lf 1597579)) (node (lf 3825541159) (lf 1035947767908483077) (lf 990910679236673616) (lf 3825541159)) (node (lf 44535388921925) (lf 1135006070466052148) (lf 44535388921925) (lf 44535388921925)) (node (lf 909411) (lf 9298185957018279116896) (lf 909411) (lf 909411))) (node (node (lf 9887797121270329483268) (lf 3424627) (lf 7674701301061115166742) (lf 9887797121270329483268)) (node (lf 1466419) (lf 1035926877187244076) (lf 1466419) (lf 1466419)) (node (lf 6107586579) (lf 963870383332311094) (lf 6107586579) (lf 6107586579)) (node (lf 2007251) (lf 124809334915092) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 100064484048942) (lf 999920074293493792) (lf 1253401)) (node (lf 3825655861) (lf 1035951066443415596) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388194831515674) (lf 1008908578629353530) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072827) (lf 855780692867924016) (lf 2072827) (lf 2072827))) (node (node (lf 14966841505) (lf 981886982408585274) (lf 7969930285327948841008) (lf 14966841505)) (node (lf 14161633475) (lf 981902372551442478) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 1144034160575987790) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227925) (lf 6493893502061884063756) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3490133) (lf 6493974571253223391252) (lf 319495)) (node (lf 15637815465) (lf 1144037459110920199) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301325) (lf 9298185932829023305780) (lf 121510062301325) (lf 121510062301325)) (node (lf 1663147) (lf 1022395190134030348) (lf 1663147) (lf 1663147))) (node (node (lf 2214731789) (lf 3441023) (lf 6493992588950267789338) (lf 2214731789)) (node (lf 1482805) (lf 102259816349740) (lf 1482805) (lf 1482805)) (node (lf 52232775720983) (lf 9371972910223507357750) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564533) (lf 1022407285701640218) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 139647037456430) (lf 1153035864822644772) (lf 12416393365)) (node (lf 1126004372998078634) (lf 98963563118638) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305037) (lf 1008918473160114252) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 1022424879901212728) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1318945) (lf 112155823800327) (lf 1153025970560024632) (lf 1318945)) (node (lf 1026932878448541828) (lf 1035953265466703918) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 811075) (lf 1008926169741606996) (lf 811075) (lf 811075)) (node (lf 3244321) (lf 6493974566855176880140) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384583) (lf 3375457) (lf 990896381558767636) (lf 1384583)) (node (lf 3288703013) (lf 1144040758250029158) (lf 3288703013) (lf 3288703013)) (node (lf 52232238784527) (lf 837769593765707830) (lf 52232238784527) (lf 52232238784527)) (node (lf 138554371768524) (lf 1044959917515800588) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 7674638256168252850316) (lf 102258474057733) (lf 6789194540624220913696) (lf 7674638256168252850316)) (node (lf 9002839869819446395028) (lf 1035940071326973996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631447) (lf 9371864826031473524794) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023655) (lf 1022421579755667488) (lf 2023655) (lf 2023655))) (node (node (lf 14698373275) (lf 1035926879402246196) (lf 1153025969352065062) (lf 14698373275)) (node (lf 4228341815) (lf 963872580610506798) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195735) (lf 9371909871923351961676) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249067233) (lf 1022435875822960708) (lf 17249067233) (lf 17249067233))) (node (node (lf 1351717) (lf 8926396494) (lf 8191291221909447508030) (lf 1351717)) (node (lf 4899528773) (lf 9297978767246163886132) (lf 4899528773) (lf 4899528773)) (node (lf 9003056068993060733092) (lf 8412697199984778100822) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522861) (lf 7674728317161321299980) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548875) (lf 3178821) (lf 8191102044336818536462) (lf 548875)) (node (lf 56628540203047) (lf 1026938371845161046) (lf 1153043563551637572) (lf 56628540203047)) (node (lf 5302231115) (lf 9298077846437966217268) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960348811304) (lf 9298167939321234718810) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 9597722763) (lf 3457387) (lf 6789194535126662774806) (lf 9597722763)) (node (lf 3288719401) (lf 7516569644) (lf 3288719401) (lf 3288719401)) (node (lf 101553901350691461164236816) (lf 963870381587464246) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312604388730732592) (lf 1022399588717477908) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147957909) (lf 7516553221) (lf 1153025968949411872) (lf 12147957909)) (node (lf 135802102669463) (lf 981902372551442476) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210304249880) (lf 8486466146488078221370) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17248755897) (lf 140752723410980) (lf 17248755897) (lf 17248755897))) (node (node (lf 120957017735308) (lf 1135007169977434117) (lf 8560145030894435418160) (lf 120957017735308)) (node (lf 4228259873) (lf 125351037091886) (lf 4228259873) (lf 4228259873)) (node (lf 123710025212121) (lf 7516880974) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195149) (lf 140752723771472) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 990906276760911886) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1135026961791287386) (lf 140752254009424) (lf 7046766629)) (node (lf 59928820162573) (lf 9298122882434240004148) (lf 59928820162573) (lf 59928820162573)) (node (lf 811051) (lf 9371981940512506298464) (lf 811051) (lf 811051))) (node (node (lf 1171471) (lf 3187075) (lf 990899680227917846) (lf 1171471)) (node (lf 3959873587) (lf 837769590141796396) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 8412697182392592056374) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 1022401787874983958) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 102263641554990) (lf 1153049058693939232) (lf 5972893719)) (node (lf 11511025036863824265240) (lf 125351842578476) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 9224371956933029675210) (lf 1026922977138868282) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 1022431476434206768) (lf 2072701) (lf 2072701))) (node (node (lf 14966546575) (lf 102263641997370) (lf 1153035865627951152) (lf 14966546575)) (node (lf 46734412161093) (lf 1144031961552699438) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441489) (lf 1135030259721961550) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3178841) (lf 8560009907512451268628) (lf 1368199)) (node (lf 3020251171) (lf 1035953267681312868) (lf 3020251171) (lf 3020251171)) (node (lf 130306960629901) (lf 9371981916323250487348) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389533805) (lf 1022405085738827788) (lf 8389533805) (lf 8389533805))) (node (node (lf 5436088337) (lf 9060057093) (lf 8560081968405024210970) (lf 5436088337)) (node (lf 3825639445) (lf 1008908577555300396) (lf 3825639445) (lf 3825639445)) (node (lf 65427317907479) (lf 1135007169977909302) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007221) (lf 1022425977399590938) (lf 2007221) (lf 2007221))) (node (node (lf 14564139161) (lf 918833288956182580) (lf 7010555472807673069606) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 918834384642424878) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1144026463994495052) (lf 1826911) (lf 1826911)) (node (lf 141304358887647) (lf 1044959920468590648) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1319065) (lf 1008918475777507404) (lf 990910677626060856) (lf 1319065)) (node (lf 56630687948871) (lf 126451354222638) (lf 56630687948871) (lf 56630687948871)) (node (lf 1859779) (lf 1035951066443415636) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 6493992581253686394892) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646725) (lf 3490145) (lf 1153035863748902932) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 139646903238768) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100949364581849158054887438) (lf 918834385179476022) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211023) (lf 1022401787338113038) (lf 7584211023) (lf 7584211023))) (node (node (lf 1812127763) (lf 112159246352428) (lf 7674638256163890004000) (lf 1812127763)) (node (lf 31339772796967) (lf 5637783596) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804653068439) (lf 1008908577555464250) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783959) (lf 1022435873407041568) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111115) (lf 1135006070465789957) (lf 8191291208715307974694) (lf 14698111115)) (node (lf 8523341879) (lf 1035930175722176558) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 9298140910026889052236) (lf 15101321431) (lf 15101321431)) (node (lf 3187075) (lf 140752723673156) (lf 3187075) (lf 3187075))) (node (node (lf 88253503491431971867082756) (lf 139647037456462) (lf 1153040264614051902) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 837768492375031860) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798918) (lf 8412724221582542372950) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457327) (lf 999920072951316492) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 990888684574605326) (lf 1138821)) (node (lf 819747502366670982) (lf 1135024762163740677) (lf 1153035867104346182) (lf 819747502366670982)) (node (lf 6107521091) (lf 1035926877187457076) (lf 6107521091) (lf 6107521091)) (node (lf 15638257833) (lf 9371972930014716657754) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403045515) (lf 3408241) (lf 7969786155846221561878) (lf 10403045515)) (node (lf 7583703081) (lf 837768490630152236) (lf 7583703081) (lf 7583703081)) (node (lf 123159329734800) (lf 1035927976699134006) (lf 123159329734800) (lf 123159329734800)) (node (lf 974947) (lf 1022408384810631188) (lf 974947) (lf 974947))) (node (node (lf 10256632912558071889926) (lf 138546786959365) (lf 8560181050895361425440) (lf 10256632912558071889926)) (node (lf 135801968320663) (lf 1135024762163740716) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272265) (lf 8265123232001670463546) (lf 15101272265) (lf 15101272265)) (node (lf 1153056760913395896) (lf 1022425978204897318) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10805797007) (lf 918836583665713157) (lf 990899681972748336) (lf 10805797007)) (node (lf 3825606689) (lf 139646433083438) (lf 3825606689) (lf 3825606689)) (node (lf 123710025179345) (lf 1008923970718318670) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326221) (lf 140752723837016) (lf 3326221) (lf 3326221)))) (node (node (node (lf 565253) (lf 3178833) (lf 1153040261392826382) (lf 565253)) (node (lf 11342766245) (lf 1026943869403299936) (lf 999920078051590232) (lf 11342766245)) (node (lf 12249124497688531386380) (lf 9298140896832749518900) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941731) (lf 9371981942711529554020) (lf 1941731) (lf 1941731))) (node (node (lf 9961593105863934074886) (lf 3416479) (lf 8191291199919214952470) (lf 9961593105863934074886)) (node (lf 12550840499) (lf 963870381587218476) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623812) (lf 9371927874227233570870) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1859763) (lf 1022424877619511318) (lf 1859763) (lf 1859763))) (node (node (lf 3825475609) (lf 117656804573230) (lf 7674638258362913259556) (lf 3825475609)) (node (lf 12416622761) (lf 1135033558256893996) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956382669815962) (lf 9298194943326812946490) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975724) (lf 124809335144496) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14966841495) (lf 1135009369739460666) (lf 999920075367235632) (lf 14966841495)) (node (lf 97926681115941660810297348) (lf 119854284357678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191888) (lf 1135033558256894030) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293463) (lf 5903633720499123699724) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598023) (lf 3342681) (lf 6789194534027151147028) (lf 598023)) (node (lf 3154468875) (lf 1135032459483644004) (lf 3154468875) (lf 3154468875)) (node (lf 8707854109071898132620) (lf 7527109351664846848054) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315693645) (lf 1022418279878557708) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 126452897726469) (lf 1153035864151556122) (lf 11879456911)) (node (lf 101716973740181) (lf 1135009369000722476) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038389123694614) (lf 918836584202731578) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 1022439171539320858) (lf 2023543) (lf 2023543))) (node (node (lf 1270046982567772170) (lf 98961684070407) (lf 1153018272770555942) (lf 1270046982567772170)) (node (lf 3959857197) (lf 1008906378532012078) (lf 3959857197) (lf 3959857197)) (node (lf 53332690001999) (lf 112157702914124) (lf 53332690001999) (lf 53332690001999)) (node (lf 140203773386943) (lf 1022431477373730878) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1335331) (lf 1135019265209892940) (lf 1153043562746331192) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1144052852273938478) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304280644) (lf 1144039658134208596) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211559) (lf 7674638245168773726220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384601) (lf 3424613) (lf 1153049057888632852) (lf 1384601)) (node (lf 26941189316623) (lf 1144052852273938439) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412365) (lf 8412634131997808754742) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927727) (lf 1022413881966198798) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 8926167084) (lf 8560081971703559094304) (lf 14161191059)) (node (lf 30239992635415) (lf 126450682937388) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1135009369000886330) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 140752723378208) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805797005) (lf 1144013270325116980) (lf 7010591507102250238000) (lf 10805797005)) (node (lf 69823216705583) (lf 112155421147182) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587355) (lf 1008918474234003532) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 1022439174492110918) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414894044227608580) (lf 125353251864660) (lf 1153043563148984382) (lf 88255274414894044227608580)) (node (lf 7047094345) (lf 8412553066105004310580) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 8486529212276024311894) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424567) (lf 8191020979543525720078) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 990896381156114446) (lf 1335431)) (node (lf 1035927981061849222) (lf 1144031962157006934) (lf 140752253927494) (lf 1035927981061849222)) (node (lf 13758980235) (lf 963869282075836468) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 1135026961187209306) (lf 909421) (lf 909421))) (node (node (lf 9887652990688889487364) (lf 3506545) (lf 7969822184643240591382) (lf 9887652990688889487364)) (node (lf 11879645328) (lf 963869282075574316) (lf 11879645328) (lf 11879645328)) (node (lf 5839167571) (lf 8043744286519220420662) (lf 5839167571) (lf 5839167571)) (node (lf 111830139851395718072385586) (lf 1022424877485293588) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282159251) (lf 139646432804871) (lf 8560226086891635212320) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 119854284357676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 9298140900131284402234) (lf 52232909840411) (lf 52232909840411)) (node (lf 1024123) (lf 1022439172344627238) (lf 1024123) (lf 1024123))) (node (node (lf 12819112087) (lf 102263641718842) (lf 7674737344151785357360) (lf 12819112087)) (node (lf 97322144410151951708749891) (lf 126450682986542) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025113761) (lf 1144031961552699470) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260687) (lf 1044959923018727518) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1613957) (lf 3342673) (lf 1153043559927758862) (lf 1613957)) (node (lf 11879653541) (lf 123154228707424) (lf 140752388325470) (lf 11879653541)) (node (lf 121509793849541) (lf 1008905280094470196) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958091) (lf 1135033558256975974) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 3539325) (lf 1044956069896192022) (lf 1140973581)) (node (lf 12282388643) (lf 100063074762796) (lf 12282388643) (lf 12282388643)) (node (lf 12544308436063486509076) (lf 9371954895824997842998) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8389566565) (lf 124809334931478) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805780631) (lf 9060614190) (lf 7674674287159932289060) (lf 10805780631)) (node (lf 4228341787) (lf 1144052852273938476) (lf 4228341787) (lf 4228341787)) (node (lf 139103053766861) (lf 9372080998813587701818) (lf 139103053766861) (lf 139103053766861)) (node (lf 2089087) (lf 140749300326448) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619568790) (lf 1144016568994218042) (lf 7674701319752812838968) (lf 999903581619568790)) (node (lf 125907840344261) (lf 1035951066443415598) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397715736690848) (lf 1008923970718318676) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244315) (lf 6493947545257412608012) (lf 3244315) (lf 3244315)))) (node (node (node (lf 598041) (lf 3473755) (lf 990888684977258516) (lf 598041)) (node (lf 102266058326154) (lf 126452897808486) (lf 102266058326154) (lf 102266058326154)) (node (lf 44535523139599) (lf 8043618185729653817398) (lf 44535523139599) (lf 44535523139599)) (node (lf 7315497005) (lf 1022431474018287628) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 9060073516) (lf 6789140497428692369440) (lf 14026940557)) (node (lf 134702591025301) (lf 963882476215304236) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804653084887) (lf 8412634134196832010298) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798679) (lf 792721501991600160) (lf 7986798679) (lf 7986798679))) (node (node (lf 1532059) (lf 1008905281637974068) (lf 1153022670817132582) (lf 1532059)) (node (lf 1024053) (lf 1144014369366392878) (lf 1024053) (lf 1024053)) (node (lf 69825364451415) (lf 8265105227498765598796) (lf 69825364451415) (lf 69825364451415)) (node (lf 9445881521099197104318) (lf 1044959920871243838) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 11476967587) (lf 119855827861582) (lf 990900782423916606) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 8264961099116549947444) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 138546787516500) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 1153018271025725452) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1138699) (lf 3408231) (lf 6789122477532624715798) (lf 1138699)) (node (lf 34637770711055) (lf 102258474074156) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 9371864823832450269238) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 1022425976594284558) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 117656804573228) (lf 7674674284960909033504) (lf 14161240211)) (node (lf 93696104730988573316399126) (lf 117653516222508) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 1008908577555513402) (lf 1777753) (lf 1777753)) (node (lf 16577667257) (lf 1022421580024102948) (lf 16577667257) (lf 16577667257))) (node (node (lf 14832328845) (lf 918834388602028086) (lf 8191183127821809025072) (lf 14832328845)) (node (lf 17114325179) (lf 1035940071326973998) (lf 17114325179) (lf 17114325179)) (node (lf 53332690018385) (lf 9371972922318135263308) (lf 53332690018385) (lf 53332690018385)) (node (lf 3383707) (lf 1022435876628267088) (lf 3383707) (lf 3383707))) (node (node (lf 1026913085091496068) (lf 126452897726548) (lf 8560181070686570725444) (lf 1026913085091496068)) (node (lf 14564270279) (lf 9371783757939645825076) (lf 14564270279) (lf 14564270279)) (node (lf 9076843046387410583718) (lf 9298194958719975735382) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 1153003977508569102) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548871) (lf 3522881) (lf 1153011674090078222) (lf 548871)) (node (lf 30239724216359) (lf 139647037456468) (lf 1153035866970128452) (lf 30239724216359)) (node (lf 14564335817) (lf 8412634130898297126964) (lf 14564335817) (lf 14564335817)) (node (lf 62129454227529) (lf 8412724223781565628506) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 5033287691) (lf 3309929) (lf 7305658333195195957270) (lf 5033287691)) (node (lf 1450033) (lf 119852807602220) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 1026920777310126134) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111225344864161882050265136) (lf 1044959917650018318) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10182981044251920580612) (lf 125353251864620) (lf 1153022670414479392) (lf 10182981044251920580612)) (node (lf 105015777091735) (lf 7516880940) (lf 105015777091735) (lf 105015777091735)) (node (lf 103971162662587912732344344) (lf 8043744288718243676218) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443449529) (lf 124809335046180) (lf 16443449529) (lf 16443449529))) (node (node (lf 87971266199692) (lf 1008906381149601846) (lf 7674701315354766327856) (lf 87971266199692)) (node (lf 516129) (lf 117653516173358) (lf 516129) (lf 516129)) (node (lf 1585320401457315872) (lf 1144026463994773580) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293449) (lf 1022439175163199568) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1153029266276384782) (lf 1335443)) (node (lf 7046766631) (lf 1035947770123173978) (lf 8191327260602071187536) (lf 7046766631)) (node (lf 44535388921869) (lf 1144013269855010868) (lf 44535388921869) (lf 44535388921869)) (node (lf 909387) (lf 9371972933313251541088) (lf 909387) (lf 909387))) (node (node (lf 13758472331) (lf 3473779) (lf 990896381692985366) (lf 13758472331)) (node (lf 3691421747) (lf 98963563118636) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 9298122883533751631926) (lf 14698602707) (lf 14698602707)) (node (lf 2007219) (lf 1022439171136667668) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 100059182383111) (lf 1044956070567280672) (lf 1677910037)) (node (lf 31339772813353) (lf 123152819290156) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825607806998102042) (lf 9298167921729048674362) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2089211) (lf 1022424879364341808) (lf 2089211) (lf 2089211))) (node (node (lf 12819062935) (lf 1008908580172857402) (lf 990906279042613296) (lf 12819062935)) (node (lf 8338874188302428700867) (lf 1008923970718318638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 141302345474257) (lf 1026943867054456910) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277077) (lf 7674485122781442850828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3424599) (lf 6789122476433113088020) (lf 581639)) (node (lf 15637881001) (lf 1144037459715145824) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323533) (lf 9371972909123995729972) (lf 130306155323533) (lf 130306155323533)) (node (lf 9224444023323630321834) (lf 1022398488668962828) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3288473613) (lf 3473791) (lf 7010555466210603302938) (lf 3288473613)) (node (lf 3557187605) (lf 102260219002924) (lf 3557187605) (lf 3557187605)) (node (lf 48934106488855) (lf 1035927977370370102) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852433461) (lf 1022413882771505178) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877013) (lf 819754097153851444) (lf 999920074561929252) (lf 14563877013)) (node (lf 1126004372998078618) (lf 1135006070465789998) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980386013) (lf 1026932871938031692) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 1022431476971077688) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509830169) (lf 112159246417996) (lf 8191246182614638837816) (lf 6509830169)) (node (lf 1026932878649892996) (lf 125351842578478) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 811043) (lf 119854284357716) (lf 811043) (lf 811043)) (node (lf 3277089) (lf 6789122472035066576908) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646727) (lf 3408225) (lf 8191246162823429537812) (lf 1646727)) (node (lf 26941055082509) (lf 138546787516421) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104534031) (lf 9297996782744185028662) (lf 52232104534031) (lf 52232104534031)) (node (lf 1957999) (lf 140752723214348) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 102263507337260) (lf 7010555469509138186272) (lf 1204243)) (node (lf 1098977826827436180) (lf 112157702848556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 118211661586583) (lf 102260219166778) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 1022424878290599968) (lf 2023639) (lf 2023639))) (node (node (lf 12550627475) (lf 98964972896308) (lf 8191246172719034187814) (lf 12550627475)) (node (lf 4228341807) (lf 981886979388424238) (lf 4228341807) (lf 4228341807)) (node (lf 140202833862875) (lf 8265123241897275113548) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249050849) (lf 124809335308356) (lf 17249050849) (lf 17249050849))) (node (node (lf 55528357437477) (lf 9060614222) (lf 8560226103384309628990) (lf 55528357437477)) (node (lf 5436416071) (lf 9371765743541136310324) (lf 5436416071) (lf 5436416071)) (node (lf 9003074083391570215076) (lf 981902374027870294) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359023) (lf 8560172032700990390284) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 1153012773601722382) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1035945571099918422) (lf 990906280519008326) (lf 88858040197222780681601030)) (node (lf 5167996995) (lf 9371864822732938641460) (lf 5167996995) (lf 5167996995)) (node (lf 13282160193960214593576) (lf 9371954915616207143002) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10403029131) (lf 3506539) (lf 7010555464011580047382) (lf 10403029131)) (node (lf 7583703087) (lf 138546786975788) (lf 7583703087) (lf 7583703087)) (node (lf 123159329734856) (lf 981884780365381686) (lf 123159329734856) (lf 123159329734856)) (node (lf 974965) (lf 1022401787740766228) (lf 974965) (lf 974965))) (node (node (lf 810731505810817156) (lf 8926396460) (lf 7674728328156437577760) (lf 810731505810817156)) (node (lf 100617327796375) (lf 1008923970718318636) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 963872582355566650) (lf 15101272279) (lf 15101272279)) (node (lf 15638143161) (lf 1022418281623388198) (lf 15638143161) (lf 15638143161))) (node (node (lf 120956615032972) (lf 1135007170716205110) (lf 1153025970023153712) (lf 120956615032972)) (node (lf 466993) (lf 126450682937390) (lf 466993) (lf 466993)) (node (lf 123710025212113) (lf 138546787287118) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244301) (lf 124809335472216) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106501) (lf 3440975) (lf 8191291195521168441358) (lf 106501)) (node (lf 3825606697) (lf 1135026961925505114) (lf 8560289163674697580624) (lf 3825606697)) (node (lf 12249124497688531386436) (lf 9371909858729212428340) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 614443) (lf 1135030259722092640) (lf 614443) (lf 614443))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 8191246163922941165590) (lf 9961448974183116652550)) (node (lf 3691405347) (lf 918834384642424876) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 8486484158687564480566) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 1022405086409916438) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 112159112134702) (lf 6789194542823244169252) (lf 2214797333)) (node (lf 12416639157) (lf 1135032458745249836) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956933029675162) (lf 9298185936127558189114) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1711436586065756268) (lf 936845487771353136) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966841499) (lf 1135009369000722437) (lf 990910677089189936) (lf 14966841499)) (node (lf 55531042086981) (lf 1008926169741606958) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 1144037459110920270) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3211609) (lf 1153009475469443092) (lf 1630343)) (node (lf 3959791659) (lf 125353386180708) (lf 3959791659) (lf 3959791659)) (node (lf 8707854109071898132676) (lf 1135006070466281524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 1022407284762116108) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436219409) (lf 98965106622469) (lf 1153018271965249562) (lf 5436219409)) (node (lf 31339638464533) (lf 1026922976333217836) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 1144014369366868022) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 1022431474957811738) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269787) (lf 918833289090400308) (lf 7674638259462424887334) (lf 1269787)) (node (lf 483381) (lf 100060793061422) (lf 483381) (lf 483381)) (node (lf 53332690034775) (lf 963882476215369804) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304358887615) (lf 140752723574840) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1319057) (lf 1035940071326973957) (lf 999920075904106552) (lf 1319057)) (node (lf 98530627489893313900199942) (lf 1135033558256893998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859747) (lf 123152819290196) (lf 1859747) (lf 1859747)) (node (lf 3260709) (lf 1153011673955860492) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253521) (lf 3514795) (lf 1153040261795479572) (lf 1253521)) (node (lf 34637904994347) (lf 139647037456496) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465358) (lf 7896125297933001785398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 1022405085873045518) (lf 7584210991) (lf 7584210991))) (node (node (lf 10134659219) (lf 5234851847) (lf 7969786161343779700768) (lf 10134659219)) (node (lf 34638441930791) (lf 119852807864364) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 1026922976333381690) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783927) (lf 124809335013408) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698373275) (lf 1135006071070359604) (lf 999920074696146982) (lf 14698373275)) (node (lf 8523341871) (lf 102262098051118) (lf 8523341871) (lf 8523341871)) (node (lf 17114603743) (lf 9371927886321861476428) (lf 17114603743) (lf 17114603743)) (node (lf 3195139) (lf 1022431477910601798) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 117656804573268) (lf 999920076306759742) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 7896044232040197341236) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563847118798886) (lf 1008923971792142422) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522863) (lf 140752253452300) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 8191147080333092323342) (lf 1204357)) (node (lf 1035920284480454790) (lf 1135024762902249558) (lf 8191327255104513048646) (lf 1035920284480454790)) (node (lf 6107521035) (lf 98963563331636) (lf 6107521035) (lf 6107521035)) (node (lf 15638241481) (lf 1035947768579670106) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 990888685111476246) (lf 7453250302387237781643)) (node (lf 7583703057) (lf 918833285130780716) (lf 7583703057) (lf 7583703057)) (node (lf 123159329702032) (lf 100063075008566) (lf 123159329702032) (lf 123159329702032)) (node (lf 974931) (lf 1022413882368851988) (lf 974931) (lf 974931))) (node (node (lf 10256777027746147745798) (lf 138547391594540) (lf 1153030366995988512) (lf 10256777027746147745798)) (node (lf 7010591510958326464662) (lf 1144031961552699436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 8412697184591615311930) (lf 15101272217) (lf 15101272217)) (node (lf 1108019664322756792) (lf 1022431475763118118) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12819112091) (lf 918836587491065914) (lf 8191237171017337569328) (lf 12819112091)) (node (lf 1441185969377509408) (lf 119852807913518) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 141302345490649) (lf 1035945568885194830) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162383) (lf 124809469722718) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155205) (lf 3211601) (lf 999920073085534222) (lf 1155205)) (node (lf 11879653543) (lf 1035951066443415557) (lf 140752254074968) (lf 11879653543)) (node (lf 12249124496039062568972) (lf 9371927873127721943092) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941707) (lf 1135032458745348196) (lf 1941707) (lf 1941707))) (node (node (lf 9961593105863866925062) (lf 3441021) (lf 1153035863883120662) (lf 9961593105863866925062)) (node (lf 12148170915) (lf 981884780365135916) (lf 12148170915) (lf 12148170915)) (node (lf 12544182333624451366932) (lf 8412724203990356328502) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1728691) (lf 1022425977131155478) (lf 1728691) (lf 1728691))) (node (node (lf 5972959257) (lf 123154362794030) (lf 990888686051000356) (lf 5972959257)) (node (lf 12416622745) (lf 1144040757645852716) (lf 12416622745) (lf 12416622745)) (node (lf 123709890977997) (lf 9371981919621785370682) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153060609606975708) (lf 999895880944042032) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14966841487) (lf 1144016568389681157) (lf 140752253747248) (lf 14966841487)) (node (lf 112713432342723) (lf 1135026961187029038) (lf 112713432342723) (lf 112713432342723)) (node (lf 8302034753247350751392) (lf 138546787516494) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326231) (lf 6493929530858903093260) (lf 3326231) (lf 3326231)))) (node (node (node (lf 204817) (lf 3359067) (lf 7010555462912068419604) (lf 204817)) (node (lf 3959775267) (lf 1144039658604183652) (lf 3959775267) (lf 3959775267)) (node (lf 8707854107422429315212) (lf 837769591484006454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315693613) (lf 1022421578413490188) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 9060614149) (lf 1153043560733065242) (lf 14026940559)) (node (lf 99517816152213) (lf 1144016568389681196) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610110882003) (lf 7896125300132025040954) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 140752723329050) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270064574753816586) (lf 963869285364187188) (lf 7674674288259443916838) (lf 1270064574753816586)) (node (lf 8389091381) (lf 1026920777309929518) (lf 8389091381) (lf 8389091381)) (node (lf 69825498701911) (lf 1135019264605585484) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881521099734106334) (lf 972881979761164350) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 2617548835) (lf 1144026464598868044) (lf 7674728344649111994430) (lf 2617548835)) (node (lf 127008023060679) (lf 6863008549512073887796) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280612) (lf 126451354222676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 7969786150348663422988) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646745) (lf 3457381) (lf 6493947550754970746902) (lf 1646745)) (node (lf 34637904994319) (lf 1144052852877934716) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434573) (lf 8486421108292781178934) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735119) (lf 1022418280012775438) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 9060384812) (lf 1153018272367902752) (lf 10403111059)) (node (lf 34638307581975) (lf 7516831788) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 1144016568389845050) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249001689) (lf 1022408385884373028) (lf 17249001689) (lf 17249001689))) (node (node (lf 14832378011) (lf 1144013269854748679) (lf 7305739412282139934768) (lf 14832378011)) (node (lf 69823216672815) (lf 112155823800366) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587351) (lf 9298167931624653324364) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 1044959921408114758) (lf 3482023) (lf 3482023))) (node (node (lf 125906229436579) (lf 125351037140999) (lf 1153049060707205182) (lf 125906229436579)) (node (lf 7047159881) (lf 8486340042399976734772) (lf 7047159881) (lf 7047159881)) (node (lf 135805189808295) (lf 1026938370301657174) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473719) (lf 1153002877996924942) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1597575) (lf 3342663) (lf 1153025967741452302) (lf 1597575)) (node (lf 1384489) (lf 1008926172358901850) (lf 8560289158177139441734) (lf 1384489)) (node (lf 14698504387) (lf 1008905279020630068) (lf 14698504387) (lf 14698504387)) (node (lf 893027) (lf 1144034160576168026) (lf 893027) (lf 893027))) (node (node (lf 9887797105876965343236) (lf 3539313) (lf 990893083158052886) (lf 9887797105876965343236)) (node (lf 1450128) (lf 981883680853491756) (lf 1450128) (lf 1450128)) (node (lf 6107603027) (lf 8265105215404137693238) (lf 6107603027) (lf 6107603027)) (node (lf 2023669) (lf 1022425976996937748) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 139647037456428) (lf 1153035864554209312) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 1135026961187029036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844703002698) (lf 9371927876426256826426) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1040507) (lf 1044959919260631078) (lf 1040507) (lf 1040507))) (node (node (lf 14966595735) (lf 102263507550266) (lf 990900781484392496) (lf 14966595735)) (node (lf 13356277955) (lf 7516880942) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490593) (lf 1008926169741606990) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326223) (lf 140752723886174) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1105927) (lf 3375445) (lf 1153049057485979662) (lf 1105927)) (node (lf 12416524453) (lf 123152819290119) (lf 140753059414120) (lf 12416524453)) (node (lf 121509793849485) (lf 9298167918430513791028) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958059) (lf 1144040757645934694) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 3359103) (lf 140752253534230) (lf 2214731791)) (node (lf 12550824099) (lf 1135007169977434156) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 8486529194683838267446) (lf 1761367) (lf 1761367)) (node (lf 8389566549) (lf 1022439171270885398) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 138546786975749) (lf 8560118002699601379364) (lf 12416393367)) (node (lf 3959840795) (lf 837768490630152238) (lf 3959840795) (lf 3959840795)) (node (lf 14832853197) (lf 112155823816780) (lf 14832853197) (lf 14832853197)) (node (lf 14093884496544902529118) (lf 140752723509296) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581619568782) (lf 112155421147141) (lf 990896383974686776) (lf 999903581619568782)) (node (lf 918844288368394372) (lf 123152819290158) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9445746396616225063072) (lf 1026938369496236116) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3277083) (lf 1153006176397639692) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79791760605869320014184452) (lf 3490139) (lf 1153018271562596372) (lf 79791760605869320014184452)) (node (lf 26941055131661) (lf 1135033558256893957) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232238784583) (lf 8264979114614571089974) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980484325) (lf 1022435872064864268) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879587985) (lf 98964972404780) (lf 7231862355198526914592) (lf 11879587985)) (node (lf 828761849185206420) (lf 981896874993221676) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 119311441649815) (lf 8486421110491804434490) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 1022413883174158368) (lf 7986798647) (lf 7986798647))) (node (node (lf 1794203) (lf 1026919677798285319) (lf 7674701309857208188966) (lf 1794203)) (node (lf 1024045) (lf 918836583665713198) (lf 1024045) (lf 1024045)) (node (lf 69825364451407) (lf 8486466156383682871372) (lf 69825364451407) (lf 69825364451407)) (node (lf 9408965512754617893054) (lf 140752723623998) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12013838499) (lf 123154362794062) (lf 1153030369009254462) (lf 12013838499)) (node (lf 1035945575462789254) (lf 8412535051706494795828) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 128108474179749) (lf 139646433362004) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440941) (lf 7010591487311040937996) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1006739467) (lf 3424615) (lf 7969714098252183502870) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 112155286683692) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192781) (lf 100061195911222) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 1022431474152505358) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 119852807585797) (lf 7969822190140798730272) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 119852807913516) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287348821) (lf 1035930175722389562) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248985305) (lf 1022424878559035428) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805747853) (lf 100064618463286) (lf 8560118009296671146032) (lf 10805747853)) (node (lf 17114325175) (lf 112157702848558) (lf 17114325175) (lf 17114325175)) (node (lf 53332690018337) (lf 1035940071998275660) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178761) (lf 120960238510160) (lf 3178761) (lf 3178761))) (node (node (lf 8412526037914533249156) (lf 9060614228) (lf 1153030369411907652) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 918833285265195060) (lf 15638012103) (lf 15638012103)) (node (lf 9076870067985174806694) (lf 9371981935014948159574) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 1153006176531857422) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p35140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x368a9b2c12106394d8e0a5936181be01ea9afc35906ae237a9aec4070e214d6e070807aa6b30d4c5674bf586ba0d4c5fa53578f1a22bc3d74de58aa63792510ca23144201ea9aac7cb0f011e163c2810711221e9a41cc783115220e29a9c24305311f3645487cc94af295c52c807aa6a3035c03d534f829a01ea9a6c55f1b354d2e92b86bf0c421cba99fc7290a6214bc31e933ea6930b0415f8418a4d31c9c375867d0eb121b6391837310d9481e9348856908f22ac4235145a40e174c8a2488b8cda11dc318888b08d54d1e4378832900720244015345880e13ca9a1c7f71103226c440534185120a0a99fc6ab0ebd4cf6250854f0a3d4cee03c82a2a67322d443352cb8b864b2a99bc6d70ce21cfa99ac6410d6614ca999c3cd0bd94cc63018684a65f101403d532d8e56492c1a5924d057e0b0497d47b9915a1ee2957d2af00bd492e395864504b2096c925488b911622d4416532b89421342994c66b0e7d22364468630a64f1bb43ab52f98e561adc15f82c125f214d23bac77511654c9623b8688a5bf1c84208865925bd4c8e0ae9316a643230442b47458e3e1d120b8c72b04b605c41a5531f8cee1d1293dc72b24f520ae934882a90db1b6c3a147798ef221b298ec66b0db61cfa962c72b05764b1298dc4ff09a14c662a48454a62f1cac15d8379068d0a7e395837d0ebd0a6e14f807105354c56395816f25d91df637a8121064113e642b877d11261a22279c4f90d5613ca3a0c6790e3e1b6c1bb8740a6271c7c39792b726231c7c36b86710e8117c62e185f0a61f08ec11a85e2a61b496c39f48898efa2224318530b8ada16f2984c6310502222c45a87e8a60f18c445888c111114c162e585cf042d217e3bc885ea6071cac39d53018cb222fe2af871f25fe1cbc458877d10ae22fc93a52ff8abe104c33b871f0d1e1a4c39f84950a3d4bf645a8858a5f7108497cc41f0059106620e841900594bde39f8495892a216297ac651117e1df444992f385261a12978d2d111894bbe2e685cf00594bb625385730a694bae36c85610e7d4ba645c88279136209a973c16702d600b2972c68525c722cc45a88948edb1db43cb80b0a5c3494c44952df91861dd442c88bf0efa22c439786930a3d4b7633592db8e3e1d0296cc2930d114b5e2e486cf0cbe178a96ac6f502420c6a95bd2b7117d1fbe35b84fa8ef71dec3f747778e3e1dda969c38f05f11fae3f592d1915621fa967c25305014b36125828b0501496692c8630a5970f342f852c981b60a823bbc24b06de1dda963c74725660a023f6c63110ba226c44647778e8e231c3bb87ed05120a02962c37906894b0e311862f0d1209c423752c1893a133a95fc4a70dea15cc09084fa8e7f1c7c39f52bd90ae230441052bb84a60a3c14052b990ae4ade46088b0a56b226c3f652b38fda226c46352b181de043a10ac04d04294abe4488784a55b0e7c1ed52ab807608d40ed81fe85d30c1c19c42df85be1a9c17452a98f464a9e45787c2a54b129c29740f381ea03cc35c4003800600140aa52a3856a0d12950c2b306354a7e1fd849289bb135c26e86b8a53b4a74872823321e94a761178231220903f607e852b096113a62f983ff09d14a6e0ed81fca2231b34171510fa21e44441f6911ca21f0fd41f8910ea5330fe41fd844e89d301342745297809a08e403d44e9843200ac1ee44e389d2138c35c529587f6125a896c04f07fe01ea827d12d0d02447a825d04f0ea2412a949d0f30ea243da948c5cb0e4e1bac35c528f86724a3636682e6a51705fc17347cb915e1f2a944c235009a076c10c4001801a000c000805f079e1dfc40bc8ad102d4a1e0e8856f0b714a16392865f0d9e1cd2941c06f0a314a0641486310ef2223a93fc49d09fe133a93bc16902da00b23fec8c10ff91ffe38f82ad0db60d0c3ff8740a4e749bc2c252699182219224ac7751185123e2478073092949269248534a4c711d42c452518b821b1432b92689c2f048427a4db3856a0b9a624c857093e0ebc3be883f09692cce599835f1c7a49dc3be88651c7e49cc6248e170a82057c39292510ae637ec6d985411bae13fc2c2847524da35fa928c5310a5e106c2538d7f1b66375c6fd8475198f13fc2c24c4996660d7c71e8e3f0e3e154c624925110b21dd44618cc706c6498c3a24cc7a4a221643ba88c30e4a331c1a88d32a4fb17242f0527b868e0d2435386390e7549e63d888a90f35331e38f8cc724f149de71f88bf24e649da93cc15d068d49de71f871f24c61d141b78bcca4eb1c7c33b84130e7e1a5c28f52738ab236ca936c7250cc6106c39d86a50a65494638f85411c2e154c928926c900f1dec403527188061c42937d25310c949b62a085491c2e35fc208851e98933124599526b877600b23ffc8c3116a1ffa934c1eb0bb9499e23a8584a4cb1c7c42b88590efa1dd445888c30e5e187439f52638cf22f32930c797115a20d292fc71f0e86230c3ba88590822197492e869b0a3d497638f867904961d0492dc6311186496645a888aa4af1c8424f851ea4ab0e7c1fc86cb0785494e46088bea4a3127c6eb4cc78576331c36d874306ee2f32624c35106b60d7c6998c491c7a1cac15a86d10e7618e40ae834aa49f1de4464524d8a661adc1a5524b8a66492625684af0059491e377875ea48b155420683cd08d5490e03780750545) (ReplayFast.packedGroup 6 0x4e72445c40d111522be33d92c2915b1c7c96348ab8e3a4d2a454c729249117862e485e0914f1b7499947778cf21dda450c72b2499226e2af92748fff0dcc3ff48998ce64912448c6f51c2d223e35593ba911b010c9c148878b864e5243dc24326c121d638f93aa90e71c8499e42e9827e0ba226bc66f259903f626b80fc8bab17042ea4105806204122f6c5c30bd907ce01981f283df00cc0f741f1806607c20f6c03303d90ece01a83b2876300d41d843b5806a0ed2050c02f0141028e01780a2813b00bc04e409f805e027a052c02f014904660218118822f010c08b411b8086046a08ac043022904260188108815f010405740b3808202ca058c041016102de02080b6816b010405a420f808a083a0fac03303e908460228210820f00c408343d1808e0f421e9c04707a50f3e02383ce87ab011c1ea47438e3e1d0a2f7c5c30bdd208e45a882290df22d4439478791821e1a41dc8c110f51fc646087f0802722440094811912220423ecc8910fb11f3e44887ce8f2322443c8479d91221e7240ec8911075206e448881c8ee322a43b847d791521f5a3d8c8a90f611e9645487a4901322a440d47f990121fe23f2c8090fc90e76437839c909721bc425484590de2112414c86f1051218e44d888c90c3226c44c48419156210240ac8ab10e92016402881490ab201442a483d900a20f240fc805103d203e43188868fb7218c3ed47d190c61f423b7c8af0edd202e457880e8f7722bc3dd476b915a1daa3c4c8ad10c11a76453869c8f0f228434e4631911e18c21cec80b0739017e3c4805e8f031e1c02f477f8f02017a3b9c77f00bd004e3b980128ee31dc4009476f8ede004a42cc8c3116a2164293531f8e3e4c7a1a1c72306851cbe38e872e8e8f1c7c3a345238e42148a293c7210a4d147e390851e8a431c8429045258e4214922ebc5c10bad176e2e085da8bb317042ec45dd8b821772993c727264d4f8611a8214a61f172498752b180724ac2956c04f25594bae33b92eaa5db1ca497652a58e524a92951c72b25454a6e11a929a89d308ec2744217809a085a10cc04d04310876026821c87bb013c1ee43e1809e0f821edc04f07b50f6602783d887bf013c1ef475b8e4e1d6a3acc7270eb11d76393875c8eaf1c9c3ab475f8e4e1d7a923c727248d086e026821a83fb00ec0fe45318e5214c2297c7290a5d0d36395834c8a6b1ca429a452d8e5214b2299c7290a6549b629e926c8e6f1c9439b43a78b9a0e9a05cc049017117fe2e585fe8247012c09140ab806e02aa087c039021d178e2e485e28bcb17242f245fd8b9617f22fdc5cb0bf517e62e585f883f700ec0fd42038076080a0ffc03b03fd080601d8200878300f41e043bf807a0efa1e2c03d07890f0e01e83c2878f00f41e343458e560d121a3c72b068d0d26395834886971cac1a545e78b92179a39dc7250e751ce639287388e6b1c9439a47338e4a1cca9e6c71d27994f2e38e93caa0cf00ec83353358e524cd2982c04d2609495601e92549f9f09a41328fce8ed71dac00953df80be04143d18780a7bb46041799098a7b74f6c1478293151d4f6e5e8828916714f661ee85cd07461ae29ebc6b901fe4f4a9eac64304b6096435c84ab895212ac01653d38c864f4a9c4c133006a4e229e9c641012e4bba9e8c319036a0c72927c1910316023c0554833a49e20ca9e7c6a30d521c429e6c7210e4634729dfc6cb0b92178c389823f277d4f2e390871f1c414f2602784f2a78f17042e18e32a78b103423a846ea3ab47541ca912aa7871b5c36c8dfc9c2f15b470b523ba03e09d48b2506b866641aa8a3d23b228e174c90445e18d9649c42f0471b8ab2154c6d147198e321a7c38d538d8a2a4e329e0c141027e1c529dfc7110e26053419c506b866201ea833c065003a07fa7fad06b1fea118483353bd8096013419053398b8619d436f93bc91674ce445953bd841a17ba9ddc6a509b21c529dcc7eb05011f8644d87e0a76f104c92b53b5807200ec9d753b386be237a9d8c039007625d49d7c6cd1b654eb61ad88daa75712842ae85209063226c41853a98aba1cfa9c4c4b327114e9e16186b8a7471b349d153a5a6864e929cdc28927354e96153832505f14e8e01c803b05664e8a3f3c8c10fcd4e8e19782e4a743088478f5385a70a017a9cfc35b122d4e7602f938501494e6e125828090af215c46088650b094e6695e842ea72f1b9c287871090ff21fc455882e90ef226c43b476d80821db29cac6710bd91e0e454878300bd1f2641e81cb100a1f2241cc48b1072017a9aac05f26aa07b29c9c875115622da9c8c13f00f54dd69ba850aa71f21343d6c8ad0f594e3628b807aa717220442e536182924d82451c8b511461a723c2c78500bd4dce0e593730f614e269c48107109e1e8e45787a2a7130fbc286538780be02749c2d3670f014e0e0748116a7034e042a785510aa636729c0d3811b5e156c6f953818aba157c6ca537f9b3e15846f152a79bd615546d24d938aae15646c9478da54e1e329b4c36926d14df636b86df19a11fd645587f4a6f70d3c62953798d8a229645588a50d3921464548850a6ef1f043cbc8ad0f2d4dd6428937391521f129b8c36906da319a9b7d36f15aa0d6c5fd536f86a20d3c554536d9a7a4dae1a88b3ca6d30d9c5ea5367915e1e329a6d3670aba4d329b3cde90ac2)) (q (ReplayFast.packedGroup 6 0x4b94149828f0726447ca52c47915014f769728293052e0a3c376857b091e108ca5293dd092e035c06e8fcba00a3f2c03f80a10f161e5c057551b80f201c424b54a587264b929eec40907f6101c27886a50e214b96376875b097e50e42bd92e5091e4cec21191b92a3646cc203849700e202ec07080d701ba43dc80c8fdd038e01fc04f878f0f161ec43cb80b1015e11a48d183db09be00ac84c821727ba046a972c29b25c91db6042876ca5cb50e4a8f93270cce1bb43ad91ad21ee11e4242847f090646dc0c188ef9fba46dc0c0905f0c0a049c0ce90988c0b46dc302818102ee417c867835b01d60204a5281048c0b2bd44778ad9116a15243028af915da1afc32692e4aa3f0a6c8dc8581235954761f58782a7bb0a3c2bd848f08464cec8aa8045040e546c8d98407092e02ec07080d701ba43dc80c8fdd038e01fc017809f236e1e3c220878323360fc41f291bb2346137c38793dcaa3715ec27e857f21ee03840ce849707f613ca99dc0e32676125a3f7c2b329e51df637a81210fde1df2223c6d10e7510ee21d84470c8d0c7e1158033008604ac9574317863e1ab418b5519826603a42638118aa2f091414e54eb81a253aaa8ac1df03fd544e082800901395446330830d8d96178a181c30d06061ae23c9c7d10f25543e3e6878f013954362ef83c2aa1703ac0835509aa060282a83c7a3020d541607481070f421eb444647a98fa21ea2a7fc07f29fd540e9b38798a94b529404f54b5820a52d408b54ff816253fc3cc550181da055c08b87b10f7953fe9b3809ea9fb020404e81570f721e2aa7dc6b50d520c72a7cc23d03fd4b96972872ea9ef0b8c17394f5847e07f2a79c6e9063153c609494d701da53be3cd87b1022d4cbe01e932e97f72fec1a88aa8a9db0d6c1a78ad4a9d7023405554e99a1a0d4c6fe54e789621ae2a71d4e329cb0d4ca6054e39a2253861af8ac8a9bf155c2ae8e06a9bb187496d54db81da0452a6cc0c1017e43b2a6bc0850161535606680c32001534e1f983ed23254146018803500664142a68c3f31f11533e12194c2a99b3dc478c85eb1f25532e06d93528c1f1e04407860ea99346bc2c191a6910f1b5c98892f1110d531e0eb81eca98b3aa41688f0a9bcb37e46f28deca987035414c54c186a22c52a5fc35f06a60d7454a54bd80e60a62a5dc74524de1622a5cc49d097152de08294b58f461ebaa59c6d1056a1cd4a58c639069552be1539464a95b11d46b054ab845a4abaa4bc2bb06f65254a4b54a9868e0d24356863f0eb1529e15d837b068d51fe32a947ea94b1e443d354a3882210daa50cc3d1c4607ac593549f8d921c421a2d3d5068952163749484a93b0c9415382faa9170cbca45549b919222ec3a287430c3a1a3c397549999e611d467054978dde0dec3ac54958c7e0d32a49c2bb0d71524627e9432a90b1b34a4248ad8cf222b2a47c1eb0d8a175aa46c6790e89522e1599110a9131b4439a54878d921c5215ec2bd042d52161978714a9070acc19782e0a8d31964a345481893e1482a3fc3af0bb951f66058475182d51ee15a93d52545515e9ea834a8ebb1d6c3ae86ad28ad51e6369927ca8ef38e4a17c6cb285d51d6315851ea8e71b8c3ad5471811a00b2a37c6e50bfd37ee36f86e11bf551b615a834aa8d7083414054698cb62b9aa33c6df041a4ce49a1d34305f151962e186df1149518e15a83469c2f19ec70b54618c0217eaa2fc41308223522a2ec61f0e5d516e1069164a637127498d54598472086aa2bc63f068951560378498a8a70ad417154518d7e4eec95c88c0a89f0594996544d893a12d2a25c6d909fe1d0c9378586a893106c29f8532a88f0ad435c544590be23243a1544391861dd439754418ca61af4397543f8a921ceaa1ec49f28694cce20d9332a85f1b94a1754378d7e1b6427f94370b0d50ee1d083bea8731bac33e8756a4cb499428f86210c4e1cbc95b873ea86b1afc45592650a3e230ca1a543790ce21943ba92530e5e187439f54358c4e1cfaa19c6010e2150c630083c90bf150be308930ea853217c290530f8bf217f4319930f28520852a16c1df03f550ae42288baa853076c2f15427873e0f629c1d3bb08ea4e0c45d54258caa13fc361849d28470ebc25a842f2843209c42153ef8dd6184ca0f87108a87150c9f7541f8cfa1bac1fe840b0bf150762a38732a83708ec10a5419828a0ce2a0bd2fd0a3d50562a385b4a8271c443668338a8231afc9dd540f8cbe1b3c39945e18c2e17821dec661077a49f2a06c8a311854fce32f93f2a8170ebc9ff52cd8d924b342058714a8131b249b05407848e186aa02c63f0691500e1218338a803133c423885aa48b195492253ffa4ea23029fec8c325fa23029fdd0ab098e47b2455d2fd0eea22aa9fcc3af09fe127436184b48edf1dbc3cc53f781d204649fac7ad0ee54fce367927ca7e3151c39b53ef8cc61cca9f6c6370e654fae3718756a7d3104443953e788ea4842903d2070b0d4f962ea93e3896a211443c53bb8cb21cba9d5c6630a7a1cca44cc47511314d2e32c934b273b4ae43975395906221729c1c7790b094d8633185490e654d2e250933d8822147a999c5370a594b363648712a58f091430d52c38826147a93ac4b5249b210442d5249894e14b2922c3af0ba920be4178847099d385e12588629183104492b48b5805e) (q (ReplayFast.packedGroup 6 0xe2480d5597808a566480744ef808e40ac7458e892b3e139cacb804720560114ac9900e89cf139c27786b8ab3f0114807959f008e40ac18781e12b260862acfc237047240641ca901aab3b1f0c3d18104ab2f011480780472056566427495972b3704fc38c5599862a0c2c38a5597824613a401387192b2b08e410c55938be617dc38852b182764ac2ac8c1db03f5563e0ff92ab048217eaa0dc5ff283617e2ac6c5e7048249f2ac5c47f08f22dd2ac4c6f90e021ae2996c1650a7e4cb2ac3c41b0a6e14c2ac2c16f2b060d3297cc6b725f1560e322825904b622a2ac0c14f2aff1284293557d86f6491a2eac3af0ba950d624f855f286955ee36d92daaaf3106c2965577847e080aabac02703fd55ce36c84a124c955c6293885f11924baaab7c4a12ad5229e2e188a68a571adc294852b24960d32ab6d2b90a4955ae39792b9258555a642b92c2a7571b243b093aaaacf43b4884838921f94be629a842125f14ea636c93a8aacb1ba4a4955638c021a0aab0d31502de19141a654938e56524aaafc565254955761b692daaab7180c33492f2a667159499952f38ca24bcaaacc8630d39555ea1d83bf073e13c2aaac87710b917562ea842f2aa720a443c5271878e101493855518ace1d5aaa7c405078d55363088716aa970f349758561118e20c423555498e4e1bbcaa3c2b30d715516335864f08fe1a0aaa1c1db042921be4378894aa83494c96d553f8572042c17152a18dd20cbc950553da5c21cfaa9dc1470a3151ee395947aaa731afc3975537966638a2a9ad339041a220c3fc82fcaa670dfc091552d81f203ec37dc7030df61ae2a92c27d041d5486091951b81f603e435c546f903e1e7a91cd2390ee51166319863d08a51146a37861a889b116431b8450887f113421f86468f9303343e48486a7bb0afc12c834aa5cb0f941cd810727ba0ec291cc7ad0229475616c810ea2571b4c2f34fcb903e1eda5c3c67d0ebd18161b7836706d631a22c5c58b0c0a44ac7e592e5237247541c691f50dc60dfca099231170e160c91c52e59f96448e03c94bc9f97162c302912b25ca15ec7e5933b072646e27e5d12b0af648c42c19239170e54248dc4fbf876220143ca4b87aa421c3c8ea46058b164b94a1c8605051e3efca8d8fcb223e11e42be91230af60f7c5c39117099614640a090829f97546c7df860505260a5c147858b0af6125c24780d701ba108c7e5551b872618127dfc6050b163efc1c9911f209e15f42059122a8271024203807900ee504a7dfc409080e01e403b86e30eb60dfca0987188c0b162c30284791f7e181497294390af60f7ca8d849701c6035c8d184692031546e302847929c70a6c8d646058b164b942bd8605084611fc7df94e3223e46b42bf92292a13490c28c54e38af6123a7dfc07300f20a8487b91ad0afe101c8d946058b164b942bd86051f7e16042bf94e32a1201cc03c8407054246b2a84c51900ea01bc15091b7235a111424c54e3853646ca86bc0dd092d3efe14d90f69f770a847d9c07900ea1462302c58b0af618140e4848521ee4cec88f460585361812477c115001e083a302c58b0af63f7487b85810afe46b48d9840729fe406406b84968b174b9430286e30eb6162c06f80d3287201cc1ef8fb308fe11e406c80bb032e23bc86b91b91fe20a4c81e80852a12535a477c6e30eb6067497286050b16037c069943900e60f7c7d9848308fe11e406c80bb00de1d5c3338fbb051e23ba7ddc57b0a32538a7d9d231206246b490a828f08d22e1c265819d216d162e37187570cce18f43ad860525ca15eca8d84fd0296065c0ce81a12a4a3eec818858b0a622e2414791b7054201e428c458ba1aa021485b81c5030606042c58feb20da21ac09388611f6615542a895009f6702f40588fb30f32193c9b38689052602727ddd52508f2121423f952d030606047d98ff71ffe3ea47fe80eb024e020404f878f0f161e943dc95309f673ecca7f8fbe9f67535c042879b0f321e949b387bb013e3eec7d980ed024e54c6082952f869e0552a96c53117120a3ca94c29b236d549691890d7207a11e4242847f29ae02143cc9367013e3fc40c1923caa371814972952b2a3654941479528aa570a8412182450e31549630286e30eae18f43ad92e52a360a3c5c481972a4a14d2a94d231247211e45c384ff1709549e1ff83deaa4b50e435584ad0eb60f840d0819d2a4a538c91490b7242a40c42628469170d538e23c857d170e538c90c5525a46248e491090c108f2131c5c355238c6618f422a551ba37246cc2be91aca9c7132c85c53dd900a1eaa9a2d1b70302417a302c60528e5365e8c78383230118162bd80e1092e101c1fd84092a364b94a1c837d032e06840ce837f2676086c6cb828f0c0a4faa5c4d3450a9e15545c45345974a15445c34d97a376468c8d99019237245542f584c108d2365a302c57b091e038424b8401267618f4319840707f60f8c30284450e7214c49ee9345052646da302c6670c7a18cc21184570a9214fc30293dda472430491084c729c518169a28293234646cc80c90991fba04b423480bd0c094d16542854f150d4b962bd86ed0eb64f7497280e1033a125c1fd9344a5cb4f749728293051e4c9c31e86ed0eb6548c9188a810aa22a1c0cb92ecaa474b94a52c293051e5292a90d2312a3f1a0492053dda7ba) (ReplayFast.packedGroup 6 0x1ffe12987fea06740cc9138461242d49262b99248ace315d43ad566f82ae1ee43d0566d832e0694298430987da0e6c22f8308acd74d9cb1d5669888602aab33c7810c15599603f80bd013d598e33085e2acc3075c107565f806a0fb495754f1810a02fc09494f12a021544b1c565d87fa01eab10c0852c41596e040802f019a04a402187730efe1ee49b3815506a25792b2cc6fd0e0e03ca3c6c78d013d595e95788530a155956211809eaca74abcb28c7c70395593e37f86f72a35593621183beac973f2c1e95279a4f20452b0ec14b2c3959262849507109d5676ace81caac8f10141e1564587fe0f72b21c39f07f20efab20c443092158fe2018518ac7b0324215809eac77020404f563982524dcc08b5637848e01eab1ac30b2c6708e419c563180fe02f4058562f87fa0f62184c4cb079d0bfe18482ff0d7158b6377875aaa3b011ca8e44dd8d9a0ad426e4017802e006c03d42db802a006403d42d385b60b4c35c5513a6ce544a745c4071d1558ae22583beac531b9c37283dc85bb043c16a82dd0d71542e097950a812702440498646ac4f1194058550d880a5432b12c27d015d588e11a9590ac431184058478580621e12b0fc39b0bd60f42b0ec03701b201eab0dc4070b5a1262b0cc3a107891e4e26381168147028c3c994c6ac2f03ac1678104ac2b099c0505613806604b402183f72955584609480ed26e60452b07c3df07c201cc01280b8a50701cc941560d8442075c0f85505824e5412954c1cb2552041aa13c3f9284d582e01180b8ac13021405756078a8206327efc391070e3f7ab02c39107263c8ab01cf590b063d52b00c09525dd57fe05f94f0abfb3b442c18eceabf70cbc4fb55a980960134a7d4a598b9217341e2806700c2281c4eb8a6f14b2291c24c95a8aad3127cab455dd809603dc77dc15b25dd3a66aee8efb05a23a62afcc0bf1cfd57de3408eeaabeb3a440998eecabe710ac06480a4abe30b340988104abdf049c0748114823b1aa435a8321277a04749e955ed8f1e071c3c155db90c221729d0d5db27423c2aaf5c2d1298d57a609b812f1d45579e1858218abcb0314af1c081013953e62e485cf29f1578606780c11cfd577e1688c20abbb0b341658e92abb708b41138ef6a6ab075c9aa55d9818a033472e55d78f061dfc3c795138f46544aaeac44b0789574e16c89f6aba33e242c18f92ab9f01140208e72ab9b023405c4a39808a28e478f55a387fa568a778d5cb1dda3bc42be8eeaab97572c7be857f1f0d572e2c185811f2157263d98116ab8f03ac9c455c59f02570e3408f34ab833a6c2598f50ab7f02f4957450d90a61432adec0c5010202743c6c78d039527de2e485cf13ed56ee7a38f4508563952adcc5d31dcd56de0948116ab6b011c0218eb6ab671aa435985cb0b9a0f6c27b55b19dde56be7c085831f1d56b63178524ab5717242e7824103fd4f9632a83af27c956a623f83af1ec5569e7b684b31f2956962e485cd0785234e2e485cb280e4b1c4694781901e1e02ad1c5cb0b9a136c1ee53a58dbe0dac99c820d274956869b3809cab3f3e547c685831de9566e2208401078156663018fa0a4ab1aa435a85cb0b9e4952acbc5c90b9637546ef86031bb5563e2e485cb00ce019430d4a3f83360c6a51cc5c90b9628cc51c8603147d4dfe06e8490a6bb1aa435a85cb0b9e01d40a69255842e0c727a7c6a90d4610249ae416d87fa1c420b4c16d02d24bba4fbc23f03fd255639e938126fd234e77a8f4f072a3cfa382cf751f22131c75f45f5846e085a277c247067113ae2e485cb00ee01d430d44e98d9e1cea1ebc55d0aa63422187cd070aae345202ac04300aa3ff2084c14109be048a02ac30f0d9a011480780550616406c187804720564ac47fb8109206a49543658703204e4aac277903e82134ac47fb8045201e0154185901b061e0f5c2598109204d0f5e022900f12aa0b3c80386cb25550426187804724aa40aa02ac30f008e40ac02a9255204d01564fb8ff707ae011c81584e909be40d4275903d097e0c3c022900f0966234c02a8955021217d42e892ab200e174c167903f0e0a406a084c04b0afe15f48029031027a038403d9297046a406c167900680ab12cc81e84bf000e00140288055058a04243d387ab102221541d88507084615ec2bf857d200a40c4745c0e1092127de187895f8d9a4ac22fbc39f07850f5e023902b09d2137c81a84eb207a12fc1878045201e0f5c1ff83fb07f24a2481f9031204e401c2be85d30bea12cc7fb90392562060436985bd146517d6003805100aa141c1da881110a513a61878045201e011c81584e9207e17dc81a895f00ee01e4091802701de17d410c495f8bee40d4023902b008a403c274903f12be566c091495f861e011c8158029004e03bc1ee85f59fee011c8158045201e17d434f86cd24aa1b2cac79027200e12cc2e989f68bef011c8158045201e13a481f830f0282048c07786cd24aa1c1c3658ff7204e406c95584efa00e0b3c2e9895e861f0114807804720563a2c74484ef0282137c1fe830f024600a4a8d85f707b90c3e0258315061e0c2c38985f327b113be2779005008a403c023902b2b2e564c022900f008e40ac7458e892b3200a401380f90432139c03c83dcab3304f4022900f008e40ac7458e890246139c0ce81e1203e086411b82392032)))) (q (q (ReplayFast.packedGroup 6 0x4dde9bb81ca8f1b0204062878cae3b0e241ca910aae37198493e5719a96e0452b8bc0eb02095676075812f2b3955f6018803509755256152834c86f70aec1bd94952af95c563699456ae27170c36e8786ae2319b434247eb8b861faa9d3c02900564e9ab87c471085d5c2e23b967ea6d712eca5181010132061a194c7670eca0ca49b5970aae1b0ebc36185c10822193c43b882710c6491433f842ea9071b34a41570b8ece34f2b84c10109715c1e1c590f0aaa722044534789aaa6528a2b1c7890ac55c160af85690a5d5c0e25386b8ae0319cc44456ff8ada04840de46f38de617f2b42c6632d095bf62b4815f2b0d5bee2b496a68fd71b7445245ef85021fac2f75461a56a21841408685040a5182b7cc67d0dd617eab7bc0f1021d5bd620183beade7104c292512b884e1a222f1d12b0bc610141df56f18c9e192c6bd56ef86a22c7ab76c35115d15bae06d80aaadd3197443143298eca0ca2b73cccd051e2d6a992c66d26495b9629d96e2ab07560c97c834aadc714bc29886b70c8a0d2a37cc6d30df15b861a6863f0c8a1d7c3558534ad932184344541ba2f60e448784a738d860ebc53993b9893e104429250f9a2ea0e4c87c52998f0e21c2539d5550bb90ca63b393b918a61b3494c8b3d1c860ca471d864b0d86170453b8a7317aa19bc12596b70a8a4f2c7108d89093e0ebc20888631112210c43884bb0bba04040f28db2a7731d9c1ad8b3ca5330ca43b38e432d920a6c59e835b18a61b3415a829317aa092c94c832f05c24a6c1bc87eea5332f5453b8a730d9a0ad471d8cd1277239042e586e5288e5b840ae93dd0696515c31c863f0c8a506c94c83a307b15b8671d8d892c32599ab66c6330c7a113ab60c4030785599e1d79194a42f485c1a5526b8cde1a12194d6c92d9e390c14d8328a1c318443eec6e50bf51be6330927d24d6178a195c1f700590ca659e82930ca21b2c53b8a7314e229d42e485d12d6e05740e893cb1c424c5c668835b18a60ad41a58bd5049219bcb6686390b22168c2d385451b12104437c96e106460ca419582e10fba07949f0826d0722026c8778edd21da43841f996c1041a599a37cc15d056a0d2c12d93170e56061405594eb05c601bc0dd86f92a36515c09156e18d96061cb70870b05b2178ab70cd8922f211dc6dd56cd831643c41c8835b22f6314c38582d505b20d2c31c830c913f5634b6683be8fcb017c41e84868fbb19bc3ee87e50fce227c26b92f3041a180472086e50e2d5b5e2f185e507f20e7c33083beada35b5cb688b3aad931d94b6456df8a8e1ceab64c7672d915b760a3810eadb708e410b56d98c7a14d2a47c6031c8121be32586032ab621bca4756d785260a245e956d5893e1492b69c04b009207021d2c3a509615b461478a90ad9f151c27456cdab1a01e420296cb83f6178ab64d3232d895b1eac192f906995b16668836b17a949ae0fb926aab1b179cac681faad870db4abd5417a75212842ae941711855b0697996bf9112224a3fbc253055a083417cc2f905024ad43fb56bd8c021a129dcc675051e4ee22ebc6530d7a175a97dc41b0a610ae635b82b925f614d2b3ec66f2cf949deb5d92770a5e14c4257842100595aee256841f0a595aae01583a32d555ace085818aa77308349dc96b2ad73143c2538890a6630a3c99856b78a76513a999c4a726655ad615d834aad67180c99c54578e56515a1a2c72b0689496e38f925aa8871934a21564982665922051c22101450b760a282dca55304bc954544b8aae512a9eac72b27a94f6602793d89117193c445544d8d7e5132b3ec64d2cf9137639584dca9e303b4a78563981da58e2b2dc0ed2cb50f5e09481ca861f0f5c187554b8cee552aa9ac6df2a694ffe24f93fea8171b0ca0556ab8cfa5aaaabdc66b2af513660a084d8ad2700ecb49569188025a429adc04b26b5585e0989616ac43030cb105615818e5852b13c0c32c4d587e1f8961e8f2704b43c955eb844257aab58c1292b7953fe05e94fe873b17141ce44e182821382b4bc3ff2d2d07fe12081feac57100cb154e8b8b5e3a2aa63c221298d4d760a0935ca3ab05148ea47ef865e1fba453c673114d5abe11e81fca9b3030ca6c54d5819e5352a34c64d28d12236093888c81fb0e8407e45438ece150a02ac04100a917de1fc85f6ab9b0344ae656ad880656925c3c6eb170d4f860ed93e0a55b0fe4956529b80764a6ab55c6eb2835496e2e1925b2621510ea21957aad1b0ae4b4656a9839e073403d56a7883614fc29856a58abe148ab51c4950e8d4d3e121934e89c3138409156a1a7ba08523f9c8a30fe60be226cc30b09b2048ab31c3bf2cc60f0ab4fc3fb07bd5a7637885fcad37010c0968782a8f307eca3c81fc83df089c2e981d703dd5a6637285f88167003405956978be60f6ab4ac50f09e507fe2ef81fead274a6cb1186d307794986b139261090d5a4601e80dd088601ec00f83c0ad1f1b9c27d566981ba59a2b46c2b700595a2e071829cad13035c24856878cb21044217535b827a4d6aa23c72b288d5a162a48446ad07058cb40c16125dd59fe206842eacfb0a3c34245438d92150ab3dc5cd0b961acc35484f12cf30fec1ed5279a9ae03b493c56778f2e1eb40588009022959d63378282ace70de4a3155858b8619a444444e98cbe13a290bc6390e7514ae35b852b2b09) (ReplayFast.packedGroup 6 0xeec22746d3af765dea195c6d306555f6e24f861e84db092c145826c8de31bc49875715afb61ccaaa0c2b52e29537600d97de8c3f537430f86252a821cbabbbc3490c7e5ddabf0c64d0e5d5f7e031810ea87f198ca1f512b8c9e0a2c895826cafbb19ac33b8daaa61f49f4b21930eafb71a9429657d9881a1a0ca18846aafaf4eec95b92eaafab04fc09156e98cd6510aad6c2532f914926ad6834290db21b4a3a88c50c4a229229ec41b0a7a4922ab0c40d2dd14be60b7857325f25582a6ec71d1146229446188b729b95f4e43a97d1892a4ea2a3dc6d128f55f3e33593a8a8eb1c8439f88c528ea230abe6d29b06395e8633197a0af97229442d851ea49b12e4926851eaf9319ec2068888ae5f104cb9757c783ca09b2abcc53f2af15376a6e872eaf8b57340df57018b865c022f8c6710be15f0e3258862af8335dc6d684771c5d5ee6bdc8c04af7f1bd425381210ae613d2952c15f25495ef605f81caaf7718f4bda57b9987a11dc60952a58ae64a92195c5e306555ede125828928d55ed625385710a694c560b2946d0c8a4c52bd9c1650a820d2c3228532af6315cc253872909ea069c15c92ecaf5f1e3cb1e57ad86de5e6292dc67124b55eae9fe8742af531bc4a2b53098b8619d41069308a5ef4bdc46057a7875e30e2bd2c85f11815e8e5448b2705122efabd0c53d0e7551d645292fd28e95e7e32892d8af3b1574a1e579b8aba511443a57998cf24b6aaa0d54111615e5e24a92c2af0f5e1c694836f16d15e560e081bd012a02e2bc9d793187e0d6c594579386ba0d7c550567382ba59ca202c4052b495e46227817d08a55e3e1ff84f2af1b13d427984a907b55e2e89491d1072a46dabc4d5cd03755e1e1b4836717855e1611b8298af07170c2099700af030d44594577f8aea5dc2bbec5770eb5492e0b2924aaef715c4993577986fe1bbc3ac56e18aea0df40b796e0aeef1bb42bb829eaeeb15d4bb9c15f2d4d5dc61bf924695130a4c1478a88ad9311e433696c8aedf06e43a881baa40f15449039756ae3303a40939718a7eb4fd408b576d85ea2292bb5d20729015da608884d0aecf11e4a7f57658cfa17e2bb1c28f24d55d8620183c6a5034a04b3f575f90c221aabaec6cf0cbe179abacc28f2eb15d6e23a855110ae2302bacc66f0d11178e01e803b0bcd07de2e481f686570cac2f144ab86fa5d4a0fbd447056a12a4a2b85e302c607dc25557578aa24edaa05c49f28155d561bf81210aee0702b5ac28f0cde13e2b40c145021d4d9637a936482d71aa415d83792d6a05ac9de9680aea70574a3142b985725d4632086b8adf70fdcb2b432982de5bea001c0030eca5d34194574f86a634eaba6c35f16755d2e37386cd056a4f54a3642b9856e0ae2001c00306a60ca2ba2d68d0d711fae35f871d093a1faab9ac6012e8d000e19487652e6a000c2b4864d0d7e14ec0af85310a5e561c31b86a519ca33dc33684770e5e22e441388612cfe1a0c1d483af0c025d12ba4c111040a0c82001d7350eca000c68f5745a4fa34c2b79c6012e89000e19486bf0c9a1cbc45893212e6a000c1b187652e925bcc0a781d12dfe344cb998cf6ade75bcc67b5749ae6a000c3b2860516e55cd6b9a8002ae8f1ba4366832f0e2d5d161918716ae875c1c8bd57418ba60ecab9ac36306521d940ae9734ae7f145c2878122ae7b32d41b58bb8ae6b518cb9f571f8d965632001c76500060ca492bc35f15ad000e001859106521d9492b816506be5cfcb9e93b5123e492a92bd71f0006153419487650af65cd492b9260ae7b51b4b9f571f80061534194864d0eca1afc39788b1264223042b485378c9a1cbc45c886116420a4c9928da480070ca43b286bf00065cf468f864d0e5e22e4430974119ca14dcb8f574195ae0a4c9928cf6ae7b000c19487652e7a5cfe1ae835f15555cf69da835f2e6a247cb5b573987ea121ab84c3ef2cad4dae5988603166d000e1948765000649861af8a9080070ca43b2857b00061afc326872f11724ad4147866f10c21a24b3e8601116e210424f88b126425c249b59260a4af1afc326872f11724ad44589321051e19bc430967d0d1249841fa93b724ae18bc14188358186121c3b6c76d106949861fa849f29021494b79862f082e0a0c0619260ae131afc326872f11722184b3e8601116e210424f88b126424ee49b5c6e90d7e0d749b58bfd0d9a0cbca4597090e2d4dae0a7931680070ca432686bf0e5e22e4430828f0cde1a2445b88410eca000c9b585452e6f0d7c575536b88e21afc1af8ad7093e0574b9b40038652193435f872f11722184147866f0d1211c4b3e8601116e210445893210eca15ec23b84812e72168c2d586bf0e5e22c499093b90822127c38e835d06be000c56b48bd875e4daa001c14f116e210445c92b5117a000c56048bd917a201c45c839706465cec1a5829b04923b74431573b8d4e1ab438b4003ab3a12e425d813703961f043e387970f72535c0018285040e597ab9cd3b9029e0ca435f849f2e6f07442db818b2e1313f4b84571fae6a0d7cb8f8ad6ae6b0d7c59057338ab64edab98c40d10c55cbe33d8862ae5b013402785fe8fb3083c3ec87b2ae571eec0aa5729968a0a245535727963a0a245da56f3893e5bcab92c41108695c1eb839188ae47083426b572183b6085aaafc53b02ca557ab8fc1652dc5)) (q (ReplayFast.packedGroup 6 0x5ba2c23d2530e8160febab983b892a4e72bf4d7e91aad5fee32b8e16afcb19ac33c8b9eaf7f19e41b78744a97313fca5c42618c5e0982ba4d74909a95e761d79280ad9f1274b67544982be512225dc49f075e12eaa5bc0e9024e52dab85c55f263d5b3e27f84b48c1b104424f8655075e1c7c2e08d2b1182502c42e885b10ee209c4318841248a10dc2178671097608b41fa80c9026618323c4c3af0f1251fa974c64b075e4ba4a0853998c960ebc20888c108fe4e62436c6db10d95a8e36c979cac6f19ac3a2556b851659d2663c49f2ad522ce23c95391166331aaa9c14f0a4d337e66f93baa937448c0718492a5d34ba4b855465855a5192a21d55310b922f624f88bca7db1d7c0af96d8a7571934a9c52b9a7724ae4a08539d8cee157c39f48758aba5a8c43a52bf88264afa9a5c37d0ade1d6a971c56f15a149c615688a2a41b19b43378b949a6f1cf4001426184c210da3c0c475081a5092306c7810c1934ae460955528fd348e1fe83dc9a330a3c9924d0d8dce1c5a347c6590d2e1a3c9ce933c99ff4b7ca4d874310be1a5cbf34cf181be0a8a66fd2e32eb1318e204963697ef4b84933453d99fe61245fb8d230a7a150c66f453d97ee348cc24853d1a1a108c3b38c631a3210449a593ab1a560ebc69b984917ee348c3b386c90a7a3434371927119e2156c90653abb0922fdcb678d22a6972fdc691853d1a1a15bc69bcd3719e24afe33b941698c72fdc69193ed30912fde6788bf70a7a34346318d1927d24c8443292be98c72fdc29e8d0d18c615d469b92eb11921de495fcd3319fd499e14993249a6711d42aa8cc698c72fdc23a853d1a1a1554211857b309233fc27f858510ca494c9758d370ec2123c9184bf799be2fdc9908d330a7a34349298d351a6e612429e8d0d275634646318cfe9a6b155c36c932898c75ccc6784bf799be14f46868cff09fe1274432883f17ee12d41d48c631a32153c2c297bf19e1318ec2485490cc614f46869775083634dc22785572ff52fdec2486c72d0a2fda5b6c4790c9a1614459872e95a30dfcb1648338ab64d2a29ec53d1a46510c36488330a7a348ca0e8649308d20ce29e87671a4514f65688d3519e260ecc1f8d370ab220cc27e8b6d1a3214f466f840d08ea499c43588651062494c235873f07921b6c95f8c6296db20cc27e8cff19e260fc69b975726422194bf28d32906733fc678983f1a6e156441984a71a325d5c42f88c9263e0dbc5b6483399fe33c4373983f1a6e1564c1d88331a32104cbab885d10be20c4464873f0db6318c09084f7079211acbdfc4791a6520ce6788ad11a6a60fc69b8559307615cc29e97bf09e2337c63183c9081a11d436d846b10661cfaabcc4a70ae655e2a1ec5532879614615386c71145613e2a992f6b09b154cc25c7451156230aa21cd331a6a1934a21555d8db65572c23d4430ada151c37387670d92143ca0785b50e221c54b9ac409280d510e69a984716da612c1b18d33307e34dc69a983b309a1cbca2188b918c62184bb1850f2e696136c268d34b097612c5b6584d8d7e33fac25cd35307e34dc1b78d3319fe1afcb748c6302424a84c23c35d17ed60263b2850f301160fe2bb983f1a46611cc24cad11a69611e3768763308b1d5c31998438d921cd2c1fcb6d1a6615dcc1f8d350c9a610c45c88612eb211e467858438c9a54e467f58418d261cbac1fcd33307b1d842c54ad186be2b42c1dcd330cde2db2c1cc6e30ebd4d56110935491df1ec43eb88eeb06f01fc0575835880600f402480d5269d60ce8d9905f0966466ac18c38d238960be92283af0f11492e4508541249560b600987bf02a960ae250855b2585175e2eb9393288160662088862afbf4b5cb1185faaf071c84bc1574187e25d02ab9c5532ae55c1629d9704aefb1b64bef547f8d8651fa2f8c6d70be15c56376977c82d7190c0b552458d864912b78c64d2de1136607d84d88acf1d8c2b348a18a8205941a586a73032228291cc045247155465d58bcf079a2e4a399c6552cfd159e2b3853930561cccb8a869f0c7a5542c15c5670c6618dcaa886ab0a5960a61299308a7db151c0af856927d9609e2038490b04b18cc39a57658dd65d92c0bc077302d608e9f096d6b043151c3685421a84210dac0fc0470086134ac0ec49f093a37aac0dc65f0bc559fe1d7967ea5031034940567f88ea59fac0cc6370e75605e0378492b02b19b423c8682b0270214a805811875218049f9580f88e216f2c06c1272969602e0af81baa96b03a4a5a53258c9e4c92c04c5bd0dda13cc1fd978cb00f371c2a98dcea54b150495243c1873e0f0234dc69b2679601623c8688b00711fc3278688b00319ac34157ff8c9e2ba2bfec4791b09498e2ac9262aff711c42c242fd808a010c17e57f9903e0f42b98c6592e615fde31e8456afeb1c8c33c825310c51b463688736afe71c8c127865110c521b615687230aa6127c43657f18cae310a6a3c47908fe351abf7c47f17fd4ff69fe8746afdb5f8c2af9796afd7200c465880110be12842ae87470c4e149abf4c4771b1d5f9e2a9933ca4cf156493357e58ab211e42c257e38cee157c3a353ed8a5e14c435293ecafbf19dc2b08746af7718dc298577b8a764a923ffc6790ffd10761e4846a855f171c15787868833029c20e84548777198420c83bb005904ee09d81228777) (q (ReplayFast.packedGroup 6 0x17242e586a3147e563ca03870f00da1024ae0959f1f2a3e342be8f9f1f3605dc0cf81a3030606049eb55c18632172c2e4832f310e56667138e2d188221bc5954e8985460a4c0f58ef8947f621c2e485cb147e389cacc8e2c947f0c64c438fa1066249541498f3f29960a8c06a8e6701c63a247c6847f2ecd234eafd8f0d0ba65ab47b6452d8306113a18cc6a90d6a1a8c2968a3f0e2a62242058319063a067446952d59e1a3cfc1338e66947f1a8c29685c90b9e61c435a98a105c2172c38492d52b521734b0296d11e663c8c77c8edf059628fc4ba81810306628c1c196472b8226f2c51c6a90d661ad435786a3033a065c9eb58a1a5aa5b4479a54bd8b92172c03980710c354dae23f8b2aa6bb000c6f052d58b9617242968245297a4b1a296c6a90d461c4c296829b2c0914b614d852ca4ab17242e5936a8a5b1aa435187170a5a1d9c35985cb0b9a4d74b688edf24aa146496a8121034a0f6c27d52d58d6a4b5292ac6a90d6a172c2e7807924aa085c0ce8318b13f5b4479d4a3f8d521ad40d08a3eb137153c70a58998d023cfa296c6a90c821acc35187130e2e62643b485a30b2e14b4c4d98831f39626e0018dc31b22156c6e558998d521a8c38987170a1e1da2c4bd6051dc20e3c76f58938b92173cb5755c5ab8a3e62afbcef32bee3b7ac43d88b1a76626c6289893313e621c32186b50c6a1a8cc4b834b28a605ec39d58878d5217242e586a331320904c43589fb126626c62886b50d460b82c49d89b312562760f58b3ab1370d6c59d58998d521a8c38958978ed262560018ddeb1270cbc62858919e0e174c7b3588f8c82172431a85cd0802115622a83c4b11b0d3c628588b86a22ceab00c0f72c01622635485c90b961a8c11d98878e2a6216205861ab107000cacb588180061da2c3fc407092d61f606f9352a6a3101c9a8572d8c9a22fa2f8d33725e217c24d0c50f0ada16dc4d080d703815b9636b983eadc30dbcaafc28f231d4fb6894922d0b0248f24decc271bb62c2c6ef886f1ba926862b6979492730a2414989388acf2684aaf89a727da0184027804900ce143c2a187671346267424992210ac2156c4de856713492686aaf89a70a1e5b94024804f27da26744da89a32dc226942ad89a12441486e915903708c2486a4d0d55f134e1d944d096a313795b86b70955f2dfa269ab72d55f134e5b844ce96e52e5a268c2ad96fd13495cb6aaf850f134d5b96aaf89a70b4216b49f6923cadc326d4b7089bd133a26b44cc93ed00c2019c23b84932e5a5b94918572da6022694aaf89a727da012402585b130155b864d689992abe269c03080672dc2267424984770eca5b9602780492dc740c42349214adc326b44cc955f134e4fb40308067133a11dc249876524614886918922108c240f2b47c04f00965a3aaafd3ed009e012caaf89a52dc25a3e253968eadc315ecac3565d8dda129cb6c555faabe15444ce555f933a4fb427e965d2abe1612b2ec413009e012c433886525fa494c96188731136126c4d189bd0dda13eaac3c06700c614629f6d3ed1339552e206954aa7db4fb44d3854d00c6019c27e85191342557c2c2886725fa5d5c2b989a4aabf11e44d646eb8cfa1bacb9653ed933a15bc2b68569137a268c95f89a4a68308e410a52d3a5a6155c2ae8e0aa5a737bc2a98de6947b1a54bcc4a1184964d0229cd2d327da5974aaf95870a7238042b08db68a7305942a696e30a7228f42ab8a111426560aaafd55f2b0f390c5378a6d2495557eaaf9586adb3012c02784fa93cb279c4f2802cacbb4b4cba693ed02de1534b72958782de1534ac38a3d947a2904ac1558782de15342ac89e713ca560a9f6d2d31a764fb4692855919e54fb69698d3b19e61584bbd8d0ea5a74b4c1be8cf327da34942aa8d0f2b0e4a9469c5587a5a60df41af8ad2a7db4b4c1be873d2cba4b4c1be85671a7215340af958725a60df438e8b6f0a9a50e429e836306fe3194670865919e61034c378ad28bf71b2c30885faa5a7153496986e327d959760018d00a5a71534967873d0d56129c3ad8d0f1a0233cc2aa80031a494b3e0b796e10d5a1adcb6c4883809e59723fcc67b055a0d94370820d2e8a220c3bd87f925a64b3abfcc57b0aaa11d42479226a717104c4398629a7165d12059c05f0f06207c3cd80b307a10a16bfc805e84ff0a14314827e8fe70a9c36383250fe55fae36c97eab0f70c640d3831caf6b0fec1ee57458dba4b2a210c6cd0e5219042109744aea31ca4ba8853485731b3439484a70ae21bb415c97b4b04712b4257863730455f0e2e097c288730d9c8c744318872188421858798cb25c92c23d847116161de1b9957ab0eb49a410b58738d9a4f8410a823905c161c612081fc857f0afc12c834cb0df092c1449308b0db148c29086270d2e1d1a965c67325955a9620996a4b0d7023c0165445a88a148ac34c67906de1d1ab81c7292e05619e366803b00720b92c32c15d28d9618e366953f021653d46d952a7a7024a9ac11c42108360caa2fdc6eb0cfa5d94c1185fa80a31e943b88051020961862a785551b454d560229354b0bf339cc158cf8adb35b643af57fb8b825feaad6c7232b5961763298cc6a7274e4c922585b8c8a113ac2cd19b0ba644eac2bc0d52f0961561e49764a89b0ebca08942b2899614e2ac8ceaa7274e4ca08584986ee) (ReplayFast.packedGroup 6 0xf6a286c3191e9a005c17189930d6a1a8c3fb838f0a1a0b82760d6031dc92ff62e585cf046e0862531c0390b9e173404a80f1005925e65b98351152125d6a5e951690df06149e942e386321724171886f0036018c8338979021e3a62437c2e30fef1fdc4ba8aab06a226f45fe47f786b60d3c48d89bd15ad13ae7588ec10bd63ada171c4eb128a1ad427586430fee0d2c171835316e50b8e18c86b50d460b8c170863510de1cecc498181312d21be2758bd48fef1a8c18c86b505c618d43fb817b0e762f523fbc3190d6a619c1a9968316e513ae00b85cb0b9e08743fb83811e2208342758351166d1fde35a86430696172c2e78017043a0c643fb8f0f1e22065c1c88eda8fef005c2e5886f041a298cb41450db1263cea275c53d041a2dca199c6df0cea0dc43fb431989d60c6419986a90d465ab438843338666005c92a84eb14da4e8418c86a90d661724b5695a50bee0f8c20098831e3e3c2c7c98f771f120114019850d09e23e74260845f1b3914362bd859f1de604dc06692af00061432accc07700f20ce252cc6bd10650cce1998319002e566403b8079067217242e6968507890cce2758a590665566ea478f6ea74b4e947745599ab4a0c62199ce430ed20ccc7d054d1a9a20fdc1fa8f7ca9a353447c955978b921734acd548f9f1217ac78b53c18b92173429f83c4a74b3b6c2f58ef2a65f108c1e252e78b9e17240fe52d587e20fdc7b252558b96173caca4f5f87b63d825e5cf610ba63c0252cc35f14b12f0e2e98f0509663a4a536c5c90b9e53d2532ce591cbe12cc7234a5997862cf2437c99314ca08344a243198b9e1724a7a8318866717242e58332863318d43518bcb14da21bcacb98830ed21ceca1f925514b20c640c28f5f2b823bfa18cc6b50d460b9c1ad83189ebf172401c89bd310e0ebcb02486f979613ac2e486350d463c2c7b592d50e7650fc3868f931ebe0614732826b10de2cc296ac4eb1ed62f2c32186b50e1a3e647c98f5f030a05ec1a595a69ebf1ad435182e7298a3aa42598c269daf090cb454a6d94de29b44de988b1a752f2e76b85cb002e173c121821909d617247d08f6d1e1a3c842e98e35198a08345e5445188a23bca76bc4eb0b923e847b68f0d1e7e174c71c828f17952f0e1af948f24ad13ae00b85c90b96091c387870b1786563c2759407297a4cbc20483391dae0b647af86b50d46061494585be9ebf190431a845305463e347b68e6725aa10ac5754ed7848e005c27585c90b9e1ad40fe928e9c5b62947994cbd9d56571c76b4ca99c72627462849bd8c861ad44de4c9b8b92172cb9a4943802e190c35a85cf0b9a250c5ae894506ca2dcc973834c9787326c7168ba317863d7c385870f274a4f045d64c9b9ebe1c2c3878017197a326c9d293c1195138b67af870b0e1e172c00b85cf048e086430083811c5a3c841068ddb274a37fc9e0c4ff1f294e96385870f274a567c20495b3036a59ea9d2c6a90d6606940ce84f49c5b005c32185cb30ca38b27afd3a527821c2c00b8643254618147af53c1a74a1c2c00b864316ba4a8c5b983651ebd4e962e685c92c8e1c2c38785cb002e173c12382190c021aa4351833900ee4f040a28e2d2b663c84c4f93a52b322e8ac4fc70f0e1617342e49647002e566464d53a58b9608346ed8dff06d613fc7ac4e2d988238b45e193a51979621e575976786a2339298cc6410c6a4c62b02cb312b870d4469855c184d63962adcc2651dbd495e1a99256ab4f3994785826b167a0d4c56b5599ab4e3aaaa7dce4d1dbe099c76c548f8d6a190c1a5891f12365a0aa0ed4bf26d94e4e11d821689bf172c2e684df07b93bde77b85d31e253de62e585cf0be93a266208a5786b62caa51fc4012b4926f6b41834a91a7172c2e785f529f51146adc8ed88667523c71d43198b92172c18c43318816114218ccc470c06313200bd8870632005c19886010e160cbc51f88d30b92172c4de93931f36151419948d3b10e0c6400b8331048e52f4385832f147e57ec4698c531d122cf251fc33106320cbc38580170b92311c469835d1c75234e31a86a3283921be58583af15d50cc618c832f002e1aa4351833110de1c443b380031bc20d74613486f8e1a234c7d0433186621aa435a86af0b92172c3518e351baa000c7d093cf0a2a143c9ec8f790bd64c14790411d85521e1a00bc319065e621c2e485cb2b320c6451f870b0e1a57ec1978769310e005c437829b023921be030806900e621ec070976708fe57042a4833395d617242e58d831afa21bc607411db10e5814c4f92550526628476f80dd0b065d9a00bd887063228fc385833105460ccc2e485cb0b9e1734991811d14ae005c16d95c3005a627c3018a64823b621c51f83190e1a1c2cb0283332bf60cbc19885c90b960474c4f92550526628476f85831e6a3cb40c29691137a629674b84b31e4d62861498ef904d6394a08ed887147e1da418c870d0e165814c44811cac0b3e4cb028f32b11318d435181830e75570e4dc83511235047618c8a3f0e161c3419783310ed2621c03695c306160ba40c9819b0239570e35486b30b92172cae1976707f613dc4de84ff162e37fc6fc886f185d5d9e7c48f2d2c0b0a4c92a55c388fe11e4ae085491a995706ae18f989f3f01b403386a90d661ad435786a3030205dc9eb4a3f86321aa435986b50d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc0c084232632569403c82e729fe391a173c5c90b9e07f435186b505ce190c1a58f6305a253fc7274f658c861ad42e485cf0d4605d40c1988902fe0d2c75294f70b92173c1008f0705a23d8e5f58c1906b22a6222ac6410b9218d42e684549ec317242e683c49ea33e84c4c8f8c9e8b397c72e8e630afa2552793c5c90bed3c4e2cf8f8c9dcf3e5c7b984cb1d793b2e1ba80169d6f005c35486b30b964ab427d93811b27364c4aa4eb59f0e11847ba47058e0a3ad426084c51d6d3ad67b884cb1d753a7602580f71321396623284691edd326ea81809c8a1b045c3db88550a1504067b3850d02023a740c08ee7193604dc7b285a31ed9326e0808e9d03023b9c0c28e5902f63b2c64d95e526ce1f0c062850d0af6072a73dc0c52c71264e35486b30096013c27b486f81da045a286c86f0a1a067c0da8ee7070e3d42286ceb50a1a264c765450d90de040474e80390d521ad40788a6302b606bc9778e7b1ea201349de8f130a1a0bdc494499382023a744c981811ecd264e77389931ecd3bfe0249470932704a407681011d3a061472c8081193657943c7878b0f621f343dc811502aa0bac1a7839113263d1478995d3298e3bfa665c4070a3121be7b381011d3a21bc0c08ee71eda1c341c88f4490df21bc7b481011d3a3d942bf8f6090df040474e886f1eca05ec0c081851d963b9c72c81371995298e0248a6293ef172c2e697b490df21bc0808e9d0d521acc20381470a325b647b081011d3a061472c8147080e146425f817b1d9600e435a86a3018a58e475a80ef25624f4c9a883351e8a0b8409a823d2b7a09a4793486f9ed23d8c7b5912d1dce03344fb8ecb10de3ad4c43963890df44b4773886f07260e4479394cf1e8921be0808e9d01de00e402589f710dd44b608081811d393dae7b18f6902023a742c08f6183023b9a7afd3672bc5332eade8c9b84d609a4c4549f7820205ec74e49918b9e173401b986a820304046658f448a5b0204063809c82034f640808ee707263c9a26fc07f01390406a7a84df26ce3b2c0808e5913223c9c29695169323031ca6595e28a5b3b2c0808e590a5a137c9b395e529963b5c79341019d9603acb01852d09be1e8c9ad8ee7025e041416289f71dfe2644080822d19363daa4c8c52d0b9617341f189910e1e3dac1f58f5e9323037401b8f6525aa26441f48f6b027e3d84123912cac070114b6f92551e254d6eb018f2726b603ac26f87a3020a0b1416889f71dfd4d6e0a4852d01ba00dc26f87cb0266049c7b28eb5080e4a5c9ad8f13047e3bfc13295eaac0714b401b80eb09be1e8c1219603020a04cc0938f651d6a101c9ad56038b9e1724b5782d11dfd0406b018ee7025e3b2c01880cb0f061e6c0808e7b2c1209d413b8f131ea20c1492a410180623b9c09780cb0f061f1401b81010d661ad42e785cd0092023401680ff03663da40e5857f30cd14b69ec8f270a5a0e4c77358679eca1c347b6452da7b23c9c26f852d26ce619c72c81831ecd619ea6595e31d9653d60bb8f66a99717242e7826729e94f6626f87cb0faa3c4ca658e5931264f6477f5517b0fa3b9a5a5c0eb16954f6613595ea8a5b3d8c06180c9019a39ec72c852d1dcd1f5611c930489bf1ebc26f988324a9137e3d7810100623c4c02287d509be3ad4093989d2a2e1dfc9ec98671ec54f6626f8eb501d24f643d7840707f662847b258678d6a17242e780cf019a3c9c77382432d5e052494753d989be3ad43d780e90d521ad435785cb0d46619c7b295b327b262863c98f60b0cf137c75a87af029a223425f98871ed25a0e2ca8518aa2f3ad42e585cd07c626443878f6b07d63d841ee94bd897e22324c8c3e30d521ad435785cb0d463d941f495b31321137ec338f5109be3964a5e951689bf137cb01d4cb1e4d52f63cc94bd2b4f02f4c1b44dfb0ce3d4426f80cb2b4d137e78998671ea200c4b418f6b09be5cd409795a7833a3b9aa5ed8671ea23c4ca5e8f2704ea545aa5ed8671ea21f543cc824305d20b14ad394bd0ea23db2a5ec2431e2600c4354863b0eae1c2ca5e870d05423dac7b280bb02665cd2ad3c0172c0606c40da81a71dce39ec7b48ecb2b4e535c2ac959cb0cf619c1c28f26b13f0db45ac58679eda090c789804500621c2ca5e8f6b0e1a089c7b281330efe02ec15047d59e261f541759867060e627cb418f6b044e628410781d72bf63bfac50cf510d5218ec3af836f002d627e1838f5105d61f542e485cf313a627c0eb94f5a9ea3bfac4fd525036639eac4ec2272d063daac45ceff31263c9ac33c2eb0f5e619ac43c4bf0b96173426284cb1eca348c7b0588386160bacc33d5ef1d695cd602282270efd5b7e02280431e260c2c75a56838e163db2b01c19d03363d442868e7aab83002c04e55a7817e545e0d88e7aa97b17242e583e309be4b1c7b544df87c64b541f584df1ec14f7e07493de99970e3c14d8f268a5b190431a852d29d52d2e0978104932749545fe8f45072a3c9a4c8d3d91ec1250e13594c68fef0db45a5450d8b96173c13e821d1e250c6631a86a32dbd0b8e05f80cb1ce9005e00b82e306d60b8c1b18942802f005c5ae80171322264c17183630c861ad4302968306990b8e286801705c6264c2e483190d6a173c351987105c21fda286c0170b960b8c66585c9198a14343018cce98d30d4c6344f0f87fa) (ReplayFast.packedGroup 6 0x39fa60ac0950002160c92a8101012e565ca688b8d1cf204dc19185c90b9a57541e28c15122239742118e85acd61dfa000c1010b9217349978101012e565c04a85c90b9a3adc04b81012b2e534492a8eb5171a000473c8095026e0c8c7628e8512223afc3bf805f26ce20f4b1d8e8f1d3e05ec7664e8fab2e3a3cad28c1502f601cc03c848d0d020a847634e8f9d423a3c230845f1cd206b47534ebf9cf2025409b83231222017c41e8ebe9d0b3a140804ec5812e0404acb94d124aa2e3473c8095026e00c43c184878f8a121a75fc1012b2e397472d848d08c21a0472294cf1ca5121e0e58094800339e404a813706460404acb803d0b921734ad283c500ce112caec89110efe017c9b3883d090e3dbc72e963b1d9e027cb3280011cfe131cb008eb8922300c4019802f1222391a73cce791ed656d275bd5d52bb13ad608085c90bee025408080972b2e3e2406695d1026e53447bb80471d26399401796529d27040404b8e858b921734aea4cef81d61e1260acea102f63b3a5c6cf27020129b604a8101012e565c06295fd182a020401785c90b9a54743c78eb4947f17242e5861a9223393cae98e54812f04042e485cd2c8e040451f809688ab032c0628e52883304dc0948eba812f025408095af29a233bc973845501aa3a4c04b8e811ce22e3409b8033045a017c41e8e7f19de17242e695a500e60fe41e28423091a121c1518e84812f0254080803d0b9218d42e785cd012e04dcaf481291d7603bc025802d08320f1204bce93012a040467792e708aa0354a6895af007a244404b93a1045a01343b68ec4812f040467792e7012e010404a95af2ca5025e019809714da05e47624e93812a115406a810119de4b9ca6895af1d0e3e4c7858041026e00cc0e587c50bea1e0a742c6811cea11847944e79808e011478a4455ab9a1152736cf691ee5115622a81009cb33d840804cef80f256925c6c0471e4e39f2536c033005e393a488c041012a04042e581cb0f821f1c3cb92ad0bea4abc0198f032c423c022fac21f260a4e82173d3772c11035606695f8812f00c40198e92812b040404a809701aa0b9a22aca3f08a90b9ead282e702fe623a173c03d2b4a33bcc4740d5812a2e342d581012b2e5ab404b80d502ee060c0c085f52b4a01e41fc94d10d5218ec35981a10336068cada84f70ebe1c1498280171d6e3c747a28f871f223afc7ce8f5b1d4e089c17b802f019204cc9fb4097812a2e341738101007a1aa431d86410c861ad474195970b5639fc0bb81830bea56947938e6d012e0d2c0338f9f1cfa4bbc0ce819f023e39e4742875f067a4e0422f8cea81ab1014080409585ce04042e485cd1cde591c51f8ef314da3b641168033009200f42e585cf1dd60fd404a96ad1dda035476f8e59019e24443e6969b1d5e03bc977808d29f63b8411c95e69dc33b6ca6382c5256124465318ec30f1e3bbc2e485cd2baa0f1472684230102585206ac5cd1dd603540648e4d0b92575477740d594da3b647bc8edb01aa0254b568eed14c63bcc77583f5045a00cc024803d0b9e17344888e4d011a00b407380ef1d5e04b491c82f326a63b82488cedb008a3b0c7798eeb07ea3b6411680330b92173404089110efe4d9c75ad6550789244676180811db65ab4776812d1d5e3d8421192b1058a028e13580a2812b3bcc77583f51d22573472680c91222025409881331dc260d4776409594da3b647bc8edb008a3bcc1168033007a17242e6877f26ce0254761932f2c7502567bc8edb0092173c2e680952c0200b475780e724720bdc0d58ee492233bacae68e4d01923a4477983f514da3b641168033009200f4afb94fb12223ad4b008eaf024e17242e6932f11693ad64888e4d1d223b0caf1878f0f0604ccb568eec9cb31aa435184fd0e2d29b653692c699df173c2e68049011a33ba5c6c1012d5a2e32677c02d0d661ad40cd819501fd2e360808405279d17d69e0933485cf040417385f50202569420085cb255a396475a85cd0b92019c1e280ad02022e3401e86a90d661ad435786a30eda067c9eb80ff014e4bba4aac55912a92bd672d84691cc517d62e592ad1dd211847b642e7820217242fa82e70bee3ba2173c101147e0b9a3b6c1591df50b9e08085c90b9a591c60a86430d6a17242e58f271eee0b9c7b0842302ea6224766834b19de1db46da853d06b22bd2677cdb115e60d64677476d87ea030c301876d09110b9e1738f60982b17242fb8f6e8beb04047b38f6d147e17d45c6c17f030211522fac405147e3e241f583c90b963a842fa8f55182a05245c680df1eca566c78b827d171d3d9601e929717fa100c175830b1efa3ae4a8c87af26ce4b525c6cf551f1217242e58f2d04ee2e345c78603172130567aa8f47182a0e247964c159e8e3a8401e86a90d6a172c35198931e060b941678c1512a2523c11b871708064d8a2facea1015a172c2e793190bea566c2e589e3007a3d94c51531980623e2402080ad1e5a578411896ad1efa04cc3c1878f25ab17242e683c51f02108c22596651cb94b1eb5692558d521a8c38b512d899654027cbc5c90b964b1a7b6ca3f1dd53dae18592549ecf04041f38f671dde101423880c30b921734ad283c50846112c726807f013e1e5441e8489224657da7b3cf6702013da67c784c71d793d9e23885c90b9a3d941e282e788aa)) (q (ReplayFast.packedGroup 6 0x47e200ac08d002a025c75781831d79025e00a808d012e05fc0c28eee812f0054046809702ea05f47774097812e005401b808d00ae02ec00083a90d661ad42e485cf01fe03540838e911cde03a406180c11dd63b7c20396af12222ff476c84511db60b4408287a92c19041e35986b501fe025c00a80570b92173c0a58183020e030c0608f810b5e101c28c84bf1e6a5abc7528c151e0d041e0c180d51d05025e00a8507020e060c74186b5002a1154283810703061a8c2e785c92d5e4a2c0618f811f1e173c2e496af069a27dc4888ea500020ea42e484b3012e3ddc7808bcb2bbd025e0748096820f023402b80011dda3a4473784b301d2030c0838eeb0f420d344fb87ad0f263ba2283c015006e1acc35a804901aa1db407f4455811a115476f8eed1d22033c0748eeb14da3ba404bc4c7012d115600a86b30d6a060c0ba80ff01aa11542d88e81098e141a2d8c4bf018603047968f3313ee131c79445079cea39f440795e088ab3cd40608e6901d2025c74040d5806e173c2e68efe812f016c00084b32c910056046805700020ea404b80c7002a03541a689f708aa3ca476f8eb31e66131c79a81811d2e38b407492e501362bf222ac45501764d4a22ac0d51222005492a434d8d521acc22a84f685c73c7c1798f4c81ab005404b80c7017a03240468eeb1cfe3cb47bc8f171efa3ae4354863b0d66190c35a81a11eaa0c840d1819505ee3e1c27a875f069a131462d8369002d005617180970192031c79680bd1cfe3de478b8049011a3bac75c80d501761aa431d86b30d6a172c351801500da102c1fe959b0a0e06843b68f550642068cba882f70e1a3e1c27d8757270232ba283c0970192031c7968f791e2e3ae400083a90c8218d422985c90b963d1c46982f3197e31dc1d78c94802b3de478b804902963ae400085c90b9617341ed8015269e01ec7a388d3047a09141798f031f12566c2e98cbe802b005405c42e3880e035405d849681ab025c04680d505c616bc2d08eee85c703240468eeb0b623e3206ac0970192023435486b301aa13dc27a8a6d1e263baa06ac097011a0354171881312aa141c75785a91d79255677685a91f1d204e00083a90c8218d422b85a90b4e3bd2283c57b018e023402b805b000217242e588131dbe3ba44888f790736131c9d283d31abe37d440b83af109a141a409c5b30b523e6a171c097019202340e88eea812f025c72d808d1c9a0b8cad181a31c8a030c72e880f93ee11561fd95b285c7025c72d86a90d66172c2e680d51e1e13d206ac5cb0b9a0f8204bce490d521acc1e480971c8e03a406a854d09f60b8c265854d00020e6c1e4808d1c9a1aa431d86b30d6a1a8c22a8af51c8a06840ca875f2ea2255400b42e38996391c07480010736023472683a908aa117c72e85af14ca541206ac08d1c9a398c06a81a31c89035604b8e4901aa03047298e4700ae52d416282d129f2393a06ac0c31cba398c0468e4d0b3a12fc2638e5f0296332a04bc08d1c9a0604730408d80b6000406280bf05c60234aec8e4512223de47328e5114da396c1cd85eb012e39244098e4b01da035440783d31f9656da407ca6d1cb612fc26584c71cc6397c2ca84072a75035604680c5012e392402d95d9017e39141718f791ca224447328a6d1cb617ac06a80010736012405d86b50b961a8c723880f098e397c203934f3126395417288d31c9e0b3c1798be0902700045368e5b0736298c0d68e471cc6132c407d64b1119025e062808d05c657644888e65017e39147bc8e5114da396c2f580d50092580404b40d5800217242e5803b1496174c7274097811a031417180bf1c8a3de472895d9122239945368e5b0bd60004c498e4f0ba606c4354863b0c861ad42e485cb1cae0d3429e81b30ebe3b2c5e2408d85c6025c121808d2986035211bc4c5022d025e04680cd012d023604682e3122202ec9a99254811b02fc0468a6d1cfa000417189111d0e173c2e496af1ce2174c01b80bb0b96101c11b8e6b17fa39cc2f58a4d269e234c73b82f3197d08de2038001017e02345368e7d07360b8c4888e870b9e1724b578e710ba600dc05d804b028201ec11b8e730bd6203c40997410846124a407c05b00b2203c3054bfd809a2ff49a788d288ab015c02d8454982b0b44a5a4b8d80020ea45e585eb1ded023604680bb017129b62e585cd2cf124462048f9688ab115408b47d987360f3a243c7d9022911563d9881b079d0b8e06580cd05c611547968f35088a53aa202c0eb25510f161f392ae82030fac957409787223d1a000c1012d5a04042028001012a000410f9304812b087c2e485cf03fa4e82000c101012e565ca6880950b9217340008f7d1f26033448884872baa56941e28e5f02f601cc03c84231da258ec3ca883d091a1a041518f32890f00045c68f711222025408080972b2e3df40668f932bd23a8c018951d090d244608085c90bee49541918e931222000472f80950202025cacb8f7d019a534473c8e59084656945368ed12bda58ea536c101012e565ca6880011d26397c92a8323122239e472c8423012a3df406685c90b9e01e40bd95e90efe4d9c05281fd04d63c12000c0950002072404a800124aa040404b959729a22e3473c8eb5026e17242e68c1500621dfc9b383c50202025cacb80950b06572c09b8423089639745369665035a) (q (ReplayFast.packedGroup 6 0x5ab448d48eb88ee23aa22ac04108a928fe2048a3e89771b0c25d4e658caa60ba3c4c6550f1129ce32a8a729cbb155ca1b4a69824e29a272dc0eb2be11f661f287d89cb30884b3040398dc600e272ac0bf2c11393e1be92ce9c9719ac9064e498d9a514a723c6cd288d3916366953e9c5b1b34aa442e18d9a0b822b8c5712cb91a8635086a30d4a1a7c16e4db38c5e44aa665c6bf2fb532fe366928a995f1c74b984c958e425cba631c7212e193086b8e970697fb00dc205824526c52f86b13858126ed29a60748104878b03341e24a538856243a516c12701d2132c49c95c8901f15f44074a03b08e4eea4fac6c926052756364873a9373018400c80aa93630ebc90049ab8cbe111a4cfc4c72065266e85784612169265e4609555248925ee9f4939511310b9636682e492df021405f87a10f461e5c3dc87c329ae055c2a881ca92cf000472b842b1ea9256e134852c92a700dc631494d899658e24a5c02f1d09101605f840485cf02fc17349398f3a206c058800d079d24ce2e984b318410ed61cd83e5076924be11c814505aa0ce2495c23f05b255d48ea4921828e043c36691d508061c3c37e966307420b7248dc1470806146438386fd0e1e596416e91d50952598a43fc6e90e2d17b637a812109ed0c6e2f6887f08d50af618b82bd0635245e1ca838b2309243e062963a920f0fb41fa91fc920700c40178faa91eb19b4430883108ee5f62475c40d0cda11aa473c27704ea4582470d015201609cc80e48df91be44341c4910691bf0e54c1848db806652aa40ac12d022d12f623f847719d912de25e8693096d203e09984c50a164e3c446473384fa549400580b6807b00dc025939080770bc4af7403780760d4c01b403b807a00ec473427b841a0a3c8aa403d86be00da01dd3b5007900e63b2934a806f00f43668039007636cc01b89b106a2245a036d03f23ee09f48b9406b8c9e09dc13d93252f92224a034c6010d0d00f601b803d276625ba01ec03706ba4e7a01bc06900d60a8401e893900da00dc01d85e39fba09ac89d403d921e00ec46d872d17fa01b401c803d051e192c82f913b30b25d8c168889711be2054b4288eb248a23d2036c76100da246c1a8835b276226e223ec733257a5d5a04bc0972046409422f9020853b1b8cc22426788261fb4bab406d80da099c9d1829d069e237a14ec35100d9099e036833b124211f4147836f00d201ac150829d04ce1cf401d803d070244c48c185e31126203c1a88906901f192c2e997628bc701b49298351125d01b6490847d051e0dbc034806b054219e4470873d007600f403693b52746203c473838112f644c48c187410ba64bd2036c5e3124211f4147806900d60a8414e88df0d9201a401c803b00da50fc47589251206126423f905b05a244d2492c6c91249178e490847d051e0a74364806900d60a841ad943f0bc624963b393f08bc725340348037007601b44ad849908fe3f54135913488fb11f44d593b512ce0d6c487447d86a2243a214c64b06de19e499892e126210a7614e8069006e00ec0358429054244ec23e8fcc88532384534828f12410a764708a6912420a3c49288e1085225bc14e8916885301a403582a11242238453496e10e7a4e8c9da8380853b24944708a69124219e438f8069006e00f4035824b0ca207ac14e8a5323363f7479e86cb0bc62f8444a89d508524962492c47d1249178e01d803d0bc6179432496bc88fb238453489210e7a01a403582a10ed20a3c23e803d0072416482e85a720b610ac2a289d488fb23845348921051e1cf43b4806900d60a842bd88e1007a280c4958933096604cc8ca85ab0a8a14ec2d3859121d227545169191232e031423e855d128f4dd40e54933807a464c8d785450b4e275421591a4925700dc01d803d0e12168c37f85ad0bca1134529966713a924964708a6912421cf40348039006e00f403582a10ed20a3c7d68fd3140612cc7eb85a31fb1248649086cd007200ec6d9892b06a2236a490d3ad12412386492932311c12496470892527464d7c473492591c24e8c4a548e1924a251c64a835f126623824a3c6bb0d7e1af45f089f492676124657492f91b61d044704925924a0dbc4a993b5125e251c3608caf2dd2332a497d32312a524964a99323195e24bc49994111162494cb61892492a7254c49789331256504445892531c5a32fa4a9ccaf132e0d4c4cf897b0d7e61224a3ccaf128e254c35f96e8932f0d4c4cb8caf133e504445c8861051e4c944cd4997932e0d5c9d1894c9c5b32bc495987727462492665c8e106c2251a65fc92106aa236a657c35f121d32561af88da98ef4adcbf04c5b8c72114a60ac8c710c260025fec91704ce241a5f0c03b007a19842f342c9859222925e5c66b0d092f1633592f28c1b1b0c3064af58cd64bcc532d2e12d8529361b696e892970d841ac894a94971044a0b45d783d6175a4d4d14524651a5e34b932892ab17049bc48d38d7e193466348b38c9a15544594813879a4b02407c9a904ce26c2402c07f017a326cc1b47d38d864f923d4c6f50d9a0accb8145d5875e49422d8c64d2625099e367981a83df013402586b70d560c82050c0c704ce07bc3e987cd100a1e3cba0800d01410fe606b929e87830fe41e04507805e0104adf44558186597a083c6550ba9025e04b920308c247ea04bc46908ca) (ReplayFast.packedGroup 6 0x4b145674a49a0b229245914421a0422aea20fc41f084129265248acf06a60d3c5978aa320171d8cc104a49a0162cbc3b18a48a0170d748055059965a162c812c761165e0d4c1ae900b159d40861b5901506fa2b3c8108b2ca0470d4c597502195e615ec147835308f20a6c8d68b2f2812123a80acb2d0536557a805c4ab15453f66364876126c101be03783389faf0acc19782e482cf0b040b383469f9b2cec9b58aea8473085411c823b0e253efe24f8411075e51fc6958fad10f215f4414842e9f5b0ebc9f1947e8d4f1cdc39c86a729613e7e03b94549f2f197496c4f93837e070c0e681229f130aa44aa4f879c1a4cf46bb4f79810205527b7c0bd2bc53c9e01780c7255d3c5609683e9098e142a286c12d0a19222e2e183cd1115242e336847912153a863738f148c4b189c31297ca993758f42158fbe96ff03b40ab4a7182ca3c9a533c29305122dfa52fc767281d296e2e486cb0d7123be4f485532851121e4f485532f4902be4cb94912815002e11188ef0f3602bc004800b090d29460a3963e846f03b411b4a498ade0df43ae4a37817a4ddcad34a2b870206f2315c6db13d2217c2a9871f093e147c313862b0e8e61444614a158dca1844365871294030fecb4449e99192274e2a99637263e1d1433c8b908bbb170416882c7253217724e7d72b0f312636208956d277524562a68915131a19f4bb8498d8a9a24542a8932315a214f41a987611b6925b6159832f063a0b8449fc2352e4124562a98551264633dc1a88afa921b58c403f8c9a8127024c055490b8b0a5d7c34148ff851649aa479c7213031239637b87ea8bb7558c388426d84da176c466c8cd06be243246cc6e30e2923361af88f310771afc7bc942b2fc1209606e84928fc7605c2db47df847e0ce22edc5db04d917c623b8cde8bb70d7c1a988ff119a3bec472426d924a09b22ecc02f006a104432794211ef110ce1b697ec84db1764533850f09fa24545008a15104a1b744f483cd04da1f7c3f1884710524b04219855b13a65bf4515426d8ca209b449f45d9904a27a42ed85d9107628542f8898d11b22804365890b12da29c400186e30e2125b61b6977c92171b7446388812596083449f45f193d220942ec883b142a0f3436e85db0b861ba4ba3896d11b21b2c388876514e21c7c9758561118a230c2f88847040a280424e86c709aa228c1a78111054a26bc1bc832091b329443018a669077299c2ed882513d219cc46c85c30c06294436593970eca29c438f86d714be231c461882725fa10cc4e99333140228ac24f84131076157c293898d029e61444b68f01122a5fcc4d74433805e00d4206864f08ee10ca41dc6cb272e1d9453886e713d25ae451b8a2b077a28042af88c113a517664f48825006600d4533890b14a2192c2ec887124a620ec4538a1514b626345128a710dae297a485c82513d2176c53386730d96273c3b28a710dae292450a890b14bf5b0c9ce898d2d7228aa4e7ca67272e1c4450a86e30dd2229c538898d25a22314b6145db939e294430089e9104a176c438883b114e2854373856d14b626340908a3707fe5a5252dd339127d176e3008033006a176c3618a00939f18044f488250c2e299c4e7898d0dd228945388a37142a292645392f125d528de2b681212f1928963b292e2939f1b2c41289cf14e21d9437180390e2a26bc49f8323055a0dc4a3349cf904a27a433996c31217231c43092f312291fae07996dc85eb211c24e87eb05ea135246ac3771d41209646a8825144a3dbc52f8f1d0a7a0d4448548259ede297c41289cf13f715244f0c66313a9258e2a484e8904b27844b1802f006a104451b8437104a21045248a5b0d8e27ea52dd57d13f5292624f89fa946f197448549e19ede297c01780352d0a273c7c38a4909d2151c51b89e1086211fc52d49e19ede297c7c38a4913f613a42a38a3710424c84bab89e09f0f3dbc52f9685139e00bc019878913f53de624f957c9edf0d7c4854f6d8d7e127cabe8843104e00bc01a865929453dae35f8a0284db00bc019826c9ed31c2c9f94f6781da05527b2c2f32e3114b60638223270a14b27b0d5eb05a21f3c3d38a688edb1b741e686730ab6104c250882f08d500de01b876c9eab00dc9a84f45806e628a4dec03713790ae601b82b8884300dc2104f29806e5aa2441c03711053c9e01b96c69e3f00dca274f1d806e492a1ddc03707753c5601b95409e2700dcac14f0f806e4be2785c0372f513c1601b947a9e0700dcbd841f7806e07da780c0372e9505ae01b816a8df300dc37c4eff806e49da77dc0372d6d3bde01b968c8a5700dc2954ee5806e4cb2770c0372bb905a601b81689db700dca2b4345806e0d12767c03727a93b3601b924e9d9700dc9eb4ec7806e4f4a762c03720d53afe01b938c90f700dc43d4eb9806e4d22454c03711513ade01b9296805b00dc016407b806e01ea43ac67910e93ad67ec91a708564652750c20d1d413ace0ae837d2eed3a86ba292f12ef93a7e10d94591d2708ec38c4e8f8cee1b642aa873f24de34ca743c67d042d3a1609581149cfb108cbfc4e778a9e55ba028c03100a1337e32c8cde878b011c1e2480f87e6203a5e1cbc3000139d601993549ce715ec9534e718d866172130c62304c139ae013986290eb1b6443a4cff8aa633fa734c56b3011331e35f8cc69237)))) (q (q (ReplayFast.packedGroup 6 0x46662e786b8a0c7087cac8822284670fb41fa9198845708ac1199138a09b09941375045a08a1a048265055a0aa1a048315087a1ca1a048824fc3808e01148434d739ae635c27dacfb51f8e0cb47e1511588e2443c1fa83e7284e4452848d0910856424a9afc47f08f227029adc4c529e1463606480bd20614336866833d23194d662f59250a6ab01fcb134fa5819a3e929a8c131025e049c83e4fd187223f4226fcfeb09be40c29a7d5f3013a01fc813534b872241529a4d0cf1fba294c8cd42db85b602aa94ec04d00f540068d583f12321115687690e921ca411494e90c3200204c472d84550f4d4cd6813903f2046401a999d0f724670e448c0432d85e60cb28bbd17724660fac90a517787ea0f9c9114fa79f4e03140668fd49f4f3f1406490ec8d171a2c80080bd1f893e8e7d391770192030c7d151779f9202f48014fa7818a033405f8fa6a16345e41c59186a0f341e485b8ffd2c4242c248bc91722ed40863749020a66345fc1c5918ca65f42341c5908ea08704d40949042a65b46d42c091a6a5cf0124068807a9f4b02fc81842e5a9b25354808423d847a090c172468d88024b9a345c0c5017e3e9230ec68d0c3a1a2a202d01921ee417c20290ce950f0a4c1478a86a5cf0374973531985264c2a989c293051e2a02985c28f14fd441e1c9838f220d41aeac5906b16f519960609002812719940494fb984d23ee2981c1e125124a323a5c7272a661d2ca8d52f9827e4be2978c04d25e14be618581229ff301047fc52f58182031c7d1411981d20462978cef7005a076c94652ef85260a3c46e52e785b659a2677c5cf0c6a1ad4a3c82e4985f593c0914101808e040207bc0f702450ec6365927c800f04bca858cef0f4e001c40883b0985330a461752d9808600c43b992d58f5a52f428c52cf829658fa965c2cd3019317668f855119ed0dce1b98c5d06ee2d9a1b9c37306ea2d4a8adc35319d5138631a864108a50c4e18984e0a2a71184b10946f0fb1440e881838f21e5452e36682d70d71088e8a9914b0462088c8ad514ba2a6452c113917ea2a70894119822f22a545768ae822323014b1e18397d4887710ec05551d38282220a862d17d23961a048e94c9b893e23ba516c02b2b19002e13a800a802311a45164009a71212cc004801119353ef6862826b1f794af61f3845f145907d623481f4a41748b49058fee8e6f1d8439b520b8856482a95bc7610dc61b24c1287578eae06943ac52ada03211848d14fcfa442119422f902a8e6f1b2439b45e39f9e178a953d18f2a1247b294fc64f04a619bc147869aa5331c8c129866f2d7e5d62312c62528e913e623c866d0c9a4b0c1c284f8a52f225cc0a528b89425004c1552778a1e4c2a939c293150549be56d84ff15b949ae3278861104e10bcc0886828b6b16e42da814901c2254a34dc72108fe1044344889525fa1a6c92c4f5580923d520fac0bd145907ce53487a70f221f3c0fa81f300b25702931c0ed07e614321d2c54b09620e940c283a108a54946230962128de0f42927c0312bad492e06e84012c8148e62048496a42f207c3ca520d81d256da901c4c701d25922900c14b0a3147f62e485e72e3e009c0ef94e6a3f713fc69a855724e5479e2ae88c083c3078410c51d7a006438c13a90eca16b1cf48c990b4a32f11d457b5141a3ce45042e991d6a16b42d458c5193a326154c2ab8b0ca3272c842a78b1699471b6c36b86d91945409623f9024a30b344c2a78d1e9f63160c8364faba30a3ec40668faaa30b03240629048a2e7012c026831696470dd45914d738c0635ca8a2c04d047601ea895d2e125b92a363358679151943662a6939898931b0c62493b8a1ab49ccb1b4b8f8cde19b43348b8ea16b15745874c29a16a154c2ab8c28a16b30c42ae8c2a985f310461b854f185d42be36186c7188d41ae5df847717152f8e5fc837317c5409623b8af0a04709ac2e9826e9ce72a4c1bb8a789b272cc4a4c8d24966312f466d847919a52cbe86790d50d024362591c37316a12c6e3358a4a9623309c1a78d0496071b9cbc7871092670b444994af388fe34ea0b6c21b1d6e1b94309816d0bf12b3e37286112fbd2a8e9c08aa29577154c2af8af08df712c437d4aa39b2639cc70749098ba60fc4307426f95162c8c1378925165d108636682b5242d09be2108b3104de2c6c5518acf16064c8c55d86db286a2bca137caa3159e24245888b030d7e2a2c5918aa3159e09bc2108b3106f20ca48128aba95c723243bc926295172c0c2108b3104de0d8c5458b1b090e2b8c5518acf093e154c4f4885f0a3e189cc268b2f1faf198c2a489f495172a8c567890915163b945714a8b95462b3c4848a8b16233c745974a8b95462b3c2108b310d7e4c8c55d8a0315152a8e7eb8b2308422cc48118b0304de0d8c1a78aa32d0a2b8c2438b1b254a2c447478af29faf24948114b2dab9a06e2524c7ef25363f5a137c26f165e4d641378b2f2ea62922137c26f13f62b8a137cb03084610845988925165a2c8c335864f08fe41ac58d8553309e230434a885d10be23cc43089e90d1209bc545506b88422cc44848f1d0a822b3c1b4848f23c540965458a0315c5405615b81fc94930d745514421a04a2a2c524856f164640542105059893e1fca80ac37f20294086366832f0e25405654590150dde1d6431f8a8b06ce) (q (ReplayFast.packedGroup 6 0x3f6941987f1d72429488a40918b2e4a0cc3f8091071a03f4528817b02f2113207ec38d0122165c38687092b0e3ecc07e90151c8a056c37c40fd8b2e02443a887490e9a1c2438686ff0ec20e340ae928303323ecc151987f2b0e1c9c45a817d006e05640988fa703523f9c07e8faf2e36080c89e8229220a444c8509003208608cc7ef804306a2493a07ec1a9087a03f422486b90586191a45ac59701221c24386928303323ecc151987f0ea209c2161c1e305860bac89e88b520065c6482148b5a15a1a04843838321cd0e362cb9283012206647d982a30ea21c243868761250661fc0af8fda8123165c37f870d0e124a0cc3f87490ea21c9c048838d028e294428c941f122e239407988b502461fbcb499482916b4a0c7d982a330fe22d45248181026122d6950928330fe294448b81470a320ef41f18fb31106108c1518a49030a060429f8fa705ae0b840f082231f8642b43408ba71fca3f7c45a894b1f792e9e7e290e92046436a16bc0f305ae07f435c802b09612926528928330fe1134053817f017206e248bd12f030a13821c6c0910b2e4a0c7d987610dfe1c34384987f0e921d443938bd718b6050428c8403077a11541c68ba688ab05043868709149233bc617438d8b2e4a0c7d982a30ea21d24384870d0dfe1d840488bd718b606cca6a81410a320ef420183e323a661fc1019051045230b4856868108aa44f41c68f63008e245a7b1d65308f23d8a62dc59701221d443a487090e1a1bfc3b08bd718b65dba481cfa71206424a62dcbd72b9a061a5ebd2831f660a8cc3f958709fa4b3c900819f283e0ef4bba8fc70306316c80a8203057a086c5eb901504060af4871913d220a44241b290cd06a2460c89885d315162a827e3d3630692405415e821b04063f1c5ebd05317ad3f1e89e910522120d948899175211e0bcc8a640918aea165c9418fb32b0e02440a38519283e3f1c15187610e1a1c24c3f87511fb53f1e15186ff0e1a1c242cb987f0ea21c9c0c0819f034643c4ae288e525423f1a878c6ff28c626f447240918122165c3b085750a9502462cb87510e921c24386876101224a0c7d982a330fe09c2048d2831f660a8cc3f9201033e068ca0f85750a96063c055809106920af47e3c21b1f8e43c48d35101837644040df4b89a2d6469c8f1922b04e62e22897c6350c82113a88cc6350c82115a80ad01522213ae6a029838985b059ca53812297af5be418b908917ae30b262dc3471d72316c1a45015a02a0b7a88ad1e307064722887c27d22a143d624790a520a6455c1af8c2c9def3bdc88850ed81de04ea856c131215a43b487a5101828254ca84bd09720ba45ec7b29150a1e30e3c8e44fc7a0d6364c473836723113f167e2838f1f8d437e179800aa18b43c41c79100a127445484950a1a21e424e822907b00864f7a45acfdf22f20fd445a4ff980863fe2830c90720c2594a83bc74f2f29418e1118fc30f053f4e01a802f1fa5416e0a080f69f6f507cbb296f907b200ac10a4395872a43147db91c89fb7152c138c27120913a1e0ed8e869f6f16044834c21a55e1f1c1ca81cb0b024312002c2331842010c0028fb729fa41da610d2af0f8e072c23f8581116a3f6a115d87f08a508a61158229225e08b48bf4271984209c48e45049a1be4462801c3932695239e47388e09b4f418c8244ba7a00642825c4cb8917162e9c5de876d175d07d611991a920b640447ea919d03ea424a6a3cd471b4e351c23b8d70a2f30e441c9917ea0835dc40914fe79fce41028afc3fd07bd1d2e0a0874aa2af2a745528a9f0eda2a6289ed4bf29d944765a6847f16a9444e149828f14f144265f28bd786a62f5a882cbeb08f22fca87ec98708f225fa61fd00120ba45eca5f82cd183211e461f50fb864a0dac8ba50e3a94a2a22858c37f22f1429685e834f1b2541861f883eb23f10e36097838ca0ab5d7c344500387220e1c8de438d826a4152138c2712e8504c6ab38131216109c634090a482630e541c691bc81674024822911d23ae43f4889900320c21994871803102620fac2f580b284bf097c1388804a0c3446c80184692225414e83082cd0596414a625c64d0ca25ffa616cc19189630d43b68c2ca0c344f41689060a013011c022804120113ebe0188035005e3eba86ec1fb2a2a46627e4c301260a1ae27d3cfa71f91411e90983e524093fe60238ff8a0834d44820812b208d42f6bdc84792fdd42b699890a5871a0e548e150a1a2120e0c87e508da1f6441486e90231f8d3f967f2932e845708a41154fe5825204d4846868121413f4e7f28fd29f4f032c7d34fc99f4e033c0638fc8a1370a3cac54f3b88a253ec1374ef98002394c79d90231df1422684491bd214a0bcc8af5089a15a426c1779088a15b0bc417b9156a10b42b485e85d32109456617882f722b14d8e31c985aa65f04a409a909aa2f31bbc15e513f8b9a4e9a893c2931551420606680430252597cb28507ba0f61a0484050dfa1e21a04893431f8256597c18f90dea1db0e3c843506387220e4c8bc5049a1da0e3c87e4907819a072c3e287c70f060f144834fc380863f0a172c0cb05c9411682290488ccb19941725043a65e0e541c690f8a00352fc9ed4fe7825e410a332c0cf0cc908a61188229045e418c89f4fe59fce1a047f2423384664002864cfd312964322115d0630455) (ReplayFast.packedGroup 6 0xe34256843f2f1512b612e802b004e078c37d438da5063ecc15086e3000a1c4c366838c88ab00149418fb3054206e40a085190816024c46f9232877b468c8dd915520324d648d643a58dc64b3c3ab816d83065b32012c00500461154371857525063ecc211854d0e4e13f415080fd1f4e12b42a486470eaa06d40db837f0cca1c3c0a6870702da024c28c8883077a3f0c1f18403030e24acb2c8025074a19245978229121e1e2c3cb933520f2178ca7f81292d622a2c4a5890b04620562332c0230c8e0dfc0db81b5000a4a0c7d982a108aa3e9c2118665028e146444183e3283e102c7fc821b165e088c11480931fca252a332c023000a11540c34647800a3ecc37192830542115427e875908b2100c28c814d0c2b237c95390f707164602256c00508aa1134528818888ab1b8c96784590ead112635186b50d663b2a21ec0cb25e90e361c6910724650e56094813521450e368009292866345542f591a2863f1a048fb42e58152073c0c642978c665fda098c2e50cc903068d38131018240b2005c0c1001508e68948393236d009638980f305b9008e37180050e4e15d42b7848f1f664a0c15080fd0046051c52885190816070c0c2854b0d924b3407991d5250a123c2f1831f135209ba011c5750ade00142478fb325061b8c15082d70316061c2a592850d925d8439a863301565de401280232c5e08e40fe8331091e024c14b831fa0d6351c147815885af001490092b708160b0e2a581c2857b441c6cb429fa07253fc7f74297872646b2138d107266504c609891a6846708fca1642299fba3fcc3408fea83eb417c83a868120d9070e91691b70d0248fa0acd859237504ee147967481fb172c2e498851ea102e630a807a8167239c470910f2311024e82790f6812317cc18e40058eca02447d98093028e001495880ef02764104a9987ef1d0e520a002cfb32b0e4a0c049814700f6507c1f1888314a21c34384987f05460244002817302f605e47d38fd320ee5dc410d82231f8641247f29653072a4cb2002c09301220014ae6817f037500160598fb32b0e4a0c049814700f6507c4418a510dfe1d8438686f70e1261fc04880fd054601ec1f1872706fe0df40d080b90436008403e8223021e0b140028423122e5c6cb5382d71b4e3f0c1118fa71fa605647f28c212192418cbd78fd082b33f0c111908d20f604ac18f90630ff61e3c04f8fb4800b06342a5851b1b4e3e9c7e9906b16620a3c0ac8fe506a200120acd07b210e430c87590f3025644b207ec0b31f66561c9418093028e01eca0f8a510ec21c34c3f82a3012206ec1bf837d0302086c07e91a7052e04c685991c922d640b409590de81fb11348358b31051e3ad41a996ec81673eccac392830126051c03d941f14a21bfc38686f730fe0a8c048872709fa1d7c319863f0c7a18ec3f582bd2546086c0598459030a113a059d795030214c45c4906b16620a3c865833d2311024e04992830262069c059817d0122573438681970e1261fc7d982a306fe3edc10d915f04463f0c8248da705ca3f9c8bc90030d020fd4018932d2ca502ce3869283012604c40cb987f1f660a8c7d380fd08461c24048837f03563edc10d915f04463f0c0598da71fce45e4801868107ea00c47e887832ca61e3c2c09665202d02ce11180b3208a05641669086826303f404986f7250661fc7d9958701221d7c319863d0262050403d84032f2104c6941809301221bdc3af987f01fa04c4bca41599fce088c48180b2826318f43198175259e114a07ed283012603f40cb8761011e057c2a5819081fb4a0c049808f1f661d8437f870d0e12024439384fd30722e1c31980fd02821464201927d08aa080c0ae815f21e9023e04780aa81fb0244c1c870d0e124a0c31980930dfe41dc9418fb3054661fc967927d02ba03f2049d2831f660a8c3b086ff0dee1c343848091012604c43a781590386625c3a541c381221c2438686f70dfe1d8404981310e9e05640e195cd2edd070e04887090e1a1bdc37f8761012604c43a7818702b34a0c7d982a330fe4b3c90081a1033a5c6c1fe829f0386060c80a8203045205640fa4229a27a44141a894bf1551070e151987f202a30fc10191a702b3414ca5f91268263024c9418fb305461c34384987f012260e409881592f8a4a0cc3f8093012260e4384870d1f660a8c098815908b2100c28c814103790566967818308b104c6c1c863d0c664a0cc3f844f259e09c2049d2830ec21bfc37b870d0e12024404981310e9e05640c394eb0156008488041598a964a0c7d982a330fe4b3c90081a1033a060c1fe829f01fa49f431b85350d6e4444852900103e904c60498091026253ac0c181be82631bfc3848091307218cc3b080930a9618f429a84ad2dea49f4ac38a7125063ecc151870d30fe03f680a8203214a414c88991ab23223f54811913481274a0c7d982a30ec21bfc386870930fe561c048872701fa1d3c0c794eb0156009401180212dea58bc77f976509625714049874b0bca07ec1628e2d03164c0c90083e3212e0a5c544909b245640b485990690022483a07ed2831f660a8c3b0870d0e1261fc048933f1fb61c3404898390e121bfc07e82c5267e2e1c8af863325063ecc151987f0e4e13f4967927d08aa42c40e1821b01722e24011906b1a8e51e41479147210a41748cf84cb3019))) (q (ReplayFast.packedGroup 6 0x6c476348e788fe120a139d23b04e609dc80748e587ce4942470c5772871237e2a89568917b223449c87b2916b18241d9475f81da56da3a5c0cd17c11c4e0d08f4483c751640f14237826e08da381c65111fd1bfe32698148233049c08c42b98ae20ae237dc5751c9d1a2e32a88bc8ccb19bca3046478c4e36ca18dc6730635186e062894a8c2b0dacc3745358d9a3c0a241cdaf08ee35e218fc31f23d1110e2bb9326887f049c96c43a7a876590c27d43a588d2468a1c6d18f21320bc48c04303810a2dfa177c2f105de422a17fd1d1236e0e248f942d7a462547c8dc42c3a16a464c59542b7a4563fb42159208852f0dbc1b48b5e84733794a6f989b1c4d08ae96e92e1179508a68e583912235088e1478293150907d613282691f81078e9f0821d056e0b820e1c36906da31520abcc070c063022082c0e12c3503e63358ca3012754f434440238c96194413740118c8e483a002c29b0022001401193eb01f206040ab81050125055e0c2854514a20a5a049c01101f2001401193eb0c761c9c0c081850c660bfc1389659124247541d880930726178c0ac826e81f3001411c80f9026303842d7987e81f300440a382d70816074428c401185360042072ccf5069e3062008c0050046004407295cd2872457c0a08229038654cc0138ad1043a402437193eb0c760e3438387272a5a03e4014962b02ae07d40988093044600c4097858b03c508a6072818301f1070eb16905b2f8903e607c80e5038600440a08005004651cca9980212dd5070e0e180f980220504072800500461c9c371947327d654cc0d3802901f603e452d96c12d9a08a40c541c380220504072800500461c9ca3993eb2a66069c319863d0c761ce4298952d0586145441281c282af111417f40259f9e5b8c9104011853608ac00281050456008c00280e52b9a055c0128443088a50e48af9071247e44a48db9039217e48f490e861501960042012c0e50456008cae681bb02fa008c002822b06061c3c56894390b760e947d9821b00490e962dd93ed15110c0e072822b004657340dd817d05af00140e1422b800a03940ab822903a20e92114c4070b5e435a0adc0c3019e40620abc0e52b9a055c114815a82af0394ae68005004603941148157011e06ea0abc157250508a607281830046039400280d928e64fac0cb8e8b0c7a14c40e88fb305420b5a0adc02301ca05f40dd415781ba16ea082c70f04e103f606380c9235903960ad814d004600149f580e504560a5c2018519087e1514a9140e5820a039417f819081cb1c9c3718023000a4fac319863b01fa056c1d381050e1e0ec414d9473066a0b147d38093045207d40978535165e06ac07281570af63afc0e5801d0f8607f42f1951282af00140ad870f01fa008c14d82c5020a024c7d381f50a6a2cbc9f5863302be0c0a082c7270dc6008c00293eb0c6618ec07e815b074e0a6c38786cd28e60e34162943922be3a2c0d08197045207d459781050a36074416b410581d6020414d81570f7a1efc3d2879114d2041402b94fd2c7642442418fb8874f1c3c201943b2ec20b4c18642dfab0a14f20adc023000a4fac31e943922be03f488886b70dc61b3438982df0816090430d85df074e522c9f094730c760e3414d8665030e056c77b92ef004919960e89200871b1c9c0a0838c8a6b162cace44839f9e4c4a1c6d51b2a6503f6011800527d603f414b822b071a10fe2208190871b008c00293eb01fa3f64a9185450b165e4a14bc63d0c660a5c22985a1071910f621e868a845718f4319843f25064b3c115443f8b4a16bca9140fd853603f217fc5a1091d03f6011800527d618cc07e87030e6a199407e853500460014a398483034e51cc387840b06fa06ac0af854b0a2e168407291452002009682f9181059a009207ec023000a4fac31998430a6a008c00294730906069ca1c915f0cca1c9c371947327d618cc31d82ff28722b440d5815f058615ec28b85a11f4e3ebc21f821f0672086c07e42ff88065d8436582ff0e25199629a81908c2b0fc41f591fe8a6b120c0118005032e51ca241c483030d0b0e24782c28907008c00293eb0c7a120c35285350e060a6c30a464788d240b230ac0051d160b5c2d281c28907120c0c344ad88d2404217fc70f28765d8417f93be89070014011947303a2052c3718fb32402102c389837f06711156203844c81fb024c1148223005e03f221fc0931ff207d409781e2804715bc01143bd829a14621cac0bf018a3ea2011c023071b4a0cc3f428588f2120c142425dad5612c2011c25d004600140d781990e1e102c27e8fb325060a8430a425d800a008c12e817d0536070a198c071067109761988023000a06bc371875904ba13f422c84030a320534921861486631b8c0028023035e1d6431985751f664a0c1508303b0860b0a12ec1990045078e483965320c2411a07ecff922ee0e547d29652814f0e8425840238ade4a0cc3f8022804b455484c8f652301008e00280252b9a15d49418fb300461c9c15080fd074a0e34387814d0e0e146444183e306061d541bf837d014e06140e141dd866246ea053c1c3014e10fc12e81e303ba4a3a181d4090dc61c9c0dc95212a36525c810830b060612c41cc8b2f20020ef21c6c0050046502401295cd074a15d42a684550eaa0df405392831f660a8400280fd0e4e) (q (ReplayFast.packedGroup 6 0xdbcc4f500185122c4a7fcc36f2f324acc9cd4ff38b8619d44794fef80560f727f6c36f06da2d4a5d2cdeb174a1d0464e4feb86d6462a7f3c36b0cea5eda516c6cb14593f9614d918e82df05bc7894b1b8db2157458d4fdf8cd63902314ccf919ce2d8c62c862930bd3f6e95084fd2ed13f4e3728611261d252e2e1894a9fa31704bce4e418db215749fe41c1a6fa4f0c72040f7838203dc0df4fcf84a60d9c09d4fc7827e54823fbc36f0fed3f16428850a9f8711c420e4629841a18a27e0c6cb0e213ef6129925a9f73225cbb14fb7ae925d127dac6e1041a0dac9a1974490970ea41d8483587ea20d2295c35b163105ae1bc816b109607bc29548f58c9e23d27d7c3cd06353e9e37286cb2a991f9606187e49f3f1b8415688a49b57156c6d54e879d0e440a0b4c6b30d5205a27c4c6d9193d3dde8e08f77215105a635a81692ea13dde1799162997337bc6d58d2519722efc3fc8e28863f0c7c8c74f65817a49e2117c225045e45527a8c395017a4012270c00107521382198d5991f3e0cc424c4f45847e07ea122d68b1dae091438b4a2d945a47f2781c3512bc53bde0f78ec49d1302040428fa88a0b14142808afc9d0f0e4c1c8917c9b9f03acb3797169b670e4c1c3918e85e30bc47424da795c240945934ccb825a04e483e4c2d826a04a484e4c15a46e42fc263921c974f03b43c949e18942104cab8441b8836123a3adcc152c6d120e2418ba68e771b34aa340f9804603e232dc4b3240514ce65384ff193110c6095907e8583196c3ad407780ee1a8c31a873b0ed23e6a03bcc2d00ee10c429989d50cc60b042748e0f1c62374c7138d7916560ebc7448421029e4ee4539885d104e098463142c18a66275433186490c7261944f084e90e4a332c149815d24f60d2c0c583630d5a1adc15d82c105ba5cec300822b0db21b6c64f4ccb9c1635d47118dcf25a652846954c2b86b630aa299c9d50cc614cc6948bd786a22caa299c9e106a234546848cdb17ae34942998cfc963719ac97b49e1964e2c645878b0105862b84299c66b0db24bda21dc66b2fa2149a218cf1f185a10c40af89d50c6e14c433184e90a661aac35b9607031653ac665832f29064a6c9e8443180ee036c5f9835b1599036e1a8834f154101de616843113aa198c31c86330e4a0574c32818b031a0d2c14d80770d5a1adc16082dd1b4e10ec06d912090971b24ab2443b8b06431203bcf9f00ee06340c88161021d01de21d937f004201da218cc2d09d210c44258b1b1a3e46146898d311a0a13fca0589e119c92c6e42584e9061e36cc74386cd0e76198c58d8d0b19f2343c9cc8cd696372c6c27f912107260e441c391af239a326c19a814f2592063258dcd0116363352743c84b13aa198c7a84db39b661b3439d86631e8936ce5f8835b1595212e274884b183a36cc366873b0cc63a1c1a88b169d0f153c74384ff06a209bca058aea9d0f377c6ac929f174536ce4258db2983b0d44590484b93c20da42748c1d1d0e154c4f4885f109621b44608ecd86a22bf2436c35115b9212e1b489e91096211442f82c527d20d4436c855304de49bc56d932b0d8621b4765d71929713a1e1b48ecd1dee1b642ab8743118a210474393f91d7f0d4457f4e8786a22b7a60ec36909d23afc2a989e910be3a1c78188c115fa0d5460e4e8786d227a442f85530db212849f48743118a3a1c7658f6386a22a5a75fcef7069e0d4475f4f519ea22fbc5644f519e8a3d4420894170cd619e45b74f5195860d6c5f44f459a36341c66c8acb0cd634d423f92e11f2d3c0e1a78c009def0d445864ecd86a209ba765c7231f113a1e603835504dd2fde33597d2886313a42188bf71a263ad46828d3119ca1e0467b4bf79d6a10c42748351162e09bc5758b0b0f022bea218ceb51d0e13a45fb8ac91a1e335c6858cf90cd611fc1d78f9702be581c44a8099104610c25fbc48f1b262fdc27f922497ef2b1c6808cd519ce2fdc69a4e879d6a13a44ea86330c6e19241a8826f1d962c4c57e8add08fe057c74385329d970d4413785c1069e0da438f86d90aae1d0c46288471d7e3b2c24e86c32636229408882ad1bca2af47278aae9d97155c1b486d90e86231c4308351160e2b6c0af95450a66180c57686ab11ea2c1275fcaa71536393c54b4eb982be14ca75ac15f24d93a1e24796191361393e23f91fa9bcb0acc19794830dd25f326d9c34f06a22aaa03bc07300ee043c7664bef86b60d445f74d97890638c26a3cb0906a2340a495c337125533be1a78c0c999743b462dc381037130fe9589788921308b44844c2f985e0e141c190e4985f43e41c790e6985b1da489483932a51273e04294d701da273a06dc393185a036ca644c2d87260e44a6493532392160c8e64c21a5fe55ca42cc41310b25f8a604c4ff20652f8642f89e897af0c3c6944ba79b0e11d46dc46258aa6127c3124b899a4a0da4718443b81ba10ea22ac40308a92dfe00083f107ca3dda51ac9f3146a0ebc4e64b2f8db60db41538cca9517127c9264a8982420e0214cc06500c20a62538c37d2e2929260af82b893531b5cc2744338db610ca4a5c71f0dae503499b4939af5a2d9a495c33500f5248624f92752ead242e5338ae6920f161c3bc89e892070db431548e786d20dbc5b7475b8ca609ba241c8e7090611e46a646ed8dda1d6a47fc04b023e) (ReplayFast.packedGroup 6 0x2540c8870b1de23e543b08017036a3b0447383872bed0256010870b0322062435986b501fe00840c380d50482190c1a58ef10e16025478c8ed1002a3e542a0876103720e040208001006a0bac2fa92af0f6615e425f811b1d1a3ab475d80eb09661e12120ce6f1cfe160c740418980421c2c0c481910c861ad41a580151f2a1d8478b83072f0e3a6a0c4c0210e161acc35a80ff030e03540c881890375064600083a90c6a173c11f947883131acc35a86430696008438580951e323b4400a8001006a1aa435785cb0b9a1a8c9468f950a821d842bc84f707b61c5c03c8fc92f4617d451c96531dbd02560468eeb019e3b7a010c5c90d521a8c38886430d6a18d42e7834b308661c47ca40158d6a00840c4809524aa28fc03a8241002a0b84b7b4015812a008435186a90e2a169c0c480151d3a064200ac09524aa008451f86a30d521c542d3823b043e15ec00a834d18b627dc05088fe812b008435486a3048a008404a814503125bdc197817b1dc20d344fb80a10832298c2e585cf2b2a573cae9857b02f210f418c870b27423a424b3ce6d066923fe7688e90812b23fc0c883190e1600842cd87671da206242bd8001006a1aa435986af0b92172c2e786a31d3a00541a689f71cf22dfc3828967047e4374afd82c52b2a02543bf96570f463a8c5348eba92cf06240ae8f9491ff008435485c90b961a8c4b34335800217244e489ef075e28320c4c0210d521a8c0c4871524aa28fc3b382410d6a0b8448b418980420c642d3818d063200842cd87650ece062432186b50696245c197810b01aa0e040df431980421aa42e485cb0d4623fa0c4c0210af61aa43518189066a1c520c4c0210d5217242e586a3063206244b3c5a711ff1c447a79406863300842bd8319066b169c83a431980420374359857b0d521ad435187111e9e091c01e80ff01aa41d42c781ba814330b400040218042023e92a8975312d008678c857b0b96173c04781452ba6008405080f114c605ec7d185b70b7e043c385832f2b2a32f49d095cf1785028604795d300420c642bd85cb0b9e06345fd87650e16164400b8917065e0cd408595950142106452940a18c861ad41a580010b92012c8768ec711fe530c3fb8ef91eba395c77e896701423c42529d3a10d521acc2e585cd002a13d462d8a5307c21c125fdc0210632023cae9857b0b96173c2de8917065e565465e82098832316c10480150d521a8c3888f19000200d42e585cd255e294c42984bf2c8a594c7768eaf1e2a3ba248bc6430d6a0d2c7be4021811e00041d489171e3215ec2e585cf030a05e42db85bf0e160084197810b2b2a035404a95cf17f632f62b690ec97f700545e1c4191d2100860a292b1021e00845e1806f01552f0e5e1830529d606e25e1c419002a025475842099e1a0884790408f9e3215ec35486b30d5e17242e585cf0d463b440478e95197a4f3c3b38bc3047e4374afd82c52b2a39440c881870b223b840ae8209009e00da104c6b30d5213d40228001006a172c38294e9299a13acb84822704125c647544bc3a79e1d9c35a85c9251a061c0ae94bf17f6351ca62835b178609ba65ec57b011e1c2c755408f9da23c642bd85cb0b9e32f47ac8e9d002a023cafd9595012a316c0be8e90811f3d6465e93cf0ece00041d4817d225e023a7d5d3891d49023e0478061137a3e527acccbd279e1d943b3857b0c861ad41a58f591f2b1ad47c6d28d1efb52fc9b74f59abf63c5a65ec70b0b7e05f42bd870b000232f47ca4a539e32000401a8a529d63316c748441988323ac2748c001006a594c7774e5f9e3200047768eeb1cbe3a42529d70914a63bb278cc00107da0fbc7be4f17802e0e043fb8e9a9da357a4afa4e95800202347d58eed1dd6397e0048e4c9ca300047288f191e2e002474a4a53800200d43bf970926ce3df47688a531cbd3b260008f8f1f023a940048e609d5700047ca83ef00023e547c68eab0012399a74dc0011eb23a6cae38ec89de73b6472690231de516d62d987110b6a1c52758ceed025a3aba62dc04500863ac224cc06700c212625acd11d16b12e0eae68c5a852f0a5c5c1836719c913b627684e51c8d1ab636686ad056654827b8c4ed21d908be117915c999711149bf4c2d87ca0fbc7b84431999630b421890fea11b1bd418e4101844e0402845c1b50579421e066965ea0fb41f48d650859a36157c679507f8cf20a0a139c273231e455413e9018a0fb468c80c919b22a6433a83dc5f327250bbe8ac82ef213d21fe27a869f0d6e3b6a048c09110fd1a7e34f86a509e941e64269054a0ef1194a6b507580023a9476995c71f1d41c6acc806f092540a66c9836909050046008845f08ca40a2835c0d72529332e09b8cca817302e43ee506984625bea289c5130a2201ea831c6110761184e5558aa10aa62a7a05cc613017141860018c26a0b71b6cc1f47f786d21fda6cbc58324c5120e2418d96a0ab0fcc2854717a27e1c5cacc83daa0a7444cb9450518af642f4a3e406f80e201ba827cd6b08ea3682824c36b196120ae699882b11312b8e57192eaa08f4cdc59948138dba204a822d0550b11410e9688621252d3ede35b849b079a1b7442392d11f6d35068218d4108fe3662821c4792959410623c91faa04b11d4bfe50218e3e19e4125930ca0132ee470d820d196910ee250843aa007)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1884bb188352eb10cd62af983b276d0cb69b8970b1b6e5b0c645431987360f4a187c0ad1f9d0c061b68a7a85eb510cc1542e3914e2eca121cd3b04862dba165c35319b10a1667288bf19a509164308d18848731945018ce08483000415a95891c9108260018dc283ef328c96d41f58aba10ea0d9c6791ff106463b19894831f02647a84189817a243201bc12b006d005e3378016802b144400a4179860224ba0b4d2df0d1e4ca2098c6c30d15046e2428284820b1b340fb40ff8aa213e2078c64f0d35035636285dc81471b8417a40a1826e251a04ac0331211023e3618fbe811b1ba44b6407d8ab64a2a01bc225065900861f49202802f0d9c95d40158d3e2c0a004c6c31f59000600a800100c2019c00b802100110006004807d011e02540b98037002e0054027804900ce0024000808d2401025601b8017002a019c00486a90d66063c90081992db1023e01b8001075244bc4dc8014811b3b4c7b98e831f0212fc8a9407d806e00041d4912f002a005c027804b0012143c19a85991dcd00de00b8015009e013402580090d6a17242e58181011a1c3438495a92222419c74c896112ca25245c682e309d5005e00a804f0096002400080a1002e00dc0bf8f8f1ee63af432d8ea4806f005c00083a9002a190431a8457011d005e3518009002e50fc32186b502ee0d2c0c08036802f01f400b8499002901f600a807d2b1e495203ec015009e012c00489930306138419a87050d6a060403e806300ca1aa438581a5277a0644947401780fa00544c9804f0096002400083a90b5616cc2cf912f002d01f600a800900020ea432186b50c6a023439c808f223205fc0ba807c811f012c027899312cd023635180090c861ad431a817703021cd403ec34b006f1ad400a80650b9e172408d40178e0a0cd200ac017001204c400a40218b5e125a00bc009002a038400b802100f9005e00b801500121aa4351859d0b69005e01b800903021ad488889bd002e00540468f7d0a920412046c0370012060435a911101a901f691c9254806f002400a80e10c6a1a8c00b84070e1a24ac0514017801200542d481c5000218ec35189bd02ee06040c1871301e229b4b3d983902d2028400b8aa31f223d6c7538f751daa0cf409984b301d6592467e8ce715c64b9200ac07d3126002401b807d17fa023400a863513aa26f435a82e100020ea42e48f491f323c1cc4882cb17ea311203ec01500fa023600a8095006d00564de8037053600240c184e1030200041d486b50b92173c046911104023a6404787091df20e3c00a95bb1815023e00481810306023431a86b522221a8c39a8f7c811b1c343878191011d00de0109255006e25d403ecf49071e3cd201bc02124aa25d435a802100120604888818309c21a8c35487150b564954ad58e99011a26f40bb8f7d256e150400b80f10e2603fc309855306a22fc2010c00902f2062438580211f1e3e6401b81b3031e574c03e41b380021ad42e485cf2d5e05fc65f8f0712663a92010c70b032200820c4cf9b02f300240bc8183137a1acc351818102ee16ac38586a90d6a1abc2e58191251a3df495b8541002e03c40c481b309ea13c40908716836730a41618355061d062600085c91f3a398c8118f0882f31aa43518711048e18d439a80090d6a17242e78181137a046e0fe8f8c81ff3ce47a583891eb503c635486af0346067c22440d58d4618d4051c735137a3df204ac70d1f35023e00085c91f42399c8118f0c80130a6c004402180020ea42e48f351f323c1cc48904c80130024010870d312d023600085c9183e5e9c602407d800217247cc8f0720463982010c0951de900567a38f230d023d32004c08f0b920024ae98015004205e403e808d0e163e6a046c00902f6008600a80092ba600041d485c9011a1c2c76b80211db21144adc826e8043008400a8ed707263cd2046cf9b0043002400a81852ba6008438585c900f900860048015030a574c32186b50696051435486350d461c4439a89110faa3cfc790808d0042042c7be408d808a000401a804b009e106405083931d8639340fa852c80fb035476b80fe8043254c06b8ec6802b0024ae98145002a00041d485c90b96173c2e6802101e25bdc162832f2b2a023489795b102f228d4016807d1f023c1c7308f1b0856028a046c00902f60086010818d011a1c2c01080090b92574c06a839305363be206ac0010b923bca046c0150042567c35a86350d461cd400495d30d5200041d4864108a61acc2e485cb0b9e152c51a89172ea20cbc08595951d8e06cc10440218042035477740219e320024ae98015000200d42e4808d00421c2c06a95b11f1e3c1c7cc8137045a174c519965281ab06140044021801206147cd400981aa1c2c0c880210012057431a89d51f2903567cd800981aa002435486a30489035608d870b01aa00840be8001075217240c88f3a82373bd406ac0091dae008406a870b032205f42e480ff87263be206ac6a90d461c440048911012b0e4c79f4021831600240c38445001200542474009802a00041d48f19001244bcad880211d9200042e48a351322039c7d58f8e804341d4004c0210012567c385829b00020ea42e4817d03223be41c98f3a8013008414d8f19000205f472f83931d2e3ccc79680091ca5008601082432592061a010c0210e16190c35a81890696) (ReplayFast.packedGroup 6 0x31ec6718b81086661dc3ff8253069a231c0a7854d256a0c3c0df42fd8a8e05a4122936d1a8e127c9b883810af6193c240832d0c86231c2af886119162e4cbac847105f9120667a843318cd0bf67ef864f08221b6c15698770ffe231c462815102a65fd43fa86910b8a171c7ab8ee31ea60bf42ec876b026e41e2122c1690a76151c2a2815d048a38846b68481262e32ca240ce1d2d86231c4308bb71a32368a122c1690a8e09146ee9323093e390c66684331b6d09160ae931704890bee95f85b0848b151c2a281690a764f2c12282fb093e05742bd848118f62e041b684330b62358c7808c0d06b62ba22d8c66b0aba505c317834c8903151c2a281690a764f2c12282fb0b62151c0ae862d06de190c2af857b1e02322c1b786430abe0a3c25f864f0db65b0c46388c51186232c43087f525fa201cbac93b909023064192949d2c720e5a316cf01168e0d6c54745b1893e2c6c65384331b350bee6ab8c9917425b0c46388611a32363a122cde126ba36241228e050ada16f42388bd5051e19bcb628d890c9e104424f8cd102ba3c043738c530b621b1c1538325264223049dc8dbb29360bec34a97c904962cf217dc7f10fce1e1c17d862d1dba3cc49ad9674848b2f5432782450b7a11c4bac889525fa60ac6dd42458a9a23046dd824510b916c63278821112610bc34383af0c023f0471d41698a7605a42d88e1f0d461aa61a98d1a8d4714ec6e386bf0a8a35ac351932319611a8e5018bb48b6305a429d85450b621a8c16583530d6633aa34cc3530d465f8445892531a0e1b6449c45b1a64605a42d843599a3e0d6459045b18a76151415883410d7e16c45268c708b631afc7f696e916a617c464145378cd63fb45d286d925b50d061af8afe856335bc6e586bf0a6d05a629d854505620d040b4974f0b621a4e1a98ce08b63104432c861f0b6222fca0892b928a222e4458814f24a65bfc1b190850de22e422d8d6a3050b0d4c6874169868215140b483530c9a0a12104c35319ad05a6158834104125cb4208816907f24ae40a794111162494c45c86bf0a9a1934349889102425bfc35286b706c616c434c837506b22a0234cc4f30dea14f4048832f06ba2faa349d4111162494c45c866b14961044326869306ea0d6454246938cd6292ca70437586ea5fd434a92dc87f30d4c3b143ad86a633e2104c3410a8a1c4c15883410c161aa42a292b9029e0fe41d6820887f304840dd84f307f2000c2de42098412172c5d643ad800612fc35f85cb0e2d0d0699182b18a8a0ac41d682430a8e151429d82b1075a4f2c39d8525068118ee35f8a4c8a4b1afcbf088b10ffa494c99088b9093e5cb432687f70c765ba496e86950d32315c924851d2fea2d3a1a0c7f70d5e0d041a98c5886831044335864d149a55ec3498691118e230c43192fd0a4a0d043b1c35f158d1cee2a282b1075a000c30543ad82ba0eb4c4a86b90e731ce41af8abc8e735a8c59786411162494c3a08ba91e022d1235cc15d0d710eb61d687390cd61afcbf088b124a65574b96835f15611ce639a835f15651cd6b96866b0c9a5b0c1b688c72dd21a44360835f15b623cc124986518210eb6001868e856315141d682b10487090c30f470586a63192121c6bf06a6090a30fc3531a010ac61d6853b0a8e4f2c2a2974d02ba1ae41588c792d462cbc6b08f0118150ac635f849f067619647b6900328a2504495c88bf0a9a22e445885bd104e11c4c3c968701020eac64486db1406187c157893b056260b235ccc971aaa2e7cbf28a4b140637043608f0118450eb632685450af60eb41c087050fee19ac8f6910d026e1ae435f96a30c7620ecb7497e10a9a22e42de886108e21a24c0080cb20d20a3c49346b9ae5a1ae435747058c161c14389c35319c91c164bc85cb8d7e172a34dd0ed2221182e1a98d04875b193429d8547279615140ae87050d7e1c4cb5197e1117221841d68a4d169a31bcbac847124ed0eb635f97e11172218441388b1116e19ac24f864d082205a44c6869b0a9a16f4238868930f25a1cc0083ad075e08c4305888526ce256a389c5452e6e151c29d87050d7e4f2c39a87130b97172ca2847359c961044326986504920a6cb6894111e7a4c1a38bcb9510662eb2389c35d16911c16347972d06be2bb2378ca3d2fe91ae6725864d1b22339c63f8b85164661dcb748253118e1a4447946b586ae309a359c5f116cd1abe1a98cd48d5b156c66346a98a9a5142314c6290a791a8e35f869f86a633ea34dd2530b861b5c9889585114a0d8c12494948d1f0d7c58546438c862302345c6e5015d196e30886f08c87217c46496368b97172c66f46418d7e51a4397463b8cd6612a31aca872e4d184e73d8fdc8beb07ac00445dd94ce174e985890a8b9f193c32e8b3a8b9b0a3c939406980d21c422e5c54d301d17262e186750c6116d643b85d481c7038ca95459f976e0a3c70e452d9b6e0a3c5c944ed8dba3eba000c00109d913e600086ac89ef00047e344f18002452a275c0010e75139e000952089c700043f544e180021ea226ec0012e05115e0008e4688a7000426e42d380020b4a16ec00105b91146000965888930004273443d8002524a21dc0011c591066000956487b70004a9640f3800203ca1e9c00109c50e2600086b8869b0a3c33c849f0e8a231c46192b510c24bf4b3a94810a3e)) (q (ReplayFast.packedGroup 6 0x4bf43bc931b25820c542a0858723f633640e481c707ce21d428f808b01da18bc310815505025d8c3dd9734862b044466a871f135633745618de50b821b0c0d9976d18a90c3e1ad8ac285fb053c64d42978e7a0db41b7829726462d3216fc2cb1ac60abc3b382cb1ac60abc16f835b15b90b7ec108c00812302442db41a983524a82157c2b11aca0abc5bc836f1ac20a3c4368cd730ca0ad4b39863f04b231bc56e98730db619440d9822b041a18043ee8d5e85970d7c56e42af855e358c600836115b90abe6008d5d055e21b466b42af93923c749918d5b18de2de4157836b1aca18ac6a742b1855e358c1ae8c010e5a12ac15842af8ec20aba158ccd706a6358a157c2af1aba2de46b0848f1a820a3ca7142af83a20a143b2837f1ac200140349286850b1d942b7947284ff4cdca9b424388f2237a10ec64d1ced082618a8f7083eb413c23f84791a850226302808882d349a40da9438827719b444440e7829e07d2044c7f702d100a607185a30052151429d932325c6143c04492570cd61a6418d864d0d7e5a8cbf08209117222c4208925301ce0d7c1ba8ac881cf5a8c5b2835115090226971974f0d520a14b51861e8053038c287824305be001429d854505961a3c07184fd0a1e090c16f80050a76168c2c685150a2e151416582b105fa1cac35f981d01123594a0888b7108212d425c83af1bf21b2c073973f09ce00a401383db0dca58a46ff821d04460a6c0ee40e79aca504445c92b514361afc0ae81bd03760d8c0568bad0be20a3c13f820b02750226071850f05be001427e858d048614ec2d185450596607435f85a105620bf40ae864d0e560cec38e86e110765f8445c88b7116221044239321055e12d425c981f2e6604ec088973f09a64cac07383db07365b4414d91bb219e46b479e867f0a3a60b404488628277057419d81bd0376353405683630d7e5f8445c92b510764ae41d580eb305a022409d8b9485fb0d7c56042b1800a0ac2165c2fd059618ec39a42cb8a6e0b2c1a042fd8cd60bf435f97e11162494c29b97cf06be2ad216fc2430a7600e42a282df1b8e1ae46ef42df8486038c29d850f007205742a282df1bce1ce470142df81c614ec12180390a8a13f438e82df061e387c6c3865908221b845e9832d1c7e36e42ad807d28160f24a3b432d8c2a2cea187d6a30d450b7e66796a31961090e071850f0b1a168c27e853b048650e400287051bf60d4c6878d1b19e6063c29e42438a761514071850f0b1a090c187832d0c16143c19683590c9a13f438e86bf303a0d4c4dd8ce51a2626dc20886e12fc24ae4a2688b71162053c6988a2b1082211c15781112e7e12d426980e707560f24c16942f01120b7a196c66b0c761a7c18dc6af14960eb2187cc690a1e19ac17e86bf2fc222c4929830f0a4a3272187c6d92d460dcc96e42fd98da323c5258c8c85971afc63b427b8fde24fca414245a876296a0c7c3cd00f9061e1b6836f16a105a65ae836516e5047e1af826e81cb0d7c56d40e381222894034c56f0a76151c03480e51b9232cc69b94390b7a2edc2cf8e19041a3a7c071915481cb151429d80690ade1d94371803927d616f433384710d5219348ad82cb0d3e4ba435f94110be222e45d888610d96176a034c0e50a8a151c390856f0eca1b8c01c943928e60d8c0348ddd199a2f446db8d391c7a127c15685c30ff2083436f8e010fe639a462781110d9a50cca9a40698ade1d94a1c8e9f0b7a526c0348c7b170209ec6c04069807215bc3b2943928e60d8c9f58667031e16f42388e9f29361b8c390864f02d2047cb738b5b191633241298fd12f06330c44986cb00d1047e3908765007215bca1c85bd29363a7ca39836327d6199c0c784110c9e05a423886e3023e0a3c12993091b6a3f4471986cb0e22180434388951e7a496208fc4110ade1d942de847127d618cca3994390dc62f3c36f82450d761b0c46c87111792504c300882505fa39a408f9557034e061c8ea85e685fb2e4c5e78bab2aa2156c18d4245a8722f3c36f85c3055a104424f93eb0cce1c84aac824f151d05a65b8816918cd063e3908d5719322e846818dd90822193c147982881cb1514072856f0eca00e4a1c945f0d261c8432c835318ca2dbc29e861515a503962a2856f00720394357849f0d7e19343908765287216f423897e1117222dc430975916be2d34a328b7c81cb15bc07284bf0c9a15bc2bd8765287251cc2de8b8f293639a446684710362015412285cb28220d7c45c882710c261e43448683100a063c81a830f2009091674f835318b22d8c0b4c27b0a790396326873d01ca1abc35f80032fc216f445c847110c25d641a98b5e81cb19343b286e3287216f45c7847101ca504445c88610d06180438887190d9a41c2072c3530c51024629d854702d2091404896ef1a3902462a381690122091469c83511671024619682fd048a05a42a385450af6351c0728ce317020a5c17d8d630ada224409086a50d6e13cc1e486e9069a3604048832f19dd0d364438601069e5d1c60640e58a8e05a412282fd065a351c58d864f08221ba41a693690c8615342af94c11122048435286b709e62e4c7de80e51b6a0cbc048434d96e20dbc321855f19e90cb617e824502d2151c69e935d290a4dea187c13720d10bf62a3824502d215149b69371070215ec6a3849f05fa) (q (ReplayFast.packedGroup 6 0x466cc1991a302660e6c23484c1079e541c40c4057833a00340cd90190b8a417c09e918f064e064c0cf90cf237203ac04281cf067a05543de87bf0f4a1e7472d918100ae119423491ad252a468a02bc08529ae02dc02b827d2e2e45541629632864f0bac8c785c520be00340c9819f0242433c8dc962d01d6021419e8383064e05548c080590f7a1efc18587d70f3a4554399827d262e5e1c2aa8b64864f0cf41c1815523021efc185879d2c4a455209acfed2e7900368db800d03a243da02dd4eb20310036006909900b603f60d88db280b7071400690990096406402d90cf064e04d407e91ac826b06147ee800d21324ac404283ed0b1a46e43a58465026a062429b918087db071400690990096038a193d01900b6433c05f81c50a8a15ec82f8405025e072c3e0879729ae0c9c8d68465255a46e4b21858d30650c9e0069099009603f62d080e280b7003426f9098801b03f48db800d235a16848d9858f2372131487b81290af60c9c82f80e9241a1eb43e081cb00b61432193c17b030a184c867400d801a46dc0c28fdd001a03f487b80cd025246dc2bd81cb0f821f0c3d6936707da58f404f919b0846590c8d18427237225341934427a36e05ec2c690cf174e46ca1f6d1b701020c9e0bd90ce801b03f487b80cd236e04a42bd8f411e7a417c07483271fba072c95487c10f861f1c3cb87ad26ce1e8c405881d2b6e57bc534849d0dc20a9cc2886c70f0e1a7444a883f084e406402480e309fa12d41f6842b210258f4af987c9091a003432888b52e21109eb3295a72c6201fc213842d1c2e0272193d05f01d203f487b80cd236e15ec7a08f3d0b2646cc2c691b90b3e0f5cace87c12c722534b0892a90f2e132426691a3054e1b1c1fe8787107e12d4840821f064e46040a692e70b79167e2cf91b68b2703f487b91b70af6164c2cfc17d219d164e27e905f01d20334b1c92a9097e131c2b5983281fb167c2d490cf01da46dc2c985a5237246cc26288150f5e4d9c3dd85c520be03f40c18fdc81fb03b407e80812bc605541aa980c8b8b06048db45bda0ee40622d8c17320bd16a60bb91b68b3f16a48db456ba84e468a29bc2d90bc5149696a87c08a43550c89d451d82fa3f7228ac3f307ce0fb4288d1b32346466c26d942689bf069c6d944dda31a137c8c6934e89ab266c7fd44d39f6241ba25cc2cd2e310a2e125828b0cc90bf63668f051db60d8c17e44b78a1e15b41b944a793d612261a9899c8903025c7fa84b32065107e19e8f66882f3c0c7bc441581da0bdc08a43db8ad60e8a1d6c675041a17ba1d5d00f05e63ff21d3c50f00090e8e07185b886eb038c2db437380964f221acd643074e1444279423394b61b2c2f2973b05a608ca1a6c11129390cb6196829d8ec24a1414e85750a9a0c3c3b094090dc60d3437187610d9250242a6857506a2336c68a80af1a410d363648b1903ea02bc570429d8ec20a72187c30f19fa0c546e9831b065b0df40ae876129510c6e6e8835f16010c56580831506b6307a18ac31b173219e41878cfd13e61b3415a815d2ce6061c6488b010db61ddc3a3820d1186373497e8f0b1b7a0cb46e284a106be3744b428314865b0c3c67e8b0113e63c741af8dd08637153418d8dc50abe362a18dc30f19fa27cc0b74315a67a354a187c35116010bee37384dc852f0d4455041f5a50a09ba0e3c4e904dd05460df8a890375022e253841f25d90146492804700a2022c9918c728117011c16f808b052e01440a881f50936127425082fb038e0d6c4768f1d15bd0bee15a97b31aa1054627485470a82359c0a88d5283eb0bac02382df0db2022c14b92dd118a231c43080510236071c73581f5178a180415a892502a635cc3728457096200ac1d198730bf907d64928ae082370a9c08d41c7924a301208dc71f12aa044e1ad826e808f071c028815301160a5c33582df282e105420b862f17ee12842ab86d925ba2314423833b2646011c93f84d5138627145bb8c6d01da0a3c456820b3059011e991866b05be505c20a862f257e155c2bd86d925ba230c97e88c5108e231c43092b50e7a011c14d89bf0af2123c69f8b7518d62b6498991a926360c6c45681132e46089c08d41c780a2054c16f808b1aa207d48fd41539142150431c89f48117014414b82df0676274478e8d6b124a35d436c855d0e8623243bc88c325fa231442384a10a424afc28f8d55082e13fca25931b24fe16140e480ed07ce0554244881d0f7d0146045805106a22b9a028c08b065a01441a88ada80a30c3c02881530ece60820a9c35115c1054617d8b7a80a30b7c30086d9052e4b744628847061e0b142ab927f07920d441a682df0db2155c96e88c5108e4c6c27f88c325fa210446392b515be60fc64d815302a221cc20a91fb28960c5424281c704de4fcc53f83a91f9e005c25b80b124f2082c028879a869b18042a08447135618cc13796990c062b92196c2df0db20a5c96e88c325fa231442388c710c2022c187871f178a2b6c24e892515c2155c98d8111063615044d58de504de2abc2e086c324e10c6e5e28ae105be2b7c43986212ec629fa18ac8c5108e155c36c931b093a2104461871f0b821b0c45182ad1d950c3e1a78f6281170a5c16f8b5f0cf2265436c830f17d2249466a8cdb19c2127427f85571a6a0a3c46388c51186232495a8861108e) (ReplayFast.packedGroup 6 0x4b4263841523461ed43d987db0f3a582402c815b042246b42f4969e80b7013403891b9034640640cc90cf000e016c8d98089042e17a405b840708060ff4069408980b646cc0268035097e015c84c80712372066486780ed034640640d28043000e00ac0ea82bf03b644ec01980890426348c8d18f29010a101c20191ad233658841cd876e811301c48dc81a5231e001c044821a81a7468c8d6919b0736239202dc071237206648678057213203b40d2918f000e04b402d87b305e204548c082eb042a516415f8089a4d2022202dc035097e015c84c84c72346016c8dd812d00e246e40cc90cf01da06948c781a32032001c00680d307f646b40ad96132276076c08b93e081a703b40d2819901a6085408bc2eb30ea0454084c7af0f7615e428d830281a700ac15f83dd24d2084c044405b87fe41ec2f98fee806b01c48dc8199219e015c84c80ed00b646cc40a87af006a46b493181a320321ecc3ce808502b602c423a83f0816f001c794403580ae426403891b90332433c076805b236620543d9881b034640640428043000e02dc1f1840908020fec8cd91a3006a0e6c18c80130bd207740ea8216816f01c48dc80e100ae42640cc90cf01da016c8d988150f5e0034248842307e1016e02b909900e246e40cc90cf034a463c0d19019000e052c09e805b01c201ec94e915504fa0bdc4949323067a159a02dc071237206640d1813d000e016c0278f2880b701c48dc81a3235a056c02b90990332433c07681a5231e40640068f43234641f402d83e7021222f43d9905f05e2246c8c0407180ae426400380712366052c05b90190092034c7aa888300f646b48d184030996466c184881f0f6e045a05bc0712366015c84c8007016e132c8d1804f07fa3ca205bc0ad016e01c48d98139027b101c20183fd20f904e60038f29016e015c84c90cf009e468c23481090f66045e446934482131e7440d96312c421f647ee91ad07aa466a05bc5b1032a406405b91ad08ca056c03891b30296015c84c8007001a049c07492bd2346013c1fe88832c3a3f74b18879b0f62045c25f9282816f065c8c78195203201c48d9814b0a9a015c84c800701c2101c441929d00f6468c8aa84cb04fa0bdc49a877d125101c605b90cf02e6073403840b780ae426426280ed102a1ebc9b387bb064e3f74040819302aa068480c83511edd01c60cb918f032a406402b9099098a13f42a6800720be03a440791ad01c202dc03d929d06e6455413e8934800f0e0c02b8006808b4dcc9064007a132001c86780450646065c0b9838d0972417a003c045000e042487b805721321714006905f1f6612fc965400780e2108c0228323043e46cc09c813d2132015c87b81591fba001c8db415980ae43dc3c6857f02b1001e2118445089606148d6919b3066417c06694d3000d04f602291b3027201c4211821f008604f487b823526ce243c7ee82370f660ecc8db4237808a03b41918e8505e63a4c8aa4235808a01c4211813d21ee03b40218139043e1ebc11b82f11d0a46e48c782f3036e455480c823b046a02fc8dd913b07ee00cc3bf413d81da04e41f887af022e0bc4262813c87e34d9c3dd83271fba599480c81a103250ece222844b235a421c8cd413d8766463a038c04500e2017602e90f680e3011402b813d213201c480c81a1231e0bc43d787a30f76064c7ee817f1cb6417a0c9d18f00ae4264040841e80e3011402b9099025604f4191821f00e201e400683271fba064c8dc81a5231e0e341788f650f5e1ecc9b385070922599423991ac8327015c84c91b70302417c042812b1cb60b343d0980d1b9e1e5c0c943b3834a46e21c1c045064609c20acd08b23710426022805d86460714138405ba3464ab422f81a32371011603a807100f2460475b823f048e45548dd838321ee01740d883f1235a04248d18045084646dc225919b02b20e6c1d9880d102e587cae692ac808b46b412381b1047e44ec038807900ea3adc8aa91b7043e05f48678045025e061482f4045819a00cc02287730f2e588402d4109a302091c02e81b1047e44ec019807100f201d475b9155008a0e0c87b83f1235a033410f8109001a594c2c08583237246cc26d83bc821301c40328079025204dc09790992366417c0778ec502110fc602e8079001a332c8db43d5801a492a0d8d1bb001a0fd41f891ad2496466a02ed181070643dc11f807100f201d475b9155008a091c8dd8fdd080a01740d891b9036a06bc84c90cf07aa0fdc1f883eb0a210f5610f807100f20034b2d861b235a108c24843cf9fba020489d85e32bca1e3c3c587cd0f7254bca6341b1a3020e0c87b8fdd018a08fc89d803300e201e403a8eb722aa011412391bb043e109c8d981b107e20fac8cd91a3073e091c11f80790e0e598a0d8c21f2302091c8dd807100f201d475b9155008a08fc89d8033070643dc7ee80c5084e46cc202805d001a1dfc9b391b7079e433c0d3817b213210fc82f405da1ee01740948137025e42648d9905f036a069c18381b101de46e486790ed0212406425f91a303ba0f3c234921707a9109e09b83f70afe594a202c38307db36cc87b43cf9fba178caf2438380ae426411f913b00e201e403a8eb722aa171482f8f610bc60c9e0c191b68327156cb18413d80ae426407680e90b62433a05bd05f07c6101c20083fb2366)))) (q (q (ReplayFast.packedGroup 6 0xff4292408580e246e402b909900b6417c01a90f7019a0034867959d2c222534b1c91a3097e0ff41de8325230101c602b9099006a43dc06681290086003c80c8007035a06dc28a90cf231e0f5c1c596110f8e460417582f70e1e45548dd88db0a41016e01a90f7001e406402d805da37206dc6d9405b801e406401a90f700b6433c0d58db280b7051c01a90f700ae4264094800d00b63f7473d878d097e10ac528919a80b7015c84c800f203200d487b800701a24b9c44184032346466c26583091f961d7a02bc03521ee003c07e9018801f00d487b800f219e016c0d39099025206bc8dc8057017e00348db817b02fa417c7ee807f0e9646b420380bb077a12fc906980d0f5e0d6cad0405b806a0fb202bc00f219e00d487b8057237206bc6d94057806a43dc8d98137001e433c8db857f2f7a1f043cb805726aa147202bc03521ee46cc09b857f2f7a1f1442887c326ce1f043cb800f219e46dc05f800d1e823cf48d6817d1fba01fc04f809d146e58c432e824b0cf611a494091a307de0fec28584bf098a0f7c84c815f02d22a8a007c05b0d9a037484c80ed006a43dc094814f00e2034c0078085017e0104003800d01de1ef43df87bb0f621e743e1875f00ae02c40e584bf05d601748c0814505b244ec01980b722aa5a8410d808907024fbc28c40ef80b6053c056803501ba06ec84c80ed21ee04a403880d3010a02fc18181550a360cec07795ff29ae49e425f879b05d61f341c0875304e21b347a180f3058a001c16c82d522760e241a8810881df00d487b80dd213204a405f80ef0396003c076808502aa094c19d83030a36016c36682c5029e02b40dd807106c6034c7a1867b00ba460416c82d522760d4419f80f505d60e043a9857701e60e2408a875f0dc20be473a83cf0362140438791b2822b001c3da87d10213531c8aa825d043503d616c913b05aa1b34162909901da053c01a90f7000e015c3da87af0fa24d9ca63841722aa3f741828b83042a086c2bb802704ba4a42077c00f01ba4264076808502aa094c02d803521ee04a4038836301a602fc02087c10f8e1e5c3d680b10ebe015c15683910dc219ec8c082f905b202dc019913a80b7003401a90f700e2037484c814f015a06ec07780f501a6016c91940f585d60dfc084805681df053c056803501ba06ec2a6909901da43dc094807106c6034c0078085017e12fc2bb875f2c7257fcc0987af0f76055419d8381022a03d4209867b006a43dc7a1811701de11441384117905a4d1c97e89e92eae0d3c6134115806a034cb40827081df46cc2f685830839037603881b52372034c0778f4325621b348db81851fba02ec8ea82d5258e178c22483a5031101c6069800f029e02b401a8f43231e06fc0dc827d22aa0af410480ef00e1034e0078085006a43dc82f812f01d6034c84c80dd0f4225bc3dc91b902aa06d421c40dd81a6426482f803521ee04bc00780072e2e0b1406e82e904e1037601a8007231e0af413e813f22aa0c2c19c40d3a0be03ac01a90f7025e00c40a7800f010a02fc02080ad022206e41b180d30f821f0c3e387970f5a1ee43d180b10ebe015c0aa867b0dc20ab405b82531cb60be2069d05f01d600d487b812f010a02fc0e580590f361ef4058815501a61ebc3d1834f2e2d034e00782530cf6053c0568035022206e41b180eb21ee04bc0188085017e01043af80570dc20ab41a78b4b0f4e02dc1c882f8816f12fc103820b255e004c1f183cb07320f648d14059806a43dc82f812f001a1e943d8950b2e2e1d7c02b84ff058a0c9425f82eb236646040a695990a31003e0a7803521ee02b47a08f3d1caa1e6c3cc87a50f621eec007820500b242640dc81290ebe015c1b186e1016e417ca85971720b20c0a05bc0b7017701748c040b7806a43dc72a879b0f62016484c805705d61d7c25f80ed0252003c3cb87990f764d9c05f804100b60b9c36682d9227600cc20b80890e1e3f748dd81b1045a1dca044c03521ee46cc3c991a30b0646b4ac9969e80b3003c01a90f71caa1e5c3e08f4300b202240da91b900ba46040bc80bb236604dc05b40bb81de1a8426c83130711017601a805c816f15fcbde408980b2003c01a814f015a06fc15e820901de3d0c038c17925f213944af838880b3003c01a90f71caa1e6c3d2905f025e5c5c1628059057a04fcb1a4059806a43dc72a905f025e1e6c3d29717058a003c003831105d24604b0b913b25562854944403d87d20282007c03521ee48cc01a90f7010a39540079155007a44ec3cd805905d61f3402d82c5298e178c0c291b680b70514003833880b31e643dd879b0f4a00d402c90f6807b00d487b8e550f321eec3cd87a5010a00f402cd05f025e03aca98403d806a43dc01e82d9246500f617592b121320bcc8c081450fbd003e8aa803521ee39543cd87d70f62396489d8057213200f400780eb041e417c11782d9256100f601a90f7007a0d8c6d9403d806a43dc72a879b0f62015c84c87990f764d9c05f918f246606d48dc803521ee001c006830716aa15fc2c091b3235a101c01e841701ba3f7202bc12929b500d602b909900e246e40cc81a3034a433c80c918f010a00d43cc87bb083d00d602b909900e246e40d18199219e06948c7803500b6455402c91b3203209f400696090176056cc3f91ac80b30bdc80c827d097e) (ReplayFast.packedGroup 6 0x4208bc04f00965a5208ac9eb02130d7c47840bb86c607ba04bc767012e02ea080c04d009217ac806846122d903f60278049243e40ec230922e817702ec3b089ec81771d845238a6f08f229bc030804f009201944a282a1051e467425680ba81eb284c2b88a2881db1bac5078571144d025e3b3804f0096025c4ec89df13ce19ac07a84f301da13fc4ed40f58d92277c4ec804f009a1c24ac3969d2d1e50fc4f189dd13522702076c04f009613cc4ed8557244e03769af85490cc65a144fa895111e20d544ce4097809e013400f80490096019c36480dd01da03d4b4786e706e65b6427e87090e1a126c35b943f063a0efc04b93f3146a03f44c0843313e103f607e89cb075e288a07ed75b086625f207ac049009e012c26a806300ce1464819890501de11e490884c711f903b606e8061009e012c03282a3017603b427e84f301ea0a4c52040f5852603be50984ff13fd03b6030806505461cf406e80bb009e013402490330e12561c149969d2d1e29044ff8b332dca28a206ec5590ac2157c505968f143d02ee02780490176468206bc003140d034e336980481a3154496140cb8dc61d84a4340c58dc61d84a4f40118022486a05dd01708c246a205bc29b2da2001a05ad001175102961448b0681130a3c04496f30665028614d91b080d34a1c0e88068813f11fc7cb40898dbe0a3c99c83ad25a2188c7dc4085847a0a82038c66d081a11dc237405da21605d47f04059a2be549c3884057893e1044a1140458aa6217446386970a3d00f6149803280772174463889a806f0a3c019c29b000d003e0199005001e060c81c4035a7b6001a007c033200a01c47d480372036013c815804d201e012c7fe8063003a3fdc01a9007001e00ec83381ff250a40fc2f587df0de625941ae8a608077007c03383c31fee012c7fe82c514d21e9c026900f006a401c0938033200a013c815806500aa177c81f822707d63c9c6788006801f3ea4019900500c2019400782c5007609a41518006801f012c7fe804d201e00d4803800f20cd00ee027902b204e0f940258ffd024e3ea453487a10f4e1eac40b879110aa137401d9035098e12cc284403b809e40ac0258ffd024e03a42d7803b25ca108c745403b809e40ac1f2803720360134807803b2b0e40fc25f85eb063100d61358f60801f012c7fe801d00ca1744007804480670074032803d008a00f40258ffd0252013c815804d201e018c032803304420164813805729ba3fdc01a87a70d1a0f148184057809a403c01e804b1ffa3ea41358f6100ad0166026900f044200cc0258ffd0252013c815805507ca01647d4839504d61dfc7b093671fee40e4af2817b1ffd016602c8ff7007a537202cc04d201e0884019804b1ffa04a4027902b00c601840328067006a1e9c16d83c500b240c201ec06300c20194033803d072a3e9416d8059888a40e201ec2c500963ff401e8ff714d21e9c4088031025200dc80d804f20560134807801f020240fc02c90072a1a409c02e85d100760ed202ec01d00ca07f202cc2c500963ff401e8ff714d21e9c3e780310252013c815804d201e018c03280550442075c4a181f1078a4abc7d485d120620f94b489026807b0b140258ffd025200dc80d804f20560134807801f00ce0b64803803d00b23ea413589431cea1f341f2878f204e59340524059830a40e201ec0cb0532001a01bc04d00963ff41d5803700b2017401e8ff680bb0174038c181207101761c8900480b70e3c0034037806e0166162801d00ca53747fb82cf008b07ec8034037808a01640258ffd009a403c022805b0ff600da02dc04f205640c41f3804d00960eac4688ffd099640f42639035201e08940958055078a4abc8028599130e11ec4bf4059a062013c815804b009a0c8c18b8ffd099640f4807822502561ba401b831d0ff60acc46783c5034a401202bd4dd1fed0116027902b00963ff4263903500ce018c25f84cb2d0640f201ed4b7023100ee259870f206900d61688a68801f09ac16881f2801b1ffc05a4007801a00d487b800f2032015c84c8007236601647ee80c500b646b401d90cf035a46dc8dc857f098a00f4500844123360fbc050403d800e46cc02b9099001e406401d90cf035a46e4262803521ee15fc02c8fdd018a00f48d1403b801e406402d91ad006a43dc02c8fdd008a4d9c00391b300ae4264006890f084628048d184c7007639ea02dc059008a4d9c00391b300ae426401a90f700b6433c9a48d97097e131c2b5405b800e46cc1f9803521ee160c02c8fdd018a015c84c800f203206b48dc84c5014101160228059801e573480c4045806a43dc7ee80c50f86001c8d98057213204a40079019039600ee2bf805c800f00d487b800f203200ec00391ad0b020172003c03b006a003c80c80071eaa051c0a69181057a417c02b9099001e406401a90f7001a06ac0db90cf237246dc0228a01084611147ee890f00b21e3a022c00f2032035c02b9099000e468c265980d058a0b3c89d960b03f500ee02b9099001e4064003800d008a46b47aa8147029a417c8c0805b0076463c835888d036e468c26591b880b7015c84c905f01d246043d787a32be1011601a90f700ae426409480cd00b6417c02280572132016c82f803521ee03340079019010a06ac8c7838b2302053403891b90252003426591a30396)) (q (ReplayFast.packedGroup 6 0x643a88577008e1c043a480610096019c03e898525423bdc21e895906ae269203ec6eb009601f452e8a0f1476262410e92a10d82259203ec0610096019c03e898325423bdc21e8957069e268a03ec0610096019c01f898725423bdc21e895d06ae269a01fc3cd0dba19cc209803f271660ac03e885d10be140c2808831110222ec23588a7288211e423d822711ae183a023c6eb009e45cc023898b130625fc4c48987130a43f41e684a101fe476a023c72d0dd601340259089003a0d744a884ab094d007602380a3003a284c23c8a0a8147287c23c8a28808f297423c8a3a803b0074520864d198e0c3a00ec3cd0dc211e4077807c8033028c3b0804701ae025c5208a6f003e007400c801b13ca0374030804900ca274407382a3122602ac07e8a2902a60d444d640fd8cee1c7c01d8f7f205a469c7f4825f2ac1039e4e88a6f1482007c03385410e6228a44ff83bf08fa60fc52786d720c654da06ec47513a2035e2a486632d0a27d40734047812e1d8402386c913be035c23b89cd0a92198c4fa89a706a2241206bca4713be50fc4e6840d00c200640328905054602ac06e40478ec2035c02340ed9126600a023c0210a9a27ec02389ed138223c433583511f2e2674449932324a64c744bf404793f60084076804701fa19b4010854d06d24c7c463886125de600a07ec35111d9011e2a68047081a018400c8065054602ac07e4047808e26642b99323138e272c82d897c81fb19b4026804901ba23a40a9890125de2374078901104f2453a06ec64f0e3e19b4933829301ba2252076c66d00c2006403289d70c9e103415180ab123e499c14988951e5e03767958fd504c6496206bc47901b9028e04b802114d6290c05186eb14c215d451780d70aee27ac50b876d09fe281206bc47913d5028e3b480978042025c05d854d0b2e1d9c0518a6b01ae15a451440d7a66e230c45589fe8147028c2a68569145e27ac502849f2f2e4cda051c64d0a9a4cdc46388610ce2028c9778684814704242a680a301ae159407640f580c60184032806713f2331c51040ed8c9a03b4663835f1201035e1af88fc8147180c300933706ba231c41883cd11d6035cba39337118e2204ba283cd118a028c076c35f11ed028e051835f11c5035e00e806512c2253c36586612d9502ee3b280d6812f025c010854d0eca1d9c4f689e3009e013437285fd0c02279c4f5893106de59f49709636812f008405d876714c22974326854d012e27f205dc0210a9a1bac027804d0ece1b942fe86010c221c2c06b80bb01da03d449e892915ea237207ac36f263e231c430967d06be244a076ca6b14aa263c1b689410c961b6c147822a817701340259173063a0d8c15982bb263e231c43080bb136a0d3c4b840bb8176039e4d6834f12d502eeb3e835d1245025e6638569144d008605d87650042025c4f580bb01ce122400d804906fa05741bd8f9281cf3acc24440218176025c027804b0042039c07e855501da170c07a84f31412285cbba86fb13de0ac44d186bf0cb24eec45895ad126903d60738555022a03d207ec0bb0042025c07380fd08f2040408ac0050ae23acc09c8a2e8203013c9088049205e012c26a84f3206604b42638a093026057c86940fd80c6013c0248067145215c428c80ef2065039e50f86eb1476170c52197750df60c6c4e689a70d7e19649dd88b12b5a24da010c0bb012e00842a8855b1486282c7598353134d008605d86eb012e013c02480e7004240cc08a84792422237c38489fd020203f208aca6b0e1227fc35f8cc71ce22484324884b149d008604b80bb022a039c027804b09fa13cc509804f0092025c02584fd09e6285c00880bb0dd6283c26a84790c9a48446638101004203f47fa870b030208a208ac0e70092013c02584d5097e045423c8005133e484208ac0e7094212fc375982b10b6211c52e83cd0dba03bc26740e794860c6c4698a408177025c08a81190176039c08b812f18425a8c18a412f8ab6291c25f8063009e012403385191812281a08bc0e7012e046405d8115022e291c50e855106e613f450386bf16da29ba08bc097023202ec08a81172e5a284a08bc119012e045405d855f009e0134025837325fe1c24373870d2d3a5b6424d86b724ca0c7436d86d71311039e04b811901760454027804b01ce5a540278049143a4c0416585450021039e04b8119022a035c2ad84130092012c97588c325fa0744ac081ba817704542098049009629dc05d8117142e29ac0e880e7037502ee5028a77148604bcbab983f142e1b9c42f86db2db227a405d898e825f4afc53b4119812e04645178115009e0124502812f148604f40084119823204fcb4789f0827f046404b813f063604bc4f8413f822a013c02480110af6018c02780490096019c50389f113de14642ac853f206613544e384c727cd046604b811500c6013c02480670d7e04642bd8011027a28c42ac813f14121464604413f809e013402583730dce1c2438696d92d3a03f424d86b7144e42344a58101130a459c17691c6827b007c033853f077e5a3c09e85590aaa287209ec06700c615ec28c804f0092012c240818102f606ea08cc097022a04645238a1f2d1e282c97588c30eea5044bb989cc8233025c08a8049009604640e881bb02ba04e61a989a4825f012402581d13015046602780490a76) (q (ReplayFast.packedGroup 6 0x11c5858293174619bc12580e31ab25a14585835b184d038e32585c10e421044b5f9802808f04a402380e3118e19ac43086c90b9a600c084d43f0289038e2a9963701174c8c0c34047924a0c5201dcb6f02122d9401d8b67008e2cfc952835d16e1011e01d8b6702122d94373808a8077011c5b480e316e629f4149865116c25b2401d410981c62dcc0238b6916de34d4463886114fa0a4c32880d316c1011e0848b710ece29f414d804716dd0426071810916ca2d845b992eb11861dd45b196a328222d9cb7e8b5e82132d840718b7316de1934bbd8b670abe331c5b140e396c22d8c0da8b6916de0e9c07188b1264206d45b4876502d22d9c37193b72e6615345b286ed287204240ce80152f19038e5b780e3167e06e49d58b70837306d48058b6881c706d45b48b6f074e05a45b384130d8e0d745b88543256e03145af80e30c0211dc52f810716d506d60b48b6716c65d5c42e886116de19b423c979f14f905a60b48b61036a2d8a0b4c1b116de00140b48b68836b15d45b781b116ca60f44598b708363057c15c86d30ec23df20d7c0511af106b6a408523082205120d5ca653005069e1878e2714e635e20c9d7572bb6034a0c2c64f08fe5d6444a92fd051e19bc20880f1267a148c128825509461294c1641378c9e19aca0b855308fe121c4f490d529761d6c42f8829026e0fdc28481c90a465c947af884e82fb1bd427541798aea4cfa0bbc0511b0d03ce079810e82eb173401941459aaa2ddc147829b000e2b6c32880e51aae1d9c1878145118e21840698d3e828b03fc6ac8b7706de35540a2963681ff03fc6ab87611aaa00dc5bb4159a63200ca07fcd550e5a05646a78d3f02ea0c3c247847902ee0d4c66a86fb0252152c25080ff23c505de1be86ae82eb35540ac816f800a05a63b28021050905660ac830f02b70a143b2850f004105666aa85770b161d846ab83531d6633520a6c761256e447a045c15f0115051e36682b500c30184c324145861e156469f413f882211fc93541398c3207e4186412982523afc67d412f8cd249aa094c12f027204a46e54139972e371c147866f025e2494364830f287e3544c01889324a61d0409c413d972e4c8c2558aff0512323c6e586db06ee19e409796851aa224941878dc72256600a09cd323191d04be1a08dc88253371c5cb828f0ec200ca08cc5910b4e16ac2d18116812313a494285910b4e16ac2d180908017002c17e411780160dd208ac00b0745024600580908117002c045410980160f6a071c00b01c500a600580288173002c05c41058016144a080c00b10fd03f6005816e81eb002c4954077801601da077c00b1d41039e005982281bb002c78f40d780160eea05fc00b1e2502f6005832a8177002c78740ab80163c12051c00b0a69025e00581048127002c780407d80161be203dc00b1dfd01a60058efa80cf002c772406580163b6a031c00b068901860058ece80bb002c762404f801621ea026c00b115100b6005802c8097002c03d4049809a0124c06804a809b134c825404ba106160c85b4049a0de603485c401fa7d211fc42b401d86ce0d945a740198cd6024a007c5570e7a34d413f400b80c6002c00e80190016018c007804f009a285c4f7801f0092012c2a6859d0ad206e4504836313b619dcc25404f896e018a026c063001600640338049009616cc2cd81ba801f018c005800f003b0744024804b0375003e03180190b3616542c78068801b224cbcf400b8016018c2b4800d02ba003c4d2400d8032002c031858f0b3606bc0ae856d003e003400f836923e5002e00581c502e605dc00e8197009e0124025805d20ca47bc85391dd203a01fc05e80e9024e132c23494ef0161007600f815d0e7a0dbc00e400d933a4afc4d1400b803e013c02596d302be05741b1800b0ace269427989a30db21284bf6899c80175b4c0af814f0032002c00685470a921262006c363003e0064027804b00c202ac2d084f30146025a005d6d306c6007c005800d009a02ac030404d801a007c027804b00c25a54026406186a628ba026d7eb012d003600c807d1006232c00f800d143e0134b1b8a28809b15644ee400d9002217cb5280bb1006232c400885f30d9002eb69836300c20134024804b00ca003c00680d7017e45bc85d9037224a04a400582a1236902fe05f801e81af007c36d82ad068618bca2280bf8abe02ee2a989de81570d8c1a98a4319362812007c351120100362bd80ab003e0124025800f225248f485f80bf0abe04a40e587c10f2e0034b3b40ab803e0064027804b0b5a13cc051835111f9028e36c979a812f0d4c50b401f803e02ec031406780c2019ca04849280fb018403385430925015e32a805680d3013c0258c1480c700640308067092d00fe37285fc8033006400fc03f00c20194151801e808f0a4c003403f80c201941518913000e0a2449e402186fe01a200fd2ef000d00764a283691259006e1258ff28033025c00c872d0ed200842ba80210e921d44375872700321cb404b854d00c601942bb80470e021c34385807d05d60ce425584a7003a006c5208a5d145200fc509401b8036007c033864d0cda12c41699663046603d4a209141117221841c2868880fb00842a6809700321d442bb80470e021d24030804b00ce01f44bf92a11dee10f44a88357133901f6010854d012e) (ReplayFast.packedGroup 6 0xa6c2ee8006827f005407a413b8e463e7a05ac223016904de373835882070df4081408f8caa023a099c6b109f104763558fb682131c8431241079c76000c71041038eba0664a5440d585de0352075c55330a503568b082ef214e0bcc8df40c988a2475204ec4070b5e480204dc40d0cda193c413883110c2218c21a93c504be034a02fc2b50015015e28781168027034c02f88928007015c004800300a6026c0018053013a195c02b8013001217047eb8b731a5219bc1258cf700eb1c84133400380121514001809d05365b440f585d1226e0804abb8203004e45ec03a810f059a417204ec05715ae00247eb8b3d0e5a004cc4080b68137152433189f51a75020e1498db880072d24555824b18a2192c00985c11836325442e97570005017e39084130275015e009988d069e2aac02b80039882000c01e4057869e2aac1278013311a192c2e087211836104cbab866d0fd9014e3b480b68027146c00980530d6a3412029cc270a360272009c11d1bc10026075808300a6020c588849f002603ac36285c10e42104432a83af019215ec02b81eb0baa1e24695800910e221e4017809b0a9a13f41fb8829108a10bc25d813308e25074081810700be035442a84c320a9041e23889bb02d2093c33f8888820718240b440578106507404180eb00262c4406486c50d921d9c2a38b3b03a2180c02b8b370a9a1a2a064c0c9165611f457d40c98caa07ac04783551a51020e08180eb0a36020c04ecb0b02120d846f040838caa004c075810706ba2cf4041814f013a023c595854700061a9a04ec3af0caa104416884bb1086209c21789251f99020e48e8919075e195420886c50ba24ee45398c4910ba216c0f483f7104e210421b842f026603243bf9367013a020c6318ca8820f0d6c07540138026040e075808186b62baa009c01301d61b142e08721082204dc24f85d9075e39944cb9245020e1f4c064887110f211fc1f99321108a4ee425d81330102040c09f81550982130c1ce878705520aacc168a45124a29d20aac13701d6004c24f89970fa61b14208810708fe0fcc9228879108a04cc23b850b0ac6213209fc3af0c960d84af180d50f1e130c7e2413781d6146c08e835d1bc1004e0758013026e37842eb8b0a826f004c28d811d808e2c42009c0131b0d014e575835519c9004e24f80eb0d8a17043908411075e19547328997248a1f4c083887110f20fcc2be9321108a4ee425d81330102040c0298a450026214c3df850b098604740aa405381d6491443c88450976040c732887126424ee404083af093e1b1409989970fa61044083857d08e20fcc27e854d019200bc32a85c10e42014c09f836102d229d400988390f7e04da0b4c191282904fe9228879108a399443893212772127c36281330fa6104408383f3019200bcaf1878f123a1e0a029c0eb248a21e442284bb020639944389321277202041d7849f132e1f4c20886c5020e15f41f980c9005e19542e0872100a6004c3df813f2bc61e3c3ca883d0916118c22f815511120e7412b8770827f1c842e0849f08220ebc32a8e65132e03ac3628107248a21c443c87d307e615f442293212772020425d810300a6004c3df8db9026f4c849dc84110e4206d2009c0c9005e20743c8848b013a118c22f8889073a093400940eb8ba217043908c0f12ee25cc6138411075e1954857849f027e15ec0d6854d026e399492287d3020e0324438887909fa0fcc2389321108a4ee425d8133010203acb8b87a10f4e1ee440e8791255e027410f81e7040605a424581b588c60554127888882d3087c148811719e244e4aa79132826f303c09f8c2702d2174485788b90caa504409b8c5282d3309c32a83af082221dc413947f085e528c11680c907ea06d404182612a1e05a20dacc27075e195441394a3082210bc064887728fe06b42bd85d1215e25cc4bb85c111e6318c231848b107220dc9b38133107e4c84b6a826b2bc504ce24f83af097604cc25a41ad8caa309c1d7841112e625dc4608997281634ac42e885b045a0fdc4138841085e528c25d80c902661dfc3e5816918c631420b4c1d904c207b209fcc0f184e310423e8c1a826f309c1d784110a8e41840e880570a9a2304a05885d09fa209cb8785be80af16e42dd84fd08e2015a077cc4108fe303a05ec411026d011e0948047017a1b340848b9f06de05740da9317160e601c64b86db01dd042605e80470956377a077d43f24be051205ec04718460d6c583404782d2011a045c03d04dd011e023812901163754335826f05261b245cd803d04961d9c187855301e20422045c6c90252022c492830f021202463358411027e0112045c15d030e2c2c04586510526197c3648129287e4f746ac889f2b1a104423f83a9073e0e842178419105250bc44e8ddb0cd2600a045c129056a072c048830f01162c2c14980bd01de0d2c6e182490a9e2e8c33781ac817b13a4942865f0e4a5a140b0816302f602f4724824107423da20d6c0f12d0a3562045c091061e07340a7808b0aa627a442f9685035907362a9866b056a0d2c12485cd0399072e0948047056a09bc6ea82930cd6249418785530396053c1a58249039b03c4b42814483970c3c15a86cd17ee36fc373845700c6126c0dcc36311dd06d6a5981190841011e0238187924a0c3a023c04702d31d840ba40478252))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5c68982af049e19743918475081a123c7018f7f0cda09aa114d2a50a82054c0ea892504be098c114848f090609c4117834f181d09c620694250b9e3e0c7bf8e3904de34c4336824f04d75afc0ff422984c6097c95281d5124a120c11482678dca0912114c2671062218413581ff04522baa135cd87113238fa133c4ff0aaa212443588131a66360a131c25f02a60754588425fa54a15040a981d51356581412f8d0506a22c2a12fc781045e0d44575408381062bea114cb0b15f62c5c4158b3683ef0a5c5f941f1a4561d448f141e59b4e07c456c847915cd07562a0873682d70a6c1144157924a1b9c37b86fd1f664a0c1518270827705042734131893a1b0c09d401d803a00ec1b58c56818724fc9b240b185261cb4328866b02a602c404386cf287e4c8c06188c710c2600c0698c6a818758dc4e98559190502c6364943f02a64c8c5a98b4d090e011a043c03f04be092c2e0866b010e249436480b12f3e05ac09880c302ae0d44328866b190a12f41ad96c31826231c15a88f305f6367a0abc0c3124a00fc364825f287e3512061c03f016205ac0988bc50cd61b242148293300607941ad8351287e030c29e817102ad030e1b788c706b61b9c335979f0ca20a2c06181d520a10796364825f0cd65574a1f8c6a82632494364813104ce0dbc0fb81e5119507de335955d1f124b720f2cbc50c02097c1b7877b06b6135c10283510fba33b460981d58c7e6192098c03d0e7a2494364842906de170414986510cd607dc65188c7118a232c92e88270fc22104403826306b60d440f2853d04ce30ec15a93af05c20c8c3868397038a50fc0a981d500a23824098830e84cf0a4c335980304ad098e364864704af50fc028416b807e02c499180c38cd65e7c492825f06b60d44598968517d502c649286c9007e097c1b7889324a60d441ad92dd2c6e02c436c89250186249439e8aa302d633a2061d32319da2fac27080ea81630dbc449925325ba1b64b1b866b2aba00fc1ad835104be315c6428bdb1902154c15a82fb1905021e01f825f0ca219ac1a88257010e5d6444992530161021e01f825f06a2095c1b782930ca2021c11586db1915021e01f825f06a2095c01e873d0ed215ec0eb803f04be0a6c214836f052619ac04388c70163557464540878c0e092c335871f256a5f0cab580c3010e02c43cd879f101220f4b9c8423081e10941e8919f0782465212fc24b06de1704328866b0e3e097cbac88951126496492987e72c6e119cab5425f84960dbc2e086510cd61c7c12f88c72c6e116c23292590fd2284212fc24b256a5fec22e956a84af4c8c67a403f801600fc1af825724ce36c212bc00b0e7a00fc1a8835f1a5e00f43b48bc904960dbc328866b0e3e2254449925325ba1a5403492590822384a01fc00b05261944335873d04ae022cb6186db06da231c11592b510c21804bcf847106be35ec12f84d71fce00f41028e3303ae00fc372828b0bee5b3212fc00b1791095e1a8800b06be4c8c697400b86a2002c9918257124a0a4c3358d213006224c43092531a6a342c9528d170822011212bc00b0d9250fc9918cdc801719ac04596c306da231c461886125fa5e7c00586c904ad002e00589250cd611fc690830f02a6381c72093b91bda053c049400b8d922494a1f805119ba35c40a293150dce0ad40058d6884af5b0c463886106b62494149866b1872600ca1f8c0684ab0d3c7eb8d3081db19a4ac280ec84a31d8401e424d842234b203ac5c30ce601d2122c65f0476590c83142418ce21b5c97b8046847b1c2c96b423b8c2217f4b1192d6846f011c682423582ba4f72119d7ad007508be0288ce4845b302c670835515cd08a68298006844f2a5c112c35117d1088e0ba8d0084433b3467c421586d20dbc01d4213853618d40034211806e00ea107c5c106b6310a105c153008d0826223815f2f75081e36e818e840702d40034201831630fc0c641ff8cda5e7a0fec3f91a8d07ee1918391185d07e6617838721f102960528b9e81cf039c29841f384de000c59041eb83d6023a0f8c47f232d04ce5db855117250456099869a817734742a88cf481173304006c00d198a02ec6618761011502ee05d800d198a15dc6508c870ade32dc4598c92817702ec65b800d198a1d941d3811516ae074c147811faa56001a010c765074e0084a3940bb801a33142c5811f0ec2330a006c26f001a02ec1a88c60801b003408f8cc2801b5a1463a892504de32dc23f866b03e2003205dc66b03e632dc05d8cc304de07c4149889330063f5c63a41f397be2494661836104dd07c692981f106de2d5a0f8c66b2c6e4b6c36c8ca103e232b4b858c8683e3321c2ac977b196d02ee64380bb195a0b0445f40bb990e0d4c63081f3017607c463a40bb8ab24eecbeb88b11942494c98f8363017507ce35f8c9283e355e46498c871942410466041918a1e06420b8c6e7028d013615a81710d9a1cac1a3834b27ba02fc322804d0ea60e22086c337021a39220f7c49d11320f3427f882e83db09141e341e9a36a0e3c8e741e782921f7a0eed0bb22de0bcc8e741d982ba06320ebc1190ed107560bd8076839b07346d0854f1b3107362aa85511bcd072e01e8a96836b00246be41ad85be352c6c48c7b170223546c0419183a215b408a41698dc63f0201ac29b00690136294804c82ab) (ReplayFast.packedGroup 6 0x63c6a44085a81609bc1a884ab049901de0d7800f007a05d4084854f097e00fc492807725063ecc0db9827010a4804201840b27e60284386857905ae36e46c387811c71028601f8925202a06042bc81e8810b05d425f892500ee04240d7800f010a054c7e68351014102160ab8457056a24947d9803f046a0574c3294b30c721c343848e4505c2029ca3c4077835e003c0ba84ff00ee021414d96d121dd021625f8925007e003c0d7803d0a9e05d427f85790109054e01e84ff0942153c25f858510d6219c43092fd267a21cc57581770c4e5e7a050caf319c902161c980a080ef12fc0d7800f007a153c0ba84ff00ee0604a4581cf038a04242508587240e5dac4348867108e4bf499e887315d605dc63e86210c4e0a4c82286e106a212142688ce502220ad4ba9808502a501de492923500ee069414d91eb070a46ba0bac1af001e00f4084814527d22174430803f008e24940ba865d06a200ec68084bd2eb105d6585876102ea2c1a0fbc4ab19c104262a484e92d0a003c0848fd9188d04260d79685001e00f47ec8002807b00fc01e968502123f6461b4109807e3f5ca048761069e347a01ec109007a00fc3b08e1f164235bc70a847f02524fe4a1288430c4e0756430979e821300fc109403d82120d3c084803d007e1d8460e403d8cbe00fca448a9f007a30ca084c963021200fc94287611ade387c23f8b210cba1b3c32f8bb90cde5d6444987e7264604d49cd8fd32011042601f8d1f00331d84109400f835e0064367810903aa50fc0fb803f025212fc0288e4f093a1cf438f892504ce07ec6198d1b001e1b1c99188c5295e32c20fdc267166507de25f892512c6099c028800f092a4fa20eac0190d9e06bc36c8557097e0da43a188c325fa08a40d78109007e0d3c0ea8c32821300640d784bf2d0a014401f810902525f945254109897e5a1402886d90aae12747278109267a217c464822f03ed042639e803f163a042468d82b5264661940ff8bb527c232c431f81b321c208345994109807e0d4458e4019821206bc36c8557097e00fc1048fd700a207ec1108019154e30cc107841120422d1200cc6d90aae00fc69a847f1186006497e829327d22a7a0fdc4bf1fae014401f81fb1c9e011a0fdc4bf1fae014436c8557007e08bc46288c310824bf49f481fb1c2108be3a183632ea5082608481af0db2082411984bf007e2314461884125fa08bcb42805100164fa40fd422f91864bf43648557097e00fc1148bf084131b2408481af0db2155c25f83690e86230c97e82090453128499e82568443008cbf88aa68413075436c855706d21d0c4628841097e00fc7088c332d0a01440fdd3f90251075625f803f0252393c02883512d0a2a7a084c1af021200fc0ea8047007e04a40fbc55709424cf442f821513d1075625f81d4801709bc0058d2c821312fc08481d593f60142084c49d09fe1b642ab8e4f03aa1b1c2088109058e2a2a0eac03f163a17d470841af924a0c3c0ea81f903f608240fb84bf007e249439689fb035e088458c8e0b010e2eba110c92523ce2c6c42e8b270b6a388a104c03f124a383c0018e2683f707e40ea8925061e1b240fb943f041107de25f8925188207ec0288fd703ed0826492830f097e06bc133834f041200fc4928e311c16349471492d3048108264928a57007e249458d852a83f700fc4928c3d18622c6c62041f9924a0cb20eac925065a07e40ea84bf124a2cacb4281af007e383c18781fb1182217443092671b5d07fe942823d05c107ee492803f154507e60ea8925097e5a140d7830f007e1cb436c8b1b16320d4468a82b530ca08d49918baf0c7e32acc398087036643841068e0883ab249425f9685035e0c3c01f8e0b1c62157436c89251c6200fc70597ab06c65d4c5c441b7924a08ba0a9d1b1036e404c4e7909481b707ec0fc403f9d6a00fa041c34f153900fe95281ff03aa036c0418925091e0abc6a081530a82082422389ab044218dc75c9619136200fc1374209a54a15040a981d501b6350449282af091e2754274863704423ae4b0c89b117de09ba0ffc15303fe07549528d0e83ff0d440ea92a5162507560ff8351097e020c104805128921aacb4280db0aae1b641149329118a211c463886103fe07541a78a9b09fe204c93f8aa5079208ec011905301a5082604180db0aae1b641149329118e218410481d48453036c0ea84bf01063ad402881ff1d1e0d4458341ff82a6020c25f81ff15a608a4028968506b62fe2114c08303aa036c0ff81531d1e34020ffc08303aa1b6406d8557097e4ca4463886103fe0144104ce8f0b9a4c920ffd4490d565a1404180db0aae1b6499488c5108e231c43081d508f2054c0ff8ac709fe204c93f853d079208ec01197590075075636497a1097e020c028815301b60754104835115d9082672781e586a22bda0eacce71c9e33ca06dd2a50a82020c39e89252fba075406d96850412111c0d7854d0c6618dc1b48eb90e8a1aac4638229164e2c3c57881e52a9623d4592422986a2075206dc1d5124a036a0eac9250d924a940a9808319da2b346848d250ac21b64328829300325e846c94083924a020c0a9829d0106054c4928d29010624945eb408382be49b4952854103aa24941148d911b3a13fc2478483010648948d3822fa5063eea114d2a50a82054c0ea89250452)) (q (ReplayFast.packedGroup 6 0x46241c08fd7028e00240e340018002000c0058351007e08da005c001007e011c1a887610445000e0008003007e011c1a88d0080070004001866b007e002cb428129028a104423f81d50089002e1ad835104162fb2001c187000327ec0018001007e002c1a88d1a80170a4c000800300160064328803f0426034c3b0889306a2347c929803b01d65efa00cc03f06a233aa005c03f124a0d4468a40038002000c01f801880070004007803f124a000c157835b02e2300a001c00f000200fc49280031bc60d6c0b88c308007003c0009323000600fc0058de70dce051c1ad8c32801700fc33582933006224c92996c3026a02c2001c03f1bd6387c01f89251c1e35bc23f865d196a1b245dc9759112a224c41187e71fce386c0478e152cfe3692000c00326460002001c03d0036018400580490006006c000803d093e1ba403a8d31048a34ec03b824b007501d6000800b0092006c01e824f00ea099c1a7808480eb000c32e8925093e01dca9b80751b7101de32e84110e420a4c0768c4d122a38d4031c51f01422172024c351000200f400d80610016018c0248d3a80c701844dd89b7122a00ec0c28d3a80930a4c0244061842a121a00dc03d00160d444928d291a4a5e1c49286430abe33b2006c6e90cbe5c7cbae93f303be076c385831c8017000400787250ec2002c1ad816b02fa0cbca44888f0cbe3792005c7610536080a000c03d00c601dc32e800b001a000400d86e708221c840308ccf011a38fa030c2930092051c1a8853c809311fc32e84110e4219a407686890492093c125889525fa4ee40a7946d0075006e32e84110e42003c6ff8e03052603b4124824f30ca344a000c00d00ee1b34031803d0822127c00787610dc65224319865f27d6153428f80af10ba21840008df51bee19a404f40018ec22494a44863327d61b8c3ac848f00020d4400d40018a9a1d8436892b7058a003ca598453000205ec024400d80ee1b3401f87250dca003415a845700c21d8433e8737287252cc0bd96ab02c60584978825d07a617fa030c077001a0ad4372803d0cba018c00586cd00c20ad419d800f007e249450d8a191c060a4cc328235049218fc5d698730cde061487080e30471003601e865d00c601dc005800f001a025c1a88d12812f003c01e806300ee003432e800b0d9a00fc04795c308fa36e49cc835118b9023e32f865a801b1b943668761291250e432f854d015e23841a88d0a8017003c047800d093e5f9c42f88c910ba209c2a9848700161cf4823400b8dca002a006c49f2fce217c464855327324c74006400b8822002c1b68ca480170d8c39e8925015640a42178369075e002a047c49f2fce217c46485530e7a1b3432f8091266e3f4c599407780c600f424f80770e7a154cbf3885f1192023c0f5890301164cdc04881fa811f018c03b8553007a121c39e803f011e025c04881fb04822f8a047c49f2fce216c420885d104e154c3619399075e023cabe826112d2183204bc36d011501de03b8063007a0d6c6288761182e11f40a9408d8c2a2f4a03bc07704a20d6c042407780ee197c040c761308501de01e865d08221c841ad8be704ce313430a8b4880c700f4007806303f201dc373808106b6249432e84110e422f7461c8245187618545a14081924a1cb42e8800306b630f40438b4280ef24946154063924a00f400781f900c601dc0b8849f193e10cc6ca4077924a127c1a88c5f086633b2031c9251be6018c1a88d2880c724943738e310126053c9dc885d104e018c71381a718c60ebc13040638cbe025a01ec925007a018c1a88cda80c700f41ad8225001e2494157872500c605f4197812109523794046865f1f4e5bd4831406380ee018c01e81c313d2217cbab835119a501de3b0803d06b60d445f48cd3291215449db8ce10c92217498c96c880c75d9c01ec00f124a0abc1ad803d00ee018c0b88c0e80c71b9c364849f00be018c15d8bd908662ffa031c06500c6053c0dc40778ec2055201ec00f124a0abc1ad81711809006e32e853d003600ea007c1af001e00f404093e910ba218404d85cf084601dc492835b16763f34bac8a90810306bc007807701360204162803d036a06bc007807701360204162803d00060952040c6cf287e020401e93e910b6217420884230cbe0b14250854f0e4212fc01f8725014203bc27f86c727fe07eca5783a9199e1ba451640ef807a10449f4885d1bbe0286162847f24d6199c3348acf06b62cda04dc077058a06bc007803d01421b243b0936101360d6c0a28267160e4fa42088b0508fe04bc42e409b835e003c01e80770142082c04d835b069e2b4a04dc1af001e00f425f8077014203bc9f487210226217443085c10a9e001423f80c501361804989861c81df1b243b0936101fd028627f854f0d921d849b080ef0226502c05085d3006502862a784ff0d921d849b080ef0226502c1628251014235fc934837d0459028636e80a081df1b8c3b086c709fe0b14250854f0e4212fc01f87250cbe17841338a2d06b60ea40f693ff2d9e0a945729713107d02160018c4680ef06bc007810902ea01dc042803d09fe153c0778c0b2816054e9428c4281df007c0e54085924a1d840a980ef18a101de03b8761035e003c01e810902ea01dc0428159003f13fc2a7801e810b4a1427f854f010a2b9c1a881f68143) (q (ReplayFast.packedGroup 6 0x29440bf809d089a4804a0f87271f66050c0648095021613c4258802b03d2067c0d192a1043202ca04ac6e30e4e138c08786cb2ae9010e8f191d9214e46248df914323e2033c021812b0d02025203dc2c306b630a2013c70d03d100460a1817f0302065c0d081a5033a294412e81dd2cda01ec29792fb2d7618dc31e841b24023ecc01386a50d5658bc205810f0bf249f46788de5070200149f581e30e1a030400881e51b2507760bf8181034a0674528825f03fa1c343a780052ee261fc22681cd056e07a463c978503b907360e68e0b1b5637ba12fc18102fe09740d081a514a23eec12f800515a250e4c3f915f197211340e682b70022352212fc14302fe06045288fb30096220c203840b08aa0094551920b05ae352212ec1a1034a0d8c07e837d053607f4003825700a6084c05a97a319fe308414f40d5a416178c57340b3818203540598b5884af0884019404180821f9212ac125176a1af43298e76848713fc1214251839203ac05e814d025e25ec074408b991232c463c808b194a296409b424f82be0632114c2290d11088e11181c2849b5dcc24741ad835a2b341af8176835b0d4c01e40ff803603fc047808111aa0232000c0010359075e00081d68267000409940bb800202ea083c001020d091e000988080a7000402941c180020702122c0010a5909060009860847b0004812423b80024d7211cc0012f8108de0008532846b0004625423380023e1a117c0012fd108b6000979284530004b78422580025b9a111c00129c9088600093da841f00049e3420b80021c6a104c0012799080e000937083ff00049a641fd80021da20fdc0011c4907e60008c6683ef000465941f58002329a0f9c001176d07b60008bce83d700045a341df80022eaa0edc00119e907560008d9a8397000460c41c9800238ba0e3c0011c19070e0008d10837300044d941b7800226ba0dac0011a3906be0008de88357000462741a780022e820c7c0011975061e0008e2a82fb00045ad417b8002322a0bbc0011a4d05d60008df082e300046bb416b800236b20b1c001178105660008b9282af00045ea4155800237f20a9c0011a7905360008e00826f00046664135800238da097c0011b6d04960008bd0822700046c441098002390a07fc001167903be0008d3881db00046d140eb80023872074c0011c79038e0008be48197000461a40c780022aa2062c0010a95030e0008d4a817b00046c240b180022e02057c0011ad902ae0008c7a81430004606409f8002338a04dc00115d1025e0008a8e8123000458f408f80022c52046c00115f102160008b288107000456a408180022cd203bc001167101d60008bc880c7000464c40618002377202fc001184901460008b088093000468140478002363a022c0c7270d00fe0008f7d01ba000437d81d6807b0004bc0403580025bba00dc001157e006c01e8aad007e1da437d8035156d00fe01e8aad007e01a455b403f80022afc01ac03506ba2a4a01ac03d006a2ab201ec00106a62afa01ac001006a12ac3b4403580022afc3b28ac102ba024c55996a31569006e55e803714f5006600081fc801f00047be400d89521a9427996971a19002e37a831109e9002616f8ad914fe2b9455788d515d5000e00087690069000600180010ec20024319844280130204001400180060004007803f124a2c345878b1300122a74b4282df15fa1d842c590d903e90026007892500022c3c5898003000a002447c88fb0e4a0b1436487610dc6502406280cb05be091c27784f7066201bc23f94190546049491490b720da0534003850501d2072414a93f48013000c007800126462b2458980050ec252140414003801200040078afd0d9200fc000892500120b0c0078b0f161a000ca1f8b1300160142004c001007e002458e8003000200fc0048019001a2b2a00cc66b007e249458c8fd726462b7c55b863503550036000803f06d200341a78a9e801b00fcb428adf003200344634019924a00fc58c96370ab22bba006c03f124a2c6433588610c6a600a004c6e700060004492800d061e0064b42814715c22b341b48abb001100664928b27124a0c3c550849f00324c8c1a78acc8033249418786c70d921c7c55c86db2d862314a57811b069e2c945668fd7011d0036001800d0d9250fc0a2800104162c1c00080bd06d22b1a006c0030002003400c9323042a27a442f975726462a641a78ac480331b24000801906d2121ca1f801a8033000400c848700363f5c55689031529006e5578903152d0066000836f0601003600180010dce017cb42806115862b641b48be12ead002e048939904dd002649284870c862c9a001c92500022cac01f8b2116161b2400184fd287e2bacbad8afa800700040078b1700060484004974705660cbca418de50c22030a004c001001e2c5c585800302421b2401f8b21093e07cc55580b7001a50fc59d803f164224945958aeb026e10442a6806280070004001854915d62b040078b170dce1b24585803f164224945958b3b0012051c56b800b166e023c54896d104de19bc12980e280170004560800f162e1b9c58580030a9200240a38ad706ca2cec3648089152100265758b3b007e2c8420889251656127c39081f31556091436382a701422cdc2e186df0d39000e0008ac1001e2c5c373803f16422a44b68829b06d6) (ReplayFast.packedGroup 6 0xbcb8a802b00a60f3490c916909fe083464b4007809e011427f804d000e0f346c64007808a13fc00e802f2e2a0a1401580a5000e02cc99d91170b064852015d2692c1e0f841ef802b00f2448c067404f803a0134017971528e649a48f6804f00aa0f3490c960f07be40d40398277023d01562ba8da0809f00748f6804d005e081c060836719e5007637187590c7e007496286e32ce249a4b8a915f000a13f4026802f050a013c02983cd23be081c824405399120daca2d401da4d2007413d800e803b49a4b8a915f000a01340178285009e00741068009026d013e7d9821a803b45948b483cd003901369349715009a001400480e8809b0114017926900660a3c6eb838509fe47b2022c28524d201140c38e290c9a36a4a39830f0d5a15d47044045805e5c541428009039205ac00283cd008a013430088a725a2225c3818084809b488c0b4860303f50116b8a82850392001437187590c6649a4b0783e107be549c015804d0e325b6c0fd860300d900beb8a9269050a00bc002804502c62ef45c5864d009e229c43e87752a720c3a027c6010c0605a45dd4045ae2a00bc00294730a9a49a40228053009e1804301816900ea22cc5cd405383da22cc5ce404f88f213b482188a6808b1b8c022803b2e2a00bc00292690e4e013c5a086cd290a016438a801d09ee4fec8ef404f86ae0562022c0452e2a00bc00286e30eb218fc934804f00a60d749518b4080a722cc02986010e221aec10e812880a7193437f8897112a4b4406882e2809f05640f98243034d01162ba9472805f1b8ca399269050a2efc5e68b910aea2ed412a8bc7040e0bd43659490802300441438fe48023001c0298fe304d2013c6d9910d002247b40a481cf005e47d4022819b032a42ac86884c5025a256c9ab886e808b407c0c4880508ca11a413991e923be0fec75b402f9fc600bc00891ed0292001c0cc81a3033e434402a901f1d1242ac402812d051a09cc02283e31d6d014e6d9910d030647ca027c05b2389005623f8479018500460e88015013a1c34008804e802b00443868015009f5c540274015802a013e004800280630424012c36f02490056386801124d2001437e87572ce2073c081801501aa100c07a800e802b002412840118e1a004427e81a5002a00941978380804b13f400881cf034a00540ce81a1027e50e407a800522be101c012808a802b0d8c0e2837d01fa61f4029800704265e8c2a9890680231c34008814b002a500c0034015a646003a008c1cf029606940ce80150022003c1bc837d01fa079cb19807b20e643048b8914904ca3d8200ac1a5033a052c37e8707032e1c3c25f8015020a08fc007872b06fa03f403280f30d6e00c427d96d7020d00c602781a100aa001c8399241207a00c40ce805d03ce0452018c2310062038406c819d24623fc486083f500fe09a40938044822b41cc860914905a26032083c22d0012082c08340e7844e0d3c04f40e58bd6020206ac16d08b1004e3288012817f146c2a880c5005102a60fe923081170794679403d8ad2039cb82400981164c8c1af80a9003600240fe803d016e084c14d86db000e5e8ca1e80a48153022c0608009007a0d741af84ab02ba0df4829829b14f208b400d8aa7153e0d2454c836b0c9a09247928012805307c49164009811600e41af8009017e02da004c08b02ba4f740e8802901ca019cc32825b005a04349918093056a61cc0c6863f0c7209241af801b007a1c74546955d11861dd4a2080d504de438409c804d009602a4a34872f24b2002435f841102790396045835d06be4c8c5558a9b003639cc35f96e9154d02fe1238b0a80cf0584b59404d8c2e0ee41d8403d807a0394045835d06be1bec555403d81ca022c06e8165017e1534033806906be013498a803d16562c2c58b86bf09fe4e0c57d40e5811603740b280bf0a521534033835f022a518c22b83630daa1d0c461877502561904072412b81ba059405f854d28c60d8c29484570daa1d0c461877501aa231ca36824928222a0c33c8caf15d90456045816500ce0d741af9317152e2a6c53c8f6b1525043e08b870d0b75022e087835f06a62b5c00c812b159a022cbbd8ac90d7e5bf408a408b86a60d7c569810f15ae1934045412b86be0d4c569810f0af607f4108411595865f5c562410f821e0d7c1a98ad2821f0d7c1a9810f159a1d94108410f821e0d7c1a98479158900862b78020821f0064326835300765d6444a87752a71034697e877530820342085c5c10261037e8319427285d0356348945c819f085c13940c98cfa49a438587dc81830574a5340a58b9a029204fc09f06be2b0a059c0df2a55025639497052ee6057c35286ab095e06f409d87e30245022e56588bf1589010e8769111022a0504b9d40118022074c941401183a2004201ed7370225009e01e817680233eec900840b030229440bf809d089a00440e280270086022c386920b05be05146c38d751cba02f2021c1fd0086001a045c1fd05fd0026004835f0001010e1c2831e804f05cc0c0800502f20734021802728e5010e021810b02ce003a021c19f012a0604528817f013a11340b981792402507c37180050e4e102c7d98143021e1b34a4185e501660b741c4804303c20bbc04540b38286043c0028a51013a113435b82e10e1a035204ac0050dc606040b98179039a)))) (q (q (ReplayFast.packedGroup 6 0x123c00a80c302e2012c16f80b10026027c1b38a49017e02ba025c009008a05c40178113004a030c0258575015e090c0a2404b801201140b8802f022600940618555091e005425f8005244e13fc0a24045801200bc01f811280870dbc01b402f801200bc04d804306a2027a021c043264602aa021c2eb0db60db402282df2ef602bc02581d10186157c02197e2809719dc0614045803a02bc2ae81d105d60db436d80c30cee5f8c02182df11864bf4c1580c2808723143fa88c7106202ac1b686db0a1e010c050949d0222030c209856d022e3f0c27940439186030c97e8413008a027c1a8809a807f0084012403d8012006c1ad80e2800f1d343aa8006802b005411c4039aeea009401e847f08f2030c0098038807b002411c401d8ad2074429d803d003a5734127403d8a76057c100800b004900ce02384ff03a900a6062848f005100b623c866d1062218423594313029009e23c866d01a61874310860130aa11aa011c55103a900460058153010607e433582030ca20a4c36d955d0456231c430979f00220744238860102a607e436d82030092075c00681c3093a008c2b481db036a01340a7818d031632f4596402383a200340e1820303f2025408b810f036a145c02180db0aba03dcc2b8f76801b15b402b400b80120006013803f0cd60d8c001822104ae075c00581d1001a00dc15a837930ca04340ae806900ce092431c863f0c8a096412d81d9024661cc01e854d0b36165c3a288c711864ad443092fd20fe008c11a8689179608bc30087dd00024c9446080ec804700b409181d10af6108c172844f01ae02e41db802301f2083c13680ff0382012c07a8bcb07ea408410f8431006500f60ae81d12f110036013800300a600fc00581d104ae075c14d8083070200ec0e1808705661ba419786d9036608149e8987b1d0e00f42ae81b48017000c2b6850f0dce051c1c082b3065e0484846800d001500fe01f800280a7009c0048053000500fe01f80b680a70d44029801b0012095c197802703ae0a6c11081d12835014e013833b05d60e02020d7c72a2100ce22e8040804f0dfc00986cd0012095c11087650ea2009c019805900ba014c02a405d88f2076c02dc35101190166524800480ab0a6c12691a480a71b8c00984fd0146006427f82228067004c37182570eca009c11080530106006c04680970122014423c819311be008c27e85fb00660202029c2210ca20d440ed81b50326012201cc353013d00de0048097001200e4ba9803680730024009803906c600941bc817d2af6230c97e88c710c2014c15a800304ae025c08c8bc501ba18040f9815d30ca0744049806727ba069c31f825b03be61cc8f387dd016207b403e955b00e9014e00481eb06b6025a01cc01324c2055a009c6fb0026009401c800902b207cc0b18097044219440c981a6806f0d6c0f54013853600941478009006e0df437d8765095603041168025002611e402740138026013e046835b0395004e012804f00de566424b91871e560dac0fb80130035013e0278053003619440c9806280a70dac7929175064a031c009c24b0025013e0fb90fb019500de01b8024809b157c42c401d83a2007201fc765047500ce1b3808880571b6c08d4025801200940154031818a08f49154025804a4c8c09b8031039200cc075803f0aee042409786db307e018201fd323026e00c401f804d03fa0df4092829b04423faa026c025006229c400140458dce115c049849b2aa500c601f803301d601143b2803102120494a4688c325fa01340128061093e231c41886790a1e04642b681d10b6e11c409784130a4e11bc0a780ad02a101360228765006200fc0848125291a23143fa80250a1e1b9c99181370db615b40a3815d03560d3408040458322009201fc03301d60094097855f0aa204240ad81c8806700940af8033057200fc3694033804a15cc022812f00660724abc80bd08ea123c05440458a720094022833b036101160848033039215640974033aef60096012814f029a04bc01981090ac201144f080ea806700cc09b80c1025e00940a7814d01de0114075855b082655fc42d885f11920134084804f006604dc1bf8025029a10ec08e80e903522e1a026c6d90cee0da43a3404582be00960198137004a04240228a25039101160128109008a03ac02680e9025e01840a685550dba07bcbba80bc809b01140758033026e0094084867d2efd011602280ef009a013e1a781aa809b0094084812f024a19ec02280ef04a60d9c019813706fe1fbc102822105021fa497e975700c1011601281090066030409b4025825e00ac33b814d0ac21b640128747118a011438f8033026e0de415d82bf0536088479286e90fde53cc19081ab00c23d14958849d0d8e44c41649056808b08140a685610db204943bb8076803b15a400e4033829a00ac019810906fa04bc175815d09560afc0d582a7064a049414d82211f6a0dac8ba80e926820322019c14d0dc200cc075855d024a0ddc33c8747118e4ad438f82eb00ee1ddc7f3820501d204bc20997fb026a50bc8708611284e18cc1d840338e3e00ac19d814d0dc214e401785690652049405e867930d201dc14d8221025e231c1258f372ac100be39e8002805703bc1a88076803b057c0df40078066001cb8a80b4800f00bc01b801d24d2001c74f804d008a) (q (ReplayFast.packedGroup 5 0x4c8c0ed4007800e07e4005803c802f004c00281fd0b36007400c824703ae002404880170abe023200bc017011e0074048849f08e2074401180210119008e36d801b2646001c000800e8043104c335873f118e231446188310fea4bf42378527015a053c0dd81bf022204841b18001003652740634017803a024436c83350119004e004825680070024002857b0005001600c800900260014bba801703b606d43368413004205dc05d84792eae090c42e932103864ad4418886110ca11bc2c48015015a071414788af2eaa009c0fc853d06d651aa00bc013007e06b400480190046016c00980052eea19b423c80352eae104c2a8819310ba194495a883110c2025c00b846b0c3a009c07240238012088200cc0090032017c1ad80508033002c00c401f8086085200ac0370075002e0059752800f074409089a0800b008c3778053006200bc00a848f000a15342ba8209003e012c0038175038e12840b182531116061c33e88f510ba08ca003c02f0062014c0118015091e007c0028575009a1534377864f005207cc01c8007006600b442e4029805e00c40298023002a123c0028575009601342a6864f005100e60ef93e903e500ce0ef897b03d900a61b38028803f00142ba816b03aa03b400f8046800b0dfc00292470cce00e40b581db02b200cc1b391e080732e1c0028039008a070c29e804912f606d2022c40d170e0014327804503be05542e19298808b39f42aa84ff1f0a47940d38723081a193c129806b0c624d1c0384039881a193c0bb817502c6061c39182530b860f342e4970124b24d1c449887d08da4c9413a97448047014c0188023007201140bb8175031e05ac187866d02c61fe414781870bf607ec114810b112d01160118031000a00bc02281c3009315d40ed804909fe39f2022c053004600e40188005005e193c2ba848f008a08dc019840d06ca015427f85550052069a02ac351011d0116017864f1ef601140ea81df081a4a62022c02f1cfa091414d91a48047014c01181c7006206bc120802f08fe07dc02281b480534a647c58f530ea23e12011c053006200a4011855b0a9e05aa011c02302e900a60188029038607d4029802f02ea11fc022402980aa05f402a803b00a60d940144055805e014c02a805702ee0dc4014c0150051015e327847f2d6a4fa202ac66f03f2063c129822501e1012e0bb804b0075014e0b7803182b6123c0d8857700a6058c0ac81330061014e0d8802f00a6012c0bb4053836200bc026848f002a193c94c80c51efd0136206841101d9012e0dc81b7036a02ec0c2404586ca00a2017c025005e0024089801301ce011401780090226) (ReplayFast.packedGroup 3 0x7f40e88007001a007400c82470cd6002401181c3036a231c462849d0db21574430884725e6180400780011fb65d1a008c005002607f40e88007001a00740eb8019048e002400b83510022231c43087e106a219ac97986012f3e002c0278477005e05743288293031a005404c808704960102008c011001d005e33596c3004d001e002801303fa006412381d70012005c0038020804f07dc9d481f480430d440108014804706d49d481c2804311c40028019048e19acbcf889324a607f400e800903fe5efa003c4710cd65e7c44992532d860d443f3865105261c7c00383632c6e4b6c34a801504960a0c444846702f6))) (q (ReplayFast.packedGroup 2 0x23c9d488c5163600bc24f871f003600aca57866101be0202008c0050026075c1bc800f85364622001c005002607f40e88007001a007400c824700060024149801105d61ba41a8800f0e560574005837905764b1400a801f0536439c8638639010e461c0669611145a296c84780fb014d003e00880050026) (q (ReplayFast.packedGroup 1 0x20c1a780c700020da40eb800e800f001400c8013048e002400f8221000a004c0fe81d1001200641238007001a000c00e80910022002c06386c70cd6) (ReplayFast.packedGroup 0 0x25001208840048003000a004c00c8247000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35140 : (runProg 6 (evenMask 217) (s35140,get4 s35140 0) p35140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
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
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h46 h64 h78 h79 h86 h87 h96 h103 h106 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35140 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z6934,(R u1 Z4 1)⟩,⟨(R Z915 u86 86),(R Z4581 u106 106),(R Z7804 u46 46),(R Z915 u86 86)⟩,⟨(R u68 Z1857 68),Z5354,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,(R Z5812 u120 120),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z180 1),Z3789,Z7200,(R u1 Z180 1)⟩,⟨Z1151,(R (R (R Z5062 u86 86) u87 87) u103 103),Z1151,Z1151⟩,⟨Z2046,(R Z5455 u103 103),Z2046,Z2046⟩,⟨Z2878,Z6082,Z2878,Z2878⟩⟩,⟨⟨Z440,(R Z4160 u86 86),(R Z7440 u46 46),Z440⟩,⟨Z1369,(R (R Z5150 u86 86) u106 106),Z1369,Z1369⟩,⟨Z2247,(R (R Z5547 u106 106) u120 120),Z2247,Z2247⟩,⟨(R u124 Z3091 124),Z6374,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4332 u106 106),(R Z7642 u64 64),(R u78 Z691 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5256 u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2463,Z5700,Z2463,Z2463⟩,⟨Z3352,(R Z6658 u46 46),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,Z7009,(R u65 Z28 65)⟩,⟨(R u4 Z973 4),Z4626,(R Z7831 u64 64),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),(R Z5376 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2724 53),Z5837,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z251,Z3833,Z7246,Z251⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5081 u86 86),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R u57 Z2095 57),Z5475,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),Z6146,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4190 u87 87),(R Z7479 u46 46),(R u79 Z538 79)⟩,⟨Z1393,(R Z5171 u86 86),Z1393,Z1393⟩,⟨(R Z2318 u46 46),Z5566,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6446 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4384 u106 106),Z7670,(R u79 Z739 79)⟩,⟨(R u65 Z1694 65),(R (R Z5275 u87 87) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,(R (R Z5728 u103 103) u120 120),Z2491,Z2491⟩,⟨Z3412,(R Z6710 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3710,Z7038,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4660 u120 120),(R Z7852 u64 64),(R u68 Z1012 68)⟩,⟨Z1961,Z5402,Z1961,Z1961⟩,⟨(R u117 Z2747 117),Z5868,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3881,(R Z7291 u64 64),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R Z5101 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,(R Z5495 u120 120),Z2194,Z2194⟩,⟨(R u57 Z2953 57),Z6226,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4248 u87 87),Z7533,(R u68 Z581 68)⟩,⟨(R u30 Z1455 30),(R (R Z5197 u87 87) u103 103),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u78 Z2384 78),(R Z5654 u103 103),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3233 u64 64),(R Z6491 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4472 u103 103),Z7702,(R u79 Z756 79)⟩,⟨Z1761,(R Z5296 u87 87),Z1761,Z1761⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z5757 u106 106) u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3469,Z6779,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3750,Z7122,(R u68 Z160 68)⟩,⟨Z1082,Z4704,Z1082,Z1082⟩,⟨Z1984,Z5425,Z1984,Z1984⟩,⟨(R u117 Z2785 117),(R Z6014 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4130 u86 86),Z7411,(R u68 Z378 68)⟩,⟨(R Z1336 u94 94),(R Z5131 u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2225,(R Z5528 u120 120),Z2225,Z2225⟩,⟨(R u57 Z3015 57),Z6306,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4292,(R Z7601 u46 46),(R u78 Z631 78)⟩,⟨(R u30 Z1518 30),(R (R Z5224 u87 87) u103 103),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2418,(R Z5676 u120 120),Z2418,Z2418⟩,⟨(R u124 Z3291 124),Z6602,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4533 u103 103),Z7782,(R u65 Z851 65)⟩,⟨(R Z1817 u103 103),Z5322,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2607,(R Z5788 u106 106),Z2607,Z2607⟩,⟨Z3531,(R Z6852 u46 46),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z6964,(R u1 Z12 1)⟩,⟨Z926,Z4592,(R Z7812 u46 46),Z926⟩,⟨(R u68 Z1863 68),Z5358,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2679,Z5818,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z192 1),Z3801,Z7221,(R u1 Z192 1)⟩,⟨(R u32 Z1184 32),(R (R Z5066 u86 86) u87 87),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2053,(R (R Z5460 u103 103) u120 120),Z2053,Z2053⟩,⟨(R Z2883 u64 64),(R Z6098 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z464,(R Z4168 u86 86),Z7455,Z464⟩,⟨Z1374,(R (R Z5155 u86 86) u106 106),Z1374,Z1374⟩,⟨(R Z2266 u60 60),Z5552,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3095 124),Z6390,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4352,(R Z7656 u46 46),(R u78 Z700 78)⟩,⟨(R u32 Z1611 32),(R (R Z5260 u87 87) u103 103),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5707,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3359,Z6666,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R Z7018 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4636 u120 120),(R Z7836 u64 64),(R u4 Z982 4)⟩,⟨Z1931,Z5382,Z1931,Z1931⟩,⟨(R u53 Z2729 53),(R Z5843 u120 120),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3854,Z7262,(R u78 Z269 78)⟩,⟨(R u57 Z1242 57),(R Z5086 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z5480,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),Z6162,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4196 u87 87),(R (R Z7485 u46 46) u64 64),(R u4 Z551 4)⟩,⟨(R u32 Z1399 32),(R Z5176 u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2322,Z5571,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6466,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4398,Z7675,(R u79 Z744 79)⟩,⟨Z1712,(R (R Z5281 u87 87) u120 120),Z1712,Z1712⟩,⟨Z2495,(R Z5733 u103 103),Z2495,Z2495⟩,⟨Z3418,(R Z6730 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3721,Z7076,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,Z4673,Z1023,Z1023⟩,⟨Z1967,(R Z5408 u120 120),Z1967,Z1967⟩,⟨Z2753,Z5962,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z347 4),Z3885,Z7335,(R u4 Z347 4)⟩,⟨Z1296,(R Z5106 u86 86),Z1296,Z1296⟩,⟨Z2202,Z5501,Z2202,Z2202⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6258,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4256,(R Z7565 u64 64),(R u68 Z589 68)⟩,⟨(R Z1497 u94 94),(R Z5207 u87 87),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u78 Z2394 78),(R (R Z5659 u103 103) u120 120),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3243,(R Z6518 u46 46),Z3243,Z3243⟩⟩,⟨⟨(R u32 Z778 32),Z4480,(R Z7719 u46 46),(R u32 Z778 32)⟩,⟨Z1765,(R Z5301 u87 87),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5766 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3475,Z6787,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3760,(R Z7159 u46 46),(R u68 Z164 68)⟩,⟨(R u30 Z1090 30),(R Z4714 u120 120),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1995,Z5430,Z1995,Z1995⟩,⟨(R u53 Z2807 53),Z6030,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4136 u86 86),Z7426,(R u1 Z389 1)⟩,⟨(R Z1340 u94 94),(R Z5136 u86 86),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2232,(R Z5533 u103 103),Z2232,Z2232⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6322,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4299 u120 120),(R Z7617 u64 64),(R u79 Z638 79)⟩,⟨(R u32 Z1557 32),(R Z5228 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u79 Z2431 79),Z5681,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3314 u96 96) u120 120),Z6618,(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨Z879,(R Z4545 u103 103),(R Z7786 u64 64),Z879⟩,⟨(R u4 Z1827 4),Z5328,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2613,Z5794,Z2613,Z2613⟩,⟨Z3538,(R Z6870 u46 46),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,Z6976,(R u1 Z16 1)⟩,⟨Z942,(R Z4606 u120 120),Z7820,Z942⟩,⟨(R u53 Z1879 53),(R (R Z5363 u103 103) u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u124 Z2694 124),(R Z5824 u120 120),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3823,Z7230,(R u65 Z207 65)⟩,⟨Z1195,(R (R Z5072 u86 86) u87 87),Z1195,Z1195⟩,⟨(R Z2078 u103 103),(R Z5466 u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2916 57),Z6110,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,(R (R Z4175 u86 86) u120 120),Z7466,Z493⟩,⟨Z1384,(R Z5159 u86 86),Z1384,Z1384⟩,⟨(R u124 Z2276 124),Z5557,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3099 124),Z6414,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4366,Z7661,(R (R u78 Z704 78) u94 94)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R (R (R Z5264 u87 87) u103 103) u120 120),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨Z2483,(R (R Z5716 u103 103) u106 106),Z2483,Z2483⟩,⟨Z3376,Z6678,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3684,(R Z7026 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),Z4648,(R Z7841 u64 64),(R u4 Z989 4)⟩,⟨(R Z1946 u46 46),Z5390,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2736 53),(R Z5849 u120 120),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3873,(R Z7277 u64 64),(R Z303 u15 15)⟩,⟨(R u57 Z1251 57),(R (R Z5091 u86 86) u103 103),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2131 u106 106),(R Z5484 u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2941 121),Z6182,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4212 u87 87) u103 103),Z7503,(R u4 Z560 4)⟩,⟨(R u124 Z1429 124),(R Z5182 u86 86),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2345,Z5576,Z2345,Z2345⟩,⟨Z3198,Z6473,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z748 79),Z4414,Z7679,(R u79 Z748 79)⟩,⟨Z1734,(R Z5286 u87 87),Z1734,Z1734⟩,⟨Z2499,(R Z5741 u103 103),Z2499,Z2499⟩,⟨Z3425,Z6742,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3727,Z7087,(R u4 Z145 4)⟩,⟨(R u53 Z1036 53),Z4685,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1972,(R Z5414 u120 120),Z1972,Z1972⟩,⟨(R u53 Z2757 53),Z5978,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3914,(R Z7369 u64 64),(R u68 Z361 68)⟩,⟨(R u30 Z1305 30),(R Z5110 u86 86),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2212,Z5508,Z2212,Z2212⟩,⟨(R u121 Z2979 121),Z6274,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z618,(R Z4272 u103 103),(R Z7574 u46 46),Z618⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R Z5212 u87 87) u106 106),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2403,(R Z5664 u106 106),Z2403,Z2403⟩,⟨Z3247,Z6570,Z3247,Z3247⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4500 u120 120),(R (R Z7729 u46 46) u64 64),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1788,(R (R Z5308 u87 87) u120 120),Z1788,Z1788⟩,⟨Z2560,(R Z5772 u106 106),Z2560,Z2560⟩,⟨Z3495,Z6818,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,(R (R Z7169 u46 46) u64 64),(R u68 Z169 68)⟩,⟨Z1132,Z4729,Z1132,Z1132⟩,⟨Z2030,Z5446,Z2030,Z2030⟩,⟨(R u53 Z2817 53),Z6046,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4148 u86 86) u103 103),(R Z7430 u46 46),(R u65 Z418 65)⟩,⟨Z1347,(R (R Z5141 u86 86) u103 103),Z1347,Z1347⟩,⟨Z2236,(R Z5537 u103 103),Z2236,Z2236⟩,⟨(R u121 Z3039 121),Z6338,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z645,Z4308,(R Z7631 u64 64),Z645⟩,⟨Z1564,(R Z5233 u87 87),Z1564,Z1564⟩,⟨Z2439,Z5687,Z2439,Z2439⟩,⟨Z3321,Z6634,Z3321,Z3321⟩⟩,⟨⟨Z888,(R Z4560 u106 106),(R Z7792 u46 46),Z888⟩,⟨(R u4 Z1834 4),Z5332,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2639,Z5800,Z2639,Z2639⟩,⟨Z3572,(R Z6882 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z6981 u64 64),(R u65 Z24 65)⟩,⟨Z967,Z4617,(R Z7826 u64 64),Z967⟩,⟨(R u117 Z1903 117),(R Z5371 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2707 124),Z5830,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z228,Z3829,(R Z7237 u64 64),Z228⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R Z5077 u86 86) u103 103),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R Z2082 u120 120),(R Z5471 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2922 57),Z6126,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z517,(R Z4185 u86 86),(R Z7475 u46 46),Z517⟩,⟨Z1389,(R Z5165 u86 86),Z1389,Z1389⟩,⟨(R Z2290 u106 106),Z5561,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3103 124),Z6430,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u79 Z735 79),Z4376,Z7665,(R u79 Z735 79)⟩,⟨Z1659,(R (R Z5270 u87 87) u106 106),Z1659,Z1659⟩,⟨Z2487,(R (R Z5721 u103 103) u120 120),Z2487,Z2487⟩,⟨Z3384,(R Z6694 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3691,(R (R Z7033 u46 46) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4655,(R Z7847 u64 64),(R u68 Z1004 68)⟩,⟨(R Z1950 u46 46),Z5397,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2741 117),(R Z5859 u120 120),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z3877,(R Z7286 u64 64),(R (R Z330 u87 87) u103 103)⟩,⟨(R u121 Z1271 121),(R Z5095 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2159 u46 46),(R Z5490 u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2945 121),Z6210,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4238 u87 87) u120 120),Z7510,(R u4 Z566 4)⟩,⟨(R Z1441 u96 96),(R (R Z5188 u86 86) u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2377,(R Z5582 u120 120),Z2377,Z2377⟩,⟨(R Z3208 u94 94),Z6482,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u79 Z752 79),Z4418,(R Z7686 u64 64),(R u79 Z752 79)⟩,⟨Z1741,(R Z5291 u87 87),Z1741,Z1741⟩,⟨Z2503,(R (R Z5749 u103 103) u120 120),Z2503,Z2503⟩,⟨Z3441,Z6758,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3735,Z7110,(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z4692,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1976,(R Z5421 u106 106),Z1976,Z1976⟩,⟨(R u53 Z2761 53),Z5998,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3966,(R Z7397 u64 64),(R u68 Z371 68)⟩,⟨Z1328,(R (R Z5127 u86 86) u103 103),Z1328,Z1328⟩,⟨Z2219,Z5524,Z2219,Z2219⟩,⟨(R u57 Z3011 57),Z6294,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4284,(R Z7584 u46 46),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u30 Z1509 30),(R (R Z5218 u87 87) u120 120),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2409,(R Z5671 u106 106),Z2409,Z2409⟩,⟨Z3259,Z6582,Z3259,Z3259⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4516 u103 103) u106 106),(R Z7772 u46 46),(R u1 Z817 1)⟩,⟨(R Z1813 u103 103),Z5315,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2583,(R Z5781 u106 106),Z2583,Z2583⟩,⟨Z3503,(R Z6825 u46 46),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3782,(R Z7187 u64 64),(R u68 Z173 68)⟩,⟨Z1141,(R (R Z5057 u86 86) u87 87),Z1141,Z1141⟩,⟨Z2038,(R Z5450 u120 120),Z2038,Z2038⟩,⟨(R u53 Z2821 53),Z6066,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4153 u86 86),Z7435,(R u65 Z427 65)⟩,⟨Z1363,(R (R Z5146 u86 86) u103 103),Z1363,Z1363⟩,⟨Z2240,(R Z5542 u106 106),Z2240,Z2240⟩,⟨(R u124 Z3085 124),Z6354,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4312,Z7637,(R u78 Z683 78)⟩,⟨(R u79 Z1591 79),(R Z5249 u87 87),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2448 u103 103),Z5692,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3337,(R Z6650 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z905,(R Z4568 u106 106),Z7797,Z905⟩,⟨(R u68 Z1848 68),(R Z5336 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2660,Z5806,Z2660,Z2660⟩,⟨Z3579,Z6910,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,Z6940,(R u1 Z8 1)⟩,⟨(R Z916 u86 86),(R Z4582 u106 106),Z7805,(R Z916 u86 86)⟩,⟨(R u68 Z1859 68),Z5355,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2667,(R Z5813 u120 120),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z181 1),Z3792,(R Z7201 u64 64),(R u1 Z181 1)⟩,⟨Z1153,(R (R (R Z5063 u86 86) u87 87) u106 106),Z1153,Z1153⟩,⟨Z2047,(R Z5456 u103 103),Z2047,Z2047⟩,⟨(R Z2880 u64 64),(R Z6086 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z450,(R Z4162 u86 86),Z7441,Z450⟩,⟨Z1370,(R (R Z5151 u86 86) u106 106),Z1370,Z1370⟩,⟨Z2249,(R Z5549 u106 106),Z2249,Z2249⟩,⟨(R u124 Z3092 124),Z6378,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z693 78),Z4336,Z7652,(R u78 Z693 78)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5257 u87 87),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2472,Z5701,Z2472,Z2472⟩,⟨Z3353,(R Z6659 u46 46),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,Z7010,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),Z4628,(R Z7832 u64 64),(R u4 Z976 4)⟩,⟨Z1924,(R (R Z5378 u106 106) u120 120),Z1924,Z1924⟩,⟨(R u53 Z2725 53),(R Z5839 u120 120),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3835,(R Z7247 u64 64),(R Z253 u14 14)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R Z5082 u86 86),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u57 Z2100 57),Z5476,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2932 121),Z6150,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z543,(R Z4192 u87 87),(R Z7482 u64 64),Z543⟩,⟨Z1394,(R Z5172 u86 86),Z1394,Z1394⟩,⟨(R Z2319 u46 46),Z5567,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6450,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z740 79),Z4388,(R Z7672 u64 64),(R u79 Z740 79)⟩,⟨(R u65 Z1700 65),(R (R Z5276 u87 87) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2492,(R Z5730 u103 103),Z2492,Z2492⟩,⟨Z3413,Z6716,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3712,Z7042,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),Z4668,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1963,(R Z5404 u120 120),Z1963,Z1963⟩,⟨(R u117 Z2748 117),(R Z5871 u120 120),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3882,Z7295,(R u4 Z341 4)⟩,⟨Z1282,(R Z5103 u86 86),Z1282,Z1282⟩,⟨Z2195,Z5497,Z2195,Z2195⟩,⟨(R u57 Z2954 57),Z6234,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4250 u87 87),(R Z7535 u46 46),(R u68 Z583 68)⟩,⟨Z1473,(R Z5201 u87 87),Z1473,Z1473⟩,⟨Z2388,(R Z5655 u103 103),Z2388,Z2388⟩,⟨(R Z3234 u64 64),(R Z6492 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4473 u106 106),Z7703,(R u79 Z757 79)⟩,⟨(R Z1762 u106 106),(R Z5297 u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5760 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3470,Z6780,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,Z7126,(R u68 Z161 68)⟩,⟨(R u30 Z1084 30),Z4706,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1985,Z5426,Z1985,Z1985⟩,⟨(R u117 Z2787 117),Z6018,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4132 u86 86),Z7417,(R u68 Z379 68)⟩,⟨(R Z1337 u94 94),(R Z5132 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2226,Z5530,Z2226,Z2226⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6313,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4293,Z7602,(R u78 Z633 78)⟩,⟨Z1553,(R (R Z5225 u87 87) u106 106),Z1553,Z1553⟩,⟨(R Z2426 u15 15),Z5678,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3293,Z6606,Z3293,Z3293⟩⟩,⟨⟨(R u65 Z854 65),(R Z4536 u103 103),(R Z7783 u46 46),(R u65 Z854 65)⟩,⟨Z1818,(R Z5323 u120 120),Z1818,Z1818⟩,⟨Z2608,Z5789,Z2608,Z2608⟩,⟨Z3533,(R Z6855 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3629,(R Z6967 u46 46),(R u1 Z13 1)⟩,⟨Z928,Z4596,(R (R Z7814 u46 46) u64 64),Z928⟩,⟨(R u68 Z1864 68),(R Z5359 u120 120),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2690 u60 60),(R Z5819 u120 120),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u1 Z193 1),Z3803,(R Z7223 u46 46),(R u1 Z193 1)⟩,⟨Z1186,(R (R Z5067 u86 86) u87 87),Z1186,Z1186⟩,⟨Z2055,(R Z5462 u103 103),Z2055,Z2055⟩,⟨(R Z2884 u64 64),(R Z6100 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4169 u86 86),(R Z7457 u46 46),(R u78 Z472 78)⟩,⟨Z1375,(R (R Z5156 u86 86) u106 106),Z1375,Z1375⟩,⟨(R Z2267 u60 60),Z5553,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3096 124),Z6394,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4356 u120 120),Z7657,(R (R u78 Z701 78) u94 94)⟩,⟨(R u32 Z1612 32),(R (R Z5261 u87 87) u103 103),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5710 u103 103) u106 106),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3372,(R Z6669 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3680,(R Z7021 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),Z4641,(R Z7837 u46 46),(R u4 Z984 4)⟩,⟨Z1937,Z5383,Z1937,Z1937⟩,⟨(R u53 Z2731 53),Z5845,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3861,(R Z7264 u64 64),(R Z277 u86 86)⟩,⟨(R u57 Z1244 57),(R Z5087 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2125 121),Z5481,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),(R Z6166 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4198 u87 87),(R Z7487 u64 64),(R u4 Z554 4)⟩,⟨(R u32 Z1400 32),(R Z5177 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2334,Z5572,Z2334,Z2334⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6469,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4406 u120 120),Z7676,(R u79 Z745 79)⟩,⟨Z1717,(R Z5283 u87 87),Z1717,Z1717⟩,⟨Z2496,(R (R Z5734 u103 103) u120 120),Z2496,Z2496⟩,⟨Z3420,Z6733,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3722,Z7079,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),Z4674,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1968,Z5410,Z1968,Z1968⟩,⟨(R u53 Z2754 53),Z5966,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3886,(R Z7339 u46 46),(R u4 Z351 4)⟩,⟨(R u30 Z1299 30),(R Z5107 u86 86),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2207,Z5502,Z2207,Z2207⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6262,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4258,Z7567,(R u68 Z590 68)⟩,⟨(R Z1498 u94 94),(R Z5208 u87 87),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2395 u106 106),(R Z5661 u103 103),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3244,Z6522,Z3244,Z3244⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4484,Z7720,(R (R Z780 u14 14) u15 15)⟩,⟨Z1770,(R Z5302 u87 87),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5767 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,(R Z6792 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3761,Z7160,(R u68 Z166 68)⟩,⟨(R u30 Z1093 30),(R Z4716 u120 120),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1998,(R Z5443 u103 103),Z1998,Z1998⟩,⟨(R u53 Z2808 53),Z6034,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4142 u86 86),Z7427,(R u1 Z392 1)⟩,⟨Z1341,(R Z5137 u86 86),Z1341,Z1341⟩,⟨Z2233,(R Z5534 u103 103),Z2233,Z2233⟩,⟨(R u121 Z3036 121),Z6326,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4300 u120 120),(R Z7619 u46 46),(R u79 Z639 79)⟩,⟨(R u32 Z1558 32),(R Z5229 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2433,(R Z5683 u120 120),Z2433,Z2433⟩,⟨Z3317,Z6622,Z3317,Z3317⟩⟩,⟨⟨Z882,(R Z4548 u103 103),(R Z7787 u46 46),Z882⟩,⟨(R u4 Z1828 4),(R Z5329 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2623,Z5795,Z2623,Z2623⟩,⟨Z3539,(R Z6873 u64 64),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z6977,(R u1 Z18 1)⟩,⟨Z958,(R Z4608 u120 120),Z7821,Z958⟩,⟨(R u53 Z1885 53),(R Z5366 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u124 Z2700 124),Z5826,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3826,Z7232,(R u65 Z208 65)⟩,⟨(R u32 Z1197 32),(R Z5073 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5467 u106 106),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u57 Z2917 57),Z6114,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z503,(R (R Z4176 u86 86) u120 120),Z7468,Z503⟩,⟨Z1386,(R (R Z5161 u86 86) u120 120),Z1386,Z1386⟩,⟨(R u124 Z2278 124),Z5558,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3100 124),Z6418,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z732 79),Z4368,Z7662,(R u79 Z732 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z5266 u87 87) u103 103),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨Z2484,(R Z5717 u103 103),Z2484,Z2484⟩,⟨Z3378,Z6682,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3686,Z7028,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),Z4651,(R Z7842 u64 64),(R u4 Z990 4)⟩,⟨Z1947,(R Z5393 u120 120),Z1947,Z1947⟩,⟨(R u117 Z2737 117),Z5855,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z304,Z3874,(R Z7279 u46 46),Z304⟩,⟨(R u121 Z1265 121),(R (R Z5092 u86 86) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z5486,Z2151,Z2151⟩,⟨(R u121 Z2942 121),Z6186,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4214 u87 87) u106 106),Z7504,(R u4 Z561 4)⟩,⟨(R u124 Z1430 124),(R (R Z5183 u86 86) u120 120),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2346,(R Z5577 u120 120),Z2346,Z2346⟩,⟨Z3205,Z6474,Z3205,Z3205⟩⟩,⟨⟨(R u79 Z749 79),Z4415,(R Z7681 u64 64),(R u79 Z749 79)⟩,⟨Z1735,(R Z5287 u87 87),Z1735,Z1735⟩,⟨Z2500,(R (R Z5743 u103 103) u120 120),Z2500,Z2500⟩,⟨Z3427,(R Z6747 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3729,Z7089,(R u4 Z146 4)⟩,⟨(R u53 Z1038 53),Z4686,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1973,Z5417,Z1973,Z1973⟩,⟨(R u53 Z2758 53),Z5982,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z3935 u106 106),Z7385,(R u68 Z365 68)⟩,⟨Z1316,(R (R Z5111 u86 86) u120 120),Z1316,Z1316⟩,⟨Z2213,(R Z5521 u103 103),Z2213,Z2213⟩,⟨(R u121 Z2981 121),(R Z6278 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z619,(R Z4274 u106 106),Z7576,Z619⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z5214 u87 87),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2404,(R Z5665 u106 106),Z2404,Z2404⟩,⟨Z3256,Z6577,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z799 78),Z4505,Z7730,(R u78 Z799 78)⟩,⟨Z1789,(R (R Z5309 u87 87) u120 120),Z1789,Z1789⟩,⟨Z2576,(R Z5773 u106 106),Z2576,Z2576⟩,⟨Z3496,Z6821,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3776,(R Z7171 u64 64),(R u68 Z170 68)⟩,⟨Z1134,Z4730,Z1134,Z1134⟩,⟨Z2031,Z5447,Z2031,Z2031⟩,⟨(R u53 Z2818 53),Z6050,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4149 u86 86) u106 106),Z7431,(R u65 Z421 65)⟩,⟨Z1349,(R (R Z5142 u86 86) u103 103),Z1349,Z1349⟩,⟨Z2237,(R (R Z5538 u103 103) u120 120),Z2237,Z2237⟩,⟨(R u121 Z3040 121),Z6342,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4309,(R Z7632 u64 64),(R u78 Z679 78)⟩,⟨Z1566,(R Z5234 u87 87),Z1566,Z1566⟩,⟨(R u79 Z2440 79),Z5688,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3323,(R Z6638 u46 46),Z3323,Z3323⟩⟩,⟨⟨Z889,(R Z4564 u106 106),(R (R Z7793 u46 46) u64 64),Z889⟩,⟨(R u4 Z1836 4),Z5333,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2649,Z5801,Z2649,Z2649⟩,⟨Z3574,(R Z6883 u64 64),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R Z6991 u64 64),(R u65 Z25 65)⟩,⟨(R Z968 u87 87),Z4619,(R Z7827 u46 46),(R Z968 u87 87)⟩,⟨(R u117 Z1905 117),(R Z5372 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2715 u120 120),Z5831,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z244,Z3830,Z7242,Z244⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R Z5078 u86 86) u106 106),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2083,(R Z5472 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2926 57),Z6134,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4186 u86 86),Z7476,(R Z518 u15 15)⟩,⟨Z1390,(R Z5166 u86 86),Z1390,Z1390⟩,⟨Z2295,(R Z5562 u120 120),Z2295,Z2295⟩,⟨(R u124 Z3104 124),(R Z6434 u46 46),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4378 u103 103),(R Z7666 u64 64),(R u79 Z736 79)⟩,⟨(R u1 Z1663 1),(R (R Z5271 u87 87) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,(R Z5723 u103 103),Z2488,Z2488⟩,⟨Z3385,(R (R Z6698 u46 46) u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3692,Z7034,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4656,(R Z7849 u46 46),(R u68 Z1006 68)⟩,⟨Z1954,Z5398,Z1954,Z1954⟩,⟨(R u117 Z2742 117),Z5862,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,Z3878,(R Z7287 u46 46),Z334⟩,⟨(R u121 Z1274 121),(R Z5096 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2161 u46 46),Z5492,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2946,Z6214,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4239 u87 87) u120 120),(R Z7511 u64 64),(R u68 Z574 68)⟩,⟨Z1447,(R (R Z5189 u86 86) u120 120),Z1447,Z1447⟩,⟨(R u78 Z2378 78),(R Z5583 u120 120),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3209 u94 94),Z6486,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u79 Z753 79),Z4419,(R Z7687 u64 64),(R u79 Z753 79)⟩,⟨Z1744,(R Z5292 u87 87),Z1744,Z1744⟩,⟨Z2504,(R Z5752 u103 103),Z2504,Z2504⟩,⟨Z3443,(R Z6763 u64 64),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3737,Z7112,(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R Z4693 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1979,Z5422,Z1979,Z1979⟩,⟨(R u53 Z2762 53),Z6002,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4122 u86 86) u87 87),Z7399,(R u68 Z372 68)⟩,⟨Z1329,(R (R Z5128 u86 86) u106 106),Z1329,Z1329⟩,⟨Z2220,Z5525,Z2220,Z2220⟩,⟨(R u57 Z3012 57),Z6298,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4286,Z7586,(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5220 u87 87),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2412,Z5672,Z2412,Z2412⟩,⟨Z3260,Z6590,Z3260,Z3260⟩⟩,⟨⟨(R u65 Z840 65),(R Z4520 u103 103),Z7776,(R u65 Z840 65)⟩,⟨(R Z1814 u103 103),(R Z5316 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2584,(R Z5782 u106 106),Z2584,Z2584⟩,⟨Z3505,Z6826,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3784,Z7190,(R u68 Z174 68)⟩,⟨Z1143,(R (R Z5058 u86 86) u87 87),Z1143,Z1143⟩,⟨Z2039,Z5452,Z2039,Z2039⟩,⟨(R u53 Z2822 53),Z6070,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4155 u86 86),Z7436,(R u65 Z428 65)⟩,⟨Z1364,(R (R Z5147 u86 86) u103 103),Z1364,Z1364⟩,⟨Z2241,(R Z5543 u106 106),Z2241,Z2241⟩,⟨(R u124 Z3086 124),Z6358,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4314,(R Z7639 u46 46),(R u78 Z685 78)⟩,⟨Z1592,(R Z5251 u87 87),Z1592,Z1592⟩,⟨Z2454,Z5696,Z2454,Z2454⟩,⟨Z3339,Z6653,Z3339,Z3339⟩⟩,⟨⟨(R Z911 u86 86),(R Z4569 u106 106),Z7800,(R Z911 u86 86)⟩,⟨(R u68 Z1851 68),Z5338,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2661,(R Z5807 u120 120),Z2661,Z2661⟩,⟨Z3585,Z6914,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z6945 u64 64),(R u1 Z9 1)⟩,⟨Z917,(R Z4584 u106 106),Z7806,Z917⟩,⟨(R u68 Z1860 68),Z5356,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2673,Z5816,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z186 1),Z3794,(R Z7211 u46 46),(R u1 Z186 1)⟩,⟨Z1154,(R (R Z5064 u86 86) u87 87),Z1154,Z1154⟩,⟨Z2050,(R Z5457 u103 103),Z2050,Z2050⟩,⟨(R Z2881 u64 64),Z6090,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4164 u86 86),Z7442,(R Z461 u14 14)⟩,⟨Z1372,(R (R Z5152 u86 86) u106 106),Z1372,Z1372⟩,⟨Z2253,(R Z5550 u106 106),Z2253,Z2253⟩,⟨(R u124 Z3093 124),Z6382,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z696 78),Z4340,Z7653,(R u78 Z696 78)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R (R (R Z5258 u87 87) u103 103) u106 106),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5703 u120 120),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3355,Z6661,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3674,Z7013,(R u65 Z30 65)⟩,⟨(R u4 Z978 4),Z4629,(R Z7833 u46 46),(R u4 Z978 4)⟩,⟨Z1925,(R Z5380 u106 106),Z1925,Z1925⟩,⟨(R u53 Z2726 53),Z5841,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3837,Z7259,(R Z254 u14 14)⟩,⟨Z1235,(R Z5083 u86 86),Z1235,Z1235⟩,⟨(R u57 Z2102 57),(R Z5477 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2933 121),(R Z6154 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z546,(R Z4194 u87 87),(R Z7483 u46 46),Z546⟩,⟨(R u32 Z1395 32),(R Z5173 u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2320 u46 46),(R Z5568 u120 120),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6457,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z741 79),Z4392,Z7673,(R u79 Z741 79)⟩,⟨(R u65 Z1703 65),(R Z5277 u87 87),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,(R Z5731 u103 103),Z2493,Z2493⟩,⟨Z3415,Z6719,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3713,Z7070,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),Z4671,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1965,Z5406,Z1965,Z1965⟩,⟨(R u117 Z2751 117),Z5954,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3883,Z7308,(R u4 Z345 4)⟩,⟨Z1288,(R (R Z5104 u86 86) u103 103),Z1288,Z1288⟩,⟨Z2196,Z5498,Z2196,Z2196⟩,⟨(R u57 Z2955 57),Z6238,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4252 u87 87),(R Z7556 u64 64),(R u68 Z586 68)⟩,⟨(R Z1495 u94 94),(R (R Z5204 u87 87) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u78 Z2389 78),(R Z5656 u103 103),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R Z3235 u64 64),Z6502,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z758,(R Z4475 u106 106),(R Z7704 u64 64),Z758⟩,⟨(R Z1763 u106 106),(R Z5298 u87 87),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5761 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3471,Z6781,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,(R Z7141 u46 46),(R u68 Z162 68)⟩,⟨(R u30 Z1087 30),Z4708,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1986,(R Z5427 u120 120),Z1986,Z1986⟩,⟨(R (R Z2805 u86 86) u120 120),Z6022,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨Z384,(R Z4133 u86 86),Z7423,Z384⟩,⟨Z1338,(R Z5133 u86 86),Z1338,Z1338⟩,⟨Z2228,Z5531,Z2228,Z2228⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6314,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4296,(R Z7604 u64 64),(R u78 Z635 78)⟩,⟨(R u32 Z1554 32),(R Z5226 u87 87),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2428,Z5679,Z2428,Z2428⟩,⟨(R u124 Z3296 124),Z6610,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z864,(R (R Z4538 u103 103) u120 120),Z7784,Z864⟩,⟨(R u4 Z1822 4),Z5325,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2610,Z5790,Z2610,Z2610⟩,⟨Z3534,Z6857,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,Z6968,(R u1 Z14 1)⟩,⟨Z935,Z4600,(R Z7816 u64 64),Z935⟩,⟨(R u53 Z1874 53),Z5361,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2691 u60 60),Z5821,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u65 Z202 65),Z3806,Z7227,(R u65 Z202 65)⟩,⟨(R u32 Z1187 32),(R (R (R Z5069 u86 86) u87 87) u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2056,(R Z5464 u106 106),Z2056,Z2056⟩,⟨(R Z2885 u64 64),Z6102,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4173 u86 86) u120 120),(R Z7460 u64 64),(R u78 Z478 78)⟩,⟨Z1377,(R Z5157 u86 86),Z1377,Z1377⟩,⟨(R Z2268 u60 60),Z5554,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3097 124),(R Z6398 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4361,Z7658,(R (R u78 Z702 78) u94 94)⟩,⟨(R u32 Z1614 32),(R (R Z5262 u87 87) u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2481,(R (R (R Z5713 u103 103) u106 106) u120 120),Z2481,Z2481⟩,⟨Z3373,(R Z6670 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R Z7023 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),Z4642,(R (R Z7839 u46 46) u64 64),(R u4 Z986 4)⟩,⟨Z1940,Z5388,Z1940,Z1940⟩,⟨(R u53 Z2732 53),Z5846,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z281,Z3866,(R Z7268 u46 46),Z281⟩,⟨(R u57 Z1248 57),(R Z5088 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),Z5482,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),Z6170,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4200 u87 87),(R Z7488 u64 64),(R u4 Z555 4)⟩,⟨(R Z1418 u60 60),(R (R Z5179 u86 86) u120 120),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2342,(R Z5573 u120 120),Z2342,Z2342⟩,⟨Z3158,Z6470,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z746 79),(R Z4408 u120 120),(R Z7677 u64 64),(R u79 Z746 79)⟩,⟨Z1723,(R Z5284 u87 87),Z1723,Z1723⟩,⟨Z2497,(R Z5736 u103 103),Z2497,Z2497⟩,⟨Z3422,Z6736,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3725,Z7080,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1030 53),Z4676,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1970,Z5411,Z1970,Z1970⟩,⟨(R u53 Z2755 53),Z5970,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3902 u86 86),Z7341,(R u4 Z352 4)⟩,⟨(R u30 Z1300 30),(R Z5108 u86 86),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2208,(R Z5504 u120 120),Z2208,Z2208⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6266,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4266,Z7569,(R u68 Z592 68)⟩,⟨Z1499,(R Z5210 u87 87),Z1499,Z1499⟩,⟨Z2401,(R Z5662 u103 103),Z2401,Z2401⟩,⟨Z3245,Z6526,Z3245,Z3245⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4488,(R Z7723 u46 46),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1782,(R (R Z5303 u87 87) u120 120),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5769 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,Z6794,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3762,(R Z7162 u64 64),(R u68 Z167 68)⟩,⟨Z1099,(R Z4718 u120 120),Z1099,Z1099⟩,⟨Z2000,(R Z5444 u106 106),Z2000,Z2000⟩,⟨(R u53 Z2809 53),Z6038,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4144 u86 86),Z7428,(R u1 Z398 1)⟩,⟨Z1343,(R (R (R Z5138 u86 86) u103 103) u106 106),Z1343,Z1343⟩,⟨Z2234,(R Z5535 u103 103),Z2234,Z2234⟩,⟨(R u121 Z3037 121),Z6330,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4305,Z7620,(R u79 Z640 79)⟩,⟨(R u32 Z1560 32),(R Z5230 u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u79 Z2434 79),Z5685,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3318,(R Z6626 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z885,(R Z4552 u103 103),(R Z7790 u64 64),Z885⟩,⟨(R u4 Z1831 4),(R Z5330 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2634,Z5796,Z2634,Z2634⟩,⟨Z3540,(R Z6878 u46 46),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z6978 u46 46),(R u65 Z20 65)⟩,⟨(R Z964 u87 87),Z4613,(R Z7822 u64 64),(R Z964 u87 87)⟩,⟨(R u53 Z1888 53),(R Z5368 u103 103),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u124 Z2701 124),Z5827,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3827,Z7233,(R u65 Z212 65)⟩,⟨(R u32 Z1200 32),(R Z5074 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5468 u106 106),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u57 Z2920 57),Z6118,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4181 u86 86),Z7472,(R Z514 u15 15)⟩,⟨Z1387,(R Z5163 u86 86),Z1387,Z1387⟩,⟨(R u124 Z2285 124),Z5559,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3101 124),Z6422,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z733 79),Z4373,(R Z7663 u46 46),(R u79 Z733 79)⟩,⟨(R u32 Z1623 32),(R (R Z5267 u87 87) u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2485,(R Z5718 u103 103),Z2485,Z2485⟩,⟨Z3380,(R Z6686 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3689,(R Z7030 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),Z4652,(R Z7843 u46 46),(R u68 Z999 68)⟩,⟨(R Z1948 u46 46),Z5395,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2738 117),Z5856,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3875,Z7280,(R Z306 u15 15)⟩,⟨(R u121 Z1268 121),(R Z5093 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2157 u46 46),Z5487,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2943 121),Z6202,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4220 u87 87),Z7506,(R u4 Z563 4)⟩,⟨(R u124 Z1435 124),(R Z5185 u86 86),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2347,Z5579,Z2347,Z2347⟩,⟨(R Z3206 u94 94),(R Z6478 u46 46),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u79 Z750 79),Z4416,(R Z7682 u46 46),(R u79 Z750 79)⟩,⟨Z1736,(R (R Z5288 u87 87) u120 120),Z1736,Z1736⟩,⟨Z2501,(R Z5745 u103 103),Z2501,Z2501⟩,⟨Z3428,Z6749,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3732,Z7107,(R u4 Z147 4)⟩,⟨(R u53 Z1039 53),Z4688,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1974,Z5419,Z1974,Z1974⟩,⟨(R u53 Z2759 53),Z5986,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3954,(R Z7387 u64 64),(R u68 Z366 68)⟩,⟨Z1317,(R Z5113 u86 86),Z1317,Z1317⟩,⟨Z2215,(R Z5522 u106 106),Z2215,Z2215⟩,⟨Z2999,Z6282,Z2999,Z2999⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4275 u106 106),(R Z7577 u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R u30 Z1505 30),(R Z5215 u87 87),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2406,(R (R Z5668 u106 106) u120 120),Z2406,Z2406⟩,⟨Z3257,Z6578,Z3257,Z3257⟩⟩,⟨⟨Z811,Z4506,(R Z7731 u64 64),Z811⟩,⟨Z1790,(R Z5312 u87 87),Z1790,Z1790⟩,⟨Z2581,(R Z5778 u106 106),Z2581,Z2581⟩,⟨Z3500,Z6823,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3778,(R Z7172 u64 64),(R u68 Z171 68)⟩,⟨Z1135,Z4731,Z1135,Z1135⟩,⟨Z2032,Z5448,Z2032,Z2032⟩,⟨(R u53 Z2819 53),Z6054,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4150 u86 86) u106 106),Z7432,(R u65 Z422 65)⟩,⟨Z1355,(R (R Z5143 u86 86) u103 103),Z1355,Z1355⟩,⟨Z2238,(R Z5540 u103 103),Z2238,Z2238⟩,⟨(R u121 Z3041 121),(R Z6346 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4310,Z7634,(R u78 Z680 78)⟩,⟨Z1568,(R (R Z5247 u87 87) u103 103),Z1568,Z1568⟩,⟨(R u79 Z2443 79),(R Z5689 u120 120),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3331,Z6642,Z3331,Z3331⟩⟩,⟨⟨Z890,(R Z4566 u106 106),(R Z7795 u64 64),Z890⟩,⟨(R u4 Z1837 4),Z5334,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2658,Z5802,Z2658,Z2658⟩,⟨Z3575,Z6898,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7005 u46 46),(R u65 Z26 65)⟩,⟨(R Z969 u87 87),Z4620,(R (R Z7829 u46 46) u64 64),(R Z969 u87 87)⟩,⟨(R u117 Z1907 117),(R Z5373 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),(R Z5833 u120 120),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3831,Z7243,(R Z249 u14 14)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),(R Z5079 u86 86),(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨(R u57 Z2086 57),Z5473,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2929 57),Z6138,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4187 u86 86),Z7477,(R u79 Z531 79)⟩,⟨Z1391,(R (R Z5168 u86 86) u120 120),Z1391,Z1391⟩,⟨Z2310,Z5564,Z2310,Z2310⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6438,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4380 u103 103),Z7667,(R u79 Z737 79)⟩,⟨Z1680,(R (R Z5272 u87 87) u106 106),Z1680,Z1680⟩,⟨Z2489,(R Z5724 u103 103),Z2489,Z2489⟩,⟨Z3386,Z6702,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3696,(R Z7035 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4658 u120 120),(R (R Z7850 u46 46) u64 64),(R u68 Z1008 68)⟩,⟨Z1955,(R Z5399 u120 120),Z1955,Z1955⟩,⟨(R u117 Z2744 117),(R Z5864 u120 120),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3879,(R Z7288 u46 46),(R u4 Z335 4)⟩,⟨(R u121 Z1276 121),(R (R Z5098 u86 86) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2162 u46 46),Z5493,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2951 57),(R Z6218 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4240 u87 87) u120 120),Z7516,(R u68 Z577 68)⟩,⟨(R u30 Z1450 30),(R Z5192 u86 86),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2382,Z5586,Z2382,Z2382⟩,⟨Z3211,(R Z6489 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z754 79),Z4420,Z7699,(R u79 Z754 79)⟩,⟨Z1750,(R Z5293 u87 87),Z1750,Z1750⟩,⟨Z2505,(R Z5754 u106 106),Z2505,Z2505⟩,⟨Z3445,Z6767,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3738,(R Z7114 u46 46),(R u4 Z156 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z4696 u120 120),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z1981,Z5423,Z1981,Z1981⟩,⟨(R u53 Z2763 53),Z6006,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4124 u86 86) u87 87),Z7400,(R u68 Z373 68)⟩,⟨Z1330,(R Z5129 u86 86),Z1330,Z1330⟩,⟨Z2221,Z5526,Z2221,Z2221⟩,⟨(R u57 Z3013 57),Z6301,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4288,(R Z7587 u64 64),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z5221 u87 87),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2413,Z5673,Z2413,Z2413⟩,⟨Z3261,Z6594,Z3261,Z3261⟩⟩,⟨⟨(R u65 Z843 65),(R Z4524 u103 103),(R Z7778 u46 46),(R u65 Z843 65)⟩,⟨Z1815,Z5320,Z1815,Z1815⟩,⟨Z2585,(R (R Z5784 u106 106) u120 120),Z2585,Z2585⟩,⟨Z3527,(R Z6828 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z175,Z3786,Z7191,Z175⟩,⟨Z1146,(R (R Z5059 u86 86) u87 87),Z1146,Z1146⟩,⟨Z2042,Z5453,Z2042,Z2042⟩,⟨(R u117 Z2843 117),Z6074,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4156 u86 86),Z7438,(R u65 Z431 65)⟩,⟨Z1367,(R (R Z5148 u86 86) u106 106),Z1367,Z1367⟩,⟨Z2242,(R Z5544 u106 106),Z2242,Z2242⟩,⟨(R u124 Z3088 124),Z6366,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4324,Z7640,(R u78 Z687 78)⟩,⟨(R u79 Z1595 79),(R Z5253 u87 87),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2459,Z5697,Z2459,Z2459⟩,⟨Z3341,Z6654,Z3341,Z3341⟩⟩,⟨⟨(R Z913 u86 86),(R Z4572 u106 106),Z7801,(R Z913 u86 86)⟩,⟨(R u68 Z1853 68),Z5339,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2663,Z5809,Z2663,Z2663⟩,⟨Z3589,(R Z6916 u64 64),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3619,(R Z6958 u64 64),(R u1 Z11 1)⟩,⟨Z922,(R Z4588 u106 106),(R Z7807 u64 64),Z922⟩,⟨(R u68 Z1862 68),Z5357,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2678,Z5817,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z188 1),Z3799,Z7220,(R u1 Z188 1)⟩,⟨Z1182,(R (R Z5065 u86 86) u87 87),Z1182,Z1182⟩,⟨Z2052,(R Z5458 u103 103),Z2052,Z2052⟩,⟨Z2882,Z6094,Z2882,Z2882⟩⟩,⟨⟨(R Z462 u14 14),(R Z4166 u86 86),(R Z7443 u64 64),(R Z462 u14 14)⟩,⟨Z1373,(R (R (R Z5153 u86 86) u106 106) u120 120),Z1373,Z1373⟩,⟨Z2264,Z5551,Z2264,Z2264⟩,⟨(R u124 Z3094 124),(R Z6386 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4344,Z7654,(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R (R Z5259 u87 87) u103 103),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5704 u120 120),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3357,Z6662,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R Z7015 u64 64),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),Z4632,Z7834,(R u4 Z980 4)⟩,⟨Z1928,(R Z5381 u106 106),Z1928,Z1928⟩,⟨(R u53 Z2728 53),Z5842,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3839,(R Z7261 u46 46),(R u78 Z263 78)⟩,⟨(R u57 Z1239 57),(R (R Z5084 u86 86) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z5479,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2934 121),Z6158,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4195 u87 87),(R Z7484 u46 46),(R u4 Z548 4)⟩,⟨Z1396,(R (R Z5174 u86 86) u120 120),Z1396,Z1396⟩,⟨Z2321,Z5570,Z2321,Z2321⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6462,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4396,(R Z7674 u46 46),(R u79 Z743 79)⟩,⟨Z1706,(R Z5278 u87 87),Z1706,Z1706⟩,⟨Z2494,(R Z5732 u103 103),Z2494,Z2494⟩,⟨Z3417,Z6725,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3719,Z7071,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),Z4672,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1966,Z5407,Z1966,Z1966⟩,⟨(R u117 Z2752 117),Z5958,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3884,Z7334,(R u4 Z346 4)⟩,⟨(R u30 Z1294 30),(R (R Z5105 u86 86) u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2198,(R Z5499 u120 120),Z2198,Z2198⟩,⟨(R u57 Z2956 57),Z6246,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4254,(R Z7561 u46 46),(R u68 Z587 68)⟩,⟨(R Z1496 u94 94),(R Z5206 u87 87),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u78 Z2390 78),(R Z5657 u103 103),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3237,Z6510,Z3237,Z3237⟩⟩,⟨⟨(R u32 Z777 32),(R Z4476 u106 106),Z7715,(R u32 Z777 32)⟩,⟨(R Z1764 u106 106),(R (R Z5299 u87 87) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5764 u106 106) u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3472,Z6782,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3759,Z7155,(R u68 Z163 68)⟩,⟨Z1088,(R Z4713 u120 120),Z1088,Z1088⟩,⟨Z1992,Z5429,Z1992,Z1992⟩,⟨Z2806,(R Z6026 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z387,(R Z4134 u86 86),Z7425,Z387⟩,⟨(R Z1339 u94 94),(R (R Z5134 u86 86) u120 120),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2230,(R (R Z5532 u103 103) u106 106),Z2230,Z2230⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6318,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4298 u120 120),Z7615,(R u79 Z637 79)⟩,⟨(R u32 Z1555 32),(R Z5227 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2430,Z5680,Z2430,Z2430⟩,⟨(R u124 Z3302 124),(R Z6614 u46 46),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z877,(R (R Z4540 u103 103) u120 120),Z7785,Z877⟩,⟨(R u4 Z1825 4),Z5326,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2611,(R Z5792 u120 120),Z2611,Z2611⟩,⟨Z3536,Z6861,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R Z6970 u64 64),(R u1 Z15 1)⟩,⟨Z938,Z4604,(R Z7819 u46 46),Z938⟩,⟨(R u53 Z1877 53),Z5362,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2692 u60 60),Z5822,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z206 65),Z3808,Z7229,(R u65 Z206 65)⟩,⟨(R u32 Z1191 32),(R (R Z5071 u86 86) u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5465 u106 106),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u57 Z2914 57),Z6106,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4174 u86 86) u120 120),Z7462,(R Z490 u106 106)⟩,⟨Z1381,(R Z5158 u86 86),Z1381,Z1381⟩,⟨(R u124 Z2274 124),(R Z5555 u120 120),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3098 124),Z6406,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4364,(R Z7659 u64 64),(R (R u78 Z703 78) u94 94)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z5263 u87 87) u103 103),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2482,(R (R Z5715 u103 103) u106 106),Z2482,Z2482⟩,⟨Z3375,(R Z6674 u46 46),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3683,Z7024,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),Z4644,Z7840,(R u4 Z987 4)⟩,⟨(R Z1945 u46 46),Z5389,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2735 53),(R Z5848 u120 120),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3868,Z7275,(R Z302 u15 15)⟩,⟨(R u57 Z1250 57),(R Z5090 u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z5483,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),Z6174,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4206 u87 87),Z7501,(R u4 Z557 4)⟩,⟨(R u124 Z1424 124),(R Z5181 u86 86),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2344,Z5575,Z2344,Z2344⟩,⟨(R (R Z3179 u46 46) u64 64),Z6471,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z747 79),Z4413,(R Z7678 u46 46),(R u79 Z747 79)⟩,⟨Z1729,(R Z5285 u87 87),Z1729,Z1729⟩,⟨Z2498,(R Z5737 u103 103),Z2498,Z2498⟩,⟨Z3424,Z6740,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3726,(R Z7081 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4680 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1971,(R Z5413 u120 120),Z1971,Z1971⟩,⟨(R u53 Z2756 53),Z5974,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3910,(R Z7342 u64 64),(R u4 Z353 4)⟩,⟨Z1302,(R Z5109 u86 86),Z1302,Z1302⟩,⟨Z2210,(R Z5505 u120 120),Z2210,Z2210⟩,⟨(R u121 Z2977 121),Z6270,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z599,Z4268,Z7572,Z599⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5211 u87 87) u103 103),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2402,(R Z5663 u106 106),Z2402,Z2402⟩,⟨Z3246,(R Z6530 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4493,(R Z7727 u46 46),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1787,(R Z5305 u87 87),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5770 u106 106) u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3493,(R Z6805 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,(R Z7166 u64 64),(R u68 Z168 68)⟩,⟨Z1131,(R Z4720 u120 120),Z1131,Z1131⟩,⟨Z2001,Z5445,Z2001,Z2001⟩,⟨(R u53 Z2810 53),Z6042,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4147 u86 86) u103 103),Z7429,(R u65 Z415 65)⟩,⟨Z1346,(R (R Z5140 u86 86) u103 103),Z1346,Z1346⟩,⟨Z2235,(R Z5536 u103 103),Z2235,Z2235⟩,⟨(R u121 Z3038 121),(R Z6334 u46 46),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4306,(R Z7627 u46 46),(R u79 Z641 79)⟩,⟨(R u32 Z1562 32),(R (R Z5231 u87 87) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u79 Z2437 79),Z5686,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3319,Z6630,Z3319,Z3319⟩⟩,⟨⟨Z887,(R Z4556 u106 106),(R Z7791 u46 46),Z887⟩,⟨(R u4 Z1833 4),Z5331,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2635,(R Z5798 u120 120),Z2635,Z2635⟩,⟨Z3543,(R (R Z6880 u46 46) u64 64),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,Z6979,(R u65 Z21 65)⟩,⟨(R Z966 u87 87),Z4616,Z7824,(R Z966 u87 87)⟩,⟨(R u53 Z1891 53),(R (R Z5369 u103 103) u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u124 Z2706 124),(R Z5828 u120 120),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z225,Z3828,(R Z7234 u46 46),Z225⟩,⟨(R u32 Z1202 32),(R Z5076 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z5469 u106 106) u120 120),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u57 Z2921 57),Z6122,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4182 u86 86),(R Z7473 u64 64),(R Z515 u15 15)⟩,⟨Z1388,(R Z5164 u86 86),Z1388,Z1388⟩,⟨(R u124 Z2287 124),Z5560,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3102 124),Z6426,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u79 Z734 79),Z4374,Z7664,(R u79 Z734 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R Z5269 u87 87) u106 106),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2486,(R Z5720 u103 103),Z2486,Z2486⟩,⟨Z3382,(R Z6690 u46 46),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3690,(R Z7031 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),Z4653,(R (R Z7845 u46 46) u64 64),(R u68 Z1002 68)⟩,⟨(R Z1949 u46 46),Z5396,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2740 117),(R Z5858 u120 120),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3876,(R Z7282 u64 64),(R Z307 u15 15)⟩,⟨(R u121 Z1270 121),(R Z5094 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2158 u46 46),Z5488,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2944 121),Z6206,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4228 u87 87),(R Z7508 u46 46),(R u4 Z564 4)⟩,⟨(R u124 Z1436 124),(R Z5186 u86 86),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2376,Z5580,Z2376,Z2376⟩,⟨(R Z3207 u94 94),Z6481,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u79 Z751 79),Z4417,(R (R Z7684 u46 46) u64 64),(R u79 Z751 79)⟩,⟨Z1739,(R Z5290 u87 87),Z1739,Z1739⟩,⟨Z2502,(R (R Z5748 u103 103) u120 120),Z2502,Z2502⟩,⟨Z3430,Z6752,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3733,Z7109,(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),Z4690,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1975,(R Z5420 u103 103),Z1975,Z1975⟩,⟨(R u53 Z2760 53),Z5994,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z3958 u120 120),(R Z7396 u64 64),(R u68 Z367 68)⟩,⟨Z1322,(R Z5114 u86 86),Z1322,Z1322⟩,⟨Z2216,Z5523,Z2216,Z2216⟩,⟨(R u57 Z3010 57),(R Z6290 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4280,Z7582,(R (R Z621 u14 14) u15 15)⟩,⟨(R u30 Z1507 30),(R Z5216 u87 87),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2407,(R Z5670 u106 106),Z2407,Z2407⟩,⟨Z3258,Z6581,Z3258,Z3258⟩⟩,⟨⟨(R u1 Z814 1),Z4512,Z7770,(R u1 Z814 1)⟩,⟨Z1799,Z5313,Z1799,Z1799⟩,⟨Z2582,(R (R Z5779 u106 106) u120 120),Z2582,Z2582⟩,⟨Z3501,Z6824,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3780,Z7176,(R u68 Z172 68)⟩,⟨Z1137,Z4732,Z1137,Z1137⟩,⟨Z2033,Z5449,Z2033,Z2033⟩,⟨(R u53 Z2820 53),Z6058,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4152 u86 86) u106 106),(R Z7433 u64 64),(R u65 Z424 65)⟩,⟨Z1358,(R (R (R Z5144 u86 86) u103 103) u120 120),Z1358,Z1358⟩,⟨Z2239,(R Z5541 u103 103),Z2239,Z2239⟩,⟨(R u124 Z3084 124),Z6350,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4311,Z7636,(R u78 Z682 78)⟩,⟨Z1571,(R (R Z5248 u87 87) u106 106),Z1571,Z1571⟩,⟨(R u79 Z2446 79),Z5691,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3335,Z6646,Z3335,Z3335⟩⟩,⟨⟨Z899,(R Z4567 u106 106),(R Z7796 u64 64),Z899⟩,⟨(R u4 Z1838 4),Z5335,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2659,(R Z5803 u120 120),Z2659,Z2659⟩,⟨Z3577,(R Z6900 u64 64),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3651,(R Z7008 u64 64),(R u65 Z27 65)⟩,⟨Z970,Z4624,Z7830,Z970⟩,⟨(R u117 Z1914 117),(R Z5375 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2722 53),(R Z5834 u120 120),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3832,(R Z7244 u46 46),(R Z250 u14 14)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R Z5080 u86 86),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨(R u57 Z2089 57),Z5474,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2930 121),Z6142,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4188 u86 86),(R Z7478 u64 64),(R u79 Z532 79)⟩,⟨Z1392,(R Z5170 u86 86),Z1392,Z1392⟩,⟨(R Z2316 u46 46),Z5565,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6442,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4382 u106 106),(R Z7669 u46 46),(R u79 Z738 79)⟩,⟨(R u65 Z1689 65),(R (R (R Z5273 u87 87) u106 106) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2490,(R Z5725 u103 103),Z2490,Z2490⟩,⟨Z3390,(R Z6706 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z88,Z3707,(R Z7036 u64 64),Z88⟩,⟨(R u68 Z1010 68),(R Z4659 u120 120),(R (R Z7851 u46 46) u64 64),(R u68 Z1010 68)⟩,⟨Z1959,Z5401,Z1959,Z1959⟩,⟨(R u117 Z2745 117),(R Z5865 u120 120),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3880,(R (R Z7289 u46 46) u64 64),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R Z5100 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z5494,Z2189,Z2189⟩,⟨(R u57 Z2952 57),Z6222,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4245 u87 87),Z7520,(R u68 Z580 68)⟩,⟨(R u30 Z1453 30),(R Z5194 u87 87),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u78 Z2383 78),(R (R Z5653 u103 103) u106 106),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3232 u64 64),(R Z6490 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4469 u103 103),(R Z7701 u46 46),(R u79 Z755 79)⟩,⟨(R Z1760 u106 106),(R (R Z5294 u87 87) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2506,(R Z5755 u106 106),Z2506,Z2506⟩,⟨Z3446,(R Z6778 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3739,(R Z7117 u64 64),(R u4 Z158 4)⟩,⟨Z1079,Z4701,Z1079,Z1079⟩,⟨Z1982,Z5424,Z1982,Z1982⟩,⟨(R u117 Z2784 117),Z6010,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4126 u86 86),Z7403,(R u68 Z377 68)⟩,⟨(R Z1335 u94 94),(R Z5130 u86 86),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2224,Z5527,Z2224,Z2224⟩,⟨(R u57 Z3014 57),Z6302,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4291,Z7599,(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z5223 u87 87),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2415,Z5675,Z2415,Z2415⟩,⟨Z3263,(R Z6598 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z845 65),(R Z4528 u103 103),(R Z7781 u64 64),(R u65 Z845 65)⟩,⟨(R Z1816 u103 103),Z5321,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2602,(R (R Z5785 u106 106) u120 120),Z2602,Z2602⟩,⟨Z3530,Z6830,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3787,Z7197,(R u1 Z176 1)⟩,⟨Z1150,(R (R Z5061 u86 86) u87 87),Z1150,Z1150⟩,⟨Z2044,(R (R Z5454 u103 103) u106 106),Z2044,Z2044⟩,⟨Z2865,Z6078,Z2865,Z2865⟩⟩,⟨⟨Z436,(R Z4157 u86 86),Z7439,Z436⟩,⟨Z1368,(R (R Z5149 u86 86) u106 106),Z1368,Z1368⟩,⟨Z2243,(R Z5546 u106 106),Z2243,Z2243⟩,⟨(R u124 Z3090 124),Z6370,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4328 u103 103),Z7641,(R u78 Z689 78)⟩,⟨(R u79 Z1598 79),(R (R Z5254 u87 87) u120 120),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2461,(R Z5698 u120 120),Z2461,Z2461⟩,⟨Z3351,(R Z6657 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z914,(R (R Z4576 u106 106) u120 120),(R Z7802 u64 64),Z914⟩,⟨(R u68 Z1854 68),(R Z5352 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2665,Z5810,Z2665,Z2665⟩,⟨Z3591,(R Z6931 u64 64),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35140 ok35140)
