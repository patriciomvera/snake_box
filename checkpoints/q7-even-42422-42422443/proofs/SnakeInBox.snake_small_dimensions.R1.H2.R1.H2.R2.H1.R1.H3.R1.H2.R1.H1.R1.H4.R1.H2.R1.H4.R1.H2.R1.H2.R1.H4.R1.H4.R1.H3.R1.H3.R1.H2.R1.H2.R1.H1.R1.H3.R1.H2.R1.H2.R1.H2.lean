import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s40377 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195157) (lf 1153018271696814102) (lf 90117)) (node (lf 1384489) (lf 1080966172666970119) (lf 1384489) (lf 1384489)) (node (lf 13356277955) (lf 7600878312461798129716) (lf 13356277955) (lf 13356277955)) (node (lf 140751985574048) (lf 1022431474555158548) (lf 140751985574048) (lf 140751985574048))) (node (node (lf 1646745) (lf 3342661) (lf 8560118002699601379364) (lf 1646745)) (node (lf 11879669903) (lf 1144034161046044762) (lf 11879669903) (lf 11879669903)) (node (lf 13758980291) (lf 963870382527004726) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 1022431475763118118) (lf 1941731) (lf 1941731))) (node (node (lf 3422724115) (lf 3449251) (lf 7969876246530466807864) (lf 3422724115)) (node (lf 103915996995733) (lf 102266795671606) (lf 103915996995733) (lf 103915996995733)) (node (lf 12396716465226405969936) (lf 8855419052257054507084) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9445818464106941382832) (lf 1022435875957178438) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698111123) (lf 918828890909671468) (lf 14698111123) (lf 14698111123)) (node (lf 34638710399003) (lf 17046683768) (lf 34638710399003) (lf 34638710399003)) (node (lf 8191327264458147414166) (lf 126451891093604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 8191147080333092323342) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597575) (lf 3244321) (lf 1153043560464629782) (lf 1597575)) (node (lf 12416524453) (lf 1035940073541779532) (lf 12416524453) (lf 12416524453)) (node (lf 56630151028807) (lf 8855355988668131672116) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427989127207) (lf 1022435872735952918) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 10403045515) (lf 3408215) (lf 8560118003799113007142) (lf 10403045515)) (node (lf 1071961176328683662) (lf 1080990363332509798) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 5167947789) (lf 9372080996614564446262) (lf 5167947789) (lf 5167947789)) (node (lf 8389501029) (lf 140752723509296) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268876947) (lf 3539327) (lf 8560226102284798001212) (lf 10268876947)) (node (lf 31339772796967) (lf 126456320278586) (lf 31339772796967) (lf 31339772796967)) (node (lf 680003) (lf 963883578008715342) (lf 680003) (lf 680003)) (node (lf 2023635) (lf 140753059471464) (lf 2023635) (lf 2023635))) (node (node (lf 12684796045) (lf 819754097153851444) (lf 12684796045) (lf 12684796045)) (node (lf 4094124085) (lf 8043600165833586163756) (lf 4094124085) (lf 4094124085)) (node (lf 6376087579) (lf 127558583541864) (lf 6376087579) (lf 6376087579)) (node (lf 14093884496544902398014) (lf 7231799298206673846292) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1613957) (lf 3326247) (lf 8191147090228696973344) (lf 1613957)) (node (lf 12550758563) (lf 1035941172919189582) (lf 12550758563) (lf 12550758563)) (node (lf 8486466154191170060422) (lf 9371927873127721943092) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 1022408385615937568) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7527046280383705464964) (lf 3391845) (lf 8560118009296671146032) (lf 7527046280383705464964)) (node (lf 132503030833297) (lf 138547525812344) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232238784583) (lf 8486466146488078221370) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735143) (lf 140749837393976) (lf 8523735143) (lf 8523735143))) (node (node (lf 7896026202252887867526) (lf 13825531982) (lf 8191291225207982391364) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 13825245262) (lf 135802505339063) (lf 135802505339063)) (node (lf 729157) (lf 9372081009808703979598) (lf 729157) (lf 729157)) (node (lf 958565) (lf 1153018271025725452) (lf 958565) (lf 958565))) (node (node (lf 11476983971) (lf 1135006071204577332) (lf 11476983971) (lf 11476983971)) (node (lf 12685058221) (lf 7896125292435443646508) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1022435872064864268) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067249) (lf 7010591491709087449108) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 335897) (lf 3326265) (lf 1153029267484344352) (lf 335897)) (node (lf 103915728511141) (lf 117655797940229) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270279) (lf 8043618185729653817398) (lf 14564270279) (lf 14564270279)) (node (lf 131957033582760) (lf 846766896543399972) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 3288604689) (lf 3285391) (lf 1153035865627951152) (lf 3288604689)) (node (lf 12282388627) (lf 131952938975276) (lf 12282388627) (lf 12282388627)) (node (lf 113813078204559) (lf 9372026955618059157562) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992432) (lf 140750105829436) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393367) (lf 16107044871) (lf 1153040265822011472) (lf 12416393367)) (node (lf 66524279136309) (lf 14630715482) (lf 66524279136309) (lf 66524279136309)) (node (lf 103367511405016791359471638) (lf 9372026971011221946454) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17114783959) (lf 8191020979543525720078) (lf 17114783959) (lf 17114783959))) (node (node (lf 810742502202318980) (lf 100064484589622) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4228358193) (lf 9371909854331165917228) (lf 4228358193) (lf 4228358193)) (node (lf 1144036915530088654) (lf 1022435872199081998) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3260681) (lf 7969876226739257507860) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155659) (lf 3162391) (lf 1153022669743390742) (lf 155659)) (node (lf 7046766631) (lf 1135009369739460666) (lf 7046766631) (lf 7046766631)) (node (lf 14161600707) (lf 9371765743541136310324) (lf 14161600707) (lf 14161600707)) (node (lf 811075) (lf 140752723279892) (lf 811075) (lf 811075))) (node (node (lf 1006739467) (lf 3260743) (lf 1153024869706203172) (lf 1006739467)) (node (lf 12819243151) (lf 131950321729636) (lf 12819243151) (lf 12819243151)) (node (lf 14698537163) (lf 981884781036519478) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 140752723427366) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 3219847) (lf 1153030368606601272) (lf 12013707411)) (node (lf 134702859493557) (lf 119858981978166) (lf 134702859493557) (lf 134702859493557)) (node (lf 16174948559) (lf 1080976068271964236) (lf 16174948559) (lf 16174948559)) (node (lf 1007735) (lf 1022435876628267088) (lf 1007735) (lf 1007735))) (node (node (lf 120409073868947) (lf 981879285692973100) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 7527082324569524437036) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798001593970114710) (lf 138546787582052) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347516) (lf 1153025967741452302) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1335443) (lf 3359011) (lf 1153024869035114522) (lf 1335443)) (node (lf 15637881001) (lf 112158239719431) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 8855364995867386429492) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563297027211302) (lf 1022405086678351898) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7453250302387237781643) (lf 3277145) (lf 1153025969352065062) (lf 7453250302387237781643)) (node (lf 3288702993) (lf 126452897874022) (lf 3288702993) (lf 3288702993)) (node (lf 130306155323589) (lf 918836585276473402) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389500973) (lf 1022420481854636088) (lf 8389500973) (lf 8389500973))) (node (node (lf 1237015) (lf 11543830572) (lf 1153043563014766652) (lf 1237015)) (node (lf 65425170178103) (lf 139650460008506) (lf 65425170178103) (lf 65425170178103)) (node (lf 14698602707) (lf 8486484171881704013902) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 1152999579327774732) (lf 1859795) (lf 1859795))) (node (node (lf 103364831690892) (lf 927840488210939956) (lf 103364831690892) (lf 103364831690892)) (node (lf 68723570860085) (lf 819749698234925100) (lf 68723570860085) (lf 68723570860085)) (node (lf 1126021967331868874) (lf 1022401787203895308) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304358887647) (lf 1153009475469443092) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 319495) (lf 3522861) (lf 7674674284960909033504) (lf 319495)) (node (lf 33538124898341) (lf 113258758340686) (lf 33538124898341) (lf 33538124898341)) (node (lf 4899528773) (lf 1144013269855141940) (lf 4899528773) (lf 4899528773)) (node (lf 66528037642341) (lf 1022420480244023328) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1216014781417381894) (lf 3359079) (lf 7305757426680649449520) (lf 1216014781417381894)) (node (lf 3959857203) (lf 1144052852743716988) (lf 3959857203) (lf 3959857203)) (node (lf 100949364644900102929465414) (lf 981886980059775034) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114734831) (lf 1022424880169648188) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677910037) (lf 14630821978) (lf 1153040265016705092) (lf 1677910037)) (node (lf 100617327796375) (lf 138552290541646) (lf 100617327796375) (lf 100617327796375)) (node (lf 565269) (lf 981902374564741206) (lf 565269) (lf 565269)) (node (lf 16913440948) (lf 1153024868095590412) (lf 16913440948) (lf 16913440948))) (node (node (lf 29140078370853) (lf 918834388467810358) (lf 29140078370853) (lf 29140078370853)) (node (lf 1135011022429913260) (lf 918828890037256236) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1576329145188302934) (lf 1022398488803180558) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3187075) (lf 8191183112428646236180) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1187975) (lf 3473723) (lf 8560226086891635212320) (lf 1187975)) (node (lf 130304007577741) (lf 119855693725786) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012101) (lf 7600977392753112088630) (lf 15638012101) (lf 15638012101)) (node (lf 131957033337000) (lf 1022425978070679588) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 10805715087) (lf 3457393) (lf 7010609525898806263864) (lf 10805715087)) (node (lf 1482805) (lf 100067638165556) (lf 1482805) (lf 1482805)) (node (lf 131405532684431) (lf 8043708269816829296716) (lf 131405532684431) (lf 131405532684431)) (node (lf 141303419363505) (lf 1022431477373730878) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14563877013) (lf 16912449541) (lf 1153049062452035672) (lf 14563877013)) (node (lf 8120639529) (lf 16107044964) (lf 8120639529) (lf 8120639529)) (node (lf 122610110881991) (lf 1080983764853358682) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 8191029986742780477454) (lf 16577650871) (lf 16577650871))) (node (node (lf 88859811120682653817520134) (lf 1144014369836744758) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4228259873) (lf 981879284820557868) (lf 4228259873) (lf 4228259873)) (node (lf 17248805073) (lf 140754333843470) (lf 17248805073) (lf 17248805073)) (node (lf 3195149) (lf 1153030366190682132) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548899) (lf 3293463) (lf 1153025968278323222) (lf 548899)) (node (lf 3825606697) (lf 963882479503720524) (lf 3825606697) (lf 3825606697)) (node (lf 6778626117) (lf 837768493448773684) (lf 6778626117) (lf 6778626117)) (node (lf 1859747) (lf 1022413882503069718) (lf 1859747) (lf 1859747))) (node (node (lf 1812062219) (lf 3457359) (lf 1153035864822644772) (lf 1812062219)) (node (lf 12819161231) (lf 9060679780) (lf 12819161231) (lf 12819161231)) (node (lf 8043708269824413548682) (lf 1035927976699265078) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056395) (lf 1130506872374657072) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 3441021) (lf 1153040264211398712) (lf 14161207443)) (node (lf 134702322458773) (lf 12214796342) (lf 134702322458773) (lf 134702322458773)) (node (lf 16174948557) (lf 1035940072535146572) (lf 16174948557) (lf 16174948557)) (node (lf 111830139851395718072385586) (lf 1022439175700070488) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797005) (lf 1080958477495304236) (lf 10805797005) (lf 10805797005)) (node (lf 94905178124557991190806554) (lf 8486313016404165951532) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526426882073) (lf 9372026979807314968678) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975676) (lf 8191291195521168441358) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1089541) (lf 3227941) (lf 1153049058291286042) (lf 1089541)) (node (lf 3959775243) (lf 1144026464464650316) (lf 3959775243) (lf 3959775243)) (node (lf 118211393167559) (lf 8043744285419708792884) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805189808295) (lf 1022418280818081818) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 3539291) (lf 1153035864956862502) (lf 81000834017446539126980612)) (node (lf 7583703057) (lf 1144040758250029158) (lf 7583703057) (lf 7583703057)) (node (lf 1062963875027697860) (lf 9298077849736501100602) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177901) (lf 1022431476971077688) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777044238889312262) (lf 12214902838) (lf 1153030369009254462) (lf 10256777044238889312262)) (node (lf 93696104730989123407855654) (lf 13691027532) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698569875) (lf 9371927887421373104206) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 8191020978444014092300) (lf 2007157) (lf 2007157))) (node (node (lf 158331889188880) (lf 981883683739484212) (lf 158331889188880) (lf 158331889188880)) (node (lf 8389107757) (lf 7896044227642150830124) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956382669815962) (lf 1022413881831981068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140203773386943) (lf 7674584206371291693076) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1368199) (lf 3391797) (lf 1153022670414479392) (lf 1368199)) (node (lf 33538124849165) (lf 981902375571374166) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 9371981916323250487348) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738601) (lf 1022431475360464928) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1187857) (lf 3178857) (lf 8560136023695180660784) (lf 1187857)) (node (lf 3959840787) (lf 100067101294636) (lf 3959840787) (lf 3959840787)) (node (lf 122609573945547) (lf 9371927876426256826426) (lf 122609573945547) (lf 122609573945547)) (node (lf 16040911055) (lf 1022431477239513148) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797333) (lf 1089636) (lf 8560226107782356140102) (lf 2214797333)) (node (lf 9076653869361651925158) (lf 126458199326806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775721031) (lf 1080981565830103126) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121147479) (lf 1153029266142167052) (lf 8121147479) (lf 8121147479))) (node (node (lf 88255274378863047984037892) (lf 981884783251111990) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341879) (lf 8486430109994477797420) (lf 8523341879) (lf 8523341879)) (node (lf 17114587355) (lf 1022408384407977998) (lf 17114587355) (lf 17114587355)) (node (lf 3293443) (lf 7674692292762348781588) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1187973) (lf 3408193) (lf 1153012775078117412) (lf 1187973)) (node (lf 6936768500368374268044) (lf 1080983766262743130) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8560262142083443769540) (lf 8855355989767643299894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 892971) (lf 140752723410980) (lf 892971) (lf 892971))) (node (node (lf 11879456909) (lf 3391859) (lf 8191201146618365050936) (lf 11879456909)) (node (lf 31339638464533) (lf 117659824472116) (lf 31339638464533) (lf 31339638464533)) (node (lf 8781650092566125297806) (lf 927853681478058060) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419314385) (lf 140752723623998) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7969822190145161576596) (lf 17046741118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717107974297) (lf 131956831289446) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441649815) (lf 8855473103149164445786) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 7674566188674247294990) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 12282306727) (lf 918836587625283642) (lf 12282306727) (lf 12282306727)) (node (lf 3825606689) (lf 8855473077860397006892) (lf 3825606689) (lf 3825606689)) (node (lf 14564335777) (lf 1022407285298987028) (lf 14564335777) (lf 14564335777)) (node (lf 3326221) (lf 1153049057888632852) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1153030366324899862) (lf 1597573)) (node (lf 11879653543) (lf 112159112331340) (lf 11879653543) (lf 11879653543)) (node (lf 112163408068740) (lf 7600977391653600460852) (lf 112163408068740) (lf 112163408068740)) (node (lf 107598678076773038304280612) (lf 1022421579084578838) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9597722763) (lf 3260753) (lf 6936768496512700645414) (lf 9597722763)) (node (lf 1071961176731369638) (lf 139646433263621) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 5436448837) (lf 9371981917422762115126) (lf 5436448837) (lf 5436448837)) (node (lf 7584194661) (lf 1022435874480783408) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220629) (lf 3383707) (lf 7674728343549600366652) (lf 1220629)) (node (lf 9002839869819446395028) (lf 113262180548666) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855378520966094717072) (lf 9372026965513663807564) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007251) (lf 1044959923018727518) (lf 2007251) (lf 2007251))) (node (node (lf 12684845197) (lf 1135001673023848492) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 9371756731943835041836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564384921) (lf 1144046255204139120) (lf 14564384921) (lf 14564384921)) (node (lf 69826975096895) (lf 1153043559927758862) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 565253) (lf 3211559) (lf 8560036935707285307424) (lf 565253)) (node (lf 11611234443) (lf 981897977390645326) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044291) (lf 981883681524891700) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076870067985174806694) (lf 1022431474957811738) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13758472331) (lf 3277151) (lf 7010591507102250238000) (lf 13758472331)) (node (lf 16174686381) (lf 1144046255673950320) (lf 16174686381) (lf 16174686381)) (node (lf 1062962225558880396) (lf 8855364999165921312826) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 1044936275599843384) (lf 1957999) (lf 1957999))) (node (node (lf 118209782161559) (lf 12483354682) (lf 7674737355146901635140) (lf 118209782161559)) (node (lf 105015777091763) (lf 138552156323916) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973368853) (lf 1144027563506303054) (lf 5973368853) (lf 5973368853)) (node (lf 8121131061) (lf 7674566187574735667212) (lf 8121131061) (lf 8121131061))) (node (node (lf 3422871587) (lf 1080962875541815348) (lf 3422871587) (lf 3422871587)) (node (lf 139100906021045) (lf 837764096744439852) (lf 139100906021045) (lf 139100906021045)) (node (lf 1024077) (lf 1022421578413490188) (lf 1024077) (lf 1024077)) (node (lf 9445881521099197104318) (lf 6936768486617095995412) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 204805) (lf 3408183) (lf 7969849211738563002400) (lf 204805)) (node (lf 97318390292645) (lf 1035945570965700694) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 1144013269855305780) (lf 7047094345) (lf 7047094345)) (node (lf 108807751456828358694338600) (lf 140752723378208) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435957263) (lf 3359083) (lf 1153029268558086192) (lf 5435957263)) (node (lf 12148170915) (lf 117659287601196) (lf 12148170915) (lf 12148170915)) (node (lf 114912858267791) (lf 1144016568390025274) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958095) (lf 1044938474623098940) (lf 1958095) (lf 1958095))) (node (node (lf 5972959257) (lf 15436128358) (lf 8560289158177139441734) (lf 5972959257)) (node (lf 9076653868811560468630) (lf 139652339056726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232641470487) (lf 1035945570093285462) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800631) (lf 1153035863212032012) (lf 8523800631) (lf 8523800631))) (node (node (lf 6641602578041397330052) (lf 1035927978779656246) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 8043744281021662281772) (lf 17114325179) (lf 17114325179)) (node (lf 122610245099727) (lf 1022420479036063758) (lf 122610245099727) (lf 122610245099727)) (node (lf 3383707) (lf 1153024868632461332) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1253521) (lf 3178821) (lf 1153018272636338212) (lf 1253521)) (node (lf 8707709974640019669132) (lf 119855693889626) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107553867) (lf 927841585507975222) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 1022420480646676518) (lf 811051) (lf 811051))) (node (node (lf 14027202705) (lf 3252619) (lf 7674701319752812838968) (lf 14027202705)) (node (lf 93091568007182266614972436) (lf 131953475846196) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 62127843434573) (lf 8486466156383682871372) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445818464107210014928) (lf 1022439174357893188) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1270064574753816586) (lf 819749699107340332) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 833265998702641304) (lf 16107110512) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122609976533143) (lf 9298239996915272777818) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 7305658328797149446158) (lf 1040507) (lf 1040507))) (node (node (lf 15503515811) (lf 981886982274367546) (lf 15503515811) (lf 15503515811)) (node (lf 1441185969377509408) (lf 9372026947921477763116) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 122060287901856) (lf 846758100450377748) (lf 122060287901856) (lf 122060287901856)) (node (lf 3260687) (lf 7305658333195195957270) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 6936804516513626652694) (lf 548869)) (node (lf 2751782949) (lf 1080966174210916410) (lf 2751782949) (lf 2751782949)) (node (lf 13624713411) (lf 8043600170231632674868) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1022435872601735188) (lf 1859683) (lf 1859683))) (node (node (lf 1646761) (lf 3162439) (lf 1153022670682914852) (lf 1646761)) (node (lf 12819243175) (lf 1144034161180262490) (lf 12819243175) (lf 12819243175)) (node (lf 14698520779) (lf 8486466144289054965814) (lf 14698520779) (lf 14698520779)) (node (lf 1941707) (lf 1022435873809694758) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 3473785) (lf 8191237175415384080440) (lf 1812127763)) (node (lf 99517816152213) (lf 112162400469046) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448525) (lf 981896877006602316) (lf 14027448525) (lf 14027448525)) (node (lf 9445818463007429755056) (lf 1022439174492110918) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12550627467) (lf 918828891043889196) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487963) (lf 139654889193596) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002144061571222) (lf 1135033558256894052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056411) (lf 1153018271159943182) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1204363) (lf 3277089) (lf 1153049058022850582) (lf 1204363)) (node (lf 15637749925) (lf 1080976069681348684) (lf 15637749925) (lf 15637749925)) (node (lf 56630151012419) (lf 9371864822732938641460) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273252903) (lf 1022439171270885398) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13624270987) (lf 3424599) (lf 7010609516003201613862) (lf 13624270987)) (node (lf 1450033) (lf 1080990361923141639) (lf 1450033) (lf 1450033)) (node (lf 114912724082885) (lf 7600977394952135344186) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 140749300523056) (lf 7315693645) (lf 7315693645))) (node (node (lf 12147925139) (lf 100064618266629) (lf 1153035866433257532) (lf 12147925139)) (node (lf 31339772796951) (lf 131953878499386) (lf 31339772796951) (lf 31339772796951)) (node (lf 679955) (lf 9298122896727891165262) (lf 679955) (lf 679955)) (node (lf 2023603) (lf 5903597691702104670220) (lf 2023603) (lf 2023603))) (node (node (lf 846764701211852940) (lf 819754097288069172) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094124077) (lf 819749696892747820) (lf 4094124077) (lf 4094124077)) (node (lf 6107521051) (lf 1022395190134030348) (lf 6107521051) (lf 6107521051)) (node (lf 14093884496544365527102) (lf 1153003977911222292) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3375405) (lf 1153018272367902752) (lf 1105927)) (node (lf 12550758539) (lf 1035941173053407310) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489772093574) (lf 1035926877187637300) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129454243913) (lf 1022413883174158368) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1171471) (lf 3424613) (lf 1153022671488221232) (lf 1171471)) (node (lf 1080961228892078224) (lf 139646903238776) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 44535523106831) (lf 8855401027962940342330) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 855787289937690684) (lf 7449927759) (lf 7449927759))) (node (node (lf 963870386017198214) (lf 14362386518) (lf 8560226106682844512324) (lf 963870386017198214)) (node (lf 101717107859607) (lf 126457662455886) (lf 101717107859607) (lf 101717107859607)) (node (lf 729109) (lf 981902373222563926) (lf 729109) (lf 729109)) (node (lf 7852564533) (lf 7231952416195958210572) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013854883) (lf 1144013270325116980) (lf 12013854883) (lf 12013854883)) (node (lf 139100905971885) (lf 8043699245025388494892) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451407) (lf 1022439170599796748) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249050865) (lf 7231952420594004721684) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 598041) (lf 3359035) (lf 8191246169420499304480) (lf 598041)) (node (lf 97318390243469) (lf 117656804851798) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 837769592960401462) (lf 15638012103) (lf 15638012103)) (node (lf 1080992019110232232) (lf 1022420480512458788) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436088337) (lf 3375473) (lf 1153040263674527792) (lf 5436088337)) (node (lf 12550824099) (lf 11543707692) (lf 12550824099) (lf 12550824099)) (node (lf 122609439694991) (lf 1135009369001230394) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577312605488510795824) (lf 140754334220348) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877015) (lf 16107233392) (lf 1153043564356943952) (lf 14563877015)) (node (lf 8120639543) (lf 138553095848026) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038389123694614) (lf 1144031961552978006) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783927) (lf 1153002877996924942) (lf 17114783927) (lf 17114783927))) (node (node (lf 1368103) (lf 1135007170581987382) (lf 1368103) (lf 1368103)) (node (lf 4228358177) (lf 981879283478380588) (lf 4228358177) (lf 4228358177)) (node (lf 14967054545) (lf 1022439170734014478) (lf 14967054545) (lf 14967054545)) (node (lf 3293449) (lf 8191237155624174780436) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286731) (lf 3211543) (lf 7010609507207108591638) (lf 286731)) (node (lf 3288670245) (lf 1144016568860000314) (lf 3288670245) (lf 3288670245)) (node (lf 1613893) (lf 7527109350565335220276) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 1022405086409916438) (lf 811043) (lf 811043))) (node (node (lf 1812045835) (lf 3293511) (lf 1153025969217847332) (lf 1812045835)) (node (lf 16040583345) (lf 131950455947364) (lf 16040583345) (lf 16040583345)) (node (lf 13893197963) (lf 8486484158687564480566) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 1022418282294476848) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 3375485) (lf 1153035866164822072) (lf 14161191059)) (node (lf 101716973625493) (lf 12214632502) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027448465) (lf 112158239916108) (lf 14027448465) (lf 14027448465)) (node (lf 974947) (lf 1022439175163199568) (lf 974947) (lf 974947))) (node (node (lf 120409073868939) (lf 94566926286892) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665754) (lf 7600869300864496861228) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 139646433427556) (lf 1777753) (lf 1777753)) (node (lf 139104664527037) (lf 1153029266276384782) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597587) (lf 3424547) (lf 1153025968546758682) (lf 1597587)) (node (lf 1400875) (lf 112159246712908) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 927840487338524724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777095) (lf 1022407285701640218) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155085) (lf 3342681) (lf 8191237165519779430438) (lf 1155085)) (node (lf 7583703085) (lf 1135033558256893959) (lf 7583703085) (lf 7583703085)) (node (lf 114912724033677) (lf 8486421110491804434490) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 855785090914435128) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256632912558071889926) (lf 12080685108) (lf 1153049060572987452) (lf 10256632912558071889926)) (node (lf 31339772698647) (lf 113263388508236) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134467) (lf 8855419053356566134862) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 103364428988556) (lf 927840488345157684) (lf 103364428988556) (lf 103364428988556)) (node (lf 68723570860077) (lf 9297978762848117375020) (lf 68723570860077) (lf 68723570860077)) (node (lf 1126021967331868826) (lf 1022405085738827788) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304358887615) (lf 6789140490831622602772) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 581639) (lf 3309873) (lf 7969822190140798730272) (lf 581639)) (node (lf 33538393350181) (lf 1135020364721520718) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 8855473082258443518004) (lf 5436416071) (lf 5436416071)) (node (lf 62129454227529) (lf 1022421579755667488) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13892722831) (lf 3408231) (lf 7674692308155511570480) (lf 13892722831)) (node (lf 3959873587) (lf 1144052852273938439) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929465358) (lf 8486484160886587736122) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194319) (lf 891816086956720188) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214797335) (lf 14630469639) (lf 1153043563551637572) (lf 2214797335)) (node (lf 105015642742935) (lf 139651802185806) (lf 105015642742935) (lf 105015642742935)) (node (lf 12544308436063285182484) (lf 9298140915524447191126) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2023543) (lf 1153025967607234572) (lf 2023543) (lf 2023543))) (node (node (lf 55528894308389) (lf 918834388602028086) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 9371864818334892130348) (lf 1564735) (lf 1564735)) (node (lf 1576329145188302926) (lf 1022399588314824718) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3195139) (lf 8560117993903508357140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1253511) (lf 3522875) (lf 1153035864554209312) (lf 1253511)) (node (lf 103915460010125) (lf 1035947769988956250) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564335817) (lf 8043699250522946633782) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 1022431475628900388) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 3482023) (lf 7231970454783723536440) (lf 11879456911)) (node (lf 31339638579237) (lf 102266661453876) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125297862) (lf 927853680135880780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191877809) (lf 1022435875420307518) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458905) (lf 16912523388) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 983140) (lf 8120639513) (lf 8120639513)) (node (lf 135804653084887) (lf 119854821310554) (lf 135804653084887) (lf 135804653084887)) (node (lf 66527500640313) (lf 1153003977508569102) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10847144912192706764806) (lf 1144014369366392839) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4094107697) (lf 9371927868729675431980) (lf 4094107697) (lf 4094107697)) (node (lf 14966988961) (lf 1022399588717477908) (lf 14966988961) (lf 14966988961)) (node (lf 3244301) (lf 8191291198819703324692) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 8560172038198548529174) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 981896874993221637) (lf 7046832169) (lf 7046832169)) (node (lf 97926681079912863791333380) (lf 8855274923874838855732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 1022418280549646358) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 2885804043) (lf 3178833) (lf 1153040262869221412) (lf 2885804043)) (node (lf 16040386703) (lf 138546787418117) (lf 16040386703) (lf 16040386703)) (node (lf 1679437) (lf 1144014369366769718) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 1022424879364341808) (lf 1663147) (lf 1663147))) (node (node (lf 12013756563) (lf 3473789) (lf 8560289150480558047288) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 138550679928886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14027432081) (lf 9298194953222417596492) (lf 14027432081) (lf 14027432081)) (node (lf 2023669) (lf 1044959922616074328) (lf 2023669) (lf 2023669))) (node (node (lf 12684894363) (lf 1080958477629521964) (lf 12684894363) (lf 12684894363)) (node (lf 105016045559963) (lf 8855247897879028072492) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120901657) (lf 1135033558257041510) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606910140) (lf 1153035863346249742) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 106501) (lf 3260709) (lf 7010501426313609642016) (lf 106501)) (node (lf 1417387) (lf 1144026464598868044) (lf 1417387) (lf 1417387)) (node (lf 127007486189767) (lf 8855401024664405458996) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266394310) (lf 846761398985261082) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887797121270128132100) (lf 3195229) (lf 8191327237512327004198) (lf 9887797121270128132100)) (node (lf 11216124826914660876304) (lf 1135039056419192944) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 936861435992506508) (lf 9371864826031473524794) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16980484301) (lf 972878681226281016) (lf 16980484301) (lf 16980484301))) (node (node (lf 10256777044238822162438) (lf 12214255623) (lf 1153035866567475262) (lf 10256777044238822162438)) (node (lf 93696104730989123407855638) (lf 126457528238156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 981902380672499858) (lf 1035941170838798414) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389599349) (lf 1153002877862707212) (lf 8389599349) (lf 8389599349))) (node (node (lf 1319065) (lf 98964972798004) (lf 1319065) (lf 1319065)) (node (lf 68723570810925) (lf 8043618180232095678508) (lf 68723570810925) (lf 68723570810925)) (node (lf 745549) (lf 1022418279878557708) (lf 745549) (lf 745549)) (node (lf 9445881521099734106334) (lf 8560027921910960783380) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1630343) (lf 3424565) (lf 8191201133424225517600) (lf 1630343)) (node (lf 90673421238059478307651620) (lf 117656670470230) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286981) (lf 1080962874669400116) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 1022435873407041568) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140973581) (lf 3260777) (lf 1153024870511509552) (lf 1140973581)) (node (lf 92484965266054652776169490) (lf 102266124582956) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858300559) (lf 1035930175722520634) (lf 114912858300559) (lf 114912858300559)) (node (lf 1958119) (lf 972880880249536572) (lf 1958119) (lf 1958119))) (node (node (lf 3825410069) (lf 819207) (lf 1153035867104346182) (lf 3825410069)) (node (lf 9076653869361651925142) (lf 131955757547606) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232775720983) (lf 117655798054998) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147447) (lf 8191246158425383026700) (lf 8121147447) (lf 8121147447))) (node (node (lf 88255274414891845003001860) (lf 981884783385329718) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705591) (lf 8855364991469339918380) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967038159) (lf 1022413881966198798) (lf 14967038159) (lf 14967038159)) (node (lf 3326211) (lf 7969840197942238478356) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1253509) (lf 3440961) (lf 6789194542823244169252) (lf 1253509)) (node (lf 8707709976289488486564) (lf 1080983764853276679) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663051) (lf 918834387595395126) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 1022413883576811558) (lf 909411) (lf 909411))) (node (node (lf 14026940557) (lf 3424627) (lf 8560136028093227171896) (lf 14026940557)) (node (lf 33538661720085) (lf 119858847760436) (lf 33538661720085) (lf 33538661720085)) (node (lf 8781650092566125265038) (lf 9298086866831360507980) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419314353) (lf 1022425980218163268) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269787) (lf 17046757502) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 15436021862) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 135804250415255) (lf 1035947769116541018) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643491687329514818043960) (lf 8191075022739054264334) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15503532199) (lf 927843786880041018) (lf 15503532199) (lf 15503532199)) (node (lf 1441185969646010416) (lf 1035922480349102124) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 17248755873) (lf 1022408384810631188) (lf 17248755873) (lf 17248755873)) (node (lf 3162383) (lf 6789122477532624715798) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3277083) (lf 8191291199919214952470) (lf 1138823)) (node (lf 12416524455) (lf 112156897542151) (lf 12416524455) (lf 12416524455)) (node (lf 112163609419908) (lf 8043699249423435006004) (lf 112163609419908) (lf 112163609419908)) (node (lf 107598678058756990325784612) (lf 1022424877619511318) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403029131) (lf 3342673) (lf 8560081975002093977638) (lf 10403029131)) (node (lf 1071953479747289230) (lf 139646903238756) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 59928820162629) (lf 9372026953419035902006) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389533805) (lf 1022439173015715888) (lf 8389533805) (lf 8389533805))) (node (node (lf 3556941843) (lf 3408255) (lf 7969876248729490063420) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 117660227125306) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1144026463994839116) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 140752387334238) (lf 2007219) (lf 2007219))) (node (node (lf 10805747853) (lf 1135001673158066220) (lf 10805747853) (lf 10805747853)) (node (lf 9224218816401005428890) (lf 6863008545114027376684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 119311374549144) (lf 9372081028500401651824) (lf 119311374549144) (lf 119311374549144)) (node (lf 69826438225983) (lf 1153049057485979662) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1155205) (lf 3227943) (lf 1153012774809681952) (lf 1155205)) (node (lf 1400995) (lf 981897977524863054) (lf 1400995) (lf 1400995)) (node (lf 127008023109831) (lf 8855419039062914973748) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908841) (lf 1022435873004388378) (lf 1908841) (lf 1908841))) (node (node (lf 11611021453) (lf 3318163) (lf 7231952435987167510576) (lf 11611021453)) (node (lf 16174686377) (lf 1144046255204073479) (lf 16174686377) (lf 16174686377)) (node (lf 1062963875027648652) (lf 9371873833230728282170) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7584211047) (lf 1044959920468590648) (lf 7584211047) (lf 7584211047))) (node (node (lf 118209782145171) (lf 13691297868) (lf 8560181070686570725444) (lf 118209782145171)) (node (lf 101717107957911) (lf 139651667968076) (lf 101717107957911) (lf 101717107957911)) (node (lf 680005) (lf 9298194954321929224270) (lf 680005) (lf 680005)) (node (lf 8389566565) (lf 1153009474932572172) (lf 8389566565) (lf 8389566565))) (node (node (lf 87650737709102135901454371) (lf 1080962875676033076) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12685107373) (lf 9297996777246626889772) (lf 12685107373) (lf 12685107373)) (node (lf 191323345469516) (lf 1022424876948422668) (lf 191323345469516) (lf 191323345469516)) (node (lf 9408965512754617893054) (lf 7010555462912068419604) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 204817) (lf 3424567) (lf 1153025968949411872) (lf 204817)) (node (lf 97318390292621) (lf 1035945571099918422) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047159881) (lf 9372080995515052818484) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404873) (lf 1022408385884373028) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731789) (lf 3391851) (lf 8191246178216592326704) (lf 2214731789)) (node (lf 12148170899) (lf 119858310889516) (lf 12148170899) (lf 12148170899)) (node (lf 122609573945487) (lf 1035930176930496570) (lf 122609573945487) (lf 122609573945487)) (node (lf 1974385) (lf 1044959920737026108) (lf 1974385) (lf 1974385))) (node (node (lf 5973155865) (lf 15436144742) (lf 1153043563685855302) (lf 5973155865)) (node (lf 1515577) (lf 14630551642) (lf 1515577) (lf 1515577)) (node (lf 52232641372183) (lf 9298194958719975735382) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 8191327223218675843084) (lf 7986798679) (lf 7986798679))) (node (node (lf 774711505958748292) (lf 1035927978913873974) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17114325175) (lf 963864884968865836) (lf 17114325175) (lf 17114325175)) (node (lf 140202699612375) (lf 1022424877082640398) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178761) (lf 8191210134026410508308) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1384593) (lf 3195205) (lf 6936804524210208047140) (lf 1384593)) (node (lf 8707709976289488437388) (lf 119854821228551) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107521091) (lf 927841586850152502) (lf 6107521091) (lf 6107521091)) (node (lf 1007659) (lf 1022421580158320678) (lf 1007659) (lf 1007659))) (node (node (lf 1204243) (lf 3375481) (lf 7969849224932702535736) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 12080578612) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12396576851988690042896) (lf 9371909871923351961676) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9445818464107210014896) (lf 1044959921273897028) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1270064576834265106) (lf 819749699241558060) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 101717040758936) (lf 138554572243056) (lf 101717040758936) (lf 101717040758936)) (node (lf 135804653068439) (lf 9372026973210245202010) (lf 135804653068439) (lf 135804653068439)) (node (lf 1007707) (lf 1153012773601722382) (lf 1007707) (lf 1007707))) (node (node (lf 127005875298467) (lf 102263507681338) (lf 127005875298467) (lf 127005875298467)) (node (lf 1441184869865881632) (lf 1144008871808794668) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 140752388292768) (lf 1022420479438716948) (lf 140752388292768) (lf 140752388292768)) (node (lf 3293455) (lf 1153012774138593302) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 90119) (lf 3293461) (lf 7674674279463350894614) (lf 90119)) (node (lf 3288670247) (lf 102263507845178) (lf 3288670247) (lf 3288670247)) (node (lf 14161584323) (lf 8855256909476329340980) (lf 14161584323) (lf 14161584323)) (node (lf 827491) (lf 1022439171136667668) (lf 827491) (lf 827491))) (node (node (lf 7379454317793767374980) (lf 3211591) (lf 7231970443788607258660) (lf 7379454317793767374980)) (node (lf 11879637135) (lf 126452763508836) (lf 11879637135) (lf 11879637135)) (node (lf 13758980235) (lf 963870383869182006) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 1022439172344627238) (lf 1941675) (lf 1941675))) (node (node (lf 10134659219) (lf 3539321) (lf 8560172056890246201400) (lf 10134659219)) (node (lf 103916265447589) (lf 113261912113206) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178595533) (lf 9371927886321861476428) (lf 132505178595533) (lf 132505178595533)) (node (lf 974965) (lf 1044959921408114758) (lf 974965) (lf 974965))) (node (node (lf 14698111115) (lf 927836090298646572) (lf 14698111115) (lf 14698111115)) (node (lf 34638576115739) (lf 6715425585324827770924) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076770979996205891734) (lf 1144040757645852772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056379) (lf 1153022669206519822) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335435) (lf 3293473) (lf 6936768489915630878746) (lf 1335435)) (node (lf 12416589993) (lf 1080976068271767559) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 8043708256622689763380) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 1044959918186889238) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476885643) (lf 3473751) (lf 8560136018197622521894) (lf 11476885643)) (node (lf 3288703017) (lf 1080990363466727526) (lf 3288703017) (lf 3288703017)) (node (lf 114912724082829) (lf 7896125300132025040954) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 140754334122032) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147957909) (lf 9060515845) (lf 8560262131081817030716) (lf 12147957909)) (node (lf 34638441930791) (lf 12483231802) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107619411) (lf 9371909873022863589454) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 6493893502061884063756) (lf 2056419) (lf 2056419))) (node (node (lf 87971266199692) (lf 837768495663366196) (lf 87971266199692) (lf 87971266199692)) (node (lf 8389107771) (lf 8486322023603420708908) (lf 8389107771) (lf 8389107771)) (node (lf 104576584825607806998102042) (lf 1022398488668962828) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457101795695841518534718) (lf 6789122476433113088020) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 122887) (lf 3440941) (lf 7010591498306157215776) (lf 122887)) (node (lf 1417261) (lf 1080977169192976462) (lf 1417261) (lf 1417261)) (node (lf 8486466157489704943750) (lf 1080962874132430900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500755017) (lf 1022418281220735008) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1215980696489771014) (lf 3457381) (lf 7010609521500759752752) (lf 1215980696489771014)) (node (lf 1466419) (lf 139647037456504) (lf 1466419) (lf 1466419)) (node (lf 52232238784527) (lf 9298122885732774887482) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523735119) (lf 1022421581634715708) (lf 8523735119) (lf 8523735119))) (node (node (lf 963870385950048390) (lf 14362402902) (lf 1153035866970128452) (lf 963870385950048390)) (node (lf 135802102669479) (lf 131955220676686) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973254165) (lf 8486484176279750525014) (lf 5973254165) (lf 5973254165)) (node (lf 958517) (lf 1153022669072302092) (lf 958517) (lf 958517))) (node (node (lf 8338730055520019054755) (lf 1144013270459334708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980091061) (lf 918828888695078956) (lf 16980091061) (lf 16980091061)) (node (lf 69825364418639) (lf 1044959917515800588) (lf 69825364418639) (lf 69825364418639)) (node (lf 141304291885296) (lf 7674674278363839266836) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 598057) (lf 3391803) (lf 8560181050895361425440) (lf 598057)) (node (lf 130304007577765) (lf 1135024762768031830) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399365) (lf 8855274924974350483510) (lf 14027399365) (lf 14027399365)) (node (lf 128108541313192) (lf 1022421580024102948) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 5436219409) (lf 3408241) (lf 1153043562209460272) (lf 5436219409)) (node (lf 12550824083) (lf 138550008840236) (lf 12550824083) (lf 12550824083)) (node (lf 131406606491847) (lf 1144016568390189114) (lf 131406606491847) (lf 131406606491847)) (node (lf 13577312604388730732592) (lf 1022424880303865918) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780629) (lf 1089656) (lf 1153049061915164752) (lf 10805780629)) (node (lf 3825639449) (lf 139652607492186) (lf 3825639449) (lf 3825639449)) (node (lf 122610110882003) (lf 9372081014206750490710) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577781975) (lf 6124994650483552600078) (lf 16577781975) (lf 16577781975))) (node (node (lf 10846928731713944436742) (lf 1135007170716205110) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4228325425) (lf 8486484153190006341676) (lf 4228325425) (lf 4228325425)) (node (lf 17248805081) (lf 1044959917650018318) (lf 17248805081) (lf 17248805081)) (node (lf 3326217) (lf 1153029266679037972) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3227927) (lf 8191201127926667378710) (lf 548875)) (node (lf 3825541157) (lf 1144016568994218042) (lf 3825541157) (lf 3825541157)) (node (lf 6778560579) (lf 7600896326860307644468) (lf 6778560579) (lf 6778560579)) (node (lf 1892579) (lf 1022407285433204758) (lf 1892579) (lf 1892579))) (node (node (lf 2885787659) (lf 3342663) (lf 1153029267752779812) (lf 2885787659)) (node (lf 16040468623) (lf 8926462052) (lf 16040468623) (lf 16040468623)) (node (lf 14698504387) (lf 981884782378696758) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 846773493613166640) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 3391869) (lf 8191327247407931654200) (lf 10403111059)) (node (lf 134702591025317) (lf 126456051843126) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178595473) (lf 1144026463994675276) (lf 132505178595473) (lf 132505178595473)) (node (lf 974899) (lf 1044959922079203408) (lf 974899) (lf 974899))) (node (node (lf 981886983751221386) (lf 1035922481221517356) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550600218) (lf 8043591158634331406380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901719) (lf 1144052852273938532) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975724) (lf 8191246159524894654478) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597603) (lf 3178789) (lf 1153029267081691162) (lf 1597603)) (node (lf 3959791659) (lf 1135019265209892940) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821735768226848774) (lf 9298086853637220974644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288167) (lf 1022408385213284378) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 9887652990688889487364) (lf 3391835) (lf 8191246172719034187814) (lf 9887652990688889487364)) (node (lf 62125695672337) (lf 1135033558995271782) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306155323533) (lf 8855355991966666555450) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980517101) (lf 1022421581366280248) (lf 16980517101) (lf 16980517101))) (node (node (lf 10256777027746147745798) (lf 12080701492) (lf 8191237178713918963774) (lf 10256777027746147745798)) (node (lf 34638307680279) (lf 117661435084876) (lf 34638307680279) (lf 34638307680279)) (node (lf 14430134419) (lf 981897976518230094) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 7674512144379207122956) (lf 1728691) (lf 1728691))) (node (node (lf 103364831641740) (lf 963869285229969460) (lf 103364831641740) (lf 103364831641740)) (node (lf 4094074925) (lf 9371765739143089799212) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967331803290) (lf 1022407284762116108) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304358756543) (lf 6936714443421567451156) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1171591) (lf 3277107) (lf 8191183119025716002848) (lf 1171591)) (node (lf 26941055082509) (lf 1135020364855738446) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 1035926878395613236) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 1022424878290599968) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13892706443) (lf 3424615) (lf 7969840213335401267248) (lf 13892706443)) (node (lf 3691405347) (lf 1144052852877934716) (lf 3691405347) (lf 3691405347)) (node (lf 100949364644899552838074382) (lf 8855419042361449857082) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974511) (lf 1022425979681292348) (lf 1974511) (lf 1974511))) (node (node (lf 3825410071) (lf 14630838362) (lf 1153049061109858372) (lf 3825410071)) (node (lf 135801968320663) (lf 119861129461846) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 9371927891819419615318) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 7969876222341210996748) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894341157) (lf 927841587856785462) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341815) (lf 8043708252224643252268) (lf 4228341815) (lf 4228341815)) (node (lf 14967070935) (lf 1022405085873045518) (lf 14967070935) (lf 14967070935)) (node (lf 3227907) (lf 1153022669609173012) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1384583) (lf 3350935) (lf 1153040262600785952) (lf 1384583)) (node (lf 130303739076749) (lf 1035947770123173978) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 918834386253217846) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 1022439172210409508) (lf 893027) (lf 893027))) (node (node (lf 14026940559) (lf 3539313) (lf 7674692312553558081592) (lf 14026940559)) (node (lf 33538930286629) (lf 112162266251316) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191291231262545068174) (lf 8486430127586663841868) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347177) (lf 1044959920871243838) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14563942553) (lf 16912449543) (lf 14563942553) (lf 14563942553)) (node (lf 94300641405253634983526424) (lf 16912449636) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110881943) (lf 1135026961187111002) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 1153006176531857422) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11342766243) (lf 1144014369970962486) (lf 11342766243) (lf 11342766243)) (node (lf 4094107681) (lf 1080958476085919788) (lf 4094107681) (lf 4094107681)) (node (lf 17248805025) (lf 1022401787740766228) (lf 17248805025) (lf 17248805025)) (node (lf 3260685) (lf 1153035863748902932) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 1153029266813255702) (lf 1138821)) (node (lf 7046897705) (lf 981896874993221639) (lf 7046897705) (lf 7046897705)) (node (lf 918844288368394372) (lf 9297996781644673400884) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 64328208785445) (lf 846759199962005526) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 2885902347) (lf 3211601) (lf 1153049058962374692) (lf 2885902347)) (node (lf 16040583311) (lf 138547391594596) (lf 16040583311) (lf 16040583311)) (node (lf 44535388921925) (lf 8855473083357955145782) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023323630321834) (lf 1022425978875985968) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161240211) (lf 3539325) (lf 1153049060304551992) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 139650191573046) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 9371981929517390020684) (lf 16174948553) (lf 16174948553)) (node (lf 2056437) (lf 140751984681048) (lf 2056437) (lf 2056437))) (node (node (lf 10403094669) (lf 94566926450732) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029098) (lf 810742498980167724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12691900403601495359512) (lf 1144040757646000230) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1139548161054703804) (lf 8191327224318187470862) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 172037) (lf 3309861) (lf 1153011675298037792) (lf 172037)) (node (lf 11611234467) (lf 963883578881130574) (lf 11611234467) (lf 11611234467)) (node (lf 127008023060679) (lf 9298122882434240004148) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394278) (lf 1022424877887946778) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887797121270329483268) (lf 3162463) (lf 1153040263003439142) (lf 9887797121270329483268)) (node (lf 11879686313) (lf 1135039056553410672) (lf 11879686313) (lf 11879686313)) (node (lf 8707800064226900869260) (lf 8043708259921224646714) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 1022435875017654328) (lf 16980484269) (lf 16980484269))) (node (node (lf 100615582834835) (lf 12214919222) (lf 8191327250706466537534) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 131955086458956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 729171) (lf 113257751543886) (lf 729171) (lf 729171)) (node (lf 8121131109) (lf 8191029985643268849676) (lf 8121131109) (lf 8121131109))) (node (node (lf 1319057) (lf 1035926879268028468) (lf 1319057) (lf 1319057)) (node (lf 103916399665325) (lf 8486340038001930223660) (lf 103916399665325) (lf 103916399665325)) (node (lf 1024091) (lf 846753702403866636) (lf 1024091) (lf 1024091)) (node (lf 9445881521099734106302) (lf 1153012774004375572) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 139271) (lf 3473717) (lf 8560136014899087638560) (lf 139271)) (node (lf 90673421238059478307651596) (lf 117654455762951) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 9372026952319524274228) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642281) (lf 1022439171941974048) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2214731791) (lf 3309929) (lf 7969849220534656024624) (lf 2214731791)) (node (lf 12282405043) (lf 112161729380396) (lf 12282405043) (lf 12282405043)) (node (lf 122609573945543) (lf 1080966172667314234) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718415) (lf 1022435875286089788) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893717) (lf 1106020) (lf 8191327255104513048646) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 14362280022) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106488855) (lf 1135024762163855446) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800679) (lf 1153030365653811212) (lf 8523800679) (lf 8523800679))) (node (node (lf 99517413499043) (lf 100064484425782) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325111) (lf 9298086849239174463532) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 1022418280012775438) (lf 17114587351) (lf 17114587351)) (node (lf 3416479) (lf 8191201126827155750932) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384581) (lf 3522881) (lf 6936768495413189017636) (lf 1384581)) (node (lf 8707655931444491223180) (lf 1080983766396960858) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 9371864823832450269238) (lf 5302231115) (lf 5302231115)) (node (lf 909355) (lf 1022418281623388198) (lf 909355) (lf 909355))) (node (node (lf 11879587985) (lf 3473779) (lf 1153024871048380472) (lf 11879587985)) (node (lf 93091568025198314593337380) (lf 12080414772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8781650092016033906830) (lf 9371873843126332932172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132506789224625) (lf 1022431477776384068) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 50031738707987) (lf 810742499852582956) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717040857256) (lf 138553901154406) (lf 101717040857256) (lf 101717040857256)) (node (lf 122609976631447) (lf 9298194960918998990938) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496542763149099064) (lf 1153009475066789902) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 127005875314855) (lf 963872583764852794) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441185969646010400) (lf 9298194935630231552044) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 17248690337) (lf 1022413882368851988) (lf 17248690337) (lf 17248690337)) (node (lf 3211535) (lf 1153009475603660822) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204359) (lf 3178785) (lf 1153035863883120662) (lf 1204359)) (node (lf 15637749927) (lf 112159246549068) (lf 15637749927) (lf 15637749927)) (node (lf 1630279) (lf 918833286741590068) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 1022425977131155478) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 11476770955) (lf 3424597) (lf 1153018272770555942) (lf 11476770955)) (node (lf 1071961176731369614) (lf 139646433263623) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535388872717) (lf 1135007169977974838) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 1044959919931719728) (lf 7584194637) (lf 7584194637))) (node (node (lf 3556974613) (lf 3441023) (lf 1153029269363392572) (lf 3556974613)) (node (lf 9002857885867424645268) (lf 119859250413626) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 712787) (lf 9372081008709192351820) (lf 712787) (lf 712787)) (node (lf 2056439) (lf 140752723886174) (lf 2056439) (lf 2056439))) (node (node (lf 12684894357) (lf 1144008872278605868) (lf 12684894357) (lf 12684894357)) (node (lf 9224227823600260169882) (lf 7527091331768779194412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1144052852273938552) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 5903633724897170210836) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1220741) (lf 3260711) (lf 6936768493214165762080) (lf 1220741)) (node (lf 1532075) (lf 113258623959118) (lf 1532075) (lf 1532075)) (node (lf 7896134315035445444742) (lf 981883682867068980) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243941) (lf 1044959918455324698) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13758505101) (lf 3342687) (lf 7969822198936891752496) (lf 13758505101)) (node (lf 16174686353) (lf 1144046255808168048) (lf 16174686353) (lf 16174686353)) (node (lf 1695823) (lf 8043744288718243676218) (lf 1695823) (lf 1695823)) (node (lf 8523751535) (lf 140749837197368) (lf 8523751535) (lf 8523751535))) (node (node (lf 819738705199775878) (lf 13691314252) (lf 1153030369411907652) (lf 819738705199775878)) (node (lf 105015777091751) (lf 117661569302606) (lf 105015777091751) (lf 105015777091751)) (node (lf 679957) (lf 9298239990318203011150) (lf 679957) (lf 679957)) (node (lf 1024117) (lf 1153011673955860492) (lf 1024117) (lf 1024117))) (node (node (lf 11208532131) (lf 98964972961844) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 9371783753541599313964) (lf 139100906021037) (lf 139100906021037)) (node (lf 1826911) (lf 1022425976460066828) (lf 1826911) (lf 1826911)) (node (lf 141304359002353) (lf 1153018271562596372) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 335889) (lf 3178809) (lf 7305793446681575456800) (lf 335889)) (node (lf 95119232770189) (lf 1080981567239487574) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 7527109351664846848054) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 1022413883442593828) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473613) (lf 3457387) (lf 1153030368069730352) (lf 3288473613)) (node (lf 12550856883) (lf 11543543852) (lf 12550856883) (lf 12550856883)) (node (lf 131405666967695) (lf 9371981919621785370682) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129454063665) (lf 140750105632828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893333) (lf 16107044869) (lf 1153049061244076102) (lf 10268893333)) (node (lf 3825655861) (lf 126458467762266) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 1080981566367072342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1153040261258608652) (lf 7986667575) (lf 7986667575))) (node (node (lf 810740302977712260) (lf 1080963975053443126) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 139650796044470) (lf 8855401020266358947884) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202699612367) (lf 1022425976594284558) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211529) (lf 1153025968144105492) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1646737) (lf 3227973) (lf 7231952429390097743908) (lf 1646737)) (node (lf 11879669927) (lf 119855828107354) (lf 11879669927) (lf 11879669927)) (node (lf 6107521035) (lf 9298086854736732602422) (lf 6107521035) (lf 6107521035)) (node (lf 109412288176133264657432618) (lf 1022424878693253158) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1543675923) (lf 3408249) (lf 8191210153817619808312) (lf 1543675923)) (node (lf 101716973740197) (lf 138550545711156) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901283135817486237712) (lf 981896875664425036) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8892402629997261095088) (lf 140752723673156) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1270064576834265098) (lf 837764097616855084) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 101716906541208) (lf 139654083887216) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804116066455) (lf 1144034160576233562) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007675) (lf 6936768483318561112078) (lf 1007675) (lf 1007675))) (node (node (lf 15503646887) (lf 1080966172666970117) (lf 15503646887) (lf 15503646887)) (node (lf 1597507) (lf 9372080991117006307372) (lf 1597507) (lf 1597507)) (node (lf 140752388227232) (lf 1022424877485293588) (lf 140752388227232) (lf 140752388227232)) (node (lf 3326223) (lf 6789194535126662774806) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 155655) (lf 3326229) (lf 8560117995003019984918) (lf 155655)) (node (lf 3825541159) (lf 1135009369605242938) (lf 3825541159) (lf 3825541159)) (node (lf 13624729795) (lf 9297978767246163886132) (lf 13624729795) (lf 13624729795)) (node (lf 843875) (lf 1044959918052671508) (lf 843875) (lf 843875))) (node (node (lf 1138699) (lf 3227975) (lf 7674692301558441803812) (lf 1138699)) (node (lf 16040468647) (lf 126452897726564) (lf 16040468647) (lf 16040468647)) (node (lf 13893198019) (lf 9298122883533751631926) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 1044959919260631078) (lf 1958115) (lf 1958115))) (node (node (lf 10403094675) (lf 3187075) (lf 1153029269094957112) (lf 10403094675)) (node (lf 103916265447573) (lf 117659958689846) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027448521) (lf 1035940071327170636) (lf 14027448521) (lf 14027448521)) (node (lf 958515) (lf 140752723689542) (lf 958515) (lf 958515))) (node (node (lf 14698373275) (lf 963864887317676076) (lf 14698373275) (lf 14698373275)) (node (lf 32439015923739) (lf 6862999537914772619308) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798002144061472918) (lf 1144046255204073572) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 1153024868229808142) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3326241) (lf 1153018271965249562) (lf 1597579)) (node (lf 15637815465) (lf 112159112495180) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 927840485996347444) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 140752723296278) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624369291) (lf 3227993) (lf 1153024869840420902) (lf 13624369291)) (node (lf 62125695672361) (lf 126452763656294) (lf 62125695672361) (lf 62125695672361)) (node (lf 112713566560397) (lf 8043699252721969889338) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 846777891659677752) (lf 8389501005) (lf 8389501005))) (node (node (lf 810731505810817156) (lf 11543085061) (lf 1153040264479834172) (lf 810731505810817156)) (node (lf 34638441930775) (lf 138550948364346) (lf 34638441930775) (lf 34638441930775)) (node (lf 6107586627) (lf 981897975176052814) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 7674485122781442850828) (lf 2056371) (lf 2056371))) (node (node (lf 103364831690900) (lf 918833288956182580) (lf 103364831690900) (lf 103364831690900)) (node (lf 33539064504365) (lf 8855256905078282829868) (lf 33539064504365) (lf 33539064504365)) (node (lf 122610245066907) (lf 1022399588180606988) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358953183) (lf 7010483405318030360596) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 188423) (lf 3457325) (lf 7231952427191074488352) (lf 188423)) (node (lf 26941055131685) (lf 1080977169327194190) (lf 26941055131685) (lf 26941055131685)) (node (lf 1646665) (lf 98964100382772) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 846764697520144416) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9961593089371192508422) (lf 3539301) (lf 7231970450385677025328) (lf 9961593089371192508422)) (node (lf 3691421747) (lf 1144052852273938437) (lf 3691421747) (lf 3691421747)) (node (lf 52232104501263) (lf 9371909862027747311674) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175194343) (lf 882808887701962812) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 14630469637) (lf 8191327254005001420868) (lf 1253401)) (node (lf 135802102669463) (lf 13825409102) (lf 135802102669463) (lf 135802102669463)) (node (lf 958533) (lf 8855419057754612645974) (lf 958533) (lf 958533)) (node (lf 16980549813) (lf 8560136003903971360780) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 837769595174993974) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 8855355984270085161004) (lf 16980091053) (lf 16980091053)) (node (lf 1576312102422495310) (lf 140752723214348) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3162371) (lf 7969822183543728963604) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869320014184452) (lf 3440955) (lf 8191291205416773091360) (lf 79791760605869320014184452)) (node (lf 103915728511117) (lf 1135024762902249558) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270277) (lf 9371783759039157452854) (lf 14564270277) (lf 14564270277)) (node (lf 1080992019110232232) (lf 1022424878559035428) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9731956877) (lf 3441009) (lf 1153049059767681072) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 139649520484396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609439662223) (lf 9372080998813587701818) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303419363561) (lf 1022425979815510078) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416393365) (lf 1106040) (lf 1153043564893814872) (lf 12416393365)) (node (lf 8120639541) (lf 15435874404) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748119) (lf 1035947767908565082) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 7305586271203111387150) (lf 16577781943) (lf 16577781943))) (node (node (lf 10847144904496058220550) (lf 1144014369366392837) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4228325409) (lf 8855419034664868462636) (lf 4228325409) (lf 4228325409)) (node (lf 14967054497) (lf 140752723230734) (lf 14967054497) (lf 14967054497)) (node (lf 3178765) (lf 8191246162823429537812) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3277079) (lf 1153024868766679062) (lf 286739)) (node (lf 7046766629) (lf 927853682484691020) (lf 7046766629) (lf 7046766629)) (node (lf 6778593349) (lf 8043618184630142189620) (lf 6778593349) (lf 6778593349)) (node (lf 1859779) (lf 1022408384944848918) (lf 1859779) (lf 1859779))) (node (node (lf 5033271307) (lf 3440975) (lf 1153030367264423972) (lf 5033271307)) (node (lf 12819193999) (lf 8053882887) (lf 12819193999) (lf 12819193999)) (node (lf 14698504331) (lf 9371927874227233570870) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 1022420481317765168) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 3416479) (lf 8560262128882793775160) (lf 12013723795)) (node (lf 134702591025301) (lf 131953610063926) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432137) (lf 8855473095452583051340) (lf 14027432137) (lf 14027432137)) (node (lf 811059) (lf 140752723771472) (lf 811059) (lf 811059))) (node (node (lf 10805797013) (lf 1035922481355735084) (lf 10805797013) (lf 10805797013)) (node (lf 94905178115550791936065562) (lf 810742497637990444) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882121) (lf 9298240003512342544486) (lf 66526426882121) (lf 66526426882121)) (node (lf 9445872513900345131196) (lf 1153030365788028942) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 1153035864151556122) (lf 7158066364012550996100)) (node (lf 3959775267) (lf 1135019265344110668) (lf 3959775267) (lf 3959775267)) (node (lf 98531217821735768159698950) (lf 9371873829932193398836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 1022413882771505178) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887797105876965343236) (lf 3440987) (lf 1153030367398641702) (lf 9887797105876965343236)) (node (lf 7583703081) (lf 1144040758115811430) (lf 7583703081) (lf 7583703081)) (node (lf 130305886822541) (lf 918836586618650682) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 1022424879901212728) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517546404981246148614) (lf 12214255621) (lf 1153029269497610302) (lf 84023517546404981246148614)) (node (lf 34638307581975) (lf 119860458373196) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 9298140911126400680014) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 7969660049559096819724) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1318945) (lf 963869285364187188) (lf 1318945) (lf 1318945)) (node (lf 8389107765) (lf 7527109346167288709164) (lf 8389107765) (lf 8389107765)) (node (lf 1126020317460381850) (lf 1022408384273760268) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 140204310257855) (lf 7231862348601457147924) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1237127) (lf 3375413) (lf 8560118000500578123808) (lf 1237127)) (node (lf 33538393350157) (lf 1144027564110495822) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 9298194940028278063156) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 1022425977802244128) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 927820697673220230) (lf 3457383) (lf 8191201142220318539824) (lf 927820697673220230)) (node (lf 3959840803) (lf 98967589650476) (lf 3959840803) (lf 3959840803)) (node (lf 114912858300615) (lf 981886981401952314) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 936852083230507068) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 819205) (lf 8191291226307494019142) (lf 5972893719)) (node (lf 7010591510958326464662) (lf 14362116182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587159) (lf 1035945568885309526) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147495) (lf 8191237151226128269324) (lf 8121147495) (lf 8121147495))) (node (node (lf 88253503491431971867082756) (lf 963870384875814966) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8523341883) (lf 927836087949836332) (lf 8523341883) (lf 8523341883)) (node (lf 14967070927) (lf 1022407284896333838) (lf 14967070927) (lf 14967070927)) (node (lf 3260675) (lf 7231970434992514236436) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646727) (lf 3375425) (lf 1153049058693939232) (lf 1646727)) (node (lf 130304812884109) (lf 1080983764853276677) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638143177) (lf 8486421108292781178934) (lf 15638143177) (lf 15638143177)) (node (lf 1007725) (lf 1044959919126413348) (lf 1007725) (lf 1007725))) (node (node (lf 10805715085) (lf 3359091) (lf 7969840217733447778360) (lf 10805715085)) (node (lf 33538930286613) (lf 113261777895476) (lf 33538930286613) (lf 33538930286613)) (node (lf 8781587041621250719886) (lf 8855365009061525962828) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507057660081) (lf 140750239850558) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14564139161) (lf 16912539772) (lf 14564139161) (lf 14564139161)) (node (lf 101717107974313) (lf 17046683748) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415303) (lf 1144034160576069722) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 6493974567954688507918) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 100616656707747) (lf 918836587491065914) (lf 100616656707747) (lf 100616656707747)) (node (lf 4094042145) (lf 1144008871808630828) (lf 4094042145) (lf 4094042145)) (node (lf 17248755921) (lf 1022405086275698708) (lf 17248755921) (lf 17248755921)) (node (lf 3293453) (lf 1153040261795479572) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 8191246163922941165590) (lf 1204357)) (node (lf 11342766245) (lf 981896878013235276) (lf 11342766245) (lf 11342766245)) (node (lf 109964384813188) (lf 9371783757939645825076) (lf 109964384813188) (lf 109964384813188)) (node (lf 107598678076773038304280644) (lf 1022420479572934678) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 5033385995) (lf 3244369) (lf 6789194543922755797030) (lf 5033385995)) (node (lf 855780697633505422) (lf 138547525812324) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535388921869) (lf 1035927977907241014) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 1022431476434206768) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 1153025970828460092) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 112162668904506) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948497) (lf 1080976068808933452) (lf 16174948497) (lf 16174948497)) (node (lf 2007267) (lf 140752723837016) (lf 2007267) (lf 2007267))) (node (node (lf 12684845205) (lf 94567060668460) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150620029082) (lf 9297969755648862617644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384969) (lf 9372081023002843512934) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 1153040261392826382) (lf 2089087) (lf 2089087)))) (node (node (node (lf 303109) (lf 3162407) (lf 6789149504627947126816) (lf 303109)) (node (lf 12550774955) (lf 963883579015348302) (lf 12550774955) (lf 12550774955)) (node (lf 127007486173379) (lf 9371909858729212428340) (lf 127007486173379) (lf 127007486173379)) (node (lf 8781695141208057757862) (lf 1022425977399590938) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11610988683) (lf 3244383) (lf 6936804530807277813808) (lf 11610988683)) (node (lf 11879686289) (lf 1144046255204073477) (lf 11879686289) (lf 11879686289)) (node (lf 1062963875027697804) (lf 927843784531230778) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906480301) (lf 972878682836893752) (lf 15906480301) (lf 15906480301))) (node (node (lf 118207768879251) (lf 12483338298) (lf 1153043563148984382) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 13691191372) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973368901) (lf 1135020364117344334) (lf 5973368901) (lf 5973368901)) (node (lf 991349) (lf 6493974566855176880140) (lf 991349) (lf 991349))) (node (node (lf 2617548835) (lf 1035926879402246196) (lf 2617548835) (lf 2617548835)) (node (lf 12685107381) (lf 8855274919476792344620) (lf 12685107381) (lf 12685107381)) (node (lf 8389353549) (lf 1022420478901846028) (lf 8389353549) (lf 8389353549)) (node (lf 9445881521099733975230) (lf 6789194534027151147028) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 204807) (lf 3522869) (lf 1153024869437767712) (lf 204807)) (node (lf 90673421238057828838834188) (lf 117656804687958) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973352521) (lf 1135006070466347060) (lf 5973352521) (lf 5973352521)) (node (lf 108807456308923179341512744) (lf 1044959918857977888) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3288473615) (lf 3342697) (lf 1153025970023153712) (lf 3288473615)) (node (lf 12550840499) (lf 113261241024556) (lf 12550840499) (lf 12550840499)) (node (lf 131405666967751) (lf 102262635266106) (lf 131405666967751) (lf 131405666967751)) (node (lf 2089199) (lf 999902478013808700) (lf 2089199) (lf 2089199))) (node (node (lf 3825475609) (lf 15435874309) (lf 1153040265150922822) (lf 3825475609)) (node (lf 9076653869361651826838) (lf 138552827412566) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641470535) (lf 1144031961552814166) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523800663) (lf 8191291194421656813580) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517413531813) (lf 100064618643510) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866551) (lf 9371873825534146887724) (lf 140200551866551) (lf 140200551866551)) (node (lf 17114587343) (lf 846754801915494414) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 8560136008302017871892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646725) (lf 3547567) (lf 8560081973902582349860) (lf 1646725)) (node (lf 8707709976289488486540) (lf 119854821228549) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107537483) (lf 8043708257722201391158) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 846767996055027750) (lf 811083) (lf 811083))) (node (node (lf 14027071633) (lf 3539315) (lf 7231979461982978293816) (lf 14027071633)) (node (lf 93091568025198314593337364) (lf 126455917625396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1712209) (lf 8043744298613848326220) (lf 1712209) (lf 1712209)) (node (lf 141303419117745) (lf 1022435875822960708) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50031738707979) (lf 810742499986800684) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717040857240) (lf 139653412798566) (lf 101717040857240) (lf 101717040857240)) (node (lf 118211661586583) (lf 9371981937213971415130) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 1153011674090078222) (lf 1024123) (lf 1024123))) (node (node (lf 12282290339) (lf 963872583899070522) (lf 12282290339) (lf 12282290339)) (node (lf 1441185969645944864) (lf 9371981911925203976236) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 140752388292816) (lf 1022418280415428628) (lf 140752388292816) (lf 140752388292816)) (node (lf 3244303) (lf 6936723451720333836310) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335431) (lf 3211553) (lf 1153040261929697302) (lf 1335431)) (node (lf 11879653541) (lf 1035940073407561804) (lf 11879653541) (lf 11879653541)) (node (lf 47834058006599) (lf 8486421107193269551156) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1022431474689376278) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3359063) (lf 6936804525309719674918) (lf 13624254603)) (node (lf 1071961176731336846) (lf 139647037456484) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5436448781) (lf 1144014369366933558) (lf 5436448781) (lf 5436448781)) (node (lf 7584194605) (lf 140749300326448) (lf 7584194605) (lf 7584194605))) (node (node (lf 10182836929063844724740) (lf 3473791) (lf 1153030368875036732) (lf 10182836929063844724740)) (node (lf 1499191) (lf 12483067962) (lf 1499191) (lf 1499191)) (node (lf 745555) (lf 963883576666538062) (lf 745555) (lf 745555)) (node (lf 2023651) (lf 140754334498910) (lf 2023651) (lf 2023651))) (node (node (lf 12684894349) (lf 1144008872412823596) (lf 12684894349) (lf 12684894349)) (node (lf 1548349) (lf 7896026213243641315372) (lf 1548349) (lf 1548349)) (node (lf 6376087635) (lf 138001326563388) (lf 6376087635) (lf 6376087635)) (node (lf 14093884496544902529086) (lf 6789077440436839301140) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1351813) (lf 3309863) (lf 7674638256163890004000) (lf 1351813)) (node (lf 1400971) (lf 113258758176846) (lf 1400971) (lf 1400971)) (node (lf 8486430125394151096454) (lf 9298140896832749518900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755045) (lf 1022407286104293408) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 13758734477) (lf 3375461) (lf 8191183127821809025072) (lf 13758734477)) (node (lf 132503030833321) (lf 138547391594616) (lf 132503030833321) (lf 132503030833321)) (node (lf 44535523139599) (lf 963872581550260282) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584211023) (lf 140752723574840) (lf 7584211023) (lf 7584211023))) (node (node (lf 963853893275631750) (lf 13825515598) (lf 7969930296323065118788) (lf 963853893275631750)) (node (lf 105015777091735) (lf 119860592590926) (lf 105015777091735) (lf 105015777091735)) (node (lf 5570600981) (lf 1144027563506466894) (lf 5570600981) (lf 5570600981)) (node (lf 8389566517) (lf 6936768482219049484300) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013838499) (lf 1135006071070359604) (lf 12013838499) (lf 12013838499)) (node (lf 16980091067) (lf 7600977387255553949740) (lf 16980091067) (lf 16980091067)) (node (lf 52232909938767) (lf 1022431474018287628) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249067261) (lf 6936804515414115024916) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 598033) (lf 3277113) (lf 8560172043696106668064) (lf 598033)) (node (lf 103915460059277) (lf 1080981567373705302) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 7896044233139708969014) (lf 14027399367) (lf 14027399367)) (node (lf 131957033582792) (lf 1022418281489170468) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5435957261) (lf 3539307) (lf 8191291214212866113584) (lf 5435957261)) (node (lf 12282388643) (lf 126455380754476) (lf 12282388643) (lf 12282388643)) (node (lf 122609439695047) (lf 1080966173204283450) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577312605488510992464) (lf 140752723607612) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780631) (lf 16107217008) (lf 8191327260602071187536) (lf 10805780631)) (node (lf 31339772813353) (lf 131956025983066) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151126) (lf 9298239994716249522262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 1153049057351761932) (lf 17114783975) (lf 17114783975))) (node (node (lf 810742502000967812) (lf 1080963975187660854) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4228358201) (lf 9298122878036193493036) (lf 4228358201) (lf 4228358201)) (node (lf 140202699579599) (lf 1022431474152505358) (lf 140202699579599) (lf 140202699579599)) (node (lf 3227913) (lf 7305793440084505690132) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384601) (lf 3293509) (lf 7674674287159932289060) (lf 1384601)) (node (lf 12819243179) (lf 1135026961925505114) (lf 12819243179) (lf 12819243179)) (node (lf 13893214411) (lf 8043744286519220420662) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 1022425978204897318) (lf 1958125) (lf 1958125))) (node (node (lf 1812111379) (lf 3424633) (lf 1153025970560024632) (lf 1812111379)) (node (lf 101716973740181) (lf 139650057355316) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396716465226540187664) (lf 8486484170782192386124) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 9445818464107209818288) (lf 1022431477910601798) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12550627475) (lf 837764097751072812) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 16912449656) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 9372081016405773746266) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 7674638246268285353998) (lf 2072827) (lf 2072827))) (node (node (lf 8486322021408760414342) (lf 1080966174076698682) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4765294659) (lf 7527091336166825705524) (lf 4765294659) (lf 4765294659)) (node (lf 1153043564894748832) (lf 1022425976996937748) (lf 1153043564894748832) (lf 1153043564894748832)) (node (lf 3178773) (lf 6936768487716607623190) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p40377 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1c37d49178f12476448b489191d6224296ac5c10f39485e3bb92170f114b460e692d0a5a70b2417a42e785ce1cba968c6a50c0a1d0c1d682c706ba1864967c2f5118b23144758854a59b08b41d19260a59700ec01f82b9046609d2964c8c312022112963c2c706ba0cc2962c68b0dfd23ce480851b11e54a9e22b92a6a587080c74352a7a54e019a960c28105120e7295fc067254e02d295ec6cd047a0f5415052bb8d921ed295cc6c70c694ade8c8886ea56b23ac46247c9808a1f22064c04501914ace36086248fbf23e43ef8066904f226c0d8886d104d4ac627f9285a50a019a943c067250e073a957c73b0d42181418c8317038e0e7c30c8789255b230c4808910a55705840424809920e2022947c16b251d23c648788f10e214aa60d89297a52e2032400c90910014a9e94987dca54b156c2638a36a54703f409651cb82c604f23f4d1cb0fd14a8628b8084a53f0134028829a90b7240442d529d8e864a6e48088f391e61c42428c90f10a1229e47c88a6a53320743f9c9070fe54a5e47c8820a4f34a5c93c8d4aa52f17042e28d2e914b1d6c2ae88a50c494a5644a929392121fa2948c16d251f03d4042528d81ee0212945c3af074a304268fc5c10b86347a944c06703a24a1e41787dca50b1f7c47c8896a5070b040425281809a0a82418c8f9106149fe54d8a9f010949f60768084a2eb45d41f9527b82de021293cc5c31a4549de11683ab071949d615c92738d9a0a72938c529081210f2937c35906a204340b0813ea2f70eec8bd526d85ca0b8c8ff520b8f021b5c905526b8f021d7c36787b4a4d31df41e9921aa487490c3da48a39202228a933c0f9010921ae43b886a919f23ac46751dd8efa0f4c8ee4917922e218c3cfc7790f3e1c341c45265a322242a931c6e105460a62930c77d079a477292fc083058549763aa86c10f39496e07580cea4b31a3439485aea4af109431252558cc2494e112837ca4a31414277524f88fe12c2926c469010948063c2916f073645c417182e5240146363c287910f261c6c8c6524b903a205648388148fc31f84033516f8f0a1a4c120824322dd49263c283d90f71491e31786648fb31f6442152458d5e1be2921c7230729490635e879c91bb237433e523f8d921eca91ec6b10912486291dc7910e3216a291cc7610f6548de3bb87570f4144d62a19134921b1e1448685aaa46b1e140c385ad0b561a4c486c72d07391f563ea890ca46713e437152318a2212da917c23d0d2948b63c2823d07b21b5c3dd8723073948ae3c387c4a4531e1411e83d90dae0e5439187baa44f08f41dd92258d6e02fc13b47a38ef21e8a911c43b22d9488636287a2a43f1b243dc521d921a243c438521b8eb21e822c3c10d028916062c387210b01486636586948917122c243802ea42f478490ac7790eaa1b043cf5213844e1992314c6070c51484630686d108761d9431c520f88fe47aa906c7bd0f69482e1ec87b4a4130f6c3da48d98fb2236433e52078d62481615c8272a407243c4565201891e48020c4c0a703124806246802ea3ff1214240802ea3fb0ef435a8272a3f70aac37051f98c7a189a8fbc8cd123947d63078611005d47ce3ab85c50f3947c63598792a3df243448788e48f931f243f980c6a3db45cc47151eb8d6e46ca8f4c6bd23cf1de43cf51e585561b8a8f1c23d053947868ec8916919b2404466437786ee19f2452c8cf11d622928efc0bf04f1477616583888f3b1de43ce51db82de0df28ecc9191215475e0828126a3ab019c42f87e191c21f828e9c2e10e5e04441a951d1880210fa8e7c041013e129c06051cd807e085c0de81dc863b0cfc1b9431386261c6c18e51cb9212207a0bec5290b5505ee0be800902f5042608581090e5d472616b8394a38f04f43b4813ea38b0b541a9516d8ece45b28e1c45f09ae14628e0c5ed0bd61bfa2b2c5650ad61cba8dfc03d02ce02128dec62f08c6469a8ddc1bd03b546e6029840708fe10f2832d1b30d2a1e0c0c6505da0ba4194224905ea0bb113c22a905ca36f137c203843ca36b117422f84b0a3671e1411b8694a3631b4423f8694a34b08cc8d2426d807609b425680c0a34f01448d351af80a2086c04251ad8dae0f728d5c2330d6e46a62418694a34f07fc0168440a34b1b4c14d51a380a6118c04251a1a0de1b74835519f84ce0b0a8cec19b033e0c6a417c909105d466e10b919a8003002c00081cf0d4a074a8cdc051037a07fa002c00d000a000403384270fb6220e4838882a333143c042519788da02128cac90b0fb2218c47783890cf21c428c9c66d0ce21c441c488f31202219a8c5c7830b9e462a8c8c91910c5463e3bc82cb0eb20e448c2879ea2ff18143a186a522fd4636342839490eb1e0c24185ae8faf1f5c43a45d98f0614a42ec918b891216a28c4c7830a52176424485b0a30f1cfc35483b30f1146063bc918690cb1de48c087d9121645f443287d51236461e3d087a30e0a19ac3c4517d87161c1c8be51859236460e4878864a3031de4431891707161c343d0517f839a18728bec38d0ce21e228bdc2370731236e33e891b06ef243c46d437586ee01fc1ba51798e661a9c3c451778e720d9c3b8517590de45ce48c8916a2e316bc396839aa2df16bc2978531005d45b630686d303fa18e28b5c7630f75198603c807f0585197e32f80830cc1) (ReplayFast.packedGroup 6 0x4db62028414a6d71d7c36787b2a6d31adc05f84b6a6cf1aa41d88788a6cb1d1494d536390ee225a9b0c66b0f394d7e95a8616a6bb18ec20e8632a01344242aa9008a6b718ec9acc58b0ed947868f08788a6af1b4c3195355880210f29a9c78924ca0e2a9a8c6cf0ebe11849a7c46f0c654d36367875f0c7218cc9a5c21d0cd14d262c6855ca68f0efc1ee5345921e4d0e3b69341919223ea450c7d511414cfe478891aa67b0d6c18a533b8faa23f299cc7350c7e1dba99bc23707354cd61148666a6671dc445e88aea6630edc1cd532f8fba4cb641f81e4a6570a7414f823b03fd4ca611e8394a0db41bc836876b20a14c9e31f92438d46490a992c215040e23e2991c7cb0fe94c8609788090fa54c7e1df8790a63b028492d531b8142033a98cc6830f194c5e281847f09d54c5636b9238a61f1b5c3dc52ff891216a2960c6d524714afe359878ca5671b542eb87b2a55f1a243d952a3843e0782947c2270cc549de086813ca4df16042bf852d0279495e2e685290b51490e2088616a4771b543d9488f911e228c2ae44ed8d1213b290dd0b50c46455a906c4010881482631f876ca3bf16343b6519f80964c3a8c9c033257d463e3bb92aea2fb08841bc48a58c0e22928b8d2eb24dd19be337919292331ddc8be490f8eb6495a484c7832475241e3c0924292031e148b848ff87a6463a47cc60725fd23de3c0920891eb1e1496048ef808e4a8a475c607256523a6112928e91c31df493b431d82c20c7246fc6b723bd23763c0920c91af1de490d48d381e2467a1c6c77d0719185e3028616823f00d408f46258c0e18920e8c03703a1074e01b81d2839f00dc0e744138072104a058c033016102ce01980b2815b00cc05640af806602ba05ac033016904be023812e825b011c0964133808e04ca098c047026104ae023812a818b011406240c7808a031a0f3c04903cd07a602481e883cb01240f241eb809207aa214c04b085110ae025842a884f012c213442f809610ba216c04b08591e863bc87a08c4f181c31348c1921e23023f2c9190fc91f8e48c87e291932464464489f9232227a3e7c8e10f9d20f6470883c9067238441947ed91c21fb244cc8e111a51fe647087f89113238444c488791c222223e6c8f90f9921f647c887c907723e441d480d91f2203243bc8f9110d215e43b8856909321dc42448d591d62372461c8eb11d106ee48081ba917b240447f48539202214a44ec901113922ee48088c290db21b445e488190da220245ac86d11ad22ae43688aa913721b444d488d90da2232459c8bb11a9212e45d884a907f22ec41f4835917620d23e5c9090f9521ee48488b2909b242443d48179212205a3e3c9070f8d20de48388b49057241c41b471191ee1c42414c8f50e211f9647787108cfb237c33e42d3909a0b4a0ddc82b03751f8e41481ba80cf1f9403347dd8fc6019a3edc7dd00cd1f4e3ed806680271f4c00947cf8f9e004a3e8c7d100251f363e680128f971f2c0095313838e18728fcc6bb0c0e47e2456c91b121e22b42d252218ef248821c4c77d07110e463be839087171df41c5438f8efa0e3a8bcc77722f11e963bc87a48b4b1dec2d246198c0a186230dc6050c351876302861ca5f7014c97d40a3809a028a8e5c04f23954aee3c092baa4b7013492d52b98c1a4ae2977c50525dd4ba635792e8a5b71abc96d527180a649c28bdc78522f549d61199274a43f1e0490f523f8f0248fa924c6d7249148e63c09238a38f013c8e351d7807a475a8e8c05323a147f611b91fc8b0f013c2c351f18efe47c28f9c6c523e505f63c1817ca3931e148e451b780a646da8ddc217237546f610e91bc84db03cc13641ff80a207fa220c053088111160298444887f014c21f443d80a610f2221c05308851ede3c087b68f6b1e043da47b98f021ee23d9c7810f651eee3c087baa2d71e048b541db807e076a2d6c7830b5916ae3c185aa873b1e141ce45b18f0616c22d4c7830b5116be3c185ae8f231dfc3c841c58c22071231cc60d0c7104fe027813e8283013c0a04145809e05120a1c04f0285033e02680ce818300ec0604127807a049a09ec04f027918de30686368c6b183431a46338c1a18ca0ecc03f03b1078601f81e083bb00fc0ee41df807e077a20ac041082910660208418882f010420b441b8082106a1cac78507290e5e3c2839687331e141cc439b8f0a0e6a8c3c777230d1e563bf87948f271dfc3c9478f8efe1e3a3c6c77f0f194bf602692fca5db00fc97652cb8d624b2a92cc78324b13cf6127824b1e791f1e3e38012a6230fc4837530f88964ac2986c4410c1e1024397530b8e5e045c05442438d1e090c120872f261314ac296802e81531a3c34680a923e94c1e84c90b706563ffa982d05721ea0fc4869530389a217442485301835a069c04d80c0a5ff1b0431352fd81da134c05152fb899e101c21f40a38146033a97ccb490b8a2d5a97bc6a5039a094a97ac0530b014bce11b83bb032209da978c16f06e54bbe365847f09e14bb6036801f03b94bae027805106b14ba636585050dfd4b9e8b988be922f1ddc48b48638b7227ba3ecc7d910c54b9639d86a10f131ddc3c452e387620e944be52e190aa211e4758846a5bf0f444bc52dda1123f6417890f4a5b700ec020851109754b6601e803f1bf6398c1788ea8a5af1b2c28486fea3b3)) (q (ReplayFast.packedGroup 6 0x549e24185acaa4b14942d253a387a2235c1b193a31239548e3ac91e6a95752ac47d552184420782a8fc7f9103554768f0879c8e070734a6947018e0619fc380551b8d5e144437c490f8c0e243aa8cd2590d29545e0af813eaa2b1cb42d3916f0739544e9b391ef23f5544699d876caa1f0b1c3ae87e4aa1b176c3dd53458d7e181c3209344aa1705840a15509a6761dc2a83c5290afd541621d87650afd4b563ab92d4aa0719243b651b18c1a46c2450c8a10abd540648e88bd0ed953fe435892123cd53f62e6817ca9f7122427554f98f821ecaa5ac6a506ce0734a5a54f787a2479aa7ac63d0d7647eaa79c5cd26e153c6a58876ca9df1db49a08624a9db0b6c084831aa9d7479c33a8388a9d3214c45e929b05ee14e43b854e7a3f653963b794e3917a239aa70c2ab04a54b4e1b392d2a9bf1d9431954dd85ba0e528fdc69f23f50e1e33c838711e1536e3649238a9b3235441454d7a806479aa6ac5d726d5534ea1982c7272953469b68415080215faa67c5d10f65533611181e0a99711a420d54c9858e1f92a63c7c3257d531635e83cf287d530e1b183cd259a4ade95b83f2a9830b5439754bf85560fcaa5ec22d0711528635e874d0c9252848f3524f8a06493a99ec91f123a4ad445e86190ede071c99e54a585465292a5dc723062952b6a56891ea97317342bf48e591822392a08d411123952de32494b58c3252c43b754b38c92185aa58c8c111f94d7e9af8902a7ab4ad49ea54af85b6048c18b423984f609dc0ea8239005d52b646186e0a95745cc3ce54a98e7e0ea43c454a7a3da1e72a52c1c704e54c4e2059312a94714a443a54a1a3da1b7aa33d4670829527e088810f0e5d1ff644687fca93b1b4c14c5493a9261f4aa2fc16328bd12ee25d86830965209e071882709f5526e17182410735526631181e6a92f058410d834306f1525631181e7085a22344205493901204aaa48c03301be1f4aa47c4a9082952363428693096d522e1858126a91311bc332548780ca01842618427026213ce446881289db13b4279484b8d9e1eea159c7dd10960aca944c209009200dc0db928903ce20ac41687d30c960742a42d4691059520e0419406a437486c8b454818256003c0f2547f8dae0a243dc547d8cfe1a2425b547b8d6e4f126acc63d1ab151e643783f4a51300dc321863d251151de04480b10fce1fcc06247c981221f22a3ac44f0fbd51ce34d873f075e1e22a38c7670da607f431a546f8d061a4c139546d8d6a51ae3a3879486af12942568694869f0d5c391834ea8d320ac0f3543181ce50c2a33c50308795196089872e837f06fc0ee5463844600a4084831103b9518608f80090159517e2b8813ea8bb0d1c19d872ea8b70d2439747ef906a1fbaa2cc4d50af210f2a2bc5a11031515600480aea8a72024477545183a6513e0f4944d905620b2402c8351009512e19581b703d1511e04494468feb4a4c3fa53f1823e4fc409654498112031aa23c0c7288e1fd240cc10302f204b44068818a88f4a4c057544582f220543f354438132039c067479fa2e646443cf54418e561c7c1aa543f8efa50f446a8869123e1e7aa1ec70b0e1e50ee8f39439a30a0e22a1bc21f03b950d611081daa8670b1c1ae82f4a563187c332524d8082493260ac45701c64ac25cbcc1507462e5a5ddc3ad07422eeaa18c099018150be23f9368a85b14a42c15411917a1dba671cce328214ff61d293fca85719ac8f354298ea61d4464354278fca23ea956d2ad0c2d50963868388a847040c095503f81ae035481f542182ce0c1c1be541f8122031aa0ec0e301b23dba7d7c035007200dc7d7541b88ae3c32a0cc1670635505e7808e830c463c4aa0ac16106f5504e354873d0f1150461d28bb899c70ec41d18ce2a81f1cdc3a28c58a81b21b4409540b8eaa48548fb88eaa813045c017540781020dea906c45d241950163aa92152672500e45e891ca80306dc0e753ff84c6076a9fec3a317bd4fee1d883a5075e2e1a9fcc71b07354f9e16e93e6a7ef057c0a153f58da207ec31c53f3823e4fc6400880aa7df1a141cd53ed847a4ee29f5c3d9047a482c391839ca77b1a8c9de53e985920e841c553e787aa4f9611e839ca7c71d343d0490787b2241a9f0c1fd06b14f7e94a80b0a7bb043409f53db846e0eec1ca53d9874a24629ebc6b50f1d4f560e38618a7a71b443b2843b0c654f462378668a79f07343a18618a79b1d1c3c748f78ec61b5c47b53cb8e9e4a6a9e4c23304ed4f1e119829ca78b08cc34a53c381b602d29e0c1cd05e94efe36b83d90f754ef6208861ca7770edc16b9376a7730edc8e453a7876e4e9a9dbc3630ee1090e121839aa76b1d94397536f8da24dba9d9c099005d4ec63b28638a75f1d643a98d98a75b16342af539d85964e729d5c15d02794ea63b28634a74f0b5c1cb53a588f211dc67753a3917a1dc29d0c2a3244d4e7e3ef87f6a73b0b1c609539b8d2609da9ccc2cb07154e5e0b18142a72b215c38849078dae08f448353938ce61e729c8c16b06f54e3e3b087baa66f0eec99b538d82be04f29a4c51d26914e2e1dc8794a713061c900538789064da29c2c18710e94e0e35a9381878e1e529bfc3a3045a0e329bec6d90d294dee45e8866a6f30b5c3975377847a0e6a942d28509f94dd611b91c8a6e707541395371890616a29b7c43b09d5) (q (ReplayFast.packedGroup 6 0x43342a290c6ac57044401482fd03b958a60ff9098ac4f0224062562580560ff409f854d084d588e200845d082958860778f3f01d23df404480f72196063cb0c90250fce040c40a8178ac3f037c24e80aeac3b037cb0dc49f015d58660cd818f1e7e409406f849f2c2f022c05755f5912e225443b92932bea58562258426ac27052c954812cac2308a4042560f88ce0212b06c0892c17034c063560985224312b03d49f027d58160b7837aac07118421e5601897a136486483ff2bff156c21355fd8bde434aafdc223234525ce4b9897101091ee636a87b8abf317cc86955f784520df2afac00d015d57ce1038203216e0c2c83a5475809651d2af8c017003a0212186c0150036021217ec30d05fa1cbaaf7c44b098213eaa30d29328c157b625080aeabd7100c20a55e984521992af3c12705fe0c3c39755e58da218d204fc4ab0835027604e809f0d29578e2b695d6abc3131406355df88d2105aa96c2172a59577626180c6abb701ec04180c1004e1052aecc3ff0c4610a2058c089093a02c2aebc16327b94f7e01d80ef0109137622880d9093a02249ef84fc89a7134c26e86948fdb20640bc805b10361fb405755d58daa1eeaae9c47f2ba31b6427552c18e661e223cfc3cf045a1e7a2efc5df2581573e3ac83d106ba45d48f3546d878651b2274c40508310a3627084e90d290a06140828d0d2957362aa812c8fdf03cc252809f018102ce05987ef2801572e07f82f1023d572612680b0ab8f058c2b6813eab8b06dc024932eab8701fc04184170056049aae0c02d0052105c0408126ab7f00b40ee55bd8296040c954812aab7715d4088813eab73138c05155b7821a472aadac4e7087956ce10181b703a556c622e84e726a9465e07c9196ab5f00e422987e0ab5b024406255ab8e8e0772ad4d5a307ce3b12ad3c5551c495696ad28e8f07e23aa2ad2c3ed07de3a2aad1c3ed07c63ab2ad0c0a123e9565e3479596ab3f013c0289440ab3b567459483cd162956761e783d11601566e57583cf15fd5606ac08e5f1d520bcc6fb559981aa377aacbc2791aa609daacac6dd1ca14e0635a87172701564e24e80df016956461778153023d563e0a480fd0255562e1448dda9a2f1834ac584111a2e563631e8d10ab17192431f84111a1d55fe3068c43188e1904622557baaf63bec2288f0ca58755fc9618e6eab130bcca0055878de6197aac2c15902a2380aac1c34303fd357601f803b04f1356604580ac9aa71844a1b4c538c1a35746ac8d52989b314c6265581ab0237ec1768df0ab030bbc1788e62a8330dd4a0c837aaaff083c1048e5aaafb00e401b8e66aaf7116422a8ef4a50f06dc9435579a8064852abbc0db01c636faa30c80128c155d601a80391bf955ce02480451ba155c636e82b29ce739cc74e82051d0d39ce10982091ce554fe230953eaadf203c096556d8dea4cd2ab5c07b00f20df2ab4c08101060df2a50c6992941559e2fa878c99bf31346238c538c7a314a66dccdb19ae18f466f5565815a558e3f481b0aac3112c3ed555f8c1a08a4332808106f954ce3089532aabb4644427555b9c6238ac1788decaab3136421f55578c263932aaac14b0259554e0b095518e3e1ca4306860f0b0a160c26a843eaa9f3c84aa6cf170ed63afaaa5c36718395526308954784460772aa2cefd0a8a3c5aaa1c4db288555063078416aa7f1834307856908810afe15f82290df5491e01e9246aa7b39bc70382f11d7554ee48d9539a3060e2aa9bcebb07e23a72a9ac82b0fa554ce11081dc9e23396475f83f11d41388e7818f110aaa388aa98c2b90df5491e083809b23e93e263de923e951f06140c0802e94ab1af43a691e68813118c9234311808e3dac0248f7b00963e3c2048a5506863e147c486311f2e2a3c231845d1f360c447c54a8f80923dec0258f8f23a63e2c9238f9b06232a3c7bb854506223d8a7c4c04b1f1e3e243188f969f13475c7b1804b1f1e15147c5845d0096474c7c74a5580963e3c7c48a5523a63e2a52ad5311ec6012c7c78a550ae215147cb55319f12012c7c78a550ae23e5c20480491ef6475c188830f1eee3e148e98f8b151e3e6c923c21d248d2a3e3b58613151d474e20084169f13012c7c78a550ae23e5c22e85411f1529560258f8f14aa3e5c7c4808108ba05047c581050a8a3d8a7c4ca551f2e051401581051ec6151420b8f8a94ab012c7c781630af910260258f8f081218c60b185710afb11842cd440988123dd40af80491ef6012c7c78de91bce29542be8631293e04f22bec0491ef6012c7c78de91bce4e340158029021e07fc2be8083088129562048f7502be01247bd804b1f1e37a46f3834b069a0d241a191d30afa04fa204c0491ef6012c7c78de91bce54c42be840914aa0d2c1a18f8907ce3e1252ac04b1f1e379ca988de900923dec318857d14aa54cc7c2457d8aee15f4397553180923deca9883492a6650547c2553387e20f9c7c182831f1154c610c821b292f3e0c1f88f84a8b7207c8d3c801023d29560b0949702820b6c088872e88133e5c0248f7b00963e3c6f48de7241a3e2c204919b237a3ddc7cd861314aa1634547440988120d2c1a6834323a604fa204c08100fe11048d38409069a516aa97c21b03fd475e0ae91d6aa5b06f40ec552b85c609041ca55298d6e09e2a59c73529651bae37786eb0d29) (ReplayFast.packedGroup 6 0x1f4c4049621025a43242a695cd219a05a4862562f805600e4b1b562188c603ec085825d020e40940828fff273e40f4015827b2c123cfc071814b003a00a43f98809025604b418f854d09ba10f498384bd237e507c0738f7c84f7111c13d560980664266071814b21314e7e12e801d00560594b1790cb273e57c49ef8f3f2c1209ee228827aac1300ccb045619897a153421e5609820e40940828fff01a2011c08596192c421fac2d087df219e053c2f390cca73f58bc865825d0052111cb0490cd08de118423390d12192431c1ff81230336586479f87eb093e21f49cf8412ac13111cb1790cb04ba04147ff8047021600ac0a796092192117486380392c8a15342a990cf061e58f43ed5645820a3ffc0a7964381f604b4405963da5265862b04c25d020a3ffc0a7962f219603ecb0487e72c3158be12e81652c5e58b48668541218d521e18f9486ac53558c05754ed88be136421e430f861e117c86580df01b23cfc7be84e72885097612e94ed219957f64468066abe711942558414a8a7514c3e954878c3e188cb145449892602ba9cfc61303ba41d2187c43d09aa56d486580d91ef9097618790d12bfa432c22c9449207a038c12e90c908c257cc7dc8035021600acb1e843d097a590c7ff810d02c64094af894871efa01149cf941eac8700d408580e3213158f6071857121323ffaa43c0e7207a038c7dc8035021642647ff810d034542660238e918fc20a4e41181b084bb57cc18790d11f7200d4085963d219611ac12e8fff02c657c406894751042590a12ec0231f72512481e963d219611acaf9830f21a2042c07d801d002e00a47478e912c8a034406d948701aa021479f812b1efa05bc408880b216e20fc400811f05d20bc483a826d03b20974269964b05264262b25c46b06ae14642f786faac93134ca2156459f720c3c868844f009657cc01a810b2c89591e26d80ed019d58f618790d1289240f4af98fb9006a042c0719475104258f284cd0990c4607aab1ed449207a038cb1e56458fa6202407d812b063e012c085830f21a2113caf98fb9006a1f8440180fb023e0ba41ae92f1216d590ea24903d2c7b57cc0d85449abe60c3c8688fb90216007400b816d2c5e432c22c96431ffe011cb2290c92c7a4f7c0428f3f01a203a4a488f7d0fe6130ca245645ac863ffc023830f21a258bc865845902da57cc085801d002e11849ef80851e7e034407494911efa1fcc04485e72bc2433ab21c16d003a005cb2190c908c206d40425643821a409418790d102da57cc7dc80350216007400b802b0a92431c23393df010a3cfc068808b28ea1fac057964189261052af9cfb902aa4334b2095f2ac5f11acb175641805658fe2338416ac7b119caf9563b819e3df2b1cc81d036158d62a98555219e56c486456338a9209ee20b90c684e309c4342827aac5f05b407b95f0ac132024ae654878252007400b80d1010a05bc0b690b7260e40f419380d52c11518e2a6859a868b13cc21541358ece1992085c10b216e0854868834508de11a486690c72c6604d47ff810b216e0854868834508c6432423790cd0aaa11a486383ff08da432c03e820d20ea081c84c806500c2080407d802300523a3c74894630c5a07fc18f812f101e521c4438f7d084e12f40674345821642dc10a90d1041a41d4103909904023a3c748834528c618b4332430f80560c3aaf9c549218d4ac60b693de868b00ac08590b7042a4344187d5df218e15247dc410b82163ee4b178345040200acaef90c70a8a58d2085d62f25620b6c1a2820100523a3c748810b061e57cc39790990c5a07fab1ad605219958be1a2820106f64344958820f20ea0c2c7dc816f28b7150c86652b1868a0dd226ec62f03fd1026a2d81b0868b137483a8203041e426486884092192137483a820f21a20c7c09a8fff00ca018410080fb00560d14237962b0a9a04bc4078417110e431c1ff92b108550d1686684dd20ea083c86883452c6a00acaef54ed8a863ee21a2c4dd20ea080c84c8345041e43440158e8f1d2253b4187963889bb00acb1783450ed2426410490d12c56433426e830b2c733ee42a29637abbe431ab1ad0c70a8a3ee40b395f6ac5f3a44747962f05fa1372b19c5451f7158be18f81351ffe018410080fb0052042c7dc812b10162004b1781dcac63119c2cd562f85d2047ab15c16f218b11bc2cd44dd840200a40ee413584023a3c74884dd026a42dc1a183472c5504d626e8135040e083484c91cd20e9137626e90c4ac5b007400b8465251913760828fb90056085486895df218e13740b1962e89bb0854868802b2bbe431c0828fb909ba58baa0ac883085615340a144dd8056085486895df218e11bc2cd854d09ba4316b1690b689bb04147dc806500c2080407d8029040e083410a909920ea43440ff862f0c3e43241ff91cd08560ba48d38884826b0804082962d062600a40ed82450056505486895df218e42dc10390991f7204d41a590c509ba0f9c81e44dd840e426420490c904021374237962f8a8a433226ec01d002e021433493df01d203dc36d8f3f1efa432c26184dcac5b58b41008e8f1d2258bc1a187672c574264b15820320e958be0b0820106f55826b048f7ca82b08041048215213242dc1a19414ac5b0804014962d21a2082410a90992b0642dab16c1051f720804332846f08d2)))) (q (q (ReplayFast.packedGroup 6 0x5732058c0d9016156261019588857f1ac415f55a986b656a2a23c0d3288d52661049498a6731d3c99c41bb8c1606ea3f1c60b0fc559ee078967aaceb058cb3a5669844659a2b2dc4632cb559462369650a91f11b4a4744d788c6135ab46c3c528d547261dc91c8a5e308a497844dd843a1372a00c203280152ce34c94b2ab2f1a04acb548b82ce522a487c6c3121d516622f9458a7eb1d9c9fa53ff843e4ffa81fc0d9207d5076072941ca64b1d5499248f98eaa23e2477c14911dd23ae3aa88ea91bb1b2446e48d3844a234a188c0450621474e22e91d2a9ff119caa0484b8ebe212a9aac45d26a94bee22f92faa3a311748e851bb807e46ea8eec3d329fe477246dc60711b64852b45c3d729b9593616d964cad1347fc936817f07355a1e1b1876ea5a71ce496953c985724f22b42c3c70f7a1e4ab41c3c70f255a068c88388a79b0f0c9e6543b8cd619c4a1d567f8ece18e293dc22524f559f63698636acf7087c13182c2acf311b437a9677844e19a2b3ac573028159ce4788859066159c622b80e50fa559be235859aacdb1acc3ca566b88be1354221566988d21992b33c6d92885599636c931aacc7011c0a787deacc30824309965f836e0742b2ec427001a031ab2dc62f087d596607684db2635595e36c84eeacab1ac437e56538d161a4c27a534da69a197a412c83510495946254841a84f703cc13d5197844e465a052c0a7014a1a52315c4932c45135e31584d7087d593e2559622ac9b0b64017564b8d9611fc3578694a51b057c94656458ec24aea9bcc78526f1590e1d7836725ca4cec99c54c38746530ab1ed337236658ee0c1817f23e94bbe357847f05024bbab19c2ab26ce58868f786e2ac33183c30687290e3e15fc385c45f087d1c265ac8b4b0b7e2d9214fc7810dae1ecc38f8694852f0a7c34582968cfb1c2c384867c99bb319c8b68cdcac0308f41cc55ff8e321e52afcd3db0d6a1c6c3ca51c9a3921d1cafac6850f2912ce8e984b2abcb4ad430e55bb85ba4ca2a4ac0e926355196add93dd0b5d516e29485db0b514d163ad858d2689457e34d94a8a26b1ccca8e4fdba26a3f6a8aacf9522be130c8aa53078d8e18ca452c4250c7e22928dcc45107fe1304aff50cda38e56ec39750cbabde1304afa50c982c20cfc09e4fff8fc222a645485949f7313b4906962323721b442784f3f882a588c20184ea89cb4a4cb0b427b89560302001c0031ffe041413d8fb884bb1f7c3fb80c48217033c25e94948007000c03f808304ba1534085814f09c9042e12e80030106153403f810b09cb166c866430f887a57942204217822a5192085c25d0a9a011c0018083021603ec01585550aa64324867843d09ca110418784d52196115c79f90250226041c7dc80350fc2203c0958217063e086c11082290c6a1c4c18d8374a16f127c81ec0892c31085e85b825d0aa6433c2aa90c90056000c041854d087a135486584570216011c1878f3f204a041c7dc80350fc2203c09480fb02564c1c10b821d20ea0c4c8688f7d85e21dac57d4f3f84ba154c8678555219200ac00180830a9a10f426a90cb08ae56d47be84bd061e011c094810b01f6507c3fb880d0fbe04ac01b90750442085c983425dac0243340a795f904ba40f4a2d8fb9020e066c8128f3f011620642d085eb219d516eb00945aac33034c057560184ba40f42f895f8a65b4cb440855f984ba40f48659601029e57e4866560184f63ee412e96432079514e1ff9614a73f1304b0a50c78b42171a13dc003010600acb19425d808e042c015814b04ba40940838fb9006a431c86580e304f6514a863c25d204a041c7dc800300f6020c07d8023005655544059293273e15248638415092612ac79f80db015e0224b1d539f8296202440e880f110e4e7c7be80d525514e7e0a584d921924e7c86384492c014e7e0018083005610542558f3f01b606c212ec14b01f655544078887273e3df4b0c90cb04ba017cb1084bd09b6136486790c9084e0034a2b5621800601ecb105635836e0792b10c023019d580626d9601219d586607d80e32c25583e01c84510fc14e7e06a825d81f6584a001d39f207a097400190cd02d25864b078f7d020a3ffc07d946321330354b094003ac324e7c81e960f1efa09740828fff020e409400190c901aa052c07d802b0362584c40e854d0fe610f425e941e80074e7c81e960f1efa035400190cb04ba04147ff814b008e042c07d95cd089a203c3f095af0066431c79f80f3213158669cf903d2c1e3df406a8003219609740828fff0296011c08580fb08be11ac23290c9219a431cae695af101d583e00190cb04ba03b484c90c72c1215048665609803a005c0b4948788d6021284cc0032196097423281212be1000e9cf903d04ba04147ff810b01f600ac071827b2c123cfc84c8039218e000c0739487219a584c2a69634a90f007400b81692c1d000e84c80032c424344015825d04f64e7c81e80e3020a3ffc0a58107204a03ec0148f7d2c324324aee84c30fee21dc4068429290e04aab0cd0990072431c015845d082a426401c90c708ba03ec12e81051ffe4e7c81e802b04f6038c0a58493104e5864b09563788c2021284cc10b04ba04147ff939f207a00ac13d9098ac5f10a425e9442abbb0244aee56218056097413d939f207a038c0828fff0296011c08580fb2c5e) (q (ReplayFast.packedGroup 6 0x2fe45fd8bad0e821a6432496cf12064ad446194b30dc2102c20886bf17962f5c6ccc6b3249d000e00183bf030e36643a3966d269635ec2d98d18a69748045b7907524bf1d04682841129664ad448196cf21aa323a900cd7d0b66346a83ac5b3167540966b785b31a1936666cc940f204a31546c38d7b075a0734302877b0a3e435464d93af29a540966cc90251b322dbc83a8649170141d615590d1299a41d40e68afe9b332fac6cc87472cda16cc5e54d9997de1d045cc90d51b31000e1df934b00062b9c812c3ad15fd36665f7860524be2fea001c3bf2936077c573800318aa361c6cc81cd06ce41ec86a83748007526c1558003204a41d49a78c4918b2270c4e286492402434462085a10b66433c61185ed0bd21acc8ff84b1034e570ca14c4690cd14d3e0e68b6ea4bf2eb492f8753058e5bda9a5c2d70e8e4cceafa839aa4bf2fbc5fc8bfb2d9e2eb2428c3672d9e0b1c47e885105ed43561ea95ba9f77019c44d84fa9d672e041b38afe97573eec2a190d495731d442c6877088735c2c62c835d193d07ce5d581f30f7e5c020f9cbab079607cc11b83950e362e0c1ccc6b50f2907ce5d5970107964724add823d06ea0e645be8b812e1607cc32f8c3f2e1a17cc0c7910f0a863f2a0f9c3cb239256ec5c08ab926521c6cb36823d07320b943968723058a54ac3698eb3030610e40f986330c72165c9a54eb397025c2c1ba940f07962d6475985f31d6e0a74a1881ad189f05a40934c3f8c925c3a55cd25f157110e60298439005d2f7e2cd857d269d2eae1df971907760f2c5d582dd0ec60edc9f393bf0bae1754b708bdf1b06364c6c78bf5189e356c324875129692eae1e583b7047a2dfc5728b7b16da1cdc3028649175616f42eb85d50ba24ccca14839d296a5bcc16296f7187d2eae57282ab16fe1cdc1e5884b277e2dd43a5876129ea5b645d5571da3760a64150821f2dd95c6e31e8d96ae330efc3e257178d3218f4a7a88e5279d5c5627b84baaccb0a64b328296ae27058c09f549d83fa527275bc6611d6e166ab88c22705854f863b393e0a4bf497c4ce56bfad7e16a2b87c6411b09497e54d89c32d2e27a275bc07d24bd07ce36986390c6616140f98669010204f2759c51d0ea216343b88eb71d66509ab86d0f307c6413ab85c36706c630226b1c0f90585243648686930b5934fe6be8d3f0b7e358ab84c29924b60a82b83d1cb0b115c16020823d0f0a1a54201841524da4a060289280ae031f14b809228ae075374345916aae031f141e585bd0bae17542e895bb047a2dfc9998398a6831d3c35d86410c4e4d043b756ff8ba248d2b7ec69f04a95bee25d84b7008247fa865c49f21952f7e8b881e317bd5be68fd94e32d0d5bdeb7a88fca66750a439b817316260d8c5a48b5716c611e42c68525266616925efcb7b0d762dfc39b86410e9e189c46688cf11ce240c8fd876d0b1a2f7ab7ac77b0a3e23c2b79d6870ede301e1b38c0697571aec64e8bab190e1cdc320869f0b1a1b84b78d4e30ed95bbe1bd8318addb03ac16153458e6e4d12a91c3d12a454f5632487350d3252b452a82a3123e4f5413956eb84525ba62318668adcf1ac437f54bb8e2652ea9b9d6cd046a4dcab72d2b51186186412586e0adc70b540ea9270adc307f4b4f835906a200acb6fc161027d5b760fe876728e20d4431d835b0edd5b6e082813eadb3538cb6753158baa4c52b6bc6cd05721ac437d82730c76071cb6856d58eb245cc8c891e70cea4982938c23b03ee07128dbd47122da118c93891b70b5d5b4e972890b232245cc39d86a126a60e34386867523cd5b46350873b0c315b3e3249686a8571d34399887110de1f548b9942b0f115ae63588511017e237c25b81d523fd51beb66823505b207540e283db050607b4a3796b90b521c64a0c56cdad922a3c2d585ad0a625b2e247802ead9314bc24685a8ad8f120c05f86b709715a1e3a99686ad8b00fc03a803d00e60dec18956c3847a0b5c0fc96c183aa0712b5fc7290d295af616b9336a627144405f948d09764c4c46f51998a264662b5dc48d091e2a3c0178123034d5ae6b5c872d0b515ae62d685a90e3214bc18a81d5151d5adea56874d07d65ac2b5ac6cb0b9e13c2b59c6b1046e09cab58c6492d5f504452a54ad8d7a1a6452a864929595ab61d081cd297a557496956ab87421a64b5387d929795aa635e83ad0556573ab53c1cd045a5382931c6d328e207f431d9262ad4b0e943c4890b23220f3c3ac92610cea4782b51d1e12d03242c33a9680ad4308cc3588694ad3f45b4a38969d88c610f2a17c503285d5a6e3a186492d2553ce29494f2a86f1adca94943704ed5a662e889098f261a0c48454e5a9ca1b82b4bc6a50e861924b4994b1279d5a56a018a54a3c347848f352a18a2a4a82a5ec2c9074e52f240dc7cf103605e2b49c3610ea61dba121c7850485236e3bc88daad2311ac04f50cb81be432a059c2030165579e0b395e6a7471d349d1546788be519aa5ac743296930560ac8c14a61b014c98651dd8eb24772b19c69b2c651e7e1d1879ea133040c84c56138206584a89ac74d226919ee0a581b0870f19ec1c3568f84525222a1ec6732879338e3c38ce2aa471af4a9156858d5a5a12946c04f251957e61e395f8ab97054cae555dd81b25772ae4c0dd2b91578606c95e0abb31154aec55cd829e) (ReplayFast.packedGroup 6 0x1b7a87dc6bf0c921a6420884f92966239647286de9d7308cc912453d916214f458a485187464adca5e453da1f63ae4458873700065a5cb7b8b9917de0e84afa853d10a15a5e5de8c172d2e336287dceb911621b6c3e280030e8e0f14b3690fb2dee2f2cb1f8beea1f759b4659963f19b13ae645886db0f8a000cb7997192e163ae460483a1078e08cc1ba93810d6a1dfc36d8c930c9243cc32f86d30d2a43eca1788df090a47341ee9708a1f7324c63a94cb082243aa75cc8b10db61f141e396f32e320dd4458970b0db61f1411983cd05961df435a90fb038e237c1398eb921d20e84624963f18453ae615a82330ea64e0435a877f0db61cdc141828b0d2a5ba42018c3f0cbe5a1c75c910511fa14ec47850fb8ea61df439b8fc918920e8496990fb10ae14d44828770ae3322c4b80c6db28da1f12b74c6b50f2a1c4c31a96e90c715bce00188b116515b063ad929aa9b3078c1ad8350a17b02fc7e39700a097181c3a796f485b30b64b604fc18d9e1d7c31a48b18f821efc0018fc111620f245938b7b16fe2bf4572923320961df416487370d3e08b48b585e50bae17542e88b4916ae2d8c35f851d0ea2163423c8ed329b142e6083812691631efc5bf82450f821efc5938b7b217a2bf416483a1046642e458983cd2e4605ccb798867071222c428d851f16c617442d556f3879a0e84b8c83f305620b2439b972091630f341d0971907e60ac4b91875305921df439b8679070e1c44a69885911fa215c45850b98dae45ac1ed85d70baa5bcc85c572387420b2439b83cd2e324e641f9886705625c86429885b117a4b4c458c2f7023a4a22457c77d115e22c494d886b2e3f19e41c857198ea60e8416483670efa21cc43894e9230619e493054e98e6e53a2963c5450ee94a263a9968725124b1ab82c46708295bce0fe969f004e5c227e0c7bf00063f045bf87c10f7e5bcc3e087bf20972c9c8258b129f831efc5bf873704661f043df83c116f65bcc5898fc10ea65c1446f81c71f922db2b86c5d12d995c1659c963f16d93f1e1e081b3024a46ca603cc071f8d5c0635b868b28fa54a46ae81d7233157562eb95d4ad8308d4b60510388fe440ab7bc2ab2985412e82594c315c95bce1ed876305aa45ac2eb85d52dc242e2b72c23b03f20712b6cc03f007609c2b1fc73708225b3cb00d4b1296545ae36b83db22d557d6302877d059657d224bc4970dc552de2e89526a75b1d449d653e58a1e105a9d3c50308fe12da9bac02b031948ce593922d87462b928d4d3690bea46ca8bdc4112bb5443e35791a8a2031d9495c50fb9d4e534a64ec0f10181000e00187c30f822e0a5d5c6ab11a907ce0ea8278800707cc5d58002980f150c2a4910097572eac1ec920117560f6475b86d70f7e0dd46038ead07764f6c8bd922905ca061c2f28c9d21f6049c2a0808121ee5c1435b910ea4030b749ed4fc79f8615047e351b3817e06b2887cb630b662ce285ccb7b16fe2d5c5a4934516e93f065bf836316253ade1da9374993b443c7e04bab8f7e412c3df8c9d07b208f436b93b91756198492a8eb7180e0b743b1916b06a617549ee4eb782fe0f6411e93b90cc2049c92a86d71f82443c3dd87611d6e42e2887c5e52173150c87d4bab87b208f49dc86d70f7e42e486a916b032e17945d550b986ea301c85c510d8d7e48ca64ec7bf07b248b49f38fb7274e17941728375180e43ec85c86610a86049c7e04c578c821b82603cc0718ae0d7464e4c0786c6301a881c50309e142f657e836716fd412e5bd82ab15c941263248d92895f1c842d844a7894e12bc34a4fb787b24f92001c00317062df4a368fb69f931a64a5b4fb78d6a0ef411b940f21aa0dd421c87952bf21c4c38c871b0736061c0bf8fb7024e0654040807f02d209e413b8669239a56ac1458635005a57047e4942f097610fc2f4857f0e12440c2a0910c9f93480461f910f0a8244127dbc237077a1ad43ca871b073605fc0c387190e2643547db942f017e06b42f985ed036604f42c187091f92150c8864fb7846e0ef435a87950e360e6c0bf81872bf235749c08fb705160a0c8d982a3204a480434c8649208e162c2f98775035a240cb3d92b511860714a5986e108221afc519848b19e9411e8238fcb1f8e532c2a08fc2a08f15242a1910f299644027dbc3bd046e1ad43ca871b0736061cb0092f3209617bc7db83ef1f4a41242a486dd208e532c8274fb79f6e409490085490c9242eca6590c0a09742f41f78fa50a86412a85ed0bd0a863edab00cfbf204a48042a4864921d6532c87955f58ea6509cb6755db8d321924a5995bb91ca1b82001c00317054ebe33f934b8d1212c2201c4030831000eadd800316f9497e112837a8007000c1df925f0e8e59b40c3934aa4bf0a8c86a93af047a1e140c3925f0d6659b438b871b26520a2c34a848108fe4ca414190d508721984929940f0d3e08f40bf81272bb657d41d68c59181230bc32496cf0d7e5b9448155f59f7e15242a190eb2c7e43baaedc439281e2a6c54f8d8b189235bc64991ff075a1dec28f8753038a3a9c0e394d2a4bf4354812920124be19242d98c7525a2308aaddc003077e435411e86612c020e6c14582890e361c8c39682d705ca59b43ca9253024e10e409e86831202069c0d585f30bda17d40da858309e20b0c38495db220615247e453af97de))) (q (ReplayFast.packedGroup 6 0x3adc5a68af315724ceca394ba58d361cf45d28cab0796212cb789341122222f455c970324535cbc6a24cab8ea61a6c39e934112222454429885b117a1f5c3b894bf0b2648a41cf83f3056232ac9d083b717195bc634d971911fa1f549a053a1830e549a5d2c73d27420f2c4258ba5271e244445e8ab92d9e5bc4b81d4f316a15bc64258d66a74308dc35b82450ea61e0439e938f12222454429885b117a1f5c55c87710b265cb41f982b119564e8424186d72d7d4e8691493bf076a1d84618538f8d364d06b9692c0974b1a6c35d86412e32240c46193a10dc10cd6b918003066a2e94944d2890ba216e46535289a2d62c025d2c69b174a17542e8973911fa1f54b9b823725112e9634d873d2682260c4888915117a1f5c55c9719174a0f2c425916b2e5e320a5d2d4bf174a0f5c425973492f70e7cb818ba112f225ec9c449838e7a16e44c153418d361cf411b9289122222f4b8c934122d65c8463753418d3608dc9448913256a411c39e8911117a5c64b908c9105ba0f5c9ed5289a5820e7c2dc968b18d627244e59388866b5c8cb78833510c7174458e43358ea6000c39e88632512244448a885b117a1f5c55c97192d0e1dc431d858b066a0f2c4258cc1176b1b5c9c74335a97e2ecc5d88bb50ec214a436786350b06078c0948334a5131cf49b385b9175d218e001873d26822ae4b8c96870c76218a655c2c725120bd2431c5b910c6329c4f88ca519565b343b086cf03f218d29a0c73d11fa1f54a3985b910c6329c4f88c0b2d9a0b640f1934103f232aab78d72300065bc43d685d50ba25cac75b97372e77244445e973995722d32b9bc73d26ce16e45e1572b8ea65cdc48888bd157230c41d7972aae6f51ccb98c5b918355bc6b9180032de25cc2b9ad23517c90b361998335059a0124a9a81e6ae631a6c39e85b91306244448a88bd0fae2ae4b8c9731297e2f0c5e09733830e53f2b98c3cb10962ccab97c761277d5cb61cf9228ae570b1c17b4983a5824d9c1cf898113064e245e15729a53206c2b93c14b104d5c8e2da8002ac53022c06d9628974b2e94b90c75f277d5c769f9812a881303fc0a88408907b225c43e841285a7079441e82d2ae3319043a7876ea97f0ec4a5f570387ae5c0ab80c5d510955bce1e5884aade30eec91456eb89065b1c9b485e90a1e5b2420b56d9a3a613aab60c6072d81580641f87d0ab8705ccadd527185be49c2addc4890b9e16b2173c02b005a0b9aad5c23f047600ba458c75d2535000e45880031701523605f936909761204aef52c78d4a185a812d2cd26f65a1a61fc3c1017e52349124c2f879a4e621c6c5cd2d99000e4588003071a2fde3e18b7c85ef1cdc42988bd05ee150c3b84bd78c0e1b0c46a46e58a521cba29ec6c311b10e364588b8280070e34b79853d1162000c37286db0f8a1acc6178aff07420b241b38737204a30fc39b8bf717de493c34c8bd70d7e1b84aed88e710a622f496382f685c30b8401751df8e6e477a617c737078e50bc1198c3f11be071c617836705920e843ba8b6e985f312461786990c321afcadd52d3845a0e8412992e125a534e6b7891fa8dcb000cb79853d1162570c36d87c51a721b92812d5f516dd1b961d082c906ce2cec34e8c3f2b56211447386e10dca19d424f96fd15cd34e61d082c906ce1dfc35a83c70466357461f87752b5634348128a9f11ce1a748d486e10d7e34e2ae1c38d11622bfa8d4c6d90912173cb66823b2d7d2ae639b8ab8800722c436d87c500060aac151838d23522b9aad5c7372db1412e39b904a8eeb1cdcad582f70a861524b008774ab571cdcad551a98d660f1c05f922504e21a4c11a84b92352570c0ee52b78d7e4adab6cc853117a0bdc2a18774ab57215442b92b5120a52cc2a08774a0d31b642448694a08f1044a59400385560e3429e88b100062f2c82385b317d5411e1558b9906ce5c8c5e5904717dd417e0b994fca08f1cdc20890fb29662f5c95a85d912062f843a8876e800722c436d87c50d6a0a8c1e3823304ee02ec05b838d04e647340e387950e361c64389853d187e5b64b79800320be0d548eb90692316033c14d91a50d12197c2d785a90322179482a9046a0d31cdc81286990c32231c42b9069224b0e849695069984616cc620505fa5da1c64ab48221237e106c33480852b5606cc0b78029034e06348c5851920be3f5c2a19124a0bf0e841f78c2320d2126482f438d91621b6c3e2972507195ba620b84baa9cf07f41a8438d916214f4b7997212e021b6c3e283c5071944860b985ac9e8f1d9c0fe835491db1d3ca73438d85aa1d1c36d87950cfe1a147a38315038e30fcb8e83cb0f2a1a5c34187372e320e8c11696e904a63434812884310924644476838d0dca05cc27c85ad0b9e34e27a3c7470db60d6c1b78c3f2dd61b6c32f97190746434416180f901e244847a3849f1a1a5c9c68a56eba8e25bac8b65727a9ea538c99c4c3f8c7651c461f57258d665a325fbc40b17de474ca59916d256a2fdc4819338ae4718ec320947117ed5c864589720a0ab0fac1f89054ae430aac36d87c50e8e51b41e297198e6e59b45e58bef0b66192420890fb17d652cc5eb92b50bb2240c5f091df8ea2477ab85c08100fe19a2b74c69f0c32231c45d884911ce094c33a86e0ad2f211c12a55f58d3e07343248fc90c321c3496752b789f2) (q (ReplayFast.packedGroup 6 0x4d5465d88cf113a22f42a58ab906c60da466e91d50d861094314810103720b4a53bc00304a61f049c7948d0e7a29dca8389112dc25b0445e818727ce53f421c8ab90b7233eab70d4bf2d8316e465954bf830e4eeaa46c253271e1f0400196c1291a52fab60c5110f8252fe2dc94bead7f22f455c5697ad2e244a3e4cbbd133a267c3e49388aa0f4d9c8bc8bca94ef0e7c1d88bbd133a29daa5fccb3146228cc3d4548d8d9a1abc15c948d0df952deb0081e4a7cb1db42a08616a797181c361847911a94efe0f192b8a743181c9e5538fae46094c3e08b64a68308dc15c9224a6630584929529584263a42944c5b90b6a3412129c0030f0e094c3e25263896e46569f284b88cdf0e943bb83cd05961d7433791950f1148a6346872e99831adc05f8cc0a43b140c2fc52018da218ca8eac73d0eee41628dbc5e926d1416628e96c09a8b5a7c8db96c88e1f19e4387838899a712242d64ccb89ee17e2660c2a304e9322e309841298df11647484c6385ae4cc25e0c4590fbd2ea62418a7b8e3216ba53bc99f2711212e22c84fa8f930eec1db8b988f57036427d83358f92224a129c003066a094c42587ab22d60f34587484b90962de2458d26526cd212e42587ab8ba21eaa425c5b522d62c3c118c3a50e7a212c11886712581212e1d2873d06c61d4c16592610462219c96088bd0cde14d43b8425380060cd44258253079a22c42e887a6916345ac58842538e7a0e9434d87891226230c46788b1063e2ea43d685d70baa17442da8a7b14ee352469686bf04a62fa411992631ae6243c31e8d6a84a70e9434d8789122a1f5c48591911226230c423822d05564874b7e94bd04a658cc8fd83f7041a055c06f8bc0975345ac458c73d074a1a6c3c4890b232224445d485d50ba22c441d2873d0eee0b2c93086790b6a352428e88b0975316d439e83a50d361e2448591910b722ea49668ae316c25bac59b4ba9991a31cca9396eb02e623845d44bc186da11648ea4ba58eda14dca59484b80061cf419a83a50d361e2448888bd1226230c4258ba5178245ac2ea85d10b6a322c5a68b5d18bf477c62bc63b28e12f063b183cb2baa244c461869b17812e96425833500060e9439e869b0f12242c8c889150fae244c4238ba518ae16d48b585d115b616e411682ab26fe487462f96fc98af1d8caea873d074a1a6c3c4891311862f06119916b0baa17442da8b3f169a1afc9a2926316b92e961ed884a90c70144029863890970cd400183a50e7a1a6c3c4891110b622f44859191122a1f5c5ce886310952e8e35d8c56973b0d8c3a982cb079a30bc55c83f507e60ccc1589612909716d442585d11611212e42586d70f761d845868b070c82477a431c003066a1eb45d283cb0b6a1cf41d2869b0f1208c458485b90e7a0e9434d87891216464448888bd1226230c467884710c62f045d18b9d1392272c637822d05565b341c48253047607e416281c703892e8ea93817311c22e8a5e0c5b90e7a1a6c3c4890b2322244445e8913256a1924a5991df0a821db43869353071205cc11694b729fa2f0262fc3f706d658a2412c82503a52e961e580030e7a0cd41d2869b0f125c8c1188ba50b725bac5814ba58e7a0e9434d878907962c24118c90b2322244445e885b06c61d4c1658c2f24c22ae43b883330462164c40c4335866a2c8c19a800307b25bfc3d54b9f86c62ae24c1c7610baa4efa4bdc753058e53a23d5c5b516bd0cd600183350f562c92450d29509f51eae4fa87a68f530eec9c447a78b6a2d8219ac0032e460cd41b383630f521e9c3d585d129e65bac8b5873d1736317c9b38911117a477c3248c628f57303c63082d50ec645ac1ed85d70baa32d465e96e1268a332a3d3c7a906c60d9c34d873d0f561e9c48992c126ce25ec1ef83ed0f5a17b42f285d50ba241642c68bd88f4f1ea44c188cf06b60d9c1b187ab174a16f43d687a70bae17545cf82dd06a60d4409481e319565b8439e8be51a8a4d9c28e87510b1a2282655c6bb0c821d3c3134b9fa7da300a3d5c7ab130717449d047ab87b23adc9008c028f531ea41b192888f531a6c3d58983122627d43d448638d7619043a7862523f61db48ef841d0b16218c8b58b9e98ef0edc9c447a991860d8c1ad869b174a1eb43d387a90bae175463b82dd06a608f49f393dd00f2198498d829c98ef31ac5d08c7705564432645c6bb0c8247ec8ef8bd8974b230c5d283d9109645ac6454ba58d7619048fd916b17411eae3d589f58ba20f6491a48638ec2541a3d5c36707b23adcb984335ae46000c39e8335174a1eac43185d129e627d448888bd15725c645d88cc12de648724fac73d26ce2b4a431c73d17664d9c90e8911079622f455c9719197a5c0466547ab974a5bac3d5869b0e7a31848b585d5197a2ae448192b5118632aa3d5c8630e7a1eac55c97192d9e5a1c31d86b70f02334c367875f0c6a0144664848329e6549cb6496bf13ea08d454747ab8d36240c95a88c319564dc439087ab0dae1eea3d5d3710e52120c3c087ab28f532aea1780bf199232d432486170d7e1b7c2059714974b1cf45d28cab0baa17449a085d10baa1eb411b8eb72e761a6c9609473073e5a2c601497ba5824d9c4bd4caba7421cf49c78911117a2ae4b8c972124512e9639e8ba50f5a17542e88cab26832b6cb9d9366a43b4d9c90e94be9957) (ReplayFast.packedGroup 6 0x1e5c3a982cb06fe0c7c2e697850b520f742ec86930d125c240f18363066154c635886cd2a61600e36584eeb00344046ba57ff8d7a1b7a8d5c7830c1a1b4c8d543378092011c19b57b18e8e1e42bcfc73505960d840e694bd074e5ec443356938b1617ea47fc7392d2523ce1e982cb0efa0e4447f979f10ce19cc47955038e6a540abfec8bd2e8d5ef63bf97bc97a72f4cbc78bce984f30a4bc78c26aff706cc24485cf0d9614242ec84eb0afa17dabfcc1e327614d2e357851108de119c9a5951aafb71424bed57f78e6a1a8c30c53cd8d6a4f32bfac36306655fce11986cd05720a62bf8c3dd05315fbe349829aafdb1d4c39996a4afd719044875485836e52140e957e98f1a1ab46224a93806e18745494b9da73205cca7e8b9d17b95f068c197c129f954e60b99538afcf05cc2d556d5873e5b52bf2c43b0b115b5639b83d30ea65b52bf1ca5523ce5f863628c28a76310ec9d857df8d8a170c3d253198b5616b438c9318afbb1b142e287a4afb7173c2fe56a585960f4cb5257d9886a05bc2fd57d78d061a2437d57d5af1e295448e88bd1572355221ac5fb2cde17f2132c765086a15fa12cc25904ca1a52be9c107189d5f463638636af9f196c3b286c7086a18cabe6c5110bf95f2e35e97c98d8a2d12665c76d0dbe162c66557c78172121425b569ba08e52c4b4d57c58eca160abe1c15d02812e9645e87370c0a2e92be0c17327315efea1d91e0af7b1b649d64ba5974a4a6a9dac60d2769537e36994deaf771c4c2c157a9af521e32ba4c7372e915ebe00e97ae895f177424484af2e415ee635886faaf6f049c03f81dcaf6b1cdc20897a0af671c6434185aeaf63214c17a57af80d6049abd6c225237d4efe3b293beaf57412c47e9718a76b14a49da57a98e3216a2bcfc3d3059616a42d785bd02e65e7c3d0578faf1e295246ec71311b95df62de977caf4f16f4a9357a58a3e5bd494d891b10ce49a4bd1c5a107212e9639b864917495e8632494f129652eae3be822d08ea2eaa993c737264d5e7e8c28390af3b1904312579b8d8a1e72920c74d24815e6635e92d4a76f1cdc28e93b6af2f183432f8f20af2b4b2497b52018ece4802aaec2c9045a07341c7955d05f55e4e363876726b95e4632486990e9a1cdc48f891d2f1e4ad445e82eb8c320bac3b7578f8c9218143a687790e6e247c48e92b5117a2e9494d578da32222fabc5c747078a1e3abc4c68b04ed5e1e3588274ad975b24b6585a8a9d745cc8c894eaaf0b061424785b0af0707dcb8457818c7e23e29add3d326b6541229ec6070a795dfe31f93ce8c531b0431456a3859250ecb5194a8aefb24449aec7510b1a147445188bd0aba4d748ef577b8756504abbcc69911a95dde07480ceaeeb1c5c8dd8314aee7061c99b42f7858e1d4c1b382f6aee30f7487f42e185be0b82bb7c0d5036121961e78864adaf08ccb6b545ba8b61a24b7f576da81a171ab95d72b235a5bfabb5c79f10855da635687bd0f195d7e362973e8d571aacbaf576782e605f2bb2c46509d51c3e8c1870f06ed5d8e34985aeaec300fc01e831aaebf1b1423a943eaa1b1b5ca86575da32252f2a86c7612a195b6e0ae96da91b71b0446d575b87724352bacca5525ce411ababc14b2c515d561129390adab0b2cb6a871111f614d412957538d96141437e57038a3e0d8c3a687790e6e5bd4b3988fd03c65c0cb4347118ef21c42b52d43b2d495cb628e972ca3cb1a7c8f2572dae5a5bce3be91832de514be92c852f0b5d5d468b98a54ae9f1d9c95c574d830e4f9aba5c6bd0d364782ba4c649296653a62a0876ca87b0f3c3a6877906ce0b241d0943d29d25d1e43397468e2350f4388929b10d65d1e48e94eaae8b4854825891aa87b19e4a1e57438d9a48baba0d127223a15147ec573f8d520ec48f0573d88d25502b50c6cd2d415cee38c8588ae6f02fc0d457358c0e11e429e5731a5de4ba2b97c7810dae48bab96c8fd15715cae3b085db0f6d5c8e3c086d723555c862ee923aae3b53a448857158d665c02b81c63b25715c061df8792adff176c91c56f38e1e23c2b78c3cd046156ae1e096be8a5f14bc29895ab0d295bae16b96e1876e4ca2b60c50508fe12d2b5fc2b91d715a261e082d7046e58f446f81d52d115a2e232841a97e303f40a4971c91db1aec32088ec97db2fb431f8bf0abeb06bc0d2548da91a094aa8cc3a31719541e1df90d484ab0d9c12a54c9846e5a2a3bac6490ee95236a1388faa6530f6499454278ea653229e3c77d05961d4ca138252824b0b540928371062d4f163678632a76f1d44a1391dea75b1ad49c093c4a71f119c20d4d39a8e22d7253bc6bb0c821d3c69c4255875a57d2129c753276d04061ec95f88007000c12987c11701000e9c782530f82000c0808a7723aa14443578483096e02aca7983a50e7a1b349d689131222211c45e86af074a2d648ef863b0dfa0a8c573822d0d5209529d6d36725ca2fba8eac511270d46a628e93ac94ef000c12987c11139283611993c72e12510c3e4489d8b722cea0c4d70903ee06223e4c1bd04e9152e28882d38d5e06e624184b682034e3c12987c100061cf4366948d14ee1444357848329e64b6c258810103722ef460b8cc726ce0d9cb5f891083731e0c0c3823d2a31040620587830e7a0ba4a5f87c9141a331c9b391a90a3a16343a889131222))))) (q (q (q (ReplayFast.packedGroup 6 0x3e242ea8c3117b25ab46a1451b83aa08c435687bd073e1e4a1c5c0fd27e10cde1988b6484630f3419b833304621dd41c583370662000c39b88af0a351dd61c5833706660f3419882311afd0e2e198800303aa0f341b1837f063e1ab43c6874706ea5dc219bc331000607541cf83a1074a0e8c19b8c5b15922b345fe86b1071635fc4578b8e871707541e683630e6e0cc43a982cb0efa147c6c686052dea59cc9e388fd03c61634b4393391aca18ec8808d96866f000c1c541d583aa1cdc19880030eea0cdc5cec5d10a370f343a982cb173a460cb7993990a365f9a19bc77506660f3419b823116c51dd618f837f0efa0b2c19b81d50662000c1d287750ba24dac3a9972b17b623f42e8873717a623c428e8b5697a7181c5ea4775874a0cdc3ba8b63074a075419b83630e6e0b2c28f8bd317ba17545ab858d278e18145b64bdd8662000c0ea833717ab4dac5ba4bd38e6e5eaa3bac3a5066e2dea1c8c69d221907563ba859d066e1f141c883cd06c61cdc198875305965bc46cd8d412dee2ff445781d517222e74be08d6483ab0e7c1d081d518b522be1e6873706620dfc18f85cd07ba3594777851d0b1a4f1a0eacacd15925b3411a81d511be347487d8d8c8eeb0cdc19887752de235fa3bac337066215662da8b82866f0cdc1e683630e6e0cc4165831f000622bc2ac87750ba24c64a9c8b9c8eeb0cdc3ba4b9d86c621c447e83f504a606bcb494559873e5a642ac48af8662000c1c883cd06c61cdc3a982cb07162e444578b9d23065bcc9cc851b02e653f443a8d571ac2349487d8cfa973b000c1b1873710e223f41fa8253035e162c2fd85cd173922be1b18331066e000c1c5831f1af65bdc5e98beb05d20dd41e390f487170e7c1d083a30f261e4435a874717310cde1b18331063e0cdc199c3310006147c1e683630e6e1d4c165877d17225bcc42c887111fa0ccc1fa83f304a606bc070858b2c2622bc1c588670bf64a6c2de86770b490cde001839f066d0e461c88bd517ba12242e7833100060f341b1873705965bc42ec95bb0b5205cc28d87212e42359455c8bf58b1a23f49e391832e3d2f765ea8391079a08c419880030e6e35fc2ef94d51a9635d428e858d0c0e4f1a5eac5b50662000c1c883cd0e6e1d4c1658bd50bbe175ca6a8bdb11fa460cb7a86792f463c6a5edc3630e6e2ae4b438d5f0c82356a5eac5b506620e446cd96f717fa50bc2d98d1c97a72fac9e68c4087230f341b1873706621d4c16580030722173c244918b1212495cbd4851b0e420e7c33f96f3299e2e4447e8b9d9aae5b3c6b04b918e6e5cb21c8c3910eeb0cc4001831f06c615641cf83cd05960f1c1e28b912dee2f8c3ba8b8c972335a45f3979f187515663c987910d6a1d1c1ba90f5074254621c8c51f0662000c1e683630e6e1d4c165831f066e0e7cb79887111fa0fd455c8253035e162c2fd86010b66175c2e9850319f50cde8f887930f221ad43a3837521ea16cc1d083a317110cc6b6a83312faa1cdc1e98753066e479c339867505961df4bd2839107a60cdc52a943d18762e44198946d0ab12e4619896d52faa1cdc1c8833107a61d4c19b91e70d8a29541658d2b287a147cbf18711074651b45e948f38eca5f922acc36307220f4c19b921524d229543a982cb1ae235a45f38735259a0e8c81288670e2218ec42d93d3066615646a34391866e49a42de83d30ea6479c33a8737072212244794391a87a1cdc198833724d216f41e9875323ce1b1433a96d50596242447987c3184e1a0ca35433187220cc439b83d30ea60cdc8f386c50d7219cc90a926914aa0b2c3be836317222f545ce8b630a3e1704388967307464ff40f193b117e92f561e982cb0efa35e46c7851f0b8259ccbfc8d5e973b0b2c1e9833714aa49a490a875323ce19cc36283311722142435c866b2daa1ac439b875304660ae41399655038e18ecb43890311fa4ad4b7a86191ad92e4669792791a7634f43b2970286630e44a1e83630e6e0cdc93485bd07a61d4c8f386c50cea485452a96d5059623cc34184891a7634f46168b9117aa4b341d1902510ce1c4431d885b0a3a0cc49df8d229723292c5268b8f85724dca479d12111e519b6a5897f6866f247442d83d305961d4c1b1833103c6246c8c192cd0cda0cdc45e8737287a5a1c31d8b9d0e261d1c5c797ed0c7e4ae45c84b9d866e5b5448e88bd0e6e246c8c192cd0cda1d4c165966d0f221f0c5ce8bdb0c0a5b3cb7a8be697b72f142d98be2973b0cdc48e88bd2daa1e5434187910f860d8c55c87371236460c966866d12421f5c42d83d324ae2e745ed96b717b95fb65c996cf171d5f5635687c30f255eee2e685292f761e52336c33728da0cdc35a96d50cda1cc43ca4a9387420bd2336c91d07a60b2c3a98363117a094c18f83750f2e1df41bf83dd1d5614d494d4337866e0e461d297ec866f247445e82cb2faa0cdc1b18ab912361d4c39b96f50c0a355219bd7d505961d4c1e9891d10b60cdc48d9183117a247c95a854d06c60ccc39b96f504a619e433686090c16164c1c8817702ea04b440587cb00722a4abead8011236460c48e885b07a61d4c1658363259a0cc40f183d30f2e0b2c1bf831f07ba2b94bf997d516f5600648e88bd10b60f4c3a982cb300a0d8c19881e30e6e5a1c31d8d6d2d9e4ce4c008d78b00b14a448e885b07a6) (q (ReplayFast.packedGroup 6 0x29a43a687310e361c4c43a85bd0cd6244448588bd26ba45cc3ce87a10d8a0f2cb6e8c810ba65712335ca69292621d42da89190da61c4c2dc866b19523324a7985cf197e584465b466ba92629a43a6866a90eb2464534874d292653dca9c8b1f0cd70f3c1d292c10cd6479c58f891914d253dc48d874d0e361cc448e88bd10ea5b72a9cd4710c761b4c3a687310e36244448588bd22e65b748ef83cb23ce1b14a9c5611a3e617149ae891c94d324645b78a6900064daaaedc463044619a2534c71312322dbc367886329261cc42de85d50ba2576c2dc85b519fa350c6648a6926ba24449b38be30d6e5a22aedcb6f0ba217542de89190d9e524c38985b90b6a33f46a1858d26ba2444bbd8be31f8e0f045ef8003074a449aae2ccb703aa31e2640ccbf03aa3202a9cc7190e2653dc5a78b41087623cc1a58638a9cf094c58554818e361c4ca7353e1a7c218c48b6546fa17a5a229ecc04b009218a29a1c3eb0dc1470638d8719076e061c1cd86930b61445e05f86b71a55355e36494ce943b1c6438985d11aae533a48cc919143a445c00188f6a22f24645b74bc58d5e487250eca1d12322f149f6946e978b246438986d700061ed250ec91929261c4c50e8bc528de1b5c00194cf222e07542da8cc8a22f16d46444bc587b62dba50ec3d9297e16d46b74919a9261cc488b83cb12320f54a5f85b50e9a359c64486c1242a5cfc1b1891d17c622f4b8c85b91ad256ac67e491987962d9c360921512362c7c43ac7d52306524c2da949307960e94a49977b0b721d34398871923c2246434b869b02e621d4a408cfd143a28645e28d090b5616bcb7183c10d9a0ae48e096ba90eb21d45f195ab1ad1445e9a1911727da2c7a88bd5392b8a524c48d87d52ef616e43cb874727b233f45f183c12b561f141d29116a7b3524c48d87d523061c64aed93d910e9576ea4985b9166157163a68719242a479c3d08d670d8a16f497f8d32aa7316d4a4955198d522b729a1d3ed268553de58f81d516154d0e1e78b1e91f31d3c9a188f8a9b71b142e1879ca9635fecbed53d982e64f62a49c74716d9521648f891d256a22f49e754278d321924a1354819952075463654118e9a5044920546f9926075466c546b8db61f12a13c6e12bb6239c2a088bd2a054ff63cb80029b13190431e8d88a7e35e4492053cf8e9a5d229e6c4610881177624485dd0b514f1e07a82c2a78b144425d53bf88da58429dec3670e721dba9dac74d0f394eb6356878ca6bf1d64a7b528784064a1a94cc80d1076520287fc0d50cf64a64ad64d7fa67218fc9af4d0d87d243fa4bdc0f105850be64bd82f903aa0efc5944be197c253cc5f5497b80060be41cf831f06ea0d8c0ea8b830eee3af46868d7f182e331c4bd891122f232cc2da94f319a135fe1b18ebd0eee0e7c39b83bb1afe25ec488936717c216d4b998bea9aff30dcb9993ac9a1b1ddc39b83630b1a147455c948d11fa305c3ea83bb26ce2e6217ccd0d00061cdc18f837506c6075476090f51d7a4ed416383af075a339c5648acd17fa08dc3d48d7f0a3e5234a13884f0b66347446f81c70a860be29dacd0d18b627144e181d5182e4e249d6c5b51881343657f8d0d063e0dd4001836303aa4eb43c986850d5a2404670969b19b14eb600185b31a962fac1d690f49a1b1cdc0ea8753276a000c9d68cb3146228cc68693891a9618146828bcb0ef6147c381c3ad0e0532ee9c28cbaa76b4eb461153b188fe141425853ad800647c2922c5050d9649129bec23d26f94e662038490984f1abc6135261874a4982458c8b125994dce292866ea67b1ccc12988fd24c3460c3ea92610ce21e22967c58b04a549a61019484a4871a94bbf52398e565dd290fc77b2e6948763c297429917115464550698f0641a2887c783221d46b628496b4a2431d5cbee510d8f064ed2880c741277918a63aa8628a0971abcb6050258efe4eb27c4c741248535b635293ce971f1efc6b64901877e061c1cd871b171e240278dc04929253c5639a933c821708240854eef806e5712336c63f0cda4ce26cdc6a5279e07349674d758d4a18fc9e794b1267135b62e88d610f1a5ea43898689299d35862e8867f0d06357ea6787210b51356e2ea92389aaf1a242d44d4b8d6a5a0a6a3c75f278934ae28884b7097651f424095df2a3530d6366951a9863120c35997a8984f144437f4bf58baa1d843db4bdd89ee12da5edc5112f9a17dc9a5929097b32bcc2d98aec97ab17449b847b78f6646b43db4bd38a0617f2532c08114c92e761e297b08ac3012c0238560972315047f247d98fb20e225c7c6830f29299603c8518915f024440c47d191661f423bac7c10ee9146e5ba864116f50cce2e9921c846305241c541d5915e0ccc165875306c60f345c881d504620cc400187750a361cdc5328b9d1a95299619996f0915f0cc400181d504621b244578b8f299e1c842e8921f0eea146c1e683630e6e0b2c2d5817314ca2ae428e8bf494cb0e941d0839f27fa299c532946f18692e3e1d281d504620cc400187750a361cdc6a5851d0b1a4f1c3028d6c915f0e940ea82310662000c3ba851b06c61cdc165851f16ae2ae42c688fd278e412c75e8f1516ea05bc9a8859a8eeb1754a6d451b8462075439b87bd0a362e7428d833305961d4c1b183cd1722075411887bd0d5a5e2c3c696850e26) (ReplayFast.packedGroup 6 0x16f43a387310e321c4c47c858b0b6a2d244b58b3916ae1b6488181390afe032c2188084a35b0e941e791e0a25b5a54a8150ab8c7e53ba47cc63f11f13d1e1e895792d0d3406350874d0d7a192465292e5284e0f84b5b4ca58d7a1d3448989111216230c45e91730dc21dbc1f28a5498ef0f44baf4c6b9206332a53aca752429318ea059215083a24742bf88bd26b12f0e36c87190e26218ca82843b27a6488c2cb85990c72524c10e80172be219a49508bb1819613b25d0c8c3268529c610696d094d70e9465a49d3a5ce4c9a466c74d2a6922962c6851d11490e36466838d0e8e2c9c53585b313a529ae335827d14d623343a38b7b119a1d1c59c8a71174209f428f88cd0e9a1d1c5e18b4908f22ec25e1c7170e2a31da5d8d4db1236480c2d2817327752e86466838d0e8e2c9a538c8cd071a1d1c4e98b2694d7521492049d3919a1d1c5cd8b62919b0e3413e874d0f2e19ac398871b0e321a842da8a6b1a4616e4855891f123a246ca4292b5117a1f549f292e526ce18ec1cf96c518c6274c9d1858d0a8223349bb8ba114e2186c335873126262b6a538c61b14e12e8638c8ba10c3634025d0c27d0e9a1c6c5cd8cff1786285c67b86c70d6258f40c191ad2732537a5cdc7190c35233633587310e263d1c59083dd119a1b1c5d88633194a474c2e6912c93a719ac3988b0f13a631749898b9a93a71c6cb62871926ee186c0bf8ba118d6274c11b96b898c70f2c1e883df18c62ae458350ab8f420f2c1e893ed1601348e350874d1a45318e5f293ed16392f96a7994fd030e2c5a535c38d0e32318c5358be504fa19ac350874d0e62348e31f8d2324b92f9630d8b2094d7318c13e874d0b6a19ac350838d0e6242ac3d085b9123e247448d92b5117a1f549f292e50c7e0e7c5908a6d14d633fc43a936717c942ae63185b507962d7492e8a75a40a2472538ca7114ea21d45f34f47994e33349898bb298c7318c2da838d14d22c72631c27d0cd61a841c6874d0e6229a4a38863b18c61e84691c91f123a4ad4661c8bd27c9318e3a687310e361c641e596dd231623ec58c91732f352ec6a7984830a224da45d848cd995a53cc661461b830e5d8c631438d84fa1d34335838d26de09f41988747162609f43a687471a46228c466916d083a4d2445d866b28e218ec8e981fd0c3e22f419882e90e621c6c3b7876d06b60da47a38b570af2150430d92c7215607aca269400919b48b413e87190e8e348c45e87310e9a19ac31f876d0b162334bc09339040e1b04312841d23be4f641e787a11236480c198871325722d5c2bf85d312d22d8c5a4851f2e8a11e421185a505a20b3c0bb94b6a57310743a38b570e321c4ca5c522d8e8e2dd2902c8bd119a09f4335871b0e265e04a6c9338a35b174c6404d23879e24749f14c7d891246b21c6c3a50e8e48b413e866b0e8e1cc41d2838d079e5adc5bd4a4b8e8e2ce21c6c39f2d7e0f3c13e93e3123e4ad448e83a5066219ac3a387190e262ce42d993271f1248145b1863b231634bc63e8d3b149a292c36392b926ba07ec1c68d22a40b247c95a9101038e1a8c358839f0ef21814362847511aa08ac9025535874a4dbe972890b22e64dba2b1c58f0852158aa12c74d2482500ca8153f5aa6a07aa9dcc74d26df0f3c3d052cf87a2235a68dc3cf0ab931de11e964a84fb4ee413e4aa791e610ec9b793f50276122a33ac5c3168d09f65b0827d297e2c9213ec27d154d15763d187a10cea509213ed2cf074a19ac38c827d079e5b4c9728173121645cc2d585bd0b9e173491b92211a4109f62ae86cd2a721c5c389800318ee346c35785110906546c613910f0962089c13e91d308d2571631c8664aa73157436492cf0e261f04a6787a69aaf1f046ab54f78a221802a73c6650e014fce07e814927e5524e38c87132e0e15fa2aed3b90aba2d82671c63d16e515762ae85bd0e32338c2d44d27879e5b4a671c483166e31de2dc92ce8abb1574553d3b916c115766938b79259e15742dc8b5529e62cda2aec6bd0cd61a6439887572a3a16e42ae8a27145631dc1d28cae8abb1c6433594930e621a6435e87572a3a15742128aa70e260e7c9c28ce2954f2aa45538c77074a2c822aed49323e616e4335891d1146247c95a87310d321af43ab951d0a3a1c4c2ae85410c2e18f45b9839f166e259c4b28c7719c731e46715493968e1c648c554818d7a1e8aa37c0032565349e6938b810e324ee45ea8b60a77316d4967535b8c7a243a967c74716fd349e3a38d2716fd47ae31e91429a8703e428c4d27800616d45c085b9143a340a65fc7592d4919ae3358b6a99131b348874c818e621c649ad4c79a70e5b1c7e3850f0a2601048e98417004242f404289198c72087431948758d6e51ba335d49312321cc438d87170e261b4c431866b047a21d42dc8a69076e5b141cd9389030605fc63c85b526ce2f8a63cc6d32d8616d40178cfd090247aa534c3d521aa0c24a4048758cd629a43a689190e621c6c48888bd10ea0f54b6e4875a92624645348911117a21d463c85b519021cc45a7858d29cd320639887190bb254149678c8898f3524c2da8a690cd6242c8b9823d0e9a31e436291e707964ee263cd4bf1a4d21d64859173122222f4369874d0e621c6c38985bd0b6a4d743ce87a10d8a0f2cb6e887507a231e243ac5d30b9e350a335c9190da6))) (q (ReplayFast.packedGroup 6 0x33a49b38ba5874a2f3443a8cb4918351bc69448a58cd609f4464858d11821cc42dc861b05b21c6438988a517aa2d7464389111749321e367858d0ea222f49ae95030b7a53e45af4ba58e62230413e866b11921a843c4839f05b21c642c6861b0b7222945ea894d12924d9c1d28adb10ea2c725cdcfd30a92446a460c2d911821d1c3898d5716c52306398866b04fa23242c6861b097a0b6418487470e321c4c46090fb174a2e6a460c58d1af231fc2e886cf11812e6e3a38b9b1a2531fe6c7861b1a7931e616c8a4b19fd30fe184800297cb07545834a1d963a075458448c9943a09f446482d906121d1c3898003262a321c90581d51989287616c83090006287413e82d90b6a0c2400188c90e264c5463f920b03aa32f25f0c049250d2e965ea8b6291930c2400188f705b122965cd8b328d730e9499e46278c7e243a30dc751084a1b0c855459388c610fa29ec5990bc10c8635893c885b30c243a38b830cd60c842da92e5073e0c243a3873105b24a245418a81074a44b48bd42d98cd616e419092e506121c6416c861b23590b6638c866b064209f48c582d90b7216d4972853d073e0c24398871329e64d9c1d28cbb270a2ef46638c79268a2c8229ec3090e3234646bd9385074a3382190c2d906122df413e85930ea614f41908cf7122222f48ef86b90d7e189a35cc3210cd61a8467b8913256a09f448888bd23be5b44461890b0eee0c2430286e10dbe0a8c27b85b50d7223641238c3f17c11ae633586a11226230c67b86df09ee1cc495a861708160c8413e8911117a16d48ef830908e612c435b91fb17c1189e18487190b6a189c692918b1a99189e18494f31aee34c49118c8e8b2719ac3508cf70e62244c95a827d1986244229ec7310cd609f448888bd19ee244c95a86a10e9e4f92190c66b0d4233dc3988913256a185c20796d1122222f446188cf0b721ddc16c830904fa34645cd8d150e9e1aec8fc93390eda2e9437086df0642080c2c980e51ddd0b665f285b90cd62f9435086b919ee0c2413e8731173634543a782d9117e23ec9f242d9919209f418486b9173634543a788a50cd62f943508cf70e32350467d85cd119228cc51887770c365b348c59257196633d423986c30a7a189c11681e305b22f2a6a0c90f231633d2452cbe50d720c2494446b9914a1ae42058c628d73229435c86930d161abc67b830904fa19ac3a387310a2253cc25b8d410006359461391df04b6240c5fe92b5258d3506a79859d19ee0c2413e866b0e621c64350861711764ad4488890325ca477c9c29387198e0eac5f048a586123d1c5b246b997ca0c248e087170e2a592c88786b90d8e33dc184827d0cd61d1c398871929e64dc463185bd08162294350861711764ad4488890325ca477c9c283a5198d22966a08d97114a35928e0c5b516c946c624184b0a35b0e94659517b99ce16d4668512d90ea4d9c5f54cf799ee19ac5f2827d0c7e0c2489685b91a2944b667b8b9b0b722f92881c69309613d1e2da8be499ef19ac13e864906122df467b863b06121b1c001951a99ef19ac13e863f06122dda640c7512691318e24186af0a2212c25f2c3090e8e2e0a5cdca4b06122cea525ca4b0b6a19ac52586a10d9e2e6c184827d0e262f943678ca71196000c1d28cf726d65df49604be58006533a5cdc74716722e6c53ac5b5165d186e30d928891971754460c0030f650e368c5861b19450c26184838d0b7a1d1c53a88c123822c9a460ca7504fa0c241c685bd0e9a19ac3a3871906620f3c58988c118c62d2436291e726e2247c59c92b517c9230653a827d06120e3433587470e322dd446088ca98c70e342de871925fe0c2253ac27d06120e342de874d0cd61cc438c86a114ea0cc41e783a5235a485cb6992e50d8a05cc48985b1256a120c2448b2b16862c145f2cc571f1129d6184838d0b7a1c6453a85b90b52120c2448b2a94eb0c241c685bd0e3217149b885b917ca2cb2534c4110e9a1af432494b322f622fc95a91731206479c1f2876e93a71d3489648f993a64852475c63f11d5232e2de88cb0c7e485448f891d256a22f499391df26e22cb2465c5bd16ea16e49b88b3291830e342de827d0cd618fc534430991f216d413e838d11f217042e188cb0b7a19ac3a3871b0e262d244b78b5724462dd431f8a6907960f3c59390d5061247141a881e303e22302534c74d0e621c643898c6291f31d1c5b188f915b629a41e583cf1d6e2c72534c7310cd629a45ae86a11196485c53a83a507aa2c72534c7310cd609f46808b5f0d8e23e456d86a111961d3438b871504660ae4b508a6922da07f4a4e829b163a0f2c27083a523c21b1459f48f98cd61a8413e88cb071a16f43a6873107624d9c48888bd11f20f2cb9f92170d8a2d7459f9471190218ec8ef8b4c91f309f43a68911117a232c398871b240a5b745ae48cb84fa1d3433587470e62232c5848b6307a20d8c1988d01163a2d7c11e88f915b60ed415c86b12d66071c7a391e7123e4ad48809341165d3d1e3a38b630e2a1b043628b5d167e46c45e1c5b9165d23e6335874716c61a8413e838d0b7a1d3439883b126ce5cfc90b89110d8a2d7445e8b3f17865ce2465c747119616d458948cb84fa0e342e085c30b7a19ac3a387310b6a2d245ab8bc316ea18fc7a348c18cd609f4bc088cb11824c9c1c685c10b86) (q (ReplayFast.packedGroup 6 0xa0c17183710d1e1cac38b831529ba36149fd8dd99db61bcc76f4d8597fa361462d4d958e2e0b8c39592051cb61c7c1a883712b3e51040af82bb1d160c5407a831f05724d2486a8d95010a4a846ec8f1da7f62ff41d18ce69bb3111cab98edb1cc63aa473c8dd91da211bc01b820d036e079406c8ed51056056c3e94e8b8e561c5c0cf819d06320f54a374e5ba40a1a1c34687290d02000c37f85f10bd64b5c2d496191e39365656489c325c64b626c6ce8b1cbe09346d94d8599ce4dbc9fc42e386e248141718d532a923612171d2050c22521439587171b1a0c5c1b8868f0d0218446ca934505c5365675d8e9d07d63b6a6c6c371240a18449a083c105c63616a9b8e570d0e1a0437d85f50df9314601f868f0d0209dc0eb80f301092fbe308803f043e4a0c0ed4ac58c1a183c2b88440955f396c3098e7c86e318ec9028a9906e22abc6c5863b158a000caa74ac5955e481431d83712882058c5628bef057a49fa5f7c6870d0211ac00186f8958b0aec9024aafa40a2a7415d860d158a3654902863b06e22abc54e8d8d2b3e51045f786870d02000c37c93592a9a03e40ae948697df183455786870d1a1cac34086112682087c0ed8bef074a58f45904bef80063b7a562c63f17012a7654e9204955f2abc31f8ac2953b18ec54cc6810d0e2a621b8c63b0d02481434383711533000c37d43719b1a000c54c860d158a481431d86810d0e1be41128a9d06e23b7a54ed3411ce2184c77e8a9b88ca55021b8d2050c761a0434386f90e56183438b839f075e31441b8976125412a66902863b0d021a1c00186f9044a0a8c6c6831f0c1a2a6454e8d851b161914323873315363c1c3118e8906860a1471395311bce2fbc9b389150fae0ec41ad8edf2842382407e81490256203c3f080d507f52a6e54f8a9b01f2089438f872b0e4a183438b845f24fe49ecaa9930ca99f2a7c54d86870d1a1cac34083a52c7a3362562cab10c7e2b126cbd63b073536363068d8d1b2e18fc6ce54418e3e1cac1a98283288152e69a480a8a96f555c71f5485843e0ae40ed546f8d1e1a041e482b904e950e627391d0a84f5c6c6c653f9874e398a9b7cd8d039a2ff2643c68d0d02321a92cc6110c1e4962902d20500064dba9f2c6810e2e067c3ca53d98c1a197c9e4d37724094ed67388ebf05e2382278ec7091e394eb630693ab80fa01ec33153998d76544a2c9c60d0c1e164a9b7d7970c1a4dba92cca8f24b14e16aa08efaa6ef1834790936fa6ca192431e8d94a6cb1834b878d8aa6b31cac38b83190c1a3c847388ebf1c120bc462853498e3e1cac144828506a14d1613b819b268756947248e4507d6390a9a0c61104c24cf610f81daa647395caca8e42a45b07345fc47d9845a0b241f883e70fb24bda902d2050006361c306922d1b214bfe1648743045a073497b92e105e94ae634686810c1e119493ec4b70831494608695a0a45b2de4914c63f1e4148262b884eaa40b183432f51f98da210ecb3f51c588da245a628cc59189218fc62851c38d0a1a2c37d51ad88d649f2314d25d23ee18a281ad0351e760934821517b8d524b02896c7130e3235da88dd3ad0a3143ee7c984c722a542ae8b1915b09863e62810c6cb00a6013423f92509fa71d3c9044f478d8a4ed2777c63d1641363e367875f10c53296035806f0b351346365868309a21be25d0c7330d361af43a68ca517420f7c1f094e497433294399869b0d7a1d3452a96af1742247a652c69b0e6632949604d79807e57ea69ecb232e6634f26bbc04f00a61622522ca47148a00ba69ecd3d1646061c5be95bb16a617145a24d658a0612ea063d323018d35363b482df0e5d34f659183d91a7935060c395ba9a7b2c8c2de923488f711ec2d24d318aa215548104d2f893e1314a234d29829e2062692c45f2386146426786949a330cac0f44d15820a4eaa689c0532c6d2ea65d492be99f705849ee4cf7879e52f267ac2c70e8a0d74b394cc78d6a0ef411b93f90f29331642997469987117c2204cbd8f0648a42d84cbb8a3a1d5c38845a78e42169c3d94cb583f659fa659c51f26c9323e3029778990f02e425c467d8cfa5f7a48bc60d0cc91c1e11683ab079e245c64387072871321e8f38705122d31fe34d878898f318e431a84072d3930fe114837885c7088c0ed424185c609041ce4be589022f125eac21b28312f3613e831b062e08849c84ba5849a36aa525c09b005d1b963c186e491930f3c460d43b2f7e5a043c448a584fa00fc01e83188e8f09f403a803f007a01ccb77438d97ca2c6a184d1bb0c72576c31a427d871a16d413e42d98f8248fa13ec27d05b20c243a387130006482c47b8b270cd70754589438d914a230416c87190bba2e9413e88c90b1a1d4433587470e62292c5e686a10b7233b431f876d11fa0e343ea83a50f112f3669d8cf30c7e53c49934a4b85b21d1c52585b916912e9616c871917a90e3613e88c90b1a1d4416c866b0e8e1cc43898d57071a5ed42dc8c7e871b1c641c648c18e8e23045b14a3980065352460c71305b2230436788630c3e229413e88c9061219ac39886a10b7231e4001936b29aa16f451c935d12221e249b3839f1749230645282d906121d1c38988c1179a51bc6974bcd84fa23243a887310b1a19ac31f876d11fa1f5445282d90e261a842dc8789073e30fc9598a391476) (ReplayFast.packedGroup 6 0x1bcc55e8c9a9d8b37dc1f88df4974b1a3c34082790152324c68e8ca1133a18ec633839f25ca244c95a96d1038e2e9413a868d0e5202fc0cc85af25112e9613c80a919263474650899d0c76319c1cf92e512264ad4b6881c70e76183464c89ed05821cac38b8bad17964e646b68c9b18120c640ce8ba49a3b26749c080a904f22eb4633863b0c1a32646498c9f0e9e52d470b4bcb8de62f2a633c279015227a44f686810e2e1e546508d9718ce0e941ee8ec4933b09e430680a91932324c4ce8c758c7e327a4cec2790152324c63a8ca127022eb44ce8d1d1cde073470bc3c5181134769c086112682077c1dc8d1c933b0b0475d8279015227b439587171db626741f59487062931d613c80a919261a8439d8e17073e4b9448992b52da2185c0e38c7504f2324c160872b0e2e54f48c78c0898eb102c13c868d0d0206846e284b9094231d270bc279015227a44f68edb138b0e946cb8c668153000c13c89c5153a02a49a082c10e561c5c75f8e8908720cac18c8d151c4d2a763068611043207fa4e2c279153a385c1ee80a9138a0edc57f4d1d8d1e1a1c306919b2fe1271668e89c51533397c54c87c49cbf1a1c34086fb2791347668e82e92a9202a416083bb06ba397c9a78ae69c3300f4308860f0142041c0174e178d0e1a3c14c89c31dd934761ae82c104f20f7475649c581520f1416089c51d5a02a413c934698b30be462c4bcba75a5c424e2c2790871270e3068611043a07fa054c0a91d8a0b0475489c51796270c96c8d96938709e41608d1d1d5227144e18d969a3b1cac754860d0e2e0c5418b919b29712f2e13c83dc938b013c0288e1681530b040548bcb003a01ac97689c5024e56025e5c0a9133b2f2c9c0899d13862e641d18d97182d26761d683a1133a365c5de4bcb97962b2462d83a11b2e339a5e5c3af17952af635d86e0816f383c71286231c3902a613c860d0e2e0b04395831523361a1c3478611015201bc036804d03b60a6c9c082b9251e2af43e2937681530b043958717062e22943478681299e0e6c05b93591a3a09dca5780a90512000c77840b78e561a3ca67839b04f2183438b82c1062a466c34380b719ce4e041b897f0816f533c38b868107461e54160872b114a1c5ca5791f504f2183418a919b062e1a3c3408bfd016e02a413b82891a2a3ab473d832b1c31533e160872b114a1c5c18b810723ea09e430683152336028413c86870d1e58ec1ee82a0a973345470b54b786ba073472f4e179c2e0cac73c548786e23a721b9c08101060dcaa42c60f2e4a1062740ce811dfd520ea428e4e85830b0413c94832a81506ea0d845b08b23c22a0dd41b1e253a0678686231d01521672086231cad51be2498418a84f15042a48e02a813115422d8ef6a6cb399cad98e7ca68b1834308952ea507150c77b4e699de6184c7344bcb93860ec41d28bca9b2336ec6e085451b49314634087170f290b0600182c11b224d1413c86870d021bec92f816725050b066c8934504f21a1c340816f058205bc34386810bde497c37e42c1a4be1bea139c6810d1e357434380850582595462882729b2318449b2822103b64e049a28d910f8a3c826c8c61126ca08840ed93812a660c1401f860d1b22000ca048edf074a533c31e8ab11b2e2c82a04c60d284d36463068d911b0e18fc5bc5365a8121a0438b87950f8a4d92a04d3650f8a09e41e28374a80f08946b153f99e423bf43098e70a70b52dc72b5365a68a3c8477e8e710c264d946c3522d9b0e48b462a4d978d1e1cac6cb536f8c1a11b4ab653458c1a09e411494070cc948166b6978d297909e613c92050f8628c413c533d88de3612971c6870d021bec37f8f111d1f08a48e24d85844e245a518c6810e2e1e321b8c61126790b8e6dd849f1de909e6001827906e23c8213cc27905c6481430686110452557c33291c508de28c49ff95870e561c5c8ce8600946308a48e286870d0228c268ec03b0d1e1cac923839b26b202dc09191f497971a1c346872b0d02305c4e2963d173128c600186fe84f318441718a311b0a0dbc13c81db060a0c84902427985c628c46c2836f06e21a34340860d04f24b8ca1093450cca471423484b517962ff46738d1d074636dc764849d1da12f2e3468681096a18349ac8e631b6e3b24768849d1796093474795871dbd4d661d283b117794d166e28e6f1db609445fe83a517794b8e171837125c6000c306968f1e414b8e97192eba5725502971c003250509e65188d850d1e1a041e08278a50755147044d8585c60dc434786812a66557cab48d8504f209d41129253284205bc7038f130a8a4e126c2c3c91b0a4fec76d4a318e3e1cac1ea92eb146148c66d58e43049a38fa72dc99f133a58ea6cace2f1c620fc471442e39b2a0b8c0018f109b1b1d3cb214ba5a6861a343478681007a068492c8275174a2ff45f585b724622f2a5d2cf110d1a1a046c68ba51d3a36c437884b71d2e127c9448d1c974b0fc45d28e3e9bb31ca4347872b0d0218443078275034202dc0cc940885c736541b8920505c6376472b86f31cb137666ec83ed1d761bcc75f42e3a40a0ae4171959f0e561c5c72d83c9114a0c640cb8123034252e272dd59f146348149f3963b25b62b242dc8a309b2b0b8c9028e5b0572365493f819327cd49fe395871707923a2e0ce83189b2b481472d8d950572)))) (q (q (ReplayFast.packedGroup 6 0x385c7458ef49c2f032c70d80fd1c2e202c235845f1cbe3bda745c0e501c63a4cbaa8e4c8023526431180110855385e0658e1b101603f438f872b0e4a183438b8e171dee55449868e5fab9a3bca70bc0cb1c36202c4778d530bc63be266cce1b0c1a183c22382731d1e3bec2278ef30882153447742738c1a3362065c0cb04e63a4a708c0d32c4d032e0b081e51cfa012401a86870d1e183430782a3040a0a6c0a1813d0046384470b807d019603a4076843f1c9a3bd477981512ac1385e0f281610d1e1a1c151829b028604f40118e111cfa081402480350c1a397c72681510fb6111c70b4e5f82c20794347868705460a6c09e8023019e050c7088e7d040a012401a871f0ba6397c77b926f02aa13643ed84571de9397e2e986870d1a17c49044e118e3e034407280e1019e3bd472684db09b217c49374cd9abd255ea5f7c60d0db61b7432f8efa84e7058492f81e59cfa012441c80350e3e1a1c3408611063e3364027833f02c22fbc3dd8efd1c223bec650820903d6188c77981e5036e399c01f95330442076c18293810f8a09cc95084611dea1bf477b93ff02aa36ec06f87da9cb7038c0d84e118d0e3bf4347860d2b0e0a625f7cbef02a2055472685e71ded2fbe19f8ee5063e20e401a8611174a2fbc77d8ca1115607940db8e67007e54cc11081db060a3adc7648e111bb6035c0698e5a9c23013c306860f24a238d41c08b210c463bcc273857908892fbe5f78161009e0c7c02488391c2208a4308803f010a47142238ef50fb6037c0728e5b9b764ffc7494ba5840a08247498ba51df52fbe0b0804f0c1a01f472d8203040a08247338e931df62fbc99a4e5b81a201f4024860d0fb6385e65095e91df53846b1a8e6699b30c7c4058cd89aa71534306860f0aa6156c77b93cd1de534761a1831f19b3563c70d48ab809208243ed485d8092011c73e83431c351bce77e86f302ae056c72685f31ded1bce455885d0de6081c024861117960dc49ff82451b7600cc3ed87d3252620ac0f2800b01592f2e0248e672afa06dc997485d90ba0c7c1958d151c351bce30684471dfa1bcc77d957b0bde502242ec35b18ea21741958e1b1bfa399c17881b702a655d4103804911560d8c77e8cd90fa64a1c415824503ce2f2c77d86231de6347423092829a3b18343078441158a15347ff8ef699b318342238ca10de63bea650c4472812113c649cac51de531d6395871726820c5c6a9485d9bfa054caba820703c6012473381b705e2079441c882b105e21749b2836d11562e943e9864f1df5319e77b85f31df92e9630695871df922ae103805f00b62e9473381b718ce3a4c6498c751c9a20ac30b81e51c360c7c192836319b2057c7728105021a37f471a81430a9a572c40388ab0b2a3bdc14485f11bb6036477a4c7598ea376c06c8ca11de9336618f832b271a386a650cc93193f393464cc5f51df931d66498e4d105a31d442e8ba51cce016c10382891dca0c941ef836d1d920bc40ce8dfc98eb2e947338367280209141548e9318ea3934649c3e701aa562c7724c7586b631d46ed80d91dea59e477d876b0be23bda63acc751b76037c77a96790be217d4aa74c75957a50c42819442974b2e947498c6781c203741f58e4d1b76067c7644ba58c224d049ff8ec91b760fb406f8e4d1dfa17d477a4abd8d1a1a0454cc4b128611bce11386f30cc527b60a8811e93d70dc412280ac93cf0fc474949c58112183430795e12c163bd425e84c70e163bca4b8c2512801185e103832b03c90e5606a80e11ba50b06ad195a91d510a7631f863d16f109e670881051be902a61ca82790152270c54e8a98815302a41e586870d1e0a844e2829d0c2e0b04395878f12e22bfc1ce835d24a2384c1978e74938b1a1c3479280853b0e5405483cb04f21a1c347860d053a466c14c837105721f149ec499d8dc247bc63f429d85821cac38b83190c2e02a41e582790d0e1a3c4ce8051153a0a7470c839d0f1d2676160872b0e2e0c6430b80a907961a1c34782990542013470c88f50f1f0f345944395a7021e3c1ca83c515fe18449c081df0f1e2674347872b01520f2c1ce861705822dbca5b8e5a933b185c1608cd9296e2ef21cac61701520f2c160868f0e5618441ca8cd9177a26740ef94b7182d2676343868f0e561c5c91c831506e20a623c7c0a9079a185e00182790f1e328405483cb0d0e1a3c30b8a9d054227b464982c10e561c5c9ec82b9175a0dc41d88ebf1ce23b7c1f381cd1cb2302493f83191c320e723c7c61727021e3c5e58a308f1f1e3c30b938106e209e45d680a919260b0475d8e6f07be073470b8eda8f1f09e43068c9918ea324a30bc2790c1a326464980a90582185c63a8ebb07ca3a7230bc0a9079609e4343868f13860a62054c6810e2e26743c682c104f202a44ce878f0c2e3b7c7888c930e561c5c6508e5f0c763afc9728913256a5b440e38e8b08711e3e4ce8279015227a44f686810e2e0e7c3c789c51941185e4ce8edf133a02a413c86810e2e185c3c68ca08c2f267413c80a90c1a326464986172452327a30bc99d27b21bd431d82790152324c39d86a126822a7415189e713d60b0475f8e711d124b94787820d036e244c48a92b50fae185c1fb845102ae038c997499d84f218340548c991926267431d8c67073e347465086a125ca244c4618ba50546) (q (ReplayFast.packedGroup 6 0x68476481cf1c361bcc07080d51d26376c0268099005e0fb4090812324a63aba0e7c0071bfa2af44e1803d009e04148fa80991bb6292c3928e4d01aa29d471a8ef702b206c440e87f3283e12f44e18ef92c32131c0e74abd800e37f43928a750e5239346dd80db0de6386c8eb868d0d0212e42d7968d13cd1bce53a8e3513861c947268ef70de6584a53acef70e4a39340ac80071bfa07740cb81951bb63b246dd80d5001e0224ab24a4b8bd23bf24e1cef70e4a39340ac80071bfa3bd407189c31c6a07740ca8ddb1b760b8cab1903c93871a0434684b10e52001c6fe81730b5e270c0d08c5113cf279c4f5c5b30b722d8a4f3ca751671270e3928e4d1dee05646dd82e32c511c960038dfd0d1a1ca4347872b0d02066c0c7819d0b5e12e471a8ec918a20e6c64c82e316723bf42f68ef90b420e9465346f38a9a15540e7433d81b6584a182c71f0e5209ce02780530b090976036806f122d093e02693b283cb04148fa41df820a571a0eec04d1c31073e77980cb8c1a183c661400f848a09441278e6706e23a4a003c00701963abc08c8211041a3a4c63a8e66800f077477a80cb1d5e054c0038e1b01fa003c6dd81df023e200c0e7883301ca0cf47498e7d28822a720efc0cb1d5e184417482f105de399c764826b03bd003e0038e1b01fa011c0ee8ef501963abc0a98119006a184406f81cf023e0ba41788e6718ea55240ef8e931df655ec00741cf81fa011c77a80cb1d5e054c01a860d0c1e1ffc40188090fc2111cabd844b1de611042a6812f063e0cac4e18e7c800f077477a80cb1d5e054c01a804f03ca09cc4018305000e376c02287db2526073c73382f12b96047c71a80fb04ba0c76308860f0076292a0e7c1dd1dea0c1401a81e501963abc0a980071bb601143ed929304e6200c02786110c1e00fc0e782e9023e03ec07f802f1c6a026c12ecdbb05c640f20e7c0cb023231d474980451d5e054c01a86112a92077c77d800f848a55c2003c1dd1dea0c14139880303ca013c0658eaf02a600d4308831d1d26001c733803f24a238d407f811f05d20bbc8e6954903be3b2473e8efb048a09ac4558dbb25260972003c27310060c7474981dd1dea0c140f2804f01963abc0a9803505e2572c08f8e35000e003c92887db007620bc6dd824d039d0c7602780cb1d5e054c08c8c751cce0bc4ae5811f1c6a03ec9288073269204f2182c0cb1d5e039406c8e931bb61bcc182427383ba3bd4419827301ca036419e8e931bb60c161428e7c84e7077477a81e501963abc0a980350d0e1a043f0804b009201147798e7d1bb609cc23084631dee3bec142876b1d261bf436e8b7884e700d40ee8ef503ca032c75781530fc2012c7798ac52505079622384570896324c77b41dd81960464395871703ba0c6463a8e931d5e0fc464f41dd81963abc64c8e4d13ce326472680cb1d5e07940ee8dda83cb0f9c1448ee483bb326472681e51c6a03fc0658eaf02a6077408f87ff0fe60354ad6425d8116037405641dd83ca38d40658eaf04ba054c08c80350e3e1ca439587250c1a1844307871705e20bbc7338ec9007e31d40ee954925da077c8e6826b1d26020c77d82451cfa36ec06e80491ab21fac3ef947519423bccaac930a83cb032c75782731c9a079417781931d91079606581190d1a1cac34086110c1e1c5c1828dbb063a399c18c81e51d92565c128897712ea2a3c25c8b8d0b662e2218ec2731c9a0c1406581190d1e1a043088c75063a077c0c98276863b032c39581190e2e0c5c0f2c27303c90c1613981911c9909ce0658eaf07ce0fc47728e9305061bcc73e425d8c1a080410a82111df63a4c37a846d0cc5032e77e80cb0bde4a0a0f2c1931c99032e065882f006a079473e8049067a09747498205063a39340a88ef517de09cc3ef87f705660fbc12283051d9236ec346868109620664a188e352b5a376a42ec49f01690c762a18c66860b1844122824d286a399a12ec0cb105e079473e833d25260c146ed825d1b76022418e8e4d015a09141b8885d1ccd0c761828ddb04ba36ec04480cb105e079473e833d009209cc949803502a227ac73382031d2109761828ddb019620bc0f28e7d067a012413980350c224ffc7338203063a066471a8091033e39340a8825c863b18449ff8e67060a08940f28e7d019620bc40081190d0e1a3c39587171d920c6c1799589048a2af404d8e3501fe047c0a48e1b063a0a8255ec68d0d0212c464e49ed81fe27b254cc68d0d02099c54c430583ca39f4065882f067a2af413983051c9a0544733820305123b945e5831f065e386c5d2c16124bd2af6026822501964a4c308803f2a66076c9ff82e9048a36eca308d59029238d49288e1a860b032c41781e51cfa399c1828dbb10bb217476482512b1121766dd80cb105e079473e833d2526064c71a82e32c2d0c160cf8abd060a3b2219ecef50c22039406c80df01c63a4c6ed8dbb1c9a067c9ff8abd1d92399c182c2452b1107961398ef503ca039406c8e93050a376a139c44704e507960f293450686386c0a4885d063e00d43f0880f2b1d079630881e5101e1fe41828e93050a376cb1380c91b7612f426193ff1de6399c2c9820f1df50c169a2833d1dca082c73391cd060a0f8476440cb9016032c0f2cd1d2689032e40580351cfa01240f280cb1c3605245d28cd90fb6) (ReplayFast.packedGroup 6 0x27160ac81571d690b06160800f17de506c003868d0d02183c53a89c5032a49f2547c037006636b253acc51001d27160228e3d1c6238ac10a80371d210b060078bef2836001c34686810c222714ac284b726d255048e9806f0106076c606804518a2314c1608a751bd90b065c5872b0e2e0c643408007138a5f1c02091f501f61a349b484b7001e2fbcb1d81990f2a0b048d38a8e98a756040cc955a98a35ca4ad64c0d8e561c5c18c8de51bc237546e48f7d1b9d2fbe071959885831f6c96182c105065692547c68d0d0e13bc6e48dff1bf638042618a8e97a3130c4134b8b806a00dc6f848f5801e001c020868d0c2201348e995410102020c5e889c525724da40ed8bef24a206bc0d386870d1e1cac3408b8b11ea0e741df83d90dfa1f125c5cc0d035e069c395871706322e2c0d786870c061a0430687450bf216f4a2184bd0ba6175c0a180a926921de437e8c9318a22de462986bd0a3a1d5c3ce891d25360b2466d4c93ab0a3c2474c8e031e02038c10986dd006a467a628c76b0a8637da5c5cb8b0f860f225f7c04d000e010434089c52f8e47d439587170c225504041868d26d2076c18c92b90e52045c0cc958117de2e2c606cf130a86381a5f7c00f0d0e1a0437e828905812f46003804d2a82020c020800f035e1a34340860f083212dc9b481a117a2365c8eb8bef058217e48eb871f0e560d543d683dc97df1c7c395860d0c2207fc1488352979f3c4cad38f0482171f042f040c39d2e0fc4758400f800e030c0858bcf001d2f4639586110e2e0c54aa0808303b52f3e343868d2a82474c23292b9288617b42754b8b8c1a55fc5e7829d0c92312a007c10b0186003c0038b8b1b9217cc2a18de097172a6c606410b801e001c3078dcd2bbe2a6c72b8b8b1c7e083c01b804d008218343088e5108b22fbca7f8e530216390c9918bd101ca314441896631c1604148fa80992462324c10d958299273904a008c6785d2475a628c0e5112e183ca37850082172fbca7f8e531ca2395c02680410c1a184430782851c82314406f8dab013200bc0828e0b02163914a20876b0656325c2fc94392905042e5f7804d0c1e18440208e5118a2037c6d58099005e041470594ff1ca62e2c71f82851c8206dc0758e5708b208948df845d1c9e15540854c51971638fc1428e4117de53fc72981dd1cae394422c820f006e013402086110c1e319c6d58099005e03ec0828e0b029e3142633ce41009238a472b8e5108b238fc10780370c1e022c63387db2526512420c4c679c52022c72094ff1ca6056c0a78e451c16271424991d705d20c1c05982511c91314678d832f189b0a247254befa9fe37bc2a18e5297a3391472b876b17a12e2e72b8b8b1c8a085454d8e5108b2184430794ff1ca6056c3b58bd127fe0dc46d582450832474c06f84931c9e012c8c94bd18d0e1a0499186fd16f12e2e54d86110442076c535c68d26d22712061c00f0186396219ac229237d030e00394ff000e5cf4003833514d6379c06195410ba6139c5c595690d021a1c37c954f16f23c1c7878f171e42314c36e85551d42389c9a493f6979f1834626957e97175504041868d0e561a04308860f0e2e106425b936903b64672535c6870d1a5b6406143359536001a171c6870d02183432f8d850dfd030e6f3944325d5003e00386870d1a1cac340860d0c22183c38b80c3097a474419a95410832577ca7f808308ca1fd400782e30bda498ca8d8c0d26d2067c0ed831b2ad2553cac08cde8feb3c342618f04866b183425e91d11c9e130c5c540c3800e1fd406191d31c9d030e0038a9b000e183caef8bef01861a1c346868f0e5618348e984ef1e0a29ac4e28493032202fc0cf93e51c6e3b341cd8bcf066a34ec59083ab17a12f3e69b8bcf075632da19ac45901b218f419a84fc97df474c77f47f5800e1fd45c58a9b17de30360cd8a6a97df2a6c70094ff0a863c223fdc83f0ff52f2e2d0855b10312af63068abc97172a6c7284abd8dea4a3a4e7c34326891fd620e84f70896001c3fa89cf14d606440cd8ded14ea5502547cc0d185a0eac5c54a7588ce150c71d4a6b8d1a1a04307927c939f38a44e780d91b56022424f88a1015d273e3468687018613dc27780410d021c5c0cc879516921a3434380c309ee13bc308860f14d62a3c2da89ce94d71a3434380c309de1834037806d00a2290c3329482939f06647248a3b2c7629aa4e2c60f08311fd6307946f0896036427d88930fe65772392c6a10e76485a379c32b139d15462f68f0e863b003c171cf0b09863c0a0e7ce23039e15442a98e1c839f3c042ad8e208243057c9ee40ad809e043418e400f898a131c77f4007800e37f40908e35001e063c726400f839e3be40908e350de6376c0038dfd01aa065c0ca8ec91b76003c04489c50fea02b20e7c0071bfa048471a819505c5048609087250242073c3798ddb1df21684394868d02e616bc3438ef509e2131459f42e39b761bcc6ed81210bc654fc77a82e31de6292e26194468de704843798ef90e4b179477e46f38de63bd452580e30e49292e5258e1b1aa601340038dfd1c3238d4b0987258e4a3932525c6f31dea01340038dfd024200f408281df23ea3be404380991b760b8c06f80af0fe2226caf78ef31387118456246f38242073e2f78efc8243001c6fe803d0c22183c3928e4d157a))) (q (ReplayFast.packedGroup 6 0x1bdc469940728324e0415083db0f890e2e6f08de50c1a37543b58d8084f3035400080b71bba001c0648a9b1bca18449ff8dcf0c2600ec068860d08d60e2c6e582791ba2188c543927b288237541958c90871711ac1c5800701aa000405b8ddd07fe032454d8de50c224ffc6e786130076017c068871f0c1a013c0b1927b010a375410c8dd10c4634cc02e887f1916124c28c85e305b2222c6f180a90b8a10aa02ec1b700be017441f8835116607a4ad983610cb10e2e00080b70d0e1a3427a85e30076000430880c927fe03546e780b70716013c25e8ddd000e2a6c6f280d11bc2141c2ab8dd1043202140ae85451b91155e00386132bb2221441795b305d215148eb8dc8871712f406a8ddd000e032454d8de50c261c7c3948dcb071611ac6f084278b0a15545a7438b81aa372c00380c91536379430980d10c1a0e2c6f095510aaa353c52b86231ba22a7410c8545288202140b38dc8871703546e580070c26032402e80d10c1a09e46e895d90c46222c543883f24f6512c6ea427980a22a7493d9440826f016c02f8278816f001c0648a9b01aa00046f2861127fe373c30980d10196117c02a84d500a6001c05b8ac50a82378205bc03b0e3e1ca46e5858324f651046ea8a9d1ba20cac58540018002025e26c8054800303240008199000e013492387292cb202b40b98285153618449ff80d500b61c7c3068589012e29ac6f58e051be237cc6ff86130c46156c6a740979c4a39bc4e28e071db63c142ad82f30715000604c80c90002496a02ac60d0c1e1c2a000ca75009a00ec04c91f501f603241428a9b0c224ffc02a805b00be017400380390e3e1a1c30184bd09b6136455580b71e0a38947438e3d1cde36841ff810b051206dc70387bb1dda02a43cc879b1e421bdc09b811f0ffe200c44188150f8e20cc2138097012a0004ad985570b82235430a817b070a20a209bce070c224ffc73782f32a7a234c76d40b78c2203249ff84bd09b202dc14280071c5a38ac71b95d9036e222c41f9498816f184406493ff153629d425e84db09b22aac39587170e3e1ca465e828500ba001c20586870d1e183405b82890f760e740548137155e184c73495d91cca188c4458b21107e0f4c0f5413789b2136c026803b013247d438f872916b617045a7857f026e140c8d682b5286102de003860d1c1a02dc3098abd8b42359a555c0c9050a001c3068e851cda3c0c78c86130c462d9a54dc46d157909e613c812c951f0ffc2134a7581920264026803b23ea1ca43958129022e0a2453a80fb01920a14026805b01a25554095854d01962a3c197832b1dce3ab4ae6822502ce46b47754a8f81f639ec73f83272b9a39d474182252c1129d6064828903420134142861127fe0174408883f14ea2a3c73d83e31cf12a3e30893ff00760174068832f0656399475681b7044a4dbc0b381e7010a3bb422f86231dcd29d641f8a7507c63994b1a8e7a94eb39e4b1a8e62872b4cb40954279901e221c21340c981c20e5406480e31d2e09e4026803b013247d407d805b000e15246fa92471c5e29d425e84db09b23a6c74a85a10ab65db40964a758192510c1ca4279809a00ec04c91f504f229ae2a48006938b38f46f296591e3123d622587e0801f113c3f04007800e53fc00744e58c2239cc9ff92c2866713943ed42c1845249320f2c60d0c921904543410b809e0792007c0070c1e577c0038a9b001d032607080db1b61003e00780072836314c4e2833317de03240858de11b9e30340ac8037041e019c44d8ddf18a629ac307954100fa117420c84930a0213ec36d82c311e9042e007800700821a04308860f02160564ac2814b1c420414027802f2f8e1062085c0c9001e06bc30085f9000e314c4e2833314d62fbc160941b00821c7c343868d0e5229d454792c3041e084c02893451cba4964aa0834300fa117416184ef0b0a042a547c00718a6271454780451d22003a547c03717162a3c0ca8e2a8193003c1998bef000e37947898159036220743f99541019211743fa48f58dba374c2618e948f5b012c0248e7e8667003c00388f5035e1c7c34686810c1e17e419980a90f5a49f2199c00718a60b04aa08081182a0ccc3068aab1b260ccc55580070082013492c860d0b6a35ca555c00f035e17e42de8333000e0134020925924ba246c3ea8aab17c6327c2da8d6a993f001c0268c53138a010439586810c1e1c5c972839f1b2e4fec18d841902465f1c8fa4be38582001c6299541010230541998b7e955729ac0034333801e0b0400388f5009a5504040804124b20d6c62989c5035e1c7c34686810c22183c20c84b726d25f1c01785f90b7a305455587ad0152497448e88bd17c62ae499c8d550666510a5f1c6c10e9e1cdc2de92590b6a348c5f186a92a3a0e7c1d58d9719911eb63d695d528852aae3068aab1ace16d46c14c15a90a0df2555c1af0bf216f43468681096e0d6c343860d0e2e328464f86fd298e1f04142828906fa02a496193ed02462c845c59443097a0f3c4668ee91dd62aac60a4ca18e6e16f432494110005327e340837d2d1a32669fe87c499271cd46bf48f5835e1802160c00718a6271400781af058223d43004c53810655024e2c68d0c22183c0ed936908310b060078bef138a506c00382c11bca37546e78215006e3a44606c04b23a63772160c00f0582) (q (ReplayFast.packedGroup 6 0x1dc00c843d00e200f402080751fc23f7c7d085550cc5282e01d80410a92150c7a6849f227d2816505803b008228d42a48f4f228e127c502914a946b00f401d80411fc612847984a0b807a01042a085431fc528162f785e5228127a68c38789075626924f1c3bf1409273e0239320938b0b5c3a34983a7ce0b7491181fd0ece45c24afc3d106c60fca4acc605253925269658a88893b127481e49438c065b1249fc93b137a0d744f0493b86c60d9c4d0493785924d4a480c23d12011d763ae94d285ef01cc038807500ee0bdc4b94931807a0104495cfcd0a92441a450c76128590bde17b800312ca228449b48d386c64442450c8f703aa24c2442c9e303aa281a402c2d511490ef61de855685ef01d40398805110a0dec1ec803d008201dc9f688d3077e0bdc450800324161d842cd8c0685ef201446982f700064faa17bc3bb073e0f649f68885030e16d44e889b114f2262417b89112825234e4028003120d22864f189bf06c22afa442c76305ba43541ec8073002e01d41db837d06a6260c09f4805900a4f9ca838187159216d4540480593d22b0c17c8ac313d21d1c0ea82d714151ffe30288d910864bda3cdc43f0b111dce6b683a72f29198e52c8a53146a124c02085190cc6297427c91ea8aa30734846438b871602142de916b2be21e6c4b98779110a1b6424485510bb204fc4a187570a3a1ffc49d895108222014a3888a10c7624ac7c482d5114a4ad44b2835b120616343b9480592a2250c00c80410b7a11044ac84eb0a12257c3318804914318142a8876728e207f431d8f89117e1f9416282c906b20f5449b4885927e17144a185290b7a22144b585a90d1a20a44959507126e50f44b248858b8a250ca7985b9127520a63b4827d05aa1b92402c63d2276156c80947ff807601046b247bb882245fa3cdc5bd22d60e2c0428949007601044b985c3127e16cc6b2893a8f330f143014615878e155a301c27d05aa5d822abc2330d6a35722a8c73712c90e2e2de916b071625ca213c051009a1a4c34482a087170e2c21384b5928a17144a0442780a6013c2de87690b1214a41f1c9410b8625321c5c05300a201342de84ed0db2594c94f82a105460f2c284896312ce52b44aa4381a07a130c450424f81da117c26c851881972014ae540c9834a069c13780c0816f1d8c959409785e23f5a02fc001000e017c04b8e0b033615246f5409780be0004003840b0d1a1ca4347872b0d021c5c064819b032a068471487950b5e39241cd824f012e394425880d90932373405b8123019632c41c08c4c819739241d785b51835025e000805f0192066c12781951c52025c6e680910716000402d80cb00aa13542a694571ca90e2e02f80c90336000472c81951c52093c04b8dcd0122016c7278bcb0bd2395204bc61127fe001c205819b15364e1439581950d1e06841cd8e490d021c5c3ca860d050a02dc04b948302462c8462183a91b05093e02f80c90002066c0038e4301ca39442a08e530bde3962064c05f0002001c06481910a9237ba064c0c9000229ac6f740c9839e017c9f285f10191073ea13800681931ca434685af000e102c34084b113cd02de01d86110c1e093a02fc05f01ba034c06f8001000e102c34686810c1a02dc0e780c90be2032c2f18e0b1b9a390c7278e5515360a142ad84a1290612e467c40c981be000406441cf81921c7c39485f10bc6373404b8588819339442f98f0e816f017c06f80010e3e1ca405b85850b06174c02a85511ca102de02f80dd01a6000400380b701920e2c2a080070c1a394c6f08e990bd62a6c14281cf282e128467c438b800e102c1a2c68d0d0212e2064c05f01be3c242a08006816f017c06980df000e102c34686810c1a183c0658445096a387c6ef8f0909ce0d14785405f800236ac05b8dbd019236fc06c805f1b4503262f880c880bf02dc6de805f000236ac1c585f31b8d0e2e003840b0d1a1a0404b84b51b86369c38f87291b82160c1a2c553000e2d3c2088b2c80bf001ca9f805e8193032c22f9550816f369c05b80c90ab6369407e800707fe00046d5840b026e13046df85f11b21032605b8007000236ac2058dc30bce364205bcda7000236ac05b855b0aaa03246e140b7800e0ffc6d380b71b7e03646d181dd1b52040c1a28dc3098204da1a2c0011b56001c2a080c98bce370205bc0011b56001c2f8805f8a823702000c05f000e036c06a80c9000255dc6d18a9b050a37146d780971b7a0ffc31180b71b4e0d146d48103071610ac27995548717025c6de855b0aaa370c2f18dc0868b001c04b8dbd07fe0774b2c8da51b86156c13cc34511dd02de06d8001019255dc54d8dc501aa368c1428daf012e36f43118279009a494405b4279800e183401f8279150902de00080db019203546d182851b5e55dc54d8dc5012e36f4311868f0e5618346d480b71b6e0e6c5908381051236e213cc6131b5902de00080db019203546d182851b5e55dc54d8dc5012e36f43118007268236b4309860d16cd000607180010192001c5f7840b15323b4414483e31dd1000630880c927fe03540038a9b000237946e78613016e09e46f0838b084e273c6ea876b16d5109e6f08ddd0e3e1ca42138dca871703540008279016e377400380c91536379430893ff1b9e184c6e886230716089430893ff0d0e1a3c39587171bce) (ReplayFast.packedGroup 6 0x14de163836100e90f0e1e1905b07ca41421e1c3f11a190b6e13e82db06350ef60c9815f021a04f409080a101d2435406785d903190e2e0a7812c85ef08f414c42cd802a46649b44275802a013c9554253804e12148ca97c6812f196c37c4077a1a63d04128907880eb1d0c9e0403f807e43cc1798fca80e71a943ff40718d9614242e794fa80830bbc7d9403f85da025a01ec759074a5a9201dd1750f4500c635e86e080330f3cba340178d7a47ea00ac01905ee005c4b2873300e601c401d804100ea01dc01e838b0062348c485917324823d1c00a863b28e22a84520904b0b72287a00ac2f7002e259401e874d0062244445e8913256a0064399801529d24b1a01ec019002e005417b8965007a00fc4e3977b1226244495a88bd0b72272412993cf13b9094e02085b518c6274201fc03d0032005400b8965047a27144d09187122616e495a89c9248635b44ec86490c1a1b4c4ee910f0b6a274201ec015002e0ec44b2836312ca006400b82f725ca244445e87790e9a0054302803f0e661e1c99c8771157200f494d82c504a622943a489b5135a44342da89b084a701cc03a837a807b01cc01e804100ea14e429b837b1f8500fe8c383b306c20b1cb8e4031802e005435489650e661e241cf90d50c0627a200cc01505ee005c4b2873300e601c403a807726ce242c8b98019071649749f18f4707960f3c4fd8a85130628f200cc2f7002e259400a873326ce24543eb8911117a216c1d886a90e9a00c400c89d506c60f44b43825312be485c1fa845b02b2084c1548657059a22d40238066803301d4039837b05ee005c4b280150e664d9c4859173048a1e1c3cb80710db61af415595230f8a0b0c3cf90c3138e271449d4015802e259439982f700320054680898a802b00644c5803f0032264417b801712ca1ccc0398071002a01d403b8275071623342da8d23131a07f44be89890c1a4af411e9069019d09d600b86a10c0a006417b89650e661d343bc897903aa0d8c4be89c512ea0ebc163971d0f1100fe00c8991002e1abc2dc89808033005c96583bd00321adc2dc8a2280334b2c1de82f7002e08cc4b2807300e200ec01f807500ee09d46ae82a3073e006433492e5121624548b987d712be27741c5947124ba2a821dec23305ee005c4b287330e9a01cc038803b007e01d403b86bd0d360ef413a8d5d05460e7c63f91e1226a244c1c588c30dc219241e889d4877b0bdc00b89650e661adc68080170b72286200cc9491315005e29f85570032005c29f85570786198c03a807306fa0d9c30a83bd13161d1c29f89910aae1f0c498474786ce1ce417b874d00e601c403a807727e25ac41c592de8c2b155c00b853f0786198c3a3861512f91d1ea1e82f68cc70bdc01d803f136625d44d3823325961adc13a83bd13720a8c33189a48787155c29f801705ee250c1dc83c312fa26044c5833112a225e41ad88048aaf14fc00b82f7007600fc55f8a2d133208cc96595290d6e09d455982a30aae26fc1da8a95140e198e1e794ac8aaf155c17b453f85ee14fc55f807300e200f401d807500ee198c5038885287a0e8c1e7838b137e4f8c16a891b124222948c187d706b64dfc1fa81732be9198e29f8663137e0edc4a1466385ee14fc2abc017145a2afc3cb8073007a010403a82e906ce0df449592db0f8914fe00b853f0aae01d4039866305d20df40e6803d007e01041b3907d0a923eaa2abc663039a0bdc51383ad0aae278c1e796ab25b62de2331c663144e5c944de466385ee1d3439a86631286269c3a389a521aa268449d83d12d624b6c4dc474785ee1d340398071007a00ec03a807706620f3c4d0838b0f42246c8c1937f02e606aa331c73505ee1d34039807100ea01dc3a389a7077227bc19883cf13920e2c16a87a1114a24741ad88bd0ede4ce433147478e8e5c941df89a48e8f1a94302822d0e8e0bdc19886b30e9a1de403980710076010403a807713420f3c1c587a10972247c239847f11aa1b144d4474785ee24fc3a388a506b61e6249fc27d06620b1416a893e92a309f417b83310f321d1c162893f879e5e3ca6389dc8f330bdc1e7807500e601c403b838b0e6a0bdc3a687a12d62247445e876f267218eca3892db154114fe00b8a190a7e5c944d9453f951a0bdc39b877900e600f4020807505d250f41b383ad06fa27ec1df8ea721d63efc86a85450a7e52344ea46638c7651c450f4557807a00fc02090850a923eb200bc96b12a2005c17b803b007e198c4f08799132a08cc9658b790aae1ad413a83c30d7a0e7c15195cf13791e663318017082201d4039837b007e01043cc893f137a073483e4799807a00fc4fc4663882201d4039801706f60bdc038866313fe1e6412282c306c600ec01f804120fa3d0c12690ba93ff1d0453489dc8f330754b1f89ff077a2642331c41100ea01cc00b837b00824b2c331879912f1198e03a8073002e0dec01e803f0cc627e61e283128cc7104403a807306f6010433189a10f330d8c3e191068cc700fc02081cd127641f200bc2f7002e1e6433195070b6626c4a1e89f88cc716cc53c40198c2a265200bc79900ea01cc03880770716005c00c8a050b9e173409f859b2d3e19941be86630d9a1f0c35686fb0f1a28d6389871b14170d4c14183548cc7124c03880770a3200f401d8a0b0cc612842a08f2e8cc7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ee186827a801f012c0074dc5821a05026e1cf331e5a17bc7974dbd8d5e4ec2118c8ef101608c440b83a902f536ee826904107d6414a6dcc27d06061cba6dbc263193936c66d88db7042608148504db79b62425c10490c09b63081c10a8211213536be1048215206d36b681c8207209d36ae1ab80c0978308545e045858eca16124cac4c7132936a622584c1132936462638d909b4f369c24f84991ea1369e8a284a11eb136967c184c321b9131685584c509823e3a6d1cf6309863fa2520c549202901de03b8f3d148136862eb87b89b3757fc8c5416b82d603dc49545398e5614e26cbc6d32049357e349868b0ba2357a6c9c14f0aaa16525a7c04d169d364606989949b0b085401a815328e935fe346868709dd35ce2aa814f009600cc06f94911ffe467c441864108590046415888300213596076804d02de24aa143c0f90dea11b428c4259837a0a1c02884692376096453495ea9abb03f4aaa4d598b322a226aad49f2a2d0d4616483a10e7e0d426a9c27d2715353e0e692f7259244020e1c1c303fd320e3ac87550eae320a6a6c0eb010934ee35e97e09a6f11fc36884ee869f013c028834e9a67014410e80849a57588cbb2841a8a17142c28380849a471a0c33f804d00a613d2462c075118a45fa68ed027205e1b748184d178d0a19fc9404d13a08a40cc1788fa69a1b0a3c97e8694877309f416b83b92665340639f83a9197d33e623b85a487130b241d083888a7f0b2429f4cdf8e6a22ec45e86190ede071c1ad831499b70d843a9877099b31e443c9871b27dd125e35e822d05560f3c1d1879f18a650fc471849699771d141648cba8bb71b4c11e83d503fa4f9c2ed970901420a82661c863155132f61648958988f0f3c8f3918527d11d063a08745188d32d6112822104e11ef635686c90f7a1be2659c0fd2b2132c601980dd0fc119c61d486709943040c0bc4c9f80a206f454d4189847a4f9c1ea8427031132463a6875516e529c610a8a70872b0b5418a40c5840a4a643fb80c50012002c1ca4c7981a65ca47084c53845a1af4155976b2df915feb1184e9271e15fa628cd99189b474c4a44aa78cfe1eca11cc52b047123ce04e80c083eb07d432e974e83f74f4c8fc821d03f610ec3b386d110c62a9c2bf88f30276058c2458b4f09e918b6316919a98870e7c63f47d98e8607343ec8a0713a20fa4bae884e982b48342774c0da12a423c311907097df03cc28c4be588ca14625f1ca650bf12f8636686f897b70f4490a490f921e47dc8f94b8bafde595a447c109189d1d6e11682c9006600dc01a8cf7079e21a4433884710a6095c17d870528751b0e17d92e104ad16feac482f31066200c4d3410b8eb6109436185bf08f2149444784c8802b00540854b4f802a46b2564c0151b2d2b1600a8dd89587005492c4abf802a344a553c015154d21d600a8874956700545ed42e1802a0b82557c0152d9514be00a852e8f5300543d44aab802a5c32550c01523312a6e00a96cc953300549504a95802a4a32549c0152c992a3e00a927a951b00549c44a89802a465a542c0152a2908e600a8238848700541214a81802a4c2253cc015260129d600a929091d300544744a6b802a45ba245c015091529a600a91fe94bb00548fa4a59802a46ba529c015234500be00a802e810b00540424a419e9209348444a3d814e124251cc6050e860b1c4784a2d802a11ac9334a27829a04aa04fc083013d23d602588f494471dec659485b8416216a33dc0db0cf51f661d187d8943f00dc5f0461b8e6a186a465c797119528663a997f493ab1a944ea4a0d8f0a4df23b9c22d0ee5281e1d392fe8f1f0f443c74a058d1231e24ffc6111a9927ee3cb8a38938f0e9c4e349b58e6a26d24d3c149134d260e2248a8e91430ec48bd45db87aa260a293c5db114111ee293847a93f3183c5f2412584fa04924f7c27d26f127a613e94ae862b09f418a431b84fa0c6a18bc27d062d1d2613e874893c709f4aa347158e2a1c5c38c87132bcd278613e8f1493bb009450649d98d5e34aa4eac3a12d4d27461648a9293931cd4bd049c78e86557212ac73904a9271634f94e0937f1cd47e449bd878242f24dcc74d2d5d26d63a696b093671cd4b6749b19a2e001a4d6c40128cd26a600a846f044e4a424d3c0fd023d269620295de934318bc986499984fa473247ac0e311e926560a480fd0ab61e64ab74991a46623261d283b115a519c63ea9183059252a4338838886a31d5c464418b86b20d4408896de831300540c58689091206224c4c989034926363b288629317490497394b2931301a400d83c70181260633f868309dd25f638987190b0925e6161929e92eb05640ab877092d7405c261901a92cb014c02690671ee6130c831495195be2b5c2128ad89293140cae94943a48a4ba411385050d9611fc275973108c6245a49fc5050d5e11fc258840b000e487218cc27d063124ee2b69396926319748ec492b802a4efa46ac2c3048a51da452c55b2c25221607580cf08fe0a0242dc24d2b92002c0e8433380660cca402c0d518a11ffe7a28f5f0ed63d723ccc7f9110e59723a3c22105fa551c33495e90d8e32d2393c03301be1f72370c1692c61198e00a91970dea198230ac5c51699180e12880b28aaf114422c913a8a7f1d0c1d3822d0ee6366c1f292048a730054393926d245d) (q (ReplayFast.packedGroup 6 0x4ff42f886db01364dac732816d0b36119c133812b1d0a152436e914c9bc723dc9fb4dcb81ba037c870403f807e4b726c8c0ed0a3134766fd901d1eb23fb48a991631b223e4a3dac7b5215d32ce34d962118fd2f7e6e58de286071154227913c82573fb42a49144813704ac04d81950606026c5e8c1691483166cb378e30870311ac25d4303813604ac0838169024e4ff40cb97b11be106fe1818223037d026e1c0809b0bae510a04dc6db013601f49e847b195260c6a04dc3810db6347403e897b02560e0468e819900fa026c24985e30bce175caf193fd1cfa374c133803502a206c42a4881f100237d43d787b117a2351c5ef935502de290488e8cb3220d2f460d888230622110c6fd87e117a2084c153895122b937d69fe8e0c9a3b026c05f8380813704ac1c0809b1a3a01e40604d1da7fa174430dcd4b13cd0e0609583810bae34721c0c61b0db60e042f184bb1ce6175c9aa43818bc64ff430d84930bce12ec2eb93551a8e37d46fd864b22ca3d7c7cd838122b938c623384ba83ff23dc0ff461b82561b6c71885d10bae2d9cb01861b1ce711bc9a6461b8256178c2e885d71c622d9c9fe96030b16351cb828da70c362caa718c5e7035a0efc6f84d1d80f24c6a447c0d501b63ca23dac32b203103168218f751d163fd4062903a84971b5c3da412b825617442eb85e31a3a05a471887af0f6243140b493fd0f021b6c03e80790afa2f7c2cd8e7508ce12ec0d080bf23e20b0c3a4864b111e39cc873912b212a092c8ae4e8ba0a23fd4195903a9c6334740b485e30bce175c0958e3128863a1eb1884ba9c631b6c9fe926b1cca5b6c6f5c64b1f3640c483790ff20452f467c190e117a2437268ec12b0bce178c6f585d70db602fca21807d12f64ff49e88d1c9bb316d456d4d1d9a3a39f41338151100a3e4c6ec8f829c1b49ac47b8e309bfb12ec35984b70902105a6f5c5e70349376636e8f9a9b9703846e54dd39bd6374a095d3fd025601e42e885e7034e06a40b489e71b932e746a58dc9024d338e10390a487570eac590424b849625425a0cdd91bf904ae36d8ce300fa04ac0b4859b00f2162c9fe85e30bae4d4423381a10586352c1e08b411b4e186a671c12b02d243149fe812b2db6179c2f18d1d00fa4e3ca1081a119c537c62e889e699c7155c73e8ce31b4e58a22abcf411ebe1b747ac42679d0e3ef2095c6db025601f42f381a504ce25ea095c5d113ce179c2eb807900fa1b6c2f193fd271e4f4473e81a5173a352ca2191db03c203046f58faf004e008cb0197131a8e36bc2ab8df11d22192c706812b0a92404a743cff10dba3fb2742cfbd0a924362741d24b02f139fe7d483f11f9939f68d090429cf71acc25b4e21829a388273cc09b018139d6a7f8e6e9ce7042418181db0e5e00b429945b1814616c20e1d19b03860c62737c6810d1a12c2733ca93062d38b608297c29c430cac062412b8362207c400881d101203f409589a70a920d7c7104daf808e36ba5a1cb431c5a3a42731c4672bd501f60418e6280f301f403c859a9ccb11bc3338e6380fe166a72fd6c916cd39760b18dc49ca741748c94e4d85060a247e084409c97089c6a64e49aa7e35fa71fc25b04d21a52711ce2321e60fbc8604e3d8d064e6a71dc67f2f11341e32486411a0d36066f88d80888711842214c7b86ba31ea71bc2272dd90c36af8830d031938d636b829a9c631b5c9954e2f85562e541b18b84865f400c874832f213d38b622a844f227136266c48e2d1fa20bc48434267834a099c0d34d899c5a0bbc1768fb08083360c94583a51ddd00fe6c4803f008242026c4c3af1b0736248248d829c5b41fc7e282f321d938a60258049008a3de26e6c0251c59190e01a803900663caa2abc6430aae454422491429b5f012c6e64d819b5e3e740a68fa499c738a40a581571ffa1b748034b67804e4dd2220c4ed08c21102325cce316d619045b345578896155a321c64b0ca6190c6c0477395d22c345808ad1161618f43b94ce38c92338a716c029031938ae34291029c53052c0ab900485cf183c1734e1d8b422bcc1b38b608527038c023814b2c1e0a4a70dc0471c35110636a84f109da121c2204b4381c606c441088230fbe23d42ab4b33808e387230dcb3716662cc430d8b2c96832d245a18b4715de36345a04deb81c237aa6e9cdd31bd537c60a88df09ba703946e940a5814a00ba713c20d042a41da711d05507da4342710d105041e41f270ec04b00923fe270dc049008a3d9270cc82f03a5385e0288219010938367068fcb041e3eaa706c20d042a3eca703c15302aa4442702c0df01a63e4a701c0892bc137b60718dec9b5f054c0a881491fe536b66d78dac9a9b01346a64dff861a03026fed04321a60fb48614dfb9bf6459422791529bf71164225915c9bc7378c7b780d31e6d37d66fa8dfb01be03647914dfb9e72034c7b84df581b6038c06a8f268023113c0084df3829631e26f8c15702963e7a6f7c04d01ce02126f6c0d51f2537ae81f941d1efd09ee232827a9bc7036c06a8f249bc306cc0da8084933b1a6c399899c9bbf430c82183e721ad09ee079827a9bb74b9439d92ac9bb30a8c98283ef07d641426ead10b07e241aa6e9c0d71ee13746029845d01092fce324863d17e5373e47b93969b9b01147b34dcb81ae03747914dc9804603026e3c0fd025d) (ReplayFast.packedGroup 6 0x7e414d4eb18e6a3aba71ac23b1c693abe3a694ab0edd3ab639a876e9d530b241d096f2997b1df465e4ea1963e104458b4b9987420e8c5cc4e9d879e2c8a74dc12714f13a6639e8c7e8e0f1a6c35e87069d2f2c9c1d08afc9d2b1b04749c6a90e0d3a3e11d8c889d171e0c91e4e8788f222b4bef4e7d81aa5ca4a0f4805900a3e1a73acb811652075458a4e738d624862738c6830d121bfa732c007081639c474493b527f256ca706c6cb0a0a38349744c9b96f233840ea8c9a9c931b1c72494e69b7f001c25084991b7d397eaa58d0a85c71a1c34082e30df13936003840b017e0d126e6c74d079e0b24bfe917696cf05bc929465da032408c3118ffa814b37345b3810d014918ce363865d0c6507b614b86cd03f207b49954e4988de11ac3804e3583da0a6a1c0c4670701389e003845508923c12600c36306ce3002706c28109dd37ae026805309d9377e14181c4857b0aec15e80849bb716cc58b4d678ef21d5499f925c99ff33fc2088d669b9f1abcba94dc38d422b72051c0a3050112de6e184b69b8f0f3c575479b8c6a1e6a6e1c4812dd136c613f828b0d2909e622582789b5f11447dd4d5da52e35726c9c48b2ba136461aa83dd052d360e441842a9a9311fc0514d3f8a362dfa696c20f042a36c48e690729a4f207440f8809252651540964adf82065552129cadf097502e605c825283171cb40c54875878221d2520c2a31481217606f885c9a431dec9e54d1d8d42376a686c44d1b25125e34e84968eb70eb43ad46158b861852683c2032895232e3b088ca99e70e9469344f19c9213c2651c1491b8d32861088e269907080cb2f4c2da57e446a199c0db066514be3c1852e98334db4b118588982b119c79f4bf38e265cea5efc67f0d0a0a6a1e1c3c31bbd13c6346868709e12f4e230843e8ff3203c3fc8e1097a302446504badab76028c2d64adf88ce37f49c748e591ca1862553cbbd03aa2eb2520c6890d264a7a085cd070215265669f89950b86170469049959a5a17146a4497ba3d247b401842998cfe1a1414c48d5856e0ad404247b981b2034c7ab44c581c603547c843139a6e0c4a243c6bd19061106a5386e2886b1a6434f8adc862711fca3e8c1509750c0e9889114853f3cec250906083ff51cc99d9176823f06845a0410bab1a342a04dcce90b6a33ca01fd3fd013600fc0b48435007e066c0858bd1007d042e04d93fd007e05a421a803f27fa026c0c7819d018a279c064c5ab0b5a1c8495740c58f221e4c3898aa6808311ac6c8403fa7fa373c01f93fd013601045e9804101364ff491d87210bba1c4c062810b01e203240cc8e7927ae279a064c09b27fa010401f80c90bf90106062810b007e4ff404d80410bfa1294256930f04fe0a7a085c03f27fa026c0858bd3018a00fc08581ff01364ff491d87210bba1c4c06481990f22279a064c09b27fa48ec38f86d50f72031401f811f0f020c0c04c80c91a190c0e04d93fd007e1b6c9b58e651bd5042e9fe809b018a00fc9b5858b0db6110c0208e6503fe13dc25580bf2886042c0cc91f1060649244c8410ba6d6549c5f98ad915be2b5c0858ada83ff4ff46514041a7fa026c062803f023e1b6c020846b0a3101069fe809b0bfa00fe06286db007e02fc020807d278d010601f85f102da4ff404d936b0db639940ff857d129100fe9fe803f00fa23dcb02403f8be24ff404d8041007e4dac22087b8807f1b6c9fe809b018a067c0c880412cf617c49b5844328fe01f4732897b249223dc6a587b707261c842d58313007e30b460c85b718490e4e26290fb215501060b6857d018a067c04d93fd072648ec39183170e261e442f8936b0daa492436d84eb1cca121c20c8e8511aa1b7402048d5a2560fac88a439382da17c49fe809b26d61b6c73281ff818a510c9fe809b26d6110c13381ff0a92166c233914d0dba4362181d12b1f0e415c7ec900f2252447c18180d513290106020912283ff37ec7c99153203a458c87080d7132904ae06c80e51f05047e07985fc818b03140b18a41023d03160628d1d0db64ff404d936b023e399403e8079261e0a24249936b0db6192c8378f9b1ebe035446a40c59a3a1b6c9fe809b26d6047c732858b0bfa140c221807d0bfa069427b839326d617f4281851326362f7c6d797d9086a051c92488f70f6e1c849b88dcd03fe36c406281b11d22525c4108c7902563d7a68ec11f02da17c47434393806a00cc6e1412ba8ea194c88487b51621047e08f812b27fa026c9b58e0d24761ee436a87130e42462c14481ad034a0e4c72f93cd09ea1a0c3c689e688830a242204c6988d6350a08fc12b18d21b6c68e812b27fa026c9b58e0d24761ee439083cb0bba38d426c8e65086a5f640a381ad034a05cc05083930522397c0c6970501f6190c08f83c71c9a2ccc5f9c2ab1d092cce5f98adc823f2ccc6d8839f1c9a360c39e8c7f023e242c8c885b90b6a4fa46534e4da22a4c44873411f86063a1415887db1002047c73f4e359c1a026c9fe923b0e4217743dc812b26d601f40d681a50726397c6e693cd03fe38c6b298e349c1b1b6c68e846b00f214626fac2331c6934769fe812b1947026c2fe4c69abae0692095d3fd01364dac2c586db02da17c403e8e650b3615f4233812b278e492447b930f0512352c9cb8e4d1a3a369c2628cf319e2328c35c8c688257))) (q (ReplayFast.packedGroup 6 0x17bc99e92e280031a3c003840b0d0e1a04306860f1cde030c00093cd08c2270c7b2843f0b320a740568e56853b001c2058e6f097a1a1c34080a9015b26c415e86fc8153001c205957b1e1a389424c97268003030c003840b1cde1a3c343868d0d0218340008e571ca2393c24c809b0df217942758e55098233b4675863f19e1026e306810b1a120a7468740018d1a1a1c27884eb0e5216a42fe80c3000e102c737868f0e3e1a043068611013626c43e086fd015200046df849901e24ffc7858e6b0c260c842cc85970b12385c0568e81157a38e2190c5b924f10006340868701861a3439484f10b52001c2058e6f013626c437e85fd0f8213ac347854900023c2c700816906e202a4003860d132a49e42da8cff0c7e33f2000c007081639bc06184f101361a04343868d0e5216a44d886fd0bfa1f0436d84eb000255ec3478e4d112e21f4190859906e3165c15e43218db618442c9934106e24ffc190459381521a3439485a9000e102c2c98f031cd2347c67e45938d1a1ca42d4800707fe20f46458e6d132a130431f8f3c81371a3434384eb0e5216a4003840b1cde3c347828f190932130404d44f181861a1c340868f0bca1be4003840b1cde2b0c0eec9b12f2d030e003840b1cde1a3c01c86870d1a1ca4340860d267a197c23786ff1c861b6c3e095e9122e17940548201043a16a40618e511caa390422884991c9a012444b88770fbe2fec4e184eb1c9e0ffc260939f0b8233a2061c68f0c1a4cf42378917043a088c10095e91c86001c2058e6f0072183c06193cd1386164c2a68bfb1c1e12f42789343158a50c46df85491d8a07746ca96131b5e387a061c68f08de245c10e820100fe1a1c306865f0d024cf437f85e52bd21b6c3d68e450e52390c003871f0b3616249a185491d8a068400a8dbf010e030c00380390a02225c44a87df2526055cb0f8db28d1f39943478e890bd2144434687290b52279a726c4990a01297624c8f088d1f39947ac85e9039e001c205868d0d02183c79092631c9a321c0ca81a114ba048c3474f218d1a1ca42d4860d0cbe3c827b2c68d0e5218343079257231611127acc007081639bc306865f15863c8678989b18c1a34fc4d885b90b6a33f2789c0071dff15047894e89800e102c7378ac313cd399677f8006979f0c1412e8053009e183452f8a8b154a0a745e74df7800e00e472c8f211d1239940008df708aa20bc4554f4d81f211ac5474f178c7e2782709c0011c253c3e24c8f0e9dff150478b4e45800e11242288efe868b06841a24df782a2055c6fb4ddd9bba0a143d64e43800239440728e429777001c508841114ad1a3e347872b0736001c5cb85411da90c1e18397ae972f4fec5dd8b969c27001c01c8e909bbb012c0228ddc9c1f01240238e0e97171b645c54e0b968e3d345824bfb97f639140a68e0a97f7052c0ab8e12954f2a9c5fd4f1b89863c6a7abc4e30d96136c14086fe9e9b2c641988b4a9e873be4574836315f5237646e97689e7b112c214936309fd29ee53d878c9e771da41aa4f3995a62b9c568833115c53cde8da843e9e5f2cec59b8b1706622c0a796cb79161e2df41988b228ee31d34a6b8770907b114441e8500992f325c8b04f2b8412003a71ec6b3274d350e6b180831a85338e01a80391fc90cbe88a8ff105e24252192c325065e402c19590a2992f1b748b44c7b999a170c65c4c2b8d0a4b125cac44d08a644f2193c21519c50c961978327064a3fda3e4c1c10f91160e3a68759172909be2c085830eca10fa12fc25f04de1a52600c7130e32160a5cac755192d2e1e6018b870b8610e25c3cc2b180231ea5c2cb87172a07545c24ddfacf6377a71dd381046e1ad471d8e3d0d2930ae6008c2a9e4f073435282569e4b1d341b382c9079e53aca3c4cdb8e72336a791c5bd24813c6e2259284991b1ccca8848e58d32239261ec37521050d661ac83532ad22962601cc8d18060d8c61e46b98eae1ae2646c36719193c063668c268d731d6435c4efd8c922b72646cc3d06ba323275ac6ad0f861e326b3c757079e448477e891a9a57181c6b34bdda98a1b8c055847317b9321614182271f8128f611d8eb485970f341654a19880634aa32dc65b1e012566399876c8d731d3464242cb8e660b2a2a7c42519010b2e165854f0d71216636981f90c710bae45e87390d32192417589588cdf1714a8e454f8cde49842a788591431101e2038a3c9adb19246b64f15891e1234213802e9e23449c807855322513bf628e8efc9e0f4b94a8c8788933b19044ce4f0188664802724ce490dfd3bf63a28ea89dcb1b3415c96e68f470f3ca9d87a29b773b946dd4e2181ae3882696c6830d121be2268c4d1300532866508d2d2102082c8604ee59dca43c41f890ce9df7223c0698f748ddf1bbc6d84d2d842634b277cc36706ba2c42542ca850b5d3bde11081d89d2f3a5c77ac3a5075e2baa779c46526d93bc623295ea9ddf022c0488f28861f29641874eed813207dc0174eeb8d5a1e4a774c4691a653b9e16a83169dcb0fbc1f690be9dbf1a1434586fc9db72f44a8f941e9da303c471f88f29d9b19244f04cf98a4a33e2189c4b306252e6e5cd85410a863f3a764c41b0832020cadf4ebb8a923fba1e9cb0f07a62c8a75bc27d2981121e21a8486871b0e345aa4e7981e639e2297c6cd0a5d370e3548dc29d6b) (q (ReplayFast.packedGroup 6 0x5fc99b4c59817e0eec11b94369813316460446ff8d9a2a6415e86fe814b475c05281a4950724f42d9894c946728cc2d98a829aab3da479a90171496406a692cfe71e623fac5258f609a3f127cb144b3385562cca47ccb7916d22dc447c8b349a1f07545b945dd9ef60cac7b544af8daa12bc2d385dc8d1f1a3c8e54cef8bbe175c01f85fa8c7b190431e8cd68c8b303c2d98c0a86d725d41b583f488431084322940a991b1d3467b937b277931b664688a0979f013c97a4333892e0cca3bec3a51d3101ce1d0877d045a0aac0394a298d3a4ada4e9c0d501c6132a4e2c2ab15a91b8e1b38e2e8ac3271459686e319de15846398c6d0b1a274a2b0d5070ac1271659687570dc633bc8f4891d117a2e7c59b46e38ac22cd41df97d48ac32c5c2b08bcf2d1a1ab459a4561962e1b8c5e78cef165a1474a3685611dfa2f222b0c75723d224843eb891b23062474451891f1186211c1d182ab06660fcc514876b0ac11b8e596875719de47a448e88bd123e230c58b8bcf002e51b48ef8bc886671af434f83a3045a062c155937f138a0fcc37183f7041a11640ab8332983f18ec3209471183d2f3e5768cef179e2cb2677c3cf07a233bc58b4cff8c7619042684cefaa0e2c0a14ec7330e9a5d2a087c145021e0a723fdc7fb1c2133b6354878899d71c245be4ce987965372661c3d115a1322e62281cf19a9319631d84d118c9312660e8497189132262518b0e990f0d9c3b849c98816272263ac5431f2931c606c84c30f31314e615829a985b5b6c0d1421b84365992562c5c115e11c265a985c116bd18563848ac50e1218542e08b3c97f7282c37f429d9a2a542c18b41f98a5a07e414e4bf78e5e4bf493a4bd387a22c225e7c3a119752f1647b8ad0977f2c5c58181d5166d2eee95a87ba968745d452a466b964e19ac5bf4ac9aea2238a34ac23d0d292b1630a8b3e958703b498d425f8b862d22000c00104bd2af60008ed08ddf00043774a9d800236e2542c0011d1d29de0008c8894bb00047064a3d800238fa518c0011d1528760008e72941b000475b40a580020292505c0011b6127be0009606938700046d549b18002355212cc00104b123ce00088f2910b000444244a78002129a4cac0011419245e0008bc48e8f00043a3490d80025172414c001105122a60008d248dcb000437248978002483a432c001243920f6000972e8feb0004b9147ad8002443a397c0012d411cae000964a8e5300049774721800227ba04ec0010139134e00084d28503000414042178002085a146c00105191c7e000964885fb000417e47178002579a375c00121991a5600086ea8d1f0004a4f468d800251ea1abc00106ad042600081088acb00042b2468b80024192343c0010d291a06000872e8c8f28745b0460f80021b2c34286930c1d184e342868b0df1184644c88a88c1f3d5c27743698e9e0da4323876e8c1b2d5c2e08b628b272d742ed8b088a8f31c41988cac89d71d3c27544f591ee2c3a051c00101d6028a278c3cf163913ae35d979c89cb2d548f98b4689a351c459044a386c62de221fcb3709f22d1a1b8cad90b8a2b5a1a2c74d0eae2d52190c3a11e490c7626884ec860b013477642e3950a243214ecdeb1b2500562f7801484bb1efc5fb41e581563bea0eec3a510c9073e1d08dcc83170e8c62940c38e42062a056c6d31479026e2518ef080bf112c6b9401588d630b2003c1af1c450006003825d00a6013400086870d1a1ca4340860d03ba00542f385f30be216a46f580ad14621be46f38d3f01360c742db8a3a802b001c02f8014800f000400386870d02077406181dd1586000400386810e2e0a742a081cf1b82067425087951592079214ec0010336073a0f2ced516720e942da8ca683bb0004003840b1cde17d42f88e64818717cc2f881dd0df23c3c06141dd8c1a197c00085f30be211bc17140a98c262a1a02acd830fa5000638f87290002015402f85e3015102b634380530d1a013427a87290e3e35dc12e804f1c4a379478292a51e31017e0038717015a144402f85b908223ad454b40ad84ba014c02880070e3e1a1c5e78f1303ca1504a0b8cc280ab000412e871f0d0e1ca434080550df200542f280a99aee329200ac007081639bc00a805f80a609741828bbb00a218345158a210b1a505a02ac001000e102c737804f00be09740298051008600e402a809b1b7e12642728e511c3e052c5a14055809a014c6bf8007081639bc12e8f0d1bca12643fa8a0e8003001c20586810c1a1c5c000879514623ad432f80550bde3c4c0e780a9068a026a054c1cf000e150425081a11b8101560008a310e2e3ad43408795270201542f280a9000e102c737809b093236fc2a481a11c0102a6306865f000e102c73786870d1a395c78680ad097a13ac4e180a8815b162c306860f17a6001c24c860d0cbe3c6478284c10a8e33c46778ced14ee2efa02ac0070002183438b8eb50cbe3bfc003840b1cde026c00ac54114b9000634780010bde396405680010d1e005428480551c4e17bc34086870df637747a681dd1532080475f81571c25077638f872b02d2058c63a8a0b153a37da00ac00708161a34340860d0c1e07749278f3703ba17bc2f1871f000e102c39485491c1205a4b378589190e00520eec5ef0bc61a3439485a903b9030e04d9796815b0004306865f0d1e) (ReplayFast.packedGroup 6 0x431ca0688ee811f02348138103008243842a190e30bce43942d0857b1e8205b408c8e852c46124c2be854d11de202c43d85bb0462067c869408d811a4364020818f1f7a150c87185e708ce023c0c894950db23cfc23f84b31291023e0c78fbd0a86438c2f390e5008243847c1812b1b52437404690d9031e3ef42a190e308ce179c0208401011e15347dc9602811f063c7de8f8300824384477880b252642dc043408d8816063c74240418be2438c020868a810f06447a040418be2438c4428041080217c4043823929d9021e2f590e50be2438c2a9814f1f06063c81385a1115d01062f890e30a863ef40c785eb21ca17c487181290b02154c81385a1013616b45a6400ba086002c02085e3010e438c3dc90d88083010430040878016178c2a090e28017410c0a5804721ca17ec2fe800b010e3e0c076808d21b200e42a48fbd02d206540cb8b4f1e82080406d867b09423a4440f845508924a4c87390dd278635e403b408d810e3e0c0de808d011e35747de41bd8a9a156c86e840129d9023e33d96911e8102360438f83029605a40ca8b4f1e82080401980db0cf6208c8e990dd0ab6003c693808121cd021e0a580d52ede207440f87f32526021c7a08089207a5834af68493098e4364b1190dc810f052cbb7881d101206547de88ef1d0a156cb2790dc8083410c0a590e10bfa396c40e881f10124a4c4008041204e021c7c190b71e8206540cc8fbd21a603f44d3958f2b220ba4179831f218641e40b7917c810f052c72d88231112207c43d929301c63a8c74f8715010e510c7a0849f10ba349c05788270a021534047808d007e1afc34f837711b2178448d890b0b3a061c8f985bb2ef62ca2043c7150296396c411888901c612f42e784e309f6124c24f8f4128625ef44f54041a086052c87085fd02e6347c0208f410b3a021c87f8f8301ce50c4a2195b92f7a279a043d0430296438472d8823111220743f980e30bfa124c04384bd09f6507c38a8f82810f410c87f94431f050106821814b0016438472d881d102a409c07195bd1a3e3d042fe8bd102f63e0ca2185cf0bae0cdc5b0400ba04e040c82185e321ca16840058f410cf6022c741400ba04e178c87285a12086002c02095272f9a140c5af803f0c29010682190270bc643942d0800b01e611ac0a580410a1206f40608027010e580c5e590dc837b410c813846b0bc6439402085090b42002c079828f037a229486e8abf26aa05a474241bda0863a9406a81bd1f050a3e35885090bc6439481390431262110ca2190dd1f06035445240418b422fbc25e8041114a3b6c86e84d91f050106081814b01aa3e0c12790dd0ab62f2c0068136801703cc2f190e502963a942a685992c262b7c84c88190f0a204440588131f06021c005883f102e21b40bd85c70b9212f41e790d7051e0a4414a909d06ae270c30b8041057e430a2bdcdcb011615e624f8243a88a02ba11cc54d21c6150486c82392002090c87285fb0bee16040c7964f204e3d04254c5a1011634a2121c2392002438c2a685d30af6438430084570af2063c86e902702060e2c405880f252631c47c197772886021c7a08dcb2c3508e6752810502ba475c13e82391a2a0b543754239a3ae2e7413e815d020a013c75285fb0bee063c9c6819b033a11948e382d521a653445068243132212a411c45798a863ef42bc868b8a8243622bcc45d0bd6438422b85792002053c02380530a9a063c8138103071620240cd8de11e820804a48457b8ba615342f590430d163d042bd88858a863ef2345c5eb2086056406d868b0362409c40f965925263e0c81e84932d1515ee75281952886409c7c180d52c2615ec80047b98f723d04255968a8f73056434590272cb21ee2345c15901b606c42a090d9103a20242a18fbd0d16400408196132b9a153486e84d589aa4d522bdcd15020a0574b6d85750af62212345cd152db61da42ba868a910b283409347b998f23e0a3c2c0e301aa43845a78f828e2b115c225845121c6437486c84e70ad24d52345cea51a2a165650691d687033a940ac81570296054487190c320020dce7de8d15020a5b6c1a3833b0e2a159c34041bda5fa1cbca18411f8452294a040c227045206bc04090d909423d0408f8e848103124c041841a80bf25ac7b4401198b2009411b83bb293635cc35b8d770d16225c9138785110a54ac46f81bd005a2a3405f849300be46cc8eb812702ce570462784bb0a225c2c0408011087a4ea497d4011828e386c12283d9002217a42c0861506e60e0405a9293103e06c46d68e528703036c0698f7286e73d3c2a08f5a802309142fd85e10a9a00447a885411eb900460f280b50fce0dcc85a9157002245a21b9c1e5016a4a4c40f87eb114e2e542ca81b120d9017e1dd823711be31646bb88972a561adca4d8025244e1e1444281bd005a087c54680bf0366063c6f08aa10976577c1ec83bb2d7e06d40d983bb046e237c913821f017e12ec6e88e290702111c2498d73048a43541b9813d00be59b46a5897d0bda18546928d550292360c6bf8c750f72464c2a18f5a9b07150c859405f9c521f1402f8d93216a150c7da405f9b06017c7d14d93840e082488a405f9b063fa47f88f631fde3fb479984c300bd360e7038d830a863d726c1ce05232535fe1038209222535de1dd8c59244e0a2ca954d7385ca)))) (q (q (ReplayFast.packedGroup 6 0x2cc0cd8f63073e003c7c2806b00d2007c036806f048a3bdc6ff8f7723e20bcc1d889c0816704a4bd78f29011a3dd409480b31f1612840c78f6d1dde003c7c280511ef60ba418586031eed02ce0468f750252063c7b68eef1e52003c7c280511ef60084037812b05d20c2c7bb841504a2124c059412baf5e04a67b180b5816a00840378416811b0e7c0d7808d02525ebc0d64129811a04a47bb806d003e076413183ef000104a6046804f1ed6052c0298f8f00a23dec035806d006e080c0958f8b025e5ebc7b185bf02520914401827b11ea3e4a097c0511ef602340278f6b1e5209442df8142825715247b197af011b01447bd804f1ed601ac036808d1ec604ac44780e11bda000409f8f770b7e0914097413f80d601b4131812f84f602d2095c2e9009e3dac0468f63134e200c01a814b00a63e3c0288f7b00423cac7cd95df016b15247c5408d85d2013c7b5814b001e3e140298f8f00a23dec010806f06163ddc046812b1e5209444b88a1f106211243f58f8b2c8202d2095c08d00a23dec0078f8506163ddc1018037009e3dac0a580531f1e008418880dd1f2657cc0438f8a81bb112c748408d801e3e141858f7705d2014c7c780511ef6013c7b5806b00d201b40378de9111e03846f6819500022e747b68103011a37fc1229401105a202456f95cd0ab63e5c2f18f98811b01a403680bf094a0b0c34a8990801f01440278f6b0bba06f4007808d027e3d8a046c0dd1e5200cc0298f8f004202347ba81e50256113c2248f9b2bbe3e2a095c1bd00a2013c7bd8f6b029a04ac08183ed1eda065c7c3408d9e5206f4028804f0bba3dec1038f6b029a014c7c78311031e3db404681031f3204bc40485eb0bce3e4c7cb8457292103760cd81a104623dd2007c01f00da0ba40ef8f7703b2003c13582631f0e0fac000400f80da0ba400f81df1eee07640de8051009e17747bd82071ed605340298f8f1e5200cc11c8f6319460bbc4078f8704c2000406e800f2a8e3e6a11cc2e92f5d08c61f68f8683bf06f40278f6b05e20bb47b18f87033a06840cb8f75111e584c7b641bd809e3dac0298f8f0aaa3e5c2a68ca482875ebc7b1413fa7e6328a095c2070656273a094c2f3134d0486185952c82330d3c49a40ff82d25b6c68a810523ae471c2b38a0c81a7041486440a189e62b7a04dc32b0296508a046c08b1795021e025803908923a42020c15908b63a42005c0d300664a9c85b400180164004000808721c605547de810502b6430c0ac90430082051c093948b033606745ce82ff04e2432486983971321021e000800b20023a94043904302ae05441b990c2810f010481385e721ca16842f890e10002018c0a3800b2002021c2a694fd0ae2437426085c7167e22dc4a4887728a65894b8290d8810f010481390e50b4200040a3800b200204fc0a180fb022216ac0944041810e0104821408787020002040c5670e2d0106000800b2002063c1de81911f7a3e0c7a0815521c6578c2f890e51a5e4382000c00b2002026c8718001204e578c8728041208617f40408f832ede207441b87f31106208c06a810d02c64f74a2f854d21ba131c3cc960d1306171c2278f4121b2167487381990956279cb2887928103043407692fd01424c6caeb95b724ae0634281950713cd000604d90e3001640040b180010082410c2f190e501fe39f47c18b4f040203b42d081731d4a021c5d6850309b2251c4a58b2f21ba0204873844f1d22186c04640ff8136438c00085e321ca16840b980412086002c8008ea5097a021c7c180912ede131c40e90dd102a517c07d8178810f058c0769443019e008cb8991cb238e06942b3859480030104821809b21c6002c80090e10bfa347c2b68f41000212f40b1813f288600acb018da48003010482190e11cb620743f98d1f1e82038c2fe81730136438c00590011d4a507c7c180e72b721c540ef9667104e069c24980012861010604d90e30be243842f390e50016400407f857121ba1304225804b0b2e013c02085a1204e063c0908fbd292a00d47c1812b010e13ec7dd889504024a4c95890b71e81010604d90e30016400407f85710a9a010408c902682430ef427641198be243842f390e521ba1304225800b2002058c2e388b7117221dc63894532c4a3e0c86c80e92636574cb8240418136438c2f890e10bce4394005900101fe15c486e84c10896165c2a6816302e653f48638b3f116e252443b9453008103fe04d90e30bce43942f8800b2002058c0278121204e168408c8fbd01fe545c0a18029153604a6005900102224384752857b1e82067c869812915e609f448689e882530eb41d78adb1a962d8a08cc00b2db6400204dc5431f7a162c11c800b2002150cb6d8fbc811f11b46994087893e021a020d6250081023606d80d51e8250c47c14041882a4362005c00b0082023c7de808d1b96026a046c041011a0464871808f1f7a150486c90e108ae0594813812921ba06f40cd8f410066022c52580af1f061fac3f8804d01d2229cb31889b1a1a08042808655249a439a0dec49f013504a6020808d0232438c2fb808f1f7a150486c90e108ba10048718457204e08e4b1195b5087a124c7c184bd0f5504660478fbd011a409c081804121c2179c87285a10af6026e0cd8f40811f0234813804121c2150c87185e721ca023c86e84c10ab6) (q (ReplayFast.packedGroup 6 0x497c01d833911420e941ab898f16425dcc9b48336872f014c0288a971d5a4ce431d97d115590e0631d8be086b70f2c910891b0faa002c77289970762504a1a7d10b09864422179c3cb149229349f1891b0faa22847728984854316e449e4031847a00c2139c3ab131d017e21398028063014402686cd0541002e179805f00162de43e18ac080170bcc02f800b0062000c2de925d123a22f4029804d069e26044b7968d04e50d3e179805f072e0d3c018800b0b7a000c92e891d1146007c036838106b60d8c1de87c3078a51b44ef81db07290ef6028804f13ca0b5479d854f14cd0e5e52687c3148d0e06018800b0b7a000c92e891d117a0d5e99c8954869f017c179800b0062000c2de925d123a22f44b782738f8626ec1b393391515017e179800b0062000c2de925d123a22f448f88c3119e1d542f2805f069e19041ab82730702243c9de89aa8703014c02793bd135e005c4be938312ed09ce320925d123a22f448f88cf00a2013c52689c12fd61ce447f8a67282227941ad8f3b0ed21cb4139435792de1b6c0348051009a01b4a36968d05862f7a1a7ca4915820d3ca36899729ea2a421a7cafb1522014c027935b2e2e298c4cb897d2705017e4b3800b0ba600c400185bd24ba247445e891f1186190402f8ba30d32477c52b42f380061e1c3cb946b00160d3c1ab8373146e173417943738b9e174c52f8a51204216dc50843578b720d3c0058031000616f492e891b0faa0d5c2e78a49141e4e1c450898486af153400580030f2e17844b1902112790d3e001800b006216d42de925d12361f541a78357129a17344508987270e16e4508435794fa1734531434f92ce10942de925d123a228c640405f8546014c028804d171500c6005805f0062000c3e185bd00a601441a782ef2fa218ec1ab8a49149a273439992cf28065a1a1abc5cf20422a0a1a7ca43155a173c810833794da16dc510403180be002c029805100da01bc1a78d8f0062293c36886690c6d00c6005805300a20d5c0188a490da20cdc31b403192c61d342de8053009a490448e88bd006234dc526972513560e049de40318b7a490448f88c306e6283c34e80310703192451f403180a201340188017054646944c243738b7a490448f88c300a6014402685d30da218dc277863b06e6158451743738d3a290401843579b1e48aa1a7c5bd00a601345218aa51552175c4c08ab10e9a490448e88bd069e48ac556434f86e65a349de89b680bf002c1a793fd15522ac42de8f47123e246c95a87d506ae0dcc3e28aad0e664d9c4c7805f136e0f0454386a10b724c4c510405f8b7a3d1c48e88bd0e9a017c8bb43738f862a943248a8686af16f47a3891d117a247c461874d277a26dc1ab8aad0f865c94b468aa514421a5c95b43578b7a3d1c48e88bd0e9a017c4ac434f801616f402980511b1e259c1a7863b06ae1f0c17786c70c721c8c1b9874b00061ccc3628f471d5e247448d836706c61f544eb89a325ca1a841cf8cde86e72b344f28a970d8a0d8c7584357866e0d3e02980512cf90cde036806f0cd10cce3cf88e3002d0bfe4b782f38b6a253202fc58d0b6a296c2e68a6c80174ff400583330b6a0bfc56685c30a3e0bcc0268053009e170c02f84790a9a2f3c2f98ac112ca3d1c262961311590cce005833312dd0bce533806b00a601340378ac10b360bca199c94d0006014c02685b909da0cdc199433180a6013cb99852929e624e42c48a2b06621da44e54337896a53cc49e43338b720ccca93893c866705cc0c3830783ba24e217fc04d00a613b44a0429180d601a4036806f12e5002e026805309da01ac034806d00de1f0c3df800b0b1617cc2cd912d27060b0c00189410d8a0bfc4b2829107d20fc419982ab060e265a199cb79060f1cdc3b8429180a6013414890da85ff1f0c8969383009a014c27683e32e6653cc49489631272125c49e400b809a014c276806b00d2013c036806f0b02002c25a89728017014c0278581128a002c026805309da007400d801f004229145bc82f38b1a4552005c04d00a613b44a0806900a60144021804d009e01b4037915500be053c2aa8f8d215a453c27c866922b21b7410490db00160b0c7a9967d017e042a177c05300a21b1cb3f42bf8d8a3a4a158c1a92fa606b2157c74d2a02295214ad3d308de484410e87650da2218c2cc850b17620212148cf810986437a147c0f3018109c61b387330ea20e94338887111fa0dac1f983f5277a45dc070845b252909ae754887111fa0fd41f9836b19b60abc158858f1d21098613e8a930d0109463a290588193174406442398d3a4ef4a7192b684631b243d641e593321a020efc77f1b7a1cac282894323a6183a0dec48918fa0a0496b414388fe265209fc6bd0d3e0aac116879f0746062c4718bdc825f120c8db937082572bac5928b2115a62c7c1b38d7482531a3c2b99396816b1af41e7833323f502ce086938c811b269454e4081820a0504b3a8080801f02347c3800f1f0a02d41838f62811b04ac1d2812b025202347ba80b3032204bcb5e80bf0b7227c2097c12b076204a40468f75016606449dd897e825702347ba80b302522e740c8812b27762822095c3a3016604a45ce802100de266c05f8a97082a28bc2088f8a825302347ba80b303363d8c0288f7b009e3dac09485bf25da3dda094c08d1eea) (ReplayFast.packedGroup 6 0x253402f85b512dd017e0358069003a0efc5ce8d4b2e2a3a6a01dc5bd02e6007c0c38939079e07744b7803b10d624849f1896680774fa49bf892d28da24a2018c06900861e346918014803f000c148803b003e25bc0188963003e00c408c805f0792002c27b818d00a201346fa418d873e363c151895b0d762674659873b1521017e1e088f700d201b4161805f156a07644cd405f80d201b4161805f13be280c4c992cd10d624544508b788233046400f88f713ca28240ea8ac0823300c498a8963007e04641d289388233014c027911f201e449c2aa89448127429c19590f480631dd400f80310232355c0c38092823300c400585110a121e0400e801b004212440c6869500a201341ec829680634fac3ba801f006248fc049c76312de259c124893480631dd4364800b0a22007c6c78781003600842f585d12606024c018878100d2007400d802100da09f41e080c1034a508418085330d021ebc08c896f12ce09264a282cb1271024e0058511003601b403781a9051e28f433297b880631cbc1e4401f803e352c034806d058600c40298051009a175c7184031803e002c034806f0a324afc018804380d601bc2f182728063007c037800b00d2146495f80510e2601b40358b9d06fa013c38d83550042105c00e812700da01ac1be8f43180d007e5c78d8f0f02002c00d802100da01bc28485110d921ab446e84910d0e199437791c2801f348c28c400b8016007c018809305420bbc4b1804d001e014c02882491a9628bc34e8043054646945c58297155a29341e5921509f2247c8a988c306b64ada021c6bd00a601340218a4d07260e442de88e322e64d7c92e89e522da2ab2021c04303b50bbe4b1806900360084036806f0586030400089c5082a369a049c01f004201bc20b8092849309246a58acc849301a403682c3133e07661558000812701a403684bb1c564ebc05f897880bf000415589288087173c6f54031803e002c6c7806d00de199c018809312c6010c2ea8967128a256c320805e812700c44b18053009a00fc2ea839280bf014c028804f22ba486c2aa865c8087014c0268392806300c44a0403b87b2109c68b883c8063175c6f5401f8016014c026803b0492024c00f8043257659143b18031084e600c51b8a49139a0b2c4f9404380a6013402f8a4f084e345c43283cf13e5007e124803b0db6002c0298021009a01bc00791332262112c00f8fdd05de124c24c8415225d007e00f82e90076002c89980532262112c026800f01b2013c80882490db6269c401888909fd007e01d800b2266014c898844b009a003c06c80512152013c808809304921b6c021801f00da5ebc7ee8035029216e427e8f1b112a081410192930002422c81e81d904c63d2a177c0d909fa224c44a87f32526507c81e902b032a3d2a049c24900761b6c005806b00a60144021801d00420134027806f001e0bcc356978b05de049c97684171f5e0c748089133215244c47ee908b225e036422580fd029206dc10183ff00ce1f6c78d87cb111a1254208849b012610a446d8a9e863b0bcc17786ad00a601342138865300627cc1e78a4e85e70134029805f1499092601d800b009a003c02982f3063a1b5c77284271a2e23dc41e8249125224d449c94c312cd0c76035806900da01bc4b984271a2e21941e7893885e744cc261913085df01b40378d8f0cca1ef201dc00b0076013402985bd09da0e4c4a04273a25a166a124c051009a0a8c62940a98d9a314a01dc03b052202a44a0800b12ce092447b893484930134007806b00a601b418f837b06c60d3a054c03b00160134029980309120c74810806d00de28cc6c786648077002c01d86db079637ac810804d00a60c7431d9803091202a41248a7d0b6628aa124d3e30492247445e91df06e5092651781db8b6629fa054c04d00a60c74365898100a201b403786650c721c4c3c6403b801600ec356978b015229244d58eeb077e50f44f940a980161ab4bc5806f0042105c00e806b024e013400780530152130c6d18549227902a60ed802100de105c9769145015242420edc04d001e01ac029806d00de0bbc363898d06f2166c1a7833922c102a60299153009a003c028806d00de19948b2835b015100ee005804d001e0f2c028804f00da01bc1799221123e247448d88cf117a00ec19b81db152e0924261901d21620cac4f282ef0cca0d5c556424980a6014402787b511d627941778aac83b71d343ea92b50016013400783cb00a60144027806d00de076c139863b0cca256417786c7131a0ce42618457215e1ed4103892304910ce60298051009e454c80e90b10aaa1bca139c7d500a601440278dfb2fa2255c54392e514e20e7c124901d21620cac4ed96d707aa09ca124c04d001e014c0288043009e03642619019215e1ed40a693f483b71ccc467877900160134007805300a2010c027806d00de187c21093250cca19740a68357124a0ce41ad915301b212fc5e087dd0fee20d412481db1e0d0926005804d001e014c02890af0e02007c1228c83181a4ffc7088f5483b7014c028801f00da370c0ed8add17ae0924606435b8986188c85843398672502a1abc63f11d60ce62619164866f0d6c560403b8796488448d87d5123a22f4362804d001e014c1a78967079601ac02980510e9a0e5c3998eaf0c761c0469697d10546))) (q (ReplayFast.packedGroup 6 0x7ec05d8e3b054605c6325897a817702ec0ca8ddf02e238d400f443187120e6c35e812f2bf20f2c1e39507051a1ae48f3891d117a247c46192b50022158434e97bd1ae600ec36c83990e621c6c3898cc7046e1b6c1f681911bbe47f40e391cd0536138431c864b0c32332c5b543ed873657e41e595070d721a741e383990e261dfc71d82a3050625ec31d86350c950a360978d732f7a00ec36c83c707321c6c66395f92a0e08dc1cd86db0d6a1dfc2e99493051a10c426783ed1c760ad41a783310b3217e21f6c0bb0322377c2fc8e350b322afa1c4c12f0d6a000cb8041fb8a0e11c42f284ec825f04bc0018d4a825f12545928495025e2d8457d83890b8616f40fd942f168d07ee16483c707321cc41d083cf0a3e1c443aa87590e3216cc67885611a2207ec6394389879e2bec1d082c907361af4a4087a3123605cc8c1838904560fb421fc5b3166d04be24a839b078e1ad49c187130e321cc46a58d9b025e2dac5928afb096a1734a7e857f03022bec36d8b37087e0e8420891190bde29940938b9a896b0b243028b550ef21d5c28e929b123a139224dcca9287a307224ac39b078e1ad424a849b094750f458f449b8d6a0f1c1cd8af5092b125457583cf04664f5224ac6490d321cdc3a686bd06ce08cc4df94a529c9122ea1e8ccc8737122c5bc946d1a9609741cd890112c2257457c8b6903962c8a1cdc48b16be0f1c1cc873109162de424a8b0f1a9609743df849b259e246c90183d128da1d3438d84a3054208dc1cd8173092211ccbde93a489472c3c251837507ba4e7475596f489372c3c1e887090b7a3cb45af82a11ae6170c47c949308762d1224acd4b04ba51b42458b7915f250f4a838b228923147c2d2448b878e5f52235c3c70d6a1dfc0d680bf08062af21b7c7130e360d6218bc2d504fa5b6c4f78347062d075e1b781d7072911063b48a0c884f16cc59a43ef8212049a1f6c0bf078e50dc0d481ab005206cc09343eb94ca180204bc6c70a2a025a199c6bd06650f8e1e28cde83971cd43a683cf07420b241b38321039e5ab4a7583bd02b221bc47d81cb07e64ef4070864f05650ef616483cf074233144e842a1854200421d5c5d305290e5e35d83a513390e460a592a902610a5621d829486f3058c183426189ee45cc79185f6806300c4346400b80160982008c00b0021029600580a486e7002c37f435b80163d320b5c00b02d50b8e00582e286af002c297435580165eb215ec00b05790d3e00588d48673002cb7d43378016399a19ac00b0f610cc60058de0863b002c6ac42c180160b02166c00b05990c360058538860f002c5164301801626a217fc00b0cc50bce005892a85df002c19a42e180162aaa150c00b10e90a5e0058ab28523002c170428f80162aba139c00b0f5109260058aa083b3002c4de418d80162a6a042c00b151901be0058a9880db002c549406b80162a3a034c00b27bd017e0058a8880a7002c926405180162a02027c00b14e9013600588e88087002c535403b8016122a018c00b14d100be00591be8043002c017401f8016021200ecb11003e2c4c010803f160e16343df85d713f633bc8b38b0d27ee190480f91df0ab6007448140218daa232a00fc797003e2c1c00185de803f1e5c00185d70a9a00fc25785f71612140c2db8b02803b233c275401b8d921a1a007c6bd0881002e0078945001600eca7e82fe8017002c00e801b0bde17a45e7401d801e251200dc00b003a1acc356801b0bd60a5a00ec00b00a6013c3c6804312f9003e00f800f23e6246c3ea800b003a17a42f584bd0a9a00ec3cb85e1004225bc5d4801a804300ec005873d26ce0a8449485112e6e310c4b1401d803e003c2e2803b0016008400e803112de0bfca9382a08043007c007803b009a47cc48f88c30d8a12f400584f700d201bc028851912c6549c8f282ff12520f1c01040518f8614440ec404d803e003c2e2800b0be217d400ec053009e459c698915a801f250400585030a12017c01d806b003a06340078127009a26240d3404d801614240078d23003e1e5c035806900a20134027806d0bea559c6a597010e261c6c1be82c31b21063612482fe80bf092400585e90bd6017c28189e7003700ec005806b003a006c5ce8d4b024e0a3c0d2405f801617ac2f48249003e28ec2da8a4d173a017c0c64249807656ec4a041db8d6604fa08cc74d118100ee00f800b00a6013c01d811903b61604124874d0eae298a124c03b023209243e1800f04e60a4214bc06900de348c3598518801f002c034806f2e4a003cb46429182e6007c4a68963125a061c35e8c47127109ce08c803b0016014c02781db0b02007c13985030b661582139c59d023200ec12487c3001617d4035806900da01bc01083bf06190086036806b00de002c03485192e4a0df435981db003e1e5c028801d0042013c3ca8417024e1c4c38d91b306aa358c6dd8b87180d092600581db00d201bc2fd81930f263bac8f8800e83b717bc0184119807609244b785b5003e076c08c85b90662253208cc173003e29440c384b50231076e005850303b616d42dc801f142e0cc459641db94ce28bc2ec81da849309240c382fe849309244b7854d003e12d40b983068493002c28181d9854225ba0c6c9f3135650f4524411993ee0774533403b801617ac2f4806b00d201b4037803b061a) (q (ReplayFast.packedGroup 6 0x3b5c765939f0265055602c8df902c61524b188ec6825304a4723834b1d860d0c75380591bf205540adc5491d8d0556233814f02a70f94746414f8432013a0a6c5711d96012c02b8063089e57f2094c34b1d860d0c1f38ea6823f038c0708ecf1d1a086418340af9b3e081c1068e771cc20d241a681e480c71824303854d0ae23b2c227842a80c308141048e8d06023b6202ccd9f01fd015e305860700c2015c723815102ae052c6fc8ea71c2a016418f834323ae39dca27811e80b3015c723814b1c2a05446fc81571d4e056476981471b3e020202bc06300ae02cc70a8149031e37e202bc06300ae3a9c0a9814d1bf2345470a40579c66015c6fc81491c2a055476980631b3e016413e812880b3018c1ba405780c6016c02c80570c1618240cd8db50116345470a814f02063b4c3e387e7015e127c099c5f11d9d047e3058605023d018e02d80610c16181c18f80631da605540a7815b1bf23854753818f020a0d0c1a38e331cee07a441c92930265047e174830b023d04ce6cf819b1b6a022c05795ed0926127c7638ecf1de61c5a031c0631c2a05246fc831f00b6016402b860b0c12063c0cd8e331b6a040c04587c70f9e1f9c40795ed02663b1c2a686e0880f022c1d3c19b1b690e3e048830f831e38ca08fc1d31cc1018e18f805900ae018430586090c0e047c6eb806301f604340828e331bf202440a987cb1d4e20e41a181e91ced018e18f806300c2051c6cf860b0c12181ca8b945f238e15342b38ecb141a10ac445883f03d20c3a08fc06300c2051c6cf86090c0e03a408f951728be471c2a685671d962834215888b107e0dcc187ce7706863a9c8eb81531bf1047e0318061028e182c30486070056008c09d8105019e37e425e81531d4e0d0c1a38e7703ce210444684291d96118408f830e86e7182c30381e686cb1e3435a8adc86531fa472d430d8d76539217dc0e318dd0a3604580df0af1095e2988020847b1ce41e78367137107ae1e7822d07461aaa0ddc6991d99045e83a81bb0d5e045c92791d300061444357847f30061b2c96b924514ba0a1415d84690e3a57120efc7c303bd045e0f590750376167411e82570006144435784b1275e045c3a486911ce234b41138297051a0beca7b81b3033657dc5cd8c071e3a435421c42fb8d5e0af69a5853d06e50a3628886af0792067c18686010aca178208bc4810d5e02e428886db0f86531c8f8825d1ce21c6438d819f0342066411394cd0c024d2ca4482bd2dca058c08b802084af06ec83a81eb047a02f420591d3239e095c3e1851123e2067c300934b0d5e5c04055828d054a3022146c7c323e20e7c357828d154e0a96366916d2a36484c613428d8efe45fc46388491e4e08ac366868684af1abca0784930b6a316c5638acb17fa367408d886519cd08f683a81bb000627620f5d0750376000c88b411b839a1a9408d92d2837715640dd907500065c520ddc55915fe06ec6708007177a095467241bb95fe07ac57383a1059241d40f581bb281e07344ea88451176214c8bf854905f506eea07849318aa2fe49168abb156e1a9408d92d316f1046e29f822d07420b2428f86050ef60a94154823d118a01d4207840d10aa213c08d884723221f9408e8f27259a0e3c203828d02ea1fac41d81bb0f9908f615482a50a7e1a941f28365297a046c434840f2bc907ae2da81ea82ff245c4fc823d27ce1b341ea848502fe5e0c01041eb800e2e0a0ddc1eb0fc5046e11683a705920734352851f0e861f7c3e987eb1056101c08d843104ae211442188bb10a632f48c882f5071e52f40bb832903d618740dd840d0f8d07ae31081ea88630a340574407845a0e9c16481cd0d4a1d0c4e386c302ee02ba146c3a701160a321f6c5d3078f0eaca82439b87765aca12ec25d0d5a1be21ccc25519c10e2612a8d7a86c308b416484110f76353c46288bf07ca5d72146c22d0592271c1c78869256a15248bf41ef83de0712145d27103ee4a8c14d42378f7e0efc4834235958a2bca0fdd62328524d5a0f9c5292f0a002a097d3fd025d05c607a8d630c0104be2dc812f164d051631f864119a904be5c78b9d11ee001c592812f092605c40f98eeb073e19140a28361058e2c7c2d98411118a2eca0f9c5b3199905c62a6803f0b1a0dd446981458b663182097d31516350406399950926cd02ee1e78b24807708d40f940078d6a5a340978101025e004448083c70d6a1dfcb8083992bf2331c01d80bb028a17b42f280071c7606b450591d7080e25f2003c6b5025e5c041e3803b017605142f285ed2bf20f2c1cc8713198e541c1ba839b07120044480877f032a001c1518a0b05160a0c23584070c72160c0b8869d0d32397c6034007825e00eca21839b0d6a0f1c05d81452e0217b4a8391fd239a46940034145825e331cafc83c70732541c0088d7312020e6c35a877f2926101c6cb8a0b25e6001e36d865f06ea3d0c3258007209d02ee01d812f2bf20f1c1cc8713198e541c1ba86b507360e2400889010efe158430a85e10d7202ec0c88dbb0d3a0f2c1518a0b05160a0c4bd84070c72192a05dc12f00220e242b095f9078e1dfc71d828b07d900ee09795f907960f1c1cc871b0e26331ca8383750d6a0e6cb808389002208dc6b986db0efe1b64bde803b08060a342b081450d721a7421885ed0bca138c26f88590cbe) (ReplayFast.packedGroup 6 0x3a9c02e8e60808b00a470a860708a6114422a84491da63b3c76c8ecb02da03dc047816b1af239dc7538d071cc100de0148e15008e182c304819b031e36d4719808b02061f1a014c04900a6056c0248d15008a3b3c01b8e8d0c0e181402c815f27ee4e340318899106600a476c821308b21b7432b4029804600a40158df91b3e032c75383370422054caa38e6080c7012402c938d004600a401593f702be018c7198d151bf2367c40180811db2032c75383372a8e572c73040cb8a5a30fc16d82fd0eca59a2040c04900b24fdc68a8df9006a00dc74680451d9e0394109814d009501660318e33009234546fc80371d1a391c02c880313da0fc417483751d4d01660228ecf009218244438059272e24ec2a685711dae4e7c7654063809234546fc95b70097150c76940458092032c76980451c8e02cc8e58d15005657cc0d54045806e3a3407080cb1da6058c02480571b3e182c30280451bf2041471696750ace02048eb8ea705d22a7410881b1104a3982022c1a31d96012c01b8e8d01c2032c76981630092015c01a81b1103a220c41585e31dae018c0a08dc5008a00ac71995f3011636d2031c1630c12181c2a68063085610bc76c8065098e0dcc6eb8e77043a2d3a0d1c0cb1da615c44d640558c12181c226805482c3100426b948f09ba18bc0e092fb0d0d04e61f88ea68197012468a81e480a734546fc4037806e0584753804900a638b46fc81391da60de472e8201043e38cc0658e60827301240298e2d03c9014e01b81611d4e119402980f902c60de402f8e170402087c76c8e77027239820b0c22504e9014e01b846500a6153407c805702ba0d5402f801f1c2e3a9c76c8201043e39dc73081391da602be3b5845b0c22044201bc03700b3012468a805383ca3b4a022c60b0c12050407d87c72c7100de0578e4700b23a9c767816308ce00dc76c82271c96014c6eb80f11b6a166c304854d0ada15c476b8ecb1c061ff49cf403782c6038c02480570c16182410a8459006e398410f801f1a9a03c46eb8db5008a00cca488089029a1f1c07d8140806f08540248037029a39747168e331bf2032e0658152815f016475380490c0e18140578ed308ce0c04027814f1db20c9c10f8e771cc204e47168df905e249a209cc0370c0e1814031814d00ba222a057c0f502be01647538ecf0c16181c0578e17003e39dc10082271db20444a3488d0815f115c0af80490c12181c234845d1db23b2c088941511a101665d2804980ae02bc73b813902c2068c7638049040208241028ed91d1a014c07a80eb01e2391c6eb8c791b6901260d38df9006a068c763813902c202bc73b804900b23b4c18f80570c16182430381e9108220ac41f888d03a608841318e8d04ea3b3c22b94910fba36d406880d91ba2375cb178eca84eb119407c827484c704e40e98221063e182c30380af1cee07a441581a71bf200d40d18ec7067e3b0c02480591da6015cb388ecf08ca2a541f48e4683a70c7c3058607015e39dc0f48839105e068c763813902c2016476986051cc2320c12281d308ae116c7678ed900be08a4746827b049a36d2101c82f25261814b2796231b6a124c42d41d3863e182c30380af1cee07a441c882f0c0a398464181390676069c18d8841116a20fc6fc803503463b1c0b0804900ae1f7406882c11db2195c15693311d19069e09c80af1cee0c7c30586070c0a04148eb948b05d2398410194508273016476981391bf2069c2a28ec6834f3a9c0578e77040e0c7c305860703d220e441781391bf2054c7308ee700b23b4c42088b502223b642349547005a105a0a9c60b0c0a0bc40e9413980b23b4c753831f0c16181c0578e77040e07a442088b502223b646cf81a31d8e02348eb4135844e014a046c469072a023411181348223181c302876b042a116c32c40af86963b0c1a18ea700b23b4c18f80570c0e18140578ed90ed6085422d8659116a22cc430836d07ce0f941748e471d1a475c0af80f5043237e400f82f11cc246ec1318db50a8a3b1c22e84651d963b3c0258726815f0d2c76183431d4e054c088813b0272017c76780af0aee14ac76581a701b2037c6eb83051b6902be02c8ed3022204e402f8ecf08ae1534057821d06963b0c1a18ea7069a0d246cf860b0c12181c30284410d02475c4cc8df91cc20bc40e9882d110610ac76583e714a603d47234111869a01647698d9f022228348eb81e58a8637e2088c34d0692367c38c811103ca069c7658463134107961a68d9f03ca3b3c07189b11c8d079610e846d152a391c06a82851bad069e02c8ed3089a012c05783431d4e015c6cf860b0c0a069c7638259072a39848eb80371bf21f6c1788e18834f0164769844d00960c7c02b86090c0e00e4ad7806710be2234215858d0a8a0db46338df8815f0d0c7538d9f015e083410881111cc23a3412c8ec703470164094c5411da501660b180590252068c73b83431d4e3b9c10a820d04223b647308e8d08de34cc15b952c834704a46cf8207040608240d18ea71cc23b643b485670ae211bc3a341a3840e0824099cea72c563b62094c129026601640aad5d7034d04a6099831f0c16181c0948e7703d2210444680590c1215342b685711dae3b2c9cf842f1d9e12f42638dd728862b0c0d14133863e182c30381291cee07a4420888d0c1205542a6856d0ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x38cc22680a1008900be02480371d8e02ac0298e61005e088402a402f8156014c7308065006e3b1c0148e151b3e182c3038ea7005e015c76c95df005a101420081bf2f6e278c7658681011a1134022862d111639dc41f8d1880af00cc02b80ae805f00bc01b8ec700523854023860b0c1200ac07d81072bbe38cc76c808b0fa20442032c049006e3b1c6cf820100aa3a9c10a8211040e3b647468e7700b3577c015825880ab059ca4581072c5a06a2029c0371d8e01242328053041608347468ea701f20d52029c033009200a470a805700a63b6422d80af1d4e01544118edd0bea19ec7234055805e00dc763804908ca00a470a804700ae1f8465880d106aa3a32029c02f009200dc76380291c2a011c30586090c0e014c75380551c8e03dc0b2818f1dd238cc73b8103011658046834055806600bc02480371d8e00a470a804700ae367c06d805507223b2c18f832b02c239da029c033005e00dc763804908ca00a470a804700ae059c0b582ef00be391c0688e8d00aa06c47658203103d00ce2a68049006e3b1c0148e150aa6155476b84d51d9500be01b8ec7009200d46fc80331b6a014c76980f30956181c4ab846500523854b27809f1de6532c765802f0b0a3b642aa8ea70ed62982029c0f308ca05a404f801e809300dc76380291c2a3b3c0248ed308ce014c72380e300b200d40198df91b6a05a40ca8e3300c7518cb09405d8eca166a02cc0591b6a3b3c0298e4701c600dc76380491da6119c0148e1500ae127c72d8d27035a15340b4859a80b33b3c0298e4700b200dc7638063032a37e40148e1501fa038c02b8e5b103a208c40488892aaa563c2a6805d1d9610049aa9623097a124c42595df1db1018e02c8dd700ca37e40148e1501fa014c7238dd71d9e00dc76380491da6119c02b8e5b103a220c40495550a9a018c76593551f72179476e40638896018a032c0531c8e3b3c02b81951b6a0ca485b40599d9e00a470a8e33020601946eb809100b101960298e47005238547198ecf01c600dc76380570ce619e4033808b1b6a019440b96131cb656f42a6881d106e017476595b126aa3b5c25e85a10b9647740bd405d9d9e014c723805701c600dc76380491da6119c0148e15008e0374100805d1bde3a340b78289050a0c92033c0291c2a040c023860b0c121f2c032c81f00a6391c76780571cb5014e01b8ec700923b4c2338ecf0052385402380570c1618240b680651c66040c0298db50066037c04587cb0f8e1f9c0338dd701d2007c10087db0896585c3158eca80cf00a470a810300b1014e029819b1bf1014e0248ed300ce00dc7638ecf0052014c70a406782da00dc763846728c5019601b8ec700923b4c0148e1500ce179c76b855b00c9019e0148e15006e3b1c0c78df91d9e014e0298065a3a63b2a029c6090c0e09e2024c0491c8e150c6fc80291c2a014c081830e80a7012472385431bf201946eb805300ce063c2038e3280a700a470a855300a63b5a033c0291c2a011c30586090716202c03387ca80cb3b3c0248e470a8637e4032805900cf00cc1d3405981b200dc76380291c2a011c02b860b0c121f2c02c880b097a130c0968ecb0a9a4d52032c543071e37e202cc60b0c12031a024c04903c9014e01b8ec7005238542a685552b623b2a024cecf01c6115c01b8ec70052385402b81b1103a220c0228ecb2c46124c41384bd26aa1534b098d2700a638ca022c6090c0e15542154037825200dc2a48df8806f00dc3048605008a3b6422a841300c20122022c16900b23b3c02f8e8d008a3a9c1f885f11c8d011602c8ecf0c12181401b8045082605a417980f3094236d2030c5ef1db901663028609006e011424c841280931264767404582d2182c302806508a211247678ecb00be3a340248e47008a03dc41c8d79105e39840e8824d074d01260b4805f1d1a01246eb8d65027101260b4805f1d1a11bc0148e1500920bbc6998ea71c4239da024c60b0c0e03cc6da80491cee1fec0f3404981e636d40148e1500ae18bc024850d27550126317965b088600b42a684dd063e1fe4098403790fe21e4440883f0fe6201c01b844700ca114c22884551da63b3c76c80491bf2016407680f31bae38446da40499012012202cc0291c2a182c303816905de34cc7538d191ced01260148e152b1e269c18f82e906ba4bc47534037806e391c43c8809005238542a08ed30a9237e40b4804901c2038c08f80591d1a3b3c73b8e3306b6026c75340498a9237e401c88810a823b4c0148e15008e015c033820100923a34108820b1d4e398418591da809300a470a804700ae220401c80670402150476985491bf205a442683071d9e01246eb8d4d08de3b6445580608093150476985491bf205a443e87eb10f2220c01c80631d960124078849d1b69018e3048607098610a2030c2851ced017610882130265016606d8053832a36d201bc8790072014c7698545006e37e2029c87f107e011443e87eb110221e401c80291c2a011c02b860b0c1217c4767805301a203d407480ef00ce3a346eb8db500c2084410580b1011239dc7538e61048a1f1c09080fd1bf1014e2f88ecf02da21fc41f804510f2220c01c80291c2a012476591b90bce3b5a024c88110fe00a470a804700ae181c3028461157e080403380d901ca375c7468e4b1c2e01ac10f8ed91cee) (q (ReplayFast.packedGroup 6 0x247ec8149006a011c0d88e91103a0034404912311de178c2a691290ab6152488f89ad223900360029057006e00bc80780091fb205242258459223e44ac0d8881d101223bcac7854d008900162f391290be2448c0b6802f201e00247ec80fd029215240da911d08ce007c10080492052474c88f844b179613042ad800d026e0012024c467036a179c89485f1224606447a48d2f1f0e525436c8c15262e352425940098012015c017900f02060134024805322390126024912300960024017900f0be2449c1c595cd1e22135488f40538012012489185410be2449a026c80b102e00bc80781030092448c004819b1e92022c0bc85a10bd644a2024c0490012179c017900f00b240a40818009225216840cd828d1e910126024912708ae3d2406f849f00b240a4b0b87f1113613ec25e802f201e1fac40681030096573488f935500a5012e025911d009a1504893404d8012063c814804b223a1534017900f03363d24250804d0bce44a2026c08b020616843f6404b8a9a0024017900f0096063c81481030be2179c8919129009a15bc88f84c1218e22dc45c8877101a22249cf812d07fa016cb8284932bdd0136004804b031e40a423385e722521684017900f0be2448c0818c190336124c7a4808b01be090a025c009009600bc0269129224e1534004900f031e12a48144059831e002202bc18f20510136017900f0012063c814810300923d24893854d0716202c949808b0bd65874891404983360026004802f201e415c0249127009a40a401b96130a9a155488f860109aa014e2a0911c809b415c0248009005e403c30096591f0e06546f98f488093012488e846720ae00dc0b4802f201e01340319028809b012488e846702d2166c00485e3224606547a4849f20ae00dc2a680528093415c01b802f201e01242a696132052065402b40498012178c891849908a2415c01b8169005e403c0a580570362209c149881f1046080442688890092393488f83ff0986104c7c3864d0099015e00485e32246415c01b8f4903521264228802f201e052c0d888270526207c41184bd25262224ac990b71c9a3e1c153931d21a5014e017900f029606c4b098d27205206547a440098bf600242a69129005e403c2ad911f009305a42be4045863e00bc807962b237a024a004c02f201e415c0a580370362207c949881d101217ecb099555205200240ca8f492bda349c88e8493271d00be024802f008a17f2026cdef08de44aa022c04d224e058c022966e806f038c01b9122809b01240179692808b012482b80531fb20544017804d0bfe15c488f91230a9a112c022804920ae396c413881d0926220ca299615223a0ff4b824053809a00bc02485ff1dc603fa026c049005e17ec2a685710b2e447c02490571dc603fc7ec815102c600dc02281b1035a20740798883003e260c04f911c808b0114024802f0bf50116026804500a612f401791290ae2447c2638f8728862b0c0d54053809200bc2fd804d00920552022c049005e44a489185ff098218c488f40379dc6038406d80d521a63d247c380370089013677196db097a00bc894804d2246014c7c384c7223e15dc01940538092510c56181a8809b5b6c024802f225213dc260911f0ae217fa024c049009a00bc2fb404d8092449c2a18fd9009a01248938ee30a824474232936d0065013602491270a863f64771850f0a8200cc88e8405082d012e0cd8f48809301240af96db1fb21524b18911c809317c4891815f005e44a42a685970ae2447c22584c10092013400080e5009603bc0348a590452429c89586dd0c4613fc9b1842c809343d42b385731dc6014c015802300160122029c02f225217c4891854d0ae2447c771804b21ea159c0af813d03221104814817d1c39012e8658f48809300bc894813b021a40a40be85a1180500be01785e700ad00ceb6d80491a2900be02c911f0c62415c025802f19f640a402c911f224e056440284e7288630b2017c059223e012c030802f2b625b6cba0402f80b2447c0309127005e415c025805306225b6c0194061a0ae43d40ab8059223e012caf19029100a1184ada802b2b8d016603090f500ae578c81480591fb2415c0a8816300a610240d892dd103a20843f98d850bc644ac891846f0446577400f83f11f0e03ac869406180ae578c81480591fb2415c0a880350096014c0d8881d10461fcc2f1962b224644acaee88f51e56084c7c390a7050a434a02cc04b2db5015e02596db224e01562a18fd880675d0402a90f5041a00ca02ad1271fb200d482b81591d2100ce01990888097012c7ec856d0a86449a029c0e301b603548918f492a863e1a025c15d020a15d4771813d009311048eb402f88ae00bca2c9122808b012433f944309b6286488e804520ae066c2a48fd8808b0124a218045000202641369089041650c435880e7049e447c00083f121ea00040708507010e051c0a5815114b2403c7ec80d305310126a1882331dc61c7a022d431048a02640738ee31b6e096c134908909a60a1c15c828522562f9412790a7223a447c0db9661289a526201bc4a5095a0a02019d0f51dc6081c1088215214e434c02c912a805f1134229911f08024472014c0291bf200bc0254029805200be030804880533b4c014802f1b6900a60198049006e3b1c0148e152c9e066c0ca8ecb1c8e) (ReplayFast.packedGroup 6 0x1d341b3943d01a65392082c2550c920ccc57540ff8e9a1af43248d6d27e222ec95a85bd11ce31aa07ed481248202ea07dd79123d103de07b83ad18722bec3248c3a81ef2f9c77e8be881eb2d8c12f8b8281bf075459140b783aa333200dce7118561ab400d40b38b7a0f2c91a40ad815a2dfc00e8b81000e2b8c0598b25092e076c59b40b3815a2dfc4808b61087e02b45bf800715c600745c0972515f65aa4a838b10815b1b6c02a801d2455015602a8afb173a2dfc05683b7297e00245b083b115c60a8421f40ad803a2e0435e805515f62e745bf8b251d260e9457180738782002202ac05500e60efc0038009075a2b8a039c055003a01765c080bb164a2dacb55800715c5015602e8b7f164a457c485919122e61a6c00e8b8100e62d8459282c907521cfc05d805506a24d4c2de976716a901ce5bf8b2522be242c8c89173003a2e046808b1107521cfc34d979916aa02ec02a92170cea488c5b9405d96fe1cfc34d82e9003a2e0435e86db00ba0ebc0048c7f0776242c57191732a460aacb198b11000213dc3b482dd27ce0f54330925303260d4c2fe856d0c01017639f805d16c22d541a285b70b822cdca8e82a107662b8a02ec0852e6635041cf8b55068a19bc5a3401d81662d843bd93fd003a17545aa852500ba2dfc0038b9d15c62bec5b588f7075a18143a181cd0eba2c4202ec0b30f4d00760598b610ef64ff49b58b730c0e01cc0568b470a4a02dc677801d00ba2dfc06f93eb164a1cf49b940e9a62a00fa039c0b316c211e49fe936b16e61aec03985b516fd037e0c9818f00120ec41d283af15c62c9457d94c901bd02ce9fe85d126d62dcc064945b095e5b240c0803f16aa2d1c22285fb084a455c8ad95170aa64062056cb470bbe2d52053c22d08f21de4a5e870f10d6246c33e409990520012039c007173a2b8c57d80c516d601cc1df8b2480bb4acc3a58007173a2b8c57d8b6b00961c0a02cc72d05be044c147404f961e326c5bc81d50a8e2c8469e86c10f4a247c95a932719a9001602c804f000a1734294973324ae462c0c6972b29fa5b241ee86830d261a2407a81050b2e16642f88f2d0a2e01bc02e97d7078624c4af4405d863a385c10f879b0e46071202cc04f0bea17bc92b92fd0bb21734b6480ff01ee1bdc29494fd021a0a3c9fe973307ba07b2027c5cd009e01642fc95b702f901662e680b302f9013e027805d00b24ff43e2890107b90166a2d805880bb013c3ba8059ae660f72027c5cd176a013c58a8b8103aa5ccc594404f8b9a0164002925729fa5b24053818f00ba013c5878b7907a207541b18d3d21f9013e02c85d9013253f42e696c924ae029c0c7805d0d121a4c5da852924e65c2415d804f0b2e099460081c32e66064c75a8f431d2e5674874404f809e09ba04cc5cd00b214a42ec80e9292a16c202ed39106ea08840c9833480b301642e685f92c0a166492f805c80db0f44587405da4ae53f4349809880b317342fc85990b2e53cc92b85d929fa5b243498689014e5ccc0c0806d032e313c02c805d2e1101b673180a70d121a4ca8696c90bb202b40368319193e5c22056cf431e5e567487c849921ed00162e694f30a525ccc92b918b0d0602b400285fd27fa51acb46837507ba03f47a1959d21f100162e680fb24ae1a0cb6494fd030a5ccc36d818f0326041c2f980050f263a5c0368bcc820f149c08297bb0f8902b692b86930d0603ec36d85cd29e61e0c05681b50be222a42c040ada4ae4bf42e680fb0a52462c34486930d065b240c697330db653cc07f85970bde31a45f785192dfe1b6c14d80ad193e1f249d58f390c9640d47af8f9b1be6408a082c5cd2d92176429497c50b021c2c2fb410387a20d8c3b840ff8b9a14a4be285810e1617e207ecf2f09f2382a07dc6db01ef1734a7985d929fa02ccadb8be324ed03d605995b70bf503ce06b82b281df1da437240ed8e720e843a98363079a14941354091817e0dd41e08fc7012103ae1e081d701cf3f1c35b80bf049200ec19c40df85ae2f3206ecb79176e07545d340dba99a4a8c37d40d98c921af439c8d6d039a22fc13088e481ab22f402640d38c7618f426840d1a106424c3b5909481971b9c3768686818f14242f0405185ae09f418a8bd5038a060c0284025831a009411d978303ee1a2492b80c30b5102c62e98c50815f1acc24197d50a961f0c0cc8a7a814317b42f587ff0e02155c5bc409f9af6045c6c3409b808e105204cc07b0435024e69e8cea812332d41bd401b8f02006a047c60d170502360038b89184202341df8c0b2dee2ffc47b8c23183e0cca046cc2101173074324804b000e2e2400483a31816541c4838bff18461af4b7c40898f862e7457640878936342a040d07516c901ae2a18b9080d35c1420a84650bed017602e919b2975019e18b810e80cb1f04613406387922e5c004406196d60d9c57a405fa9965a2c380405b8eb231da02cc78303e5015e3c181bc80ab0e9468d40539a7a31ea026c7351fa5012e39b8740809322ec175404788fe0c4a022c11716dd00de0ea8c12805f2be45918ae1140e2da2006c30100be17da004c005224e002402a4005805e403c0048fd902923b84014800520ae00dc00681b1103a207c404880111de563c4d3854d0a3a1d14163835f2a1e43d4427962b05ea083c895400d800a415c01b802f201e))) (q (ReplayFast.packedGroup 6 0x362fe85f71ce234b40b6800c80c3173402797d500a21ab402b811f026a001c0578b9d12021584030968b025a04841b381392a4250f45698ea10aa22c7a09ccf450942441a096c05103321fbc53d4121964a2d1c6b38b5480c31734057856100a21ab4003877f00c218049c780790d9a23cc6d34061afaa1ab40288193033e04e453d404f823e013c05085cd0bd60182050c0512632064c4844061815e1584003813500a22e740308193031e064448485e71b4e106ca658ec9010655a46c493c7093e0282030c0af0ac20144090819f00c21e3434185af09d2369a030c719027216ba027c11f009e0144090839f29fa24040038135173a0182027c11f025a02bc0038051009e17342b0813d02825a2c73c829e827b047c0578007025a013c2e680510ac204f408f80af000e04d4480812d009e173c2e681450b7a05cc6a18051173a000409982ab07d2520448d918327d22ee20a3c08300f614620a2c5610b7a05cc0a08e79035a0e7c59182c92f921e8a0a0c051027b18049c7807914f206646d3404f920202bc003813500a22e740c689090bfa0e7c09e807f14ca07848c5872d00ba2de43a692712dca0f4c027413d80a217f42fd813d02822b0c5a785d900f90506028818d1202001c09a814507ba0f4c0a0414584762e7493881f705164a8c5ef86892f51050602885fb0b1644dc69e81cf16f104f60288909073e2404003813500a201765ce805c825b01440969319032e2422096c051173a24040578007026a173c2e68137217204841cf8061825a017602e8061012504e62018da6826f05a41f5413580a22e7457d800700a22e745678051173a24045758051173a02bc00389010262043c09a94b103d62bba087cdc70266024ca56810e826b01445ce8af882630144044808c815f02bc48080070d660144618848314f616f48f8839f257e1c4ca798b9d0efe066425c81b923a613dc289813100021984505813528ca0dbc9ab959d090e04a2099c2ab012504c609682ab01262b8a096ce9d02532c8c5a98cbb15f104863c897b30f25047e08f800700a22e7448081292faa2dbc0908bbd19ca0e6460b4121973204845734129873e2dbc08f800700a22e744808ae7165204861b08afe823f2dbc0288b9d023e308c8f886b329e6120c57d8c3714f61d442c6819913b212e44e48c54823f047c59d890100a247c4359848314f606644ec84b9081645fc46388571702073412a912519c1047e0038ae682272bec5bc8d6b2d562fa2086cc0f1992333412a8007176503be0288b9c816b19041864051800601443e1806d815a2de202cd4fd0b9a01640774051800e1f0c0288ae1016a01440368007079e295456e843506fe1d340498ecd058a5e3a036c00700d9038e1b183d1136901b605a805115ba038c03690d515a501b6661806c81c702d40288add086a09f4b3687950d0a038c6618a55295a247c4e292b5208d038e3a682d51d9a29546748ad2816b0f1405a40e1800e2eda05ac0070169034e31d864128e22bda05ac3bf00a22b3ca1e8ad281272b743248acf047a2b4a036d4ad0dc626d2028c0e3077e038c07080d3016a09143e193fd00da09f46a983b92cda19fc342810d00a247241dc83cb02e6024c9f1891b24062cd45a9890119f22d7a028c7650e420c24028410d821a1f0c071806d23920f2c6a9869705ae038405a874d02260d8c64a8f172429044e071806d23920f2c07094050f862dc2086c7c301c601b413e966d01c2342448081098b6635a2036c7c301c202d4086806d022204240898b0f16d20b1c1d683670e9a1de4381853b1189044e6028c4518960d8ca0241118e6a1ce462241098f86038408680b506ea09143698b0f02121c4c1848af906c60eb483d81cd16d104363028029075a3112084c7c3016a0384587966d06ea034c9fe81090b16040c9d186c501260eac5a2410986c61d343bc8109184234241d681110e0504261b1874d02121d9404993e32746247c2c692b518661eec6a841098f2a19fc3bc877f021a301c08481272e1618d40f18af9075a33d4088c53521dd0436b11891903f501061cf83d106c628044fe8c1325a214dc328885310ae21cc482895f07ea336c154804081c7034c3e18b2301c303841b183d10556548c49087d707f21af448f88c323ca038c34f874d12f6194c32a891d117a26d44a9894f1d221cdc4ba40e181c20f2c05a93fd16160954ace91c915d1038615580b501c1034e05a81d5079e034c15580e1a95a2c2a069c1d5016a1f0c58740b5aa0e02d43e18b2301c202d43e180d3168a07acb928b3481c302d4a8387c31d3a034c070810d26fe05ccadd8b5f2e4a109a086c86710d622f4490921516e251c4911863b23be2d4a070d507016a1f0c59140d381a6541c05a874d0f863a7457c9215123a246c45e9183277a33dc0a240d3aa0e02d43e18af916461ce41b3874d079e0c840e78c8d0eb60ef442880e102b2116c31d81c91d2251c455140b58d3e1d3408682d5016a192400b83e311cd02d6088810d0d3e0aac35e874d0ef2044c08f8a5512f6247c48d8921108e230c8c187d723ca13dc069818b074608b438780b5015611cc73d8a1a823f0f3cb928ca88227125c58f4111aeb60432030c2ab020a018458f83cf16850436a8381070219043e60881db189104360828af4820f1cdc34f82ab0d7a) (q (ReplayFast.packedGroup 6 0x106420d8ec9004e020c06093c700ee00044e28bc68047007c00780ef00a21804011956b01e22d02011c05123e2001c08f8a78803f0104077800f00a2013c300801f271e17f41df839f000e01140068afb0176008c6d385610ba6014a011c00f00a2013c3008023003e001c01c877f0d5a018464e86cd0139008e0078051009e180400f938f0bfa0efc1cf8007008a03bc006807d0ba6008c0cc804115f602ec6d38053995e024c68540238046010600f8051001e013c300858b077e01140068041039e376a020c0ef00820032011c05100463ad401c402381de2bec028800f009e17f4300807d0ba615b403d801f077e0e7c003877f0e361e2c0298c4f0046033c02a8b6704323cec5928ae316d60d8479740558e3617f4300807d0ada15ac03f807b00ba0f740f880a90071014e03d81a511e61b3401c401f80a2003c02785fd0c020efc003804501de4afc00f8253034202f4029807d0ada17f4300807d0ad201fc04180bb0e361c4c02a805d07ba0a9401c405d87860d641ba405595f64a8c5b382191e760f746898b2515c61f645b5405380a2003c027860104a602f435985fd000e00342ce80530586077c15e4053809e007c028800f0c02018401c401f808a014495f8713001e013c2fe85bd0c02162c1df800701de00342ce805313b2077c9a580bd0bc216642b4801f0c6604ac1e781cf27c62bd457b80d51239014e0228051077e0e7c00380ef001a014c2058d9900aa01bc591405580ba043a029c051001e013c2fe85bd077e001c02280ef00a6262c251810e80a701141df839f000e03bc0068e9d00a602c4094404f877e0e7c0038045001e03bc0068051033e013c4ec8e3d097637f42058083278e000401c813300a5013e0d783bf008a03bc0258b3702620c8458b404b8b660032022c00d01de0112007c00d01de012c08b800f1b160be4a838b0a80970144006800f077e5c54bea804f079600e400485b30e9a001c0778131075a2b7407d8bc6807301545bc400f800e003c288800d0b3a02040078511001a012c01c85b3195100e60068039001e1444025808d0e9a1cc43bd86050b6602245d7851f06ce52d43818d750c76134462e408d8b6632ba025c00f2faa0e7c284851101de00341e7804b15f602342d98093979233c435286c5014d02366858add03d634d2025c00f0a2203bc006943d008316cc098400f81de0144006804b23e20e7c281859d001e027c5bc874d00de304c66a80e106ce52d40208d7518c9003e00680ef00a2012c28184f7086a01140468b250e9a024c56e8cb70556170c00740938e9a1924bff88e7117622f4ba4408d8d6613dc1e7813f15ba528457140538b3a027c5bc806f182633540708cb900a645fc9738f4680df0f3ca1e8d3b185231145c984790d4a08b4a1f404b8b6613dc83a808700d610d402580930be232bc60580d9175d01ae5bc8cad287a308201cc4f701de003402892bf1d6a1e343c886970d6a5a2c03591d7032e01bc0ce81a1015e00e42d9804b809641d40438093011900e601c804b0f1a1ad42ce809f16f2031c20880a0818f5fa4a1e8cd4815f40547a89061205a16ccbab406f80a24c7a035c0510f220efc0068051257e41d400680ef00a24afc75a878d0d6a5a2c671806b0b16012c0378b79191616cc050cbc7144a32b408d8c2080df003407784f700a24afc3c686b500d617c42c5804b00de16cc049c3cf010e528457d96ab179101be028878d0d6a1a5c95f80ef001a01bc2d9808d98162ebc07f8cae80df1af466b8c1106ca040c0838b0a80d70144034d2bf2d1600ce0358ebb22910036003800d00a22e74019804f077e5c541e597d516c201a461c8c41011a5d6461d406980d22b741d6800880d301a406d83670e9a26d4a5a8be680d303dc004403380a22e740038033001a2d6c03786ad16ca01a46678bb3181e1d341c094b480d300340038051173a01bcbea839f16b6024c57d8be900d214fc31d8c34812700340288b9d16ca50f4579406f821a2d945ad84f102260284082809280c31ab4724404f80a20efc8c64033800e01445ce800d00661444b8a80af014100ce00681210a1201445ce97d5073e1ab4b8086db00de018475a8719009e031c2a6968b0bd61dfc5ad841120c201ac01981a1032e40547a8833d205901a60348d02824300345af80af80a213dc0068435015e01445ce84f7001a2d6c5b284f12942044c086411f82d23722027c00d16ca00340288b9d023e2d6c003804f09ee13c40868113294229cc53781cb187504360868cce823f013c27b800d00a25c0434b80af800e2e740578d6f188235f406dc38917d502be1df918d0796001c5ce800901ee2d840578be7075a30ea057c6bd15921b7a050c09f1876122c5bc404f8a225a2c00685090db60144bea80a1073e2e7400383bf033a067c321804f00d60182050d7d5073e01445ce8511001a142436d85fb0b16001c1df806100df284c027406180d201846b78c4117d60d84668406995f62fa46b58361199d01860308b8d181e07ac61240618e9a073c8bb8cc917662eec481404f99fa341460d8a15194e072c681400d80a22e7408f80af000e04d402786ad1d6a015c03096c900d25ea434480db001a240405085fb0b1601bcbec8121039e0d9c750910680df123c349871b000a166403781f525f62fcc09d81ef0041) (ReplayFast.packedGroup 6 0x3f1c1ed837a81830e94097402f8a1200ba05ec8cf118632ac5d181e305460bda05cc67112360ea42ae9265230102de8c38afa816b4ff406440b1968e01ac5828b3d05962c62053d3fd11ee4c3c12585d1014e191c2da8088815f02a49fe920a81530f64053c0a727fa1d8c3b0872326523edc2c380a9015e0664b758193032e3d0c6c08f8520a231e47a240afa92a4c741e140a98ec61c8cb708374814f4ff46d040a58e9a244448e93612581016602c800481430d74a1983f3038e0a8c1cd409f8046027c5b294f31139027e2da8022813b44dc2f98fda80171e0c12b800a81271cf47834007800e03d2047c007011d023600392f88117001c12f4089800e19aa043c0071a7d020e00389e68103001c4c8407f800e27aa03ec0070a3501ee003896c80f3001c4b44077800e3262037c00716ad01ae0038b4880d3001c5894065800e2dfa031c00716c501860038b2680bf001c5ba405d800e2bf202ac0071671014e0038ae480a3001c5b6404f800e1d22021c04304820b8c1ce848d091e0b94010404b800e2dea024c76127fa17543db40418ec6355a01ccd5f046100de01b806d006b00d401c8040808b4ff498a4041a7fa4c5447b9249071900e600385d10baa2d342da8b56806b001c9fe80370a9a00e45bd803f11ee1b5c33583d927d649248f185d7006900e601b80410b1a15349fe8001006e4dac01c96c91abe03246b084af088a27d402280df09e901169fe936b000200fc15585fb22ae064c0c8827712a101069fe80010ba200e600387510b1a279c2da8b5f055607fc56d8af307823ae201bc00727fa010401b8039247e1d8c3354041806e0104364806527fa48fc3b185b9177d01069fe924880734ff49248037800e1b240328df0806b5964a4a8600805f0fb4908843b0ba607e2015c00700c5009e0038dbd18c61abc28884b1005612043668c2705765f1c9e29117004e00bc300819f03364e444838337172e2e6a017c6cd184e1abc28884b1004e36f415d82972a3600bc14187af140a5222019cb211a1e2c32017d26b2911009e6de8c630d9a009a015c6cd184e0aec14b88f70bc1009e61382bb0bc20a5a011c0071705007e1e78b16803b1d0c381401b8d261a24247848d2f060a4478a85310d0100563bc917327261f92007c3ad05560fea006c74f0169001e006805111ee014400e801b002a001c007801f077e5c5473c8cd8803f2de406f8b0e801f01440068b9d06ea007400a8c891d823af45bc8111001e00040038b8f1e8a007c5bc8b0f0ea6037405b8023049a0eb428f94d2803b003c00d800d00a22e74003877f0d5a1b24288851700be5c0447988f706ea3d0c09c8bbe801f006c0068051173a001c5c7877f01f259e400e86ad0eea1b2475a88dd0a221424b8087130506003c47982d91f8217acb3580a511ee0dd41c68f432012444200dc02700360054006879700a21dfc35697d50eea1b2475a88dd04ba1c4c11392b300560a0c5028bfa80571994a4484690c0206740194027803600761518015001a01445ce800711ee007400fc23700190076644802e803700540068051173a001c00d800116f2007495f91f12e2a1c4c00f8dfd0976094c041956908d2117430081e10ffe03446a38023033a09345f6832e803f4acc5bc819f034217f430085d500fa510c8ed81e127a2008c6508dd30002375400f8e7e804700dc27a401f806a0c441b3832f023a31bc828401d801a014400d801d002a00340288b9d000e2e3c00f85b31875007e5bc836702122de43518411192616cc6b88be70d9e1d7c18488f7039a30f200ecb35002b01445ce8007004600740d985eb002a06740cd812723e200ac20c8da7003e2714000401f80a2007400a819d23e2007c01185eb001a2e74013819b0366049c01584191b4e063c66c80071bc61b6c92a8a35177d0056011801d0bd606d40138713002a003436d8051000e1dfc01c82c30dae092c041827f0066106c2538dfc8073014400a803300a200340008015003a008c2f586db23a600e41338543192d00e6234934c803b0054028800d0c02001c5c7801d01f2144c00082ab138a16cc56d401d802a01440068601004e1c4c01185d70db62e7400380390002350c161971511ee092c642801d0ee60754095403980820054028800d0c02008c2eb86db173a29940a3851906fa00e2020c01500a200343008023003e2e740038b8f0d665c5405c96470622007415588f7170a2b6c5698927178a03b456c4039802a01440068601000e117c2368d470081009e00680230bae00540288b9d0efe4afc3c883bf004e00e2020cb33060500e636d8039006613a420c88f705cd00e60ce813707dd009e0288791077e4afc0068b8f0ec6191c0068051173a1d8c1ba875f1e861b6c32f91150b66042a011c015001a014406285fb0bee06740348051001a1c4c36b87b2803f00340289314802b003402880e8801f178c00680512cde01e453280150e2648fa006c007008a03bc0068051003e47c4bea87930f2219fc38980090096158400785970046009c5e383ad1841009e4e2800125462d9cb3b80268047003c00f80ef00460ac2013c59d029e18d40859115212a0bb45ec400f801a014400f91f10096147c02280ef2faa001c007877b0c0217dc0da85bd004e00cc0c78cd9010e01ac07e891d166e1d34024808a804f)))) (q (q (ReplayFast.packedGroup 6 0x16c01140858062014a02bc5bd0bfa142404f86148087010c5c0800d0b6a2d8402b84e512361f542dc9413166e475457140578b6a2d846a095bb164a05cc6798b6a8087013c5c0403b8b3a0054001874d007600146a0803d0d8a09cc0c38085076e010c7a183cb23ce247448d88bd0faa015c55c806e80af2284018403b9a825ccc2ce8015007601bc02b86a90d4e00c41508b2c807700f48f9891f119e00ec01e859d002a1a5c02b80510c4e025e2ed805e80af00f4399800d0f12242c8b980030e9a1b147a380b323c100ee0c48864804f005400693fd16ca031401e86c5004e44d40278614804f1a845ad4015804e16e400a4027802a00e402d802300c652c4013809900ba5ccca1e8060804f01bc02d8023007a023436291f3123e247448d88a3117a009c01d86b100a601443028735175601842ed80690e9a1de402b403b804e1b1c037805b004600f48f9891f256a246c3628475011a1e0c3bc809700a21814351837704561a1c246843d00761be431d8f888077016c01186c50ef218148f9891b08ea1a8c1bb8735123a22f4451891f11224ad43a6807900f613dc26484cb083e00ec983876700d2015e28e91a915720c8c478403b8e6a1d3436d863b0dea3abc3b697f7000208442c8824701e5009e037805b004600f48f9891d1146023401d40158072005402a80630d5e144424194f3037246c43c1805700de102c01e802700a100ee2a7805e804f016c01191f3123e233c95a87350c4e017c363951b184e28f431d801fa58e014a00ac039003e2cbc0138015009e2d9200acb650a221abc01c803b002a00f430a85e126aa3c7c1c980a31e0100565a680390e9a144439992450c7611a405897cd0c0216f42c5876d11f614748b9889f002a157c3d0925d19020cb45ae841d22da2c22058d2e9248a089c198403b9b7a2d345b28511007a47cc48e88bd23be18ec9d7951a804f2cbc0138b5a803f007c3578511090606e4006800903320d5a00fc01f1676355c02080a9177d007ea58803b007a007c485917323e6013c596401f80760034004874d0e6633b456a83bb0782007c58b96a315d900ee01e86c50e9a144435781b9288653cc8d89355072616f43ce891b0faa228405f803a807301945b080b1166e1abc01c94f300ae2e0406084e512361f549728b6a8183003403240b18b72019204ec08d0132001a035cc5700bd002e11d823f0015016e053805b07b2018202dc37f016a022201ec06b013a2c1402d8b1901622d2c39e803c8163027402d93fd17ea02c202dc09d160a01ac006805b168a1cf463f890b22e6548c0578b4a813b01ac006805b168a1a6c04e80c116965f2c2ed93e71922013c39e951d030e1852060c3d7014d027604e8b4b016b4ff447b409d80b62d14035800d16320f3c14e8b4680b7016c28880b51655016e035805b013a16d459f409d9696000c03580390139016e060806b168e1ccc2da8b3f0f06016c37480b516561eb4241822b05a60a8c00680ab147a00c4354969726cd02d62dc806a80b72d1c3a6806b009e2cf42da8b3f00b618ec30980b4818300dc5a5806b168e013c59e874d00d616d459f805b0c763b7c05aca77013b16e4595405b8b1a01ac2dc8c6d16562b5c05f82d2809f013c002809d0b6a00345e98b09167e1d6439e86c500b632fc8f08adb01822c7204ec04f000a003405a85b51612027448d873d0faa32fc3c48b1d0d2e050c04140c5927e020a05ac5d3009e00bc21d8295078e1604296938d00ee17ea027c5b5009e02d4278800d018a2cfc9118b5d0e4a2d6a062c04f0e7a02d427886c516b6003435091e10e9a2d82027c0b5018a16f43c18529031a013c4ff40c7962e33cc59840c5818a53cca7e817303ba02ea062cb1d16c223345ad40b5ae6602d2060c6a705422cba05ac3d527da2bcc18f859316c236345ad409d96ba2f6c5844093879e33fc5d0407d80da162c025806101121cdc04e805d05aa024c03e83cf055d027603680610b16073a049c58b28e24f8431d83cb055d02462da8b1c80b324544909180804f4ff4364951b0c761dd40068d1d0816009a018c03b15ce16d4018403b81222b5401d85b715b500ee0488ad50d4e00ec0069733013253f402c8ad3159e05cc39883cf126d024601d94f31bb100ee6ec803b159e52fc56980910b7a0dc4669817319e62b72048c03b159e52fc56983cf15b2003491b891b0faa024a01dcad90e7e0d4456981871a82010c56b83cb0d8a2b8c2c68c8680632b6c36b89f50ba24ff405a8d5b22d605cc2d38ad126e200c45968bc905962c5a018d16b15a20034353812f185e21ac48a92c115c500361d880311bb216d4006803105422f0a018c00d073e0212006c00d007602040188ef5074a0e7c06080c504fa02ec05f8fc7012232d407582cd02461a448d981ab042e0d043b485e10c2a0272062c3a5010250bc05d40c1818202041d2839f1d7202ea060c3a51dea020405d839f13d20ad407340bb8b722c5a006c3a50e7a0f7c1f083cb010200c477a839f2b3a08cc09280bb001a4894000949d162e01dc5909207038e19b458f400d8f1e567415c834f01821a6c67f800d174213442318cdc817702ec67240c19d3a338201dc3a50f06020477a85b9162e0764241868c806323241d280c1162e3bd41cf86b7017e00ec3c08eb90dae00c415a89e9014e) (q (ReplayFast.packedGroup 6 0x16d401c401d815e010a003c007000900662da8004802f0014009c03b001716d40134007809e000a002c023000a01943a6800b0026005c8f383cb00320b742ed805f000e5ccc9ed93ed00a6017439c836711da043c0414007800a006400b802300ca1d342ed80130f3a002c02d803d000e027401d94f300ba021c11c80548033008c032874d0026005c8f383cf00c1005e002801900c2005cba680890039005e002801900c2247c46180230bb6021c034801700a50066025801f0032008c1e7802306fe01f4031800b004601943a685b30a3e0154060803d0ba6140c03b85f68097007c03180191236460c009802300ca1d3462383cf00ba4dfc02980e90b66015200fc01900260014005802300ca1d344148c4700b9006e119878301c2036c07e80fb01aa0414062944313ba006c4f1810a8033002c0b9806b00aa0064025806b00aa013403287370026008c002831f00f601e428f817702ea01bc01e808b0192007c02f8d2b070a0b3c1c1842112421f5c48e88bd123e22443a6836906d601fc21187cb0fb6274c1fb80e501ae132a00fc00528e2002c07780d100ca1cdc48e88bd123e4ad4011874d0c761db402884b70a8202fc00f407f92421f5c48f88cf1122189431484c9099a0bec04c83f680df012c0358055001603cc2e98c4c80d705cc035404b809a019439b891b00461d3403d807900de02541c3822f009501360b9891d0016001433b807f00aa013441485a300c501fe005847508ee00f48c4806280df247c00980230ef2323c028406b80fe53f4005404d8016008c032874d00ba0b245118019a946018a009c00b000a008c36286c1007a488c02f400b800a008c00c86c100be51c431d801302e64f9c030867300de01943bc91df276e23ec8b9800a803301bc0118065000a006401e808d23e62474026805f0ece1b4c9ae404d804601bc00c803d23e62474451808d0a9e019200cc0192b86004a00cc019003b007402a401980a201bc032800500b6008c2c6801900c6023c96a9425123a22f4083804d00bd0066028801302e601bc01180650e9a1e0c00c891d2f4e1e7200cc0650b1a008c3a68005117a477c02695030c76017c07b81070b7a037a009c06f00ca016c00c891d1236480c035808100c6023ca92847b0cee11e423e873700461de4032874d00c2018c29288bd1146001418f807b00f24a6c16882cf0f9e004c407888d012e187c62b876f0eda289c2b1409780ca477c02f80650c7e0142040c06b0032247445e806f00ca001462f891d117a019402f808100461b04030891b230601943a68005079e311c9bf808500ba042402882d50782015431f86a313c101ae00c806f00ca01ac04f803b00de0064035809f123a22f404b891b24060014031952508ee022402a409f923e027c0298069800a0b7448e88bd004601943a68087277a01741da8068813f017c4678065000a5fac34f803d07aa1b6405e409780de019402d808f0076020604391de80d7176c00240198046001400c806100d6497404b406b804601bc8f9803d00b63504047401980160064035802300de47cc01e805b011e12243c1802300ca0dfc1e7808114aa08cc07c400b801601ae01193b900c9002e164805d0046019403791f3007a001402d85c1011e1e0c24483cf14aa485400a807100be10dc3b394710016032a00cc06b004601943a6801880d701bc45e8065000a008c3bc87370a3a477c9d0806a811303440a1810c80d306ec028401d8b66018a002c06901120144071800500de027c02a851d003a044c02e409f81a2027c48e88bd173e0192002c0690112038c08b80d1013e246c901811100b600140878063007a001c23c80ec822f01540448111022716cca5f80628223038c028808900d2017400e851f2e66018a00ec0230eb21de451c801d1236021406a809e81c7008c034805101c60192076c065011200ec03193bb02e6124204fc02326be1b1401e80ed0912016c01183d111ae48540478007005e017a01ac6db0069015e36d809e8063015c018403b807600c2017c02f0061009e0138030807300e4018407d8db601f200ac0150061043e49f8030814302840184041808200c2086c17f0061032e065803082175e1c01840a38db6028a084d1d50061041ebc98030820b2fdc01841038cb600c207fca85006103f6939803081f728c401840f9943a00c207bcdcf0061021e36d808681eb1b6c71b40f39b7a00c2038c071006103c60fa803081df5f3c01840ed90ca00c2074d5ab0061039e63e803081c31cbc01840df8e5200c203bc6db00ed0376378803081b71b3401840d98d8e00c206ac6b1006103463578030819f0ae401840c98a2200c2062c6fd006102de45080b68183170c743406d801a485a021c04300d9029600680a48167003439240b1a7fa3582054c00d2581028e0b882c2803b181400e409f80ee0022025c51f0a46148440d4035815201dc905402d890600b405f92628063012c39e85b50b722d7c59a94f309062d4c01a80af013e35041398b7d07965f2c01887572e7d00d6591804b0b6a2d7c2dc8b3529e62d4c241800d0e7a2de403b800901462be41e0803126ce242c8c8803516fa3a743cf937f2b865f2a01ac0770f06029c01a8d611415028e4ae896100960d441388b7d0796029a04fc18705c5010e02180648133081406b932e8047) (ReplayFast.packedGroup 5 0xe012801f003600540028007000608d40188042804b006c00a800500060f3c2da80b915e5006600c8691003e006c00a802f00020214002800d16ca0f3c0038b4d0e7a1d5cba5802501ba16e49b48b2e804b0f3c0028b5b016634e200fd3fd003700bc47b801f000a008c002801b0085007e00280152381006e00683cf0539005600d8005005a0054a39890b2322244c461802f000202141bf801f03fa009401b95bb231605cc01980c2806f51c431d91ab000a00f46a28a2902e6031c59d4025a446009200fc01b000a00b400a947312164644017801f0bb2009200fc00528e6244434d82c90e7e007c002877716ee09445ac40258b9a53f4012817300670f2c9f4401f879e0d440368b508037005400f802e802b00bc0008085002a1d8c1ed80cf0035005601680050b3a010c00a800300630b2439f800d079e0462016c005005a00040428109006e167400a802f0082010c0008085021200c44859173005e20a4000808500060f3c1a287a10b7a5b8c0c64031800a00349729179166100b600080850062001401982e1016200b401bc5b915d900ce002803312361f543be4033800a1a6c1bf800d15fe566c8f487050e1a1d5c9a9905f15e100c6002800d000202141e08056805f00c4002802f0072498443883cd006600347a183f3054600da018c031007300cc0028ae900722c541a8804f160d00e61bf803900922c1a01cc03315d224bc4998005014e0f2c1388b10806700040428039006600bc000808506fe0014006959d162a013c58387570b6a5d2c58485b902122c0a01cc005001a4ff40394033800a00bc0068cbf000202141e08003001100c6002802f001a32fc0ea8b80805f1cf4002401f80ee23da000c01f27fa001400080238b6a0052000c01f014e4ff4122837f000a0aac47b8001009200fc0518c85009600ca00fc22d048a0014006803b003e0aac3838b770046000c39e977b000222c44898b15108e488ca38916d2dfa03d417f8437086602ac04d80471b4e2cea011c01f007a1afc01d8005003e1c1c5bb837f0e7a544c62b8e74803f001400f803d057e00e200fc01f005e03640028043114224440ea804d162a008c5ac80030ece03c4081859d26ba0cc4018404d803e00bc00280431142242c8c88911117a0dfc1e788e102e656ec00c864718be2d3200fc005008622844859191007609145bb801f079e00f447081730b6a56ec5ae403b80760014155804b872e02b201dc0051d2a00e62da8022803f001400e8733010a22c411688a11226242c35482bf003e2ddc90f80238006005200fd3fd002a348447b8b0c803b00140428b73003a2c9474a8b8127fa))) (q (ReplayFast.packedGroup 4 0x6401a8009001e2c5417c8b80801f001400c8007006a002457f9473122222f439f8b811d665c642ed8b7680131af4002869b000e0034056829d17421d3489a83d10012034c5744009800a1a6c05680a9122a1f5c48888bd0b7a003403b800900320d9c8bb858b0bf606bc00783bb01090066002800700022baca3989150fae242c8b9891110a61cfc0068019160250cca91835d038e2ca409793fd014e2c5c01583cb046633041f94019800a001c0008aeb28e6244445e8b25003233fc9de401980021d343a88b29008a2c6a003c00100322c940008019000a001c34d80a9122222f400d8b0113662c7a00dc00700ee000400c801b11ee2ca200dc005000e0064000800d0f2e2c9414e80932b39001e00c800700020064592801b1652001458d85b5163a008c2de85c52d9200f466980e723160454066802101fe02ea011c001000a16d458e858d0e6602949d188a316023204083841d164201c4212803c803f013c58d401b800a4ff40114019815e001400683b7001201dc00294bf0017002c021400780020014003804f165223dc0244015825e1fd458b4003800a009c58e40018032007c00a802f063e00040428005001a000c17483c1024a006c03380250c2a17848068bf11faa048c07580828037001c00d402580020214a1780150105) (q (ReplayFast.packedGroup 3 0x1c0098001000a09cc0089288801b005400380130002001439e8009001a1ddc3a682730776004401480270b6e2c0c16383d1001e50ac050859f2729005600a8797008500560018b808027001c002800d010a02dc488885300262bec00a8ef916220b1c03a8b6a802b0024009801d0bb60002009c005000200240094003815e0006003800100062ca400a93fd0055005600080031652001400a809080070014000801f00022c943a6800715d60d9c0048005003217142e0803d000612243c1858d02020384042401980022c940048022801f001439f83d10012003496780591236215c3eb87d50142461c0424009800e) (ReplayFast.packedGroup 1 0x9000e000c57d80170001000e0048003016a004c000827300160012001c003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40377 : (runProg 6 (evenMask 217) (s40377,get4 s40377 0) p40377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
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
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h46 h64 h78 h79 h87 h96 h106 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40377 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,(R Z7237 u64 64),(R u1 Z4 1)⟩,⟨Z970,Z4407,Z970,Z970⟩,⟨(R u65 Z1689 65),Z5316,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z6146,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩⟩,⟨⟨(R u68 Z172 68),Z3641,Z7520,(R u68 Z172 68)⟩,⟨(R u87 Z1158 87),Z4646,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u117 Z1903 117),(R Z5475 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),Z6426,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3861,Z7707,(R u1 Z395 1)⟩,⟨Z1320,(R (R Z4952 u15 15) u79 79),Z1320,Z1320⟩,⟨(R Z2056 u48 48),Z5683,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2910,Z6634,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z632 78),Z4142,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1450,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1450,Z1450⟩,⟨Z2237,(R (R Z5854 u114 114) u124 124),Z2237,Z2237⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6979,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3471,(R Z7291 u64 64),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z4496,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1771,Z5359,Z1771,Z1771⟩,⟨Z2622,Z6214,Z2622,Z2622⟩⟩,⟨⟨(R u65 Z212 65),Z3718,Z7586,(R u65 Z212 65)⟩,⟨(R u87 Z1181 87),Z4694,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u46 Z1942 46),Z5508,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2758 53),(R Z6490 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z467 78),Z3886,Z7757,(R u78 Z467 78)⟩,⟨Z1343,(R (R Z4974 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5722 u124 124),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2937 121),(R Z6710 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4254,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1501 32),Z5094,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u46 Z2299 46),Z5947,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3234 u64 64),Z7045,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3506,Z7431,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),Z4534,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1815,Z5396,Z1815,Z1815⟩,⟨Z2671,Z6298,Z2671,Z2671⟩⟩,⟨⟨Z277,Z3776,Z7641,Z277⟩,⟨Z1224,(R Z4724 u124 124),Z1224,Z1224⟩,⟨Z1982,Z5554,Z1982,Z1982⟩,⟨(R u53 Z2817 53),(R Z6531 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z543,(R (R Z4080 u15 15) u79 79),Z7805,Z543⟩,⟨Z1374,(R (R (R Z5006 u15 15) u79 79) u114 114),Z1374,Z1374⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5752,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z6828 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4308,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u78 Z1543 78),Z5129,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2413,Z6010,Z2413,Z2413⟩,⟨(R u112 Z3298 112),Z7119,(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3587,(R Z7467 u64 64),(R u4 Z155 4)⟩,⟨Z1113,(R Z4609 u124 124),Z1113,Z1113⟩,⟨(R u68 Z1853 68),Z5423,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6361,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3823,(R Z7677 u64 64),(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),(R (R Z4917 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2016,Z5583,Z2016,Z2016⟩,⟨(R Z2881 u64 64),(R Z6567 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4107 u15 15) u79 79),(R Z7836 u64 64),(R u68 Z580 68)⟩,⟨Z1398,(R (R (R Z5033 u15 15) u79 79) u124 124),Z1398,Z1398⟩,⟨Z2213,Z5813,Z2213,Z2213⟩,⟨(R u121 Z3037 121),Z6898,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z916 u114 114),(R Z4358 u124 124),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u32 Z1608 32),Z5164,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2453 u79 79),Z6082,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3355,Z7147,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3422,(R Z7247 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z4416,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1700 65),Z5326,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6166 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z176 1),Z3647,(R Z7530 u64 64),(R u1 Z176 1)⟩,⟨(R u87 Z1163 87),(R Z4678 u114 114),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u117 Z1911 117),(R Z5482 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),(R Z6446 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3868,(R Z7717 u64 64),(R u65 Z421 65)⟩,⟨Z1327,(R (R Z4958 u15 15) u79 79),Z1327,Z1327⟩,⟨(R u112 Z2064 112),(R Z5694 u114 114),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2919 57),Z6654,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z644,Z4158,Z644,Z644⟩,⟨Z1469,Z5076,Z1469,Z1469⟩,⟨Z2241,(R (R Z5860 u114 114) u124 124),Z2241,Z2241⟩,⟨(R Z3180 u64 64),(R Z7008 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3477,(R Z7361 u64 64),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z4503 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1788,Z5369,Z1788,Z1788⟩,⟨Z2639,Z6234,Z2639,Z2639⟩⟩,⟨⟨Z225,Z3729,(R Z7604 u64 64),Z225⟩,⟨(R u32 Z1196 32),(R Z4700 u124 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1962,(R Z5526 u114 114),Z1962,Z1962⟩,⟨(R u53 Z2762 53),Z6494,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z493,(R (R Z4052 u15 15) u79 79),(R Z7767 u64 64),Z493⟩,⟨Z1348,(R (R Z4978 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u121 Z2121 121),Z5727,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z6730 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4270,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1507,(R Z5099 u124 124),Z1507,Z1507⟩,⟨(R Z2342 u110 110),Z5966,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3245,(R Z7081 u64 64),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3534,Z7438,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1081,(R Z4544 u124 124),Z1081,Z1081⟩,⟨(R u4 Z1822 4),(R Z5407 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2677,Z6310,Z2677,Z2677⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3784,Z7645,(R (R Z306 u15 15) u23 23)⟩,⟨(R u57 Z1242 57),Z4730,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1998,(R Z5560 u114 114),Z1998,Z1998⟩,⟨(R u117 Z2834 117),Z6538,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4090 u15 15) u79 79),(R Z7811 u64 64),(R u4 Z548 4)⟩,⟨Z1381,(R (R Z5010 u15 15) u79 79),Z1381,Z1381⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5793 u124 124),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),(R Z6847 u64 64),(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z875,Z4322,Z875,Z875⟩,⟨(R Z1548 u96 96),(R Z5135 u124 124),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R Z2424 u15 15) u48 48),Z6030,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3318,Z7125,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3594,Z7477,(R u68 Z160 68)⟩,⟨Z1118,(R Z4626 u114 114),Z1118,Z1118⟩,⟨(R u68 Z1860 68),Z5443,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2718 u114 114) u124 124),Z6374,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3829,Z7688,(R u68 Z365 68)⟩,⟨Z1288,(R (R Z4937 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2022,Z5655,Z2022,Z2022⟩,⟨Z2894,Z6578,Z2894,Z2894⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4113 u15 15) u79 79),(R Z7848 u64 64),(R u68 Z587 68)⟩,⟨(R u32 Z1412 32),(R (R (R Z5043 u15 15) u79 79) u114 114),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2220,(R Z5824 u114 114),Z2220,Z2220⟩,⟨(R u121 Z3041 121),Z6914,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z941,Z4366,Z941,Z941⟩,⟨(R u32 Z1614 32),(R Z5169 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u112 Z2488 112),(R Z6100 u64 64),(R u112 Z2488 112),(R u112 Z2488 112)⟩,⟨Z3373,(R Z7157 u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3428,(R Z7264 u64 64),(R u1 Z17 1)⟩,⟨(R u4 Z987 4),Z4480,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u42 Z1729 42),(R Z5334 u114 114),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6186,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z186 1),Z3684,(R Z7556 u64 64),(R u1 Z186 1)⟩,⟨(R u87 Z1172 87),(R (R Z4684 u114 114) u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1919,(R Z5494 u114 114),Z1919,Z1919⟩,⟨(R u117 Z2749 117),Z6456,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3876,(R Z7726 u64 64),(R u65 Z428 65)⟩,⟨Z1334,(R (R (R Z4963 u15 15) u79 79) u124 124),Z1334,Z1334⟩,⟨(R u112 Z2070 112),(R Z5699 u124 124),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z2929 57),Z6678,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4174,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1473,Z5083,Z1473,Z1473⟩,⟨Z2252,Z5865,Z2252,Z2252⟩,⟨(R Z3207 u110 110),Z7024,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨Z35,Z3491,(R Z7397 u64 64),Z35⟩,⟨(R u53 Z1043 53),Z4510,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1796,Z5382,Z1796,Z1796⟩,⟨Z2659,Z6250,Z2659,Z2659⟩⟩,⟨⟨Z251,Z3741,(R Z7622 u64 64),Z251⟩,⟨(R u32 Z1202 32),Z4708,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z1971 u110 110),Z5530,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2783 117),Z6510,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4062 u15 15) u79 79),(R Z7781 u64 64),(R Z518 u15 15)⟩,⟨Z1363,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1363,Z1363⟩,⟨(R u121 Z2128 121),Z5731,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,Z6745,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4282,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u32 Z1515 32),Z5106,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2347,Z5982,Z2347,Z2347⟩,⟨Z3257,Z7089,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3564,(R Z7443 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1093,Z4592,Z1093,Z1093⟩,⟨(R u4 Z1831 4),Z5411,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2681,Z6326,Z2681,Z2681⟩⟩,⟨⟨Z334,Z3793,Z7650,Z334⟩,⟨(R u57 Z1254 57),(R (R Z4906 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2005,Z5565,Z2005,Z2005⟩,⟨(R u117 Z2844 117),Z6546,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7821,(R u4 Z557 4)⟩,⟨Z1389,(R (R Z5024 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2194,(R Z5803 u114 114),Z2194,Z2194⟩,⟨(R u57 Z3002 57),(R Z6862 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z887,Z4338,Z887,Z887⟩,⟨(R u32 Z1560 32),Z5143,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u112 Z2430 112),Z6050,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3325,Z7131,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3615,(R Z7500 u64 64),(R u68 Z164 68)⟩,⟨Z1123,Z4634,Z1123,Z1123⟩,⟨Z1865,Z5450,Z1865,Z1865⟩,⟨(R u53 Z2725 53),(R Z6398 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3835,Z7694,(R u68 Z372 68)⟩,⟨Z1302,(R (R Z4943 u15 15) u79 79),Z1302,Z1302⟩,⟨Z2027,(R Z5660 u124 124),Z2027,Z2027⟩,⟨Z2902,(R Z6598 u64 64),Z2902,Z2902⟩⟩,⟨⟨Z595,(R (R Z4118 u15 15) u79 79),Z595,Z595⟩,⟨Z1423,(R (R Z5047 u15 15) u79 79),Z1423,Z1423⟩,⟨Z2224,Z5828,Z2224,Z2224⟩,⟨(R Z3075 u64 64),Z6940,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u87 Z948 87),Z4376,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u32 Z1623 32),Z5183,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 Z2498 112),Z6114,(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3380,(R Z7172 u64 64),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R Z7277 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R Z4490 u114 114),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5352,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2582,Z6198,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z202 65),Z3692,Z7568,(R u65 Z202 65)⟩,⟨(R u87 Z1177 87),(R Z4689 u114 114),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u46 Z1935 46),Z5502,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2754 53),Z6474,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z440,Z3881,Z7742,Z440⟩,⟨Z1338,(R (R Z4968 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2079,Z5704,Z2079,Z2079⟩,⟨(R u121 Z2933 121),Z6702,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4182,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1497,Z5087,Z1497,Z1497⟩,⟨(R u112 Z2275 112),(R Z5870 u124 124),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3230,(R Z7035 u64 64),Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3500,Z7421,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1059 117),Z4522,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1805,(R Z5391 u114 114),Z1805,Z1805⟩,⟨Z2665,Z6270,Z2665,Z2665⟩⟩,⟨⟨(R u78 Z263 78),Z3754,Z7634,(R u78 Z263 78)⟩,⟨(R u87 Z1212 87),Z4718,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R Z1975 u110 110),Z5538,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2806,Z6525,Z2806,Z2806⟩⟩,⟨⟨Z529,(R (R Z4068 u15 15) u79 79),Z7797,Z529⟩,⟨Z1368,(R (R Z5000 u15 15) u79 79),Z1368,Z1368⟩,⟨(R u42 Z2140 42),(R Z5742 u114 114),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2950 57),Z6787,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z825 1),Z4298,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1533,(R Z5112 u124 124),Z1533,Z1533⟩,⟨(R u46 (R u42 Z2365 42) 46),Z5994,(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨Z3261,Z7108,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3574,Z7456,(R u4 Z149 4)⟩,⟨Z1103,Z4602,Z1103,Z1103⟩,⟨(R u4 Z1837 4),(R Z5416 u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2690,(R Z6346 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u4 Z341 4),Z3801,(R Z7666 u64 64),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),(R (R Z4912 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2010,(R Z5576 u114 114),Z2010,Z2010⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6561,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4102 u15 15) u79 79),Z7830,(R u4 Z564 4)⟩,⟨Z1393,(R (R Z5028 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2202,(R Z5808 u124 124),Z2202,Z2202⟩,⟨(R u57 Z3012 57),(R Z6873 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z911,Z4350,Z911,Z911⟩,⟨(R u87 Z1594 87),Z5157,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2438,Z6062,Z2438,Z2438⟩,⟨Z3341,(R Z7136 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3632,(R Z7511 u64 64),(R u68 Z168 68)⟩,⟨Z1127,(R Z4638 u124 124),Z1127,Z1127⟩,⟨(R u53 Z1885 53),(R Z5458 u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),Z6410,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3854,Z7699,(R u68 Z379 68)⟩,⟨Z1312,(R (R Z4948 u15 15) u79 79),Z1312,Z1312⟩,⟨Z2033,Z5675,Z2033,Z2033⟩,⟨Z2906,Z6618,Z2906,Z2906⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4130,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1444 u124 124),(R (R (R Z5051 u15 15) u79 79) u124 124),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2233,Z5833,Z2233,Z2233⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6964,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u87 Z956 87),Z4390,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5189,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u112 (R Z2502 u110 110) 112),Z6129,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,⟨Z3386,Z7220,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,Z7238,(R u1 Z7 1)⟩,⟨(R u4 Z973 4),Z4408,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1692 65),Z5319,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6150,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z173 68),Z3642,(R Z7521 u64 64),(R u68 Z173 68)⟩,⟨(R u87 Z1160 87),Z4648,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u117 Z1905 117),Z5476,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2740 117),Z6430,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3862,Z7709,(R u1 Z398 1)⟩,⟨Z1322,(R (R Z4954 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u112 Z2058 112),(R Z5684 u124 124),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2911,Z6642,Z2911,Z2911⟩⟩,⟨⟨(R u78 Z633 78),Z4144,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1453,(R (R Z5056 u15 15) u79 79),Z1453,Z1453⟩,⟨Z2238,(R Z5855 u114 114),Z2238,Z2238⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6981 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3472,(R Z7292 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z4498,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1777,Z5362,Z1777,Z1777⟩,⟨Z2623,Z6222,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z214 65),Z3719,Z7588,(R u65 Z214 65)⟩,⟨Z1182,Z4695,Z1182,Z1182⟩,⟨Z1951,Z5521,Z1951,Z1951⟩,⟨(R u53 Z2759 53),(R Z6491 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3914,(R Z7758 u64 64),(R u78 Z472 78)⟩,⟨Z1344,(R (R Z4975 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5723,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2938 121),Z6716,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4256,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1502 32),(R Z5096 u114 114),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u46 Z2304 46),Z5954,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3235 u64 64),(R Z7052 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3527,(R Z7433 u64 64),Z88⟩,⟨(R u117 Z1069 117),Z4536,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1816,(R Z5403 u114 114),Z1816,Z1816⟩,⟨Z2672,Z6302,Z2672,Z2672⟩⟩,⟨⟨Z281,Z3778,(R Z7642 u64 64),Z281⟩,⟨(R Z1234 u96 96),(R Z4726 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1984,Z5555,Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z6533,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4086 u15 15) u79 79),Z7806,(R Z544 u79 79)⟩,⟨Z1375,(R (R Z5007 u15 15) u79 79),Z1375,Z1375⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5790 u114 114),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u57 Z2955 57),Z6831,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4310,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1544,Z5130,Z1544,Z1544⟩,⟨Z2415,Z6018,Z2415,Z2415⟩,⟨(R u112 Z3304 112),Z7120,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3589,Z7471,(R u4 Z156 4)⟩,⟨Z1114,(R Z4612 u124 124),Z1114,Z1114⟩,⟨(R u68 Z1854 68),(R Z5425 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2715 u114 114),Z6362,(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u4 Z352 4),Z3826,(R Z7681 u64 64),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2018,(R Z5584 u124 124),Z2018,Z2018⟩,⟨(R Z2883 u64 64),(R Z6568 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4108 u15 15) u79 79),(R Z7841 u64 64),(R u68 Z581 68)⟩,⟨(R u32 Z1401 32),(R (R Z5034 u15 15) u79 79),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2215,(R Z5815 u124 124),Z2215,Z2215⟩,⟨(R u121 Z3038 121),(R Z6900 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z917,Z4362,Z917,Z917⟩,⟨(R u32 Z1609 32),(R Z5166 u114 114),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u112 Z2485 112),Z6090,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3357,Z7149,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3424,Z7248,(R u1 Z13 1)⟩,⟨(R u4 Z982 4),Z4418,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1712,Z5328,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6174,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z180 1),Z3649,(R Z7538 u64 64),(R u1 Z180 1)⟩,⟨(R u87 Z1164 87),(R Z4680 u114 114),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u117 Z1913 117),Z5483,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6450,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3873,(R Z7722 u64 64),(R u65 Z422 65)⟩,⟨Z1328,(R (R (R Z4960 u15 15) u79 79) u114 114),Z1328,Z1328⟩,⟨(R u112 Z2065 112),(R (R Z5695 u114 114) u124 124),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2920 57),Z6662,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z645,(R Z4166 u114 114),Z645,Z645⟩,⟨Z1470,Z5077,Z1470,Z1470⟩,⟨Z2242,(R (R Z5861 u114 114) u124 124),Z2242,Z2242⟩,⟨Z3202,(R Z7015 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3481,(R Z7369 u64 64),(R u65 Z32 65)⟩,⟨Z1023,(R Z4504 u124 124),Z1023,Z1023⟩,⟨Z1789,(R Z5370 u124 124),Z1789,Z1789⟩,⟨Z2645,Z6238,Z2645,Z2645⟩⟩,⟨⟨Z228,Z3732,Z7609,Z228⟩,⟨(R u32 Z1197 32),Z4703,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1963,Z5527,Z1963,Z1963⟩,⟨(R u53 Z2763 53),Z6497,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4058 u15 15) u79 79),(R Z7768 u64 64),(R Z514 u15 15)⟩,⟨Z1349,(R (R Z4991 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u121 Z2123 121),Z5728,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),Z6740,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4272,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1509,Z5100,Z1509,Z1509⟩,⟨(R Z2344 u110 110),Z5970,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3246,Z7084,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,Z7439,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1087,Z4546,Z1087,Z1087⟩,⟨(R u4 Z1825 4),Z5408,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2678,Z6314,Z2678,Z2678⟩⟩,⟨⟨(R u87 Z317 87),Z3786,Z7646,(R u87 Z317 87)⟩,⟨(R u57 Z1248 57),Z4731,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2001,Z5561,Z2001,Z2001⟩,⟨(R u117 Z2835 117),Z6541,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4091 u15 15) u79 79),(R Z7816 u64 64),(R u4 Z551 4)⟩,⟨Z1384,(R (R Z5011 u15 15) u79 79),Z1384,Z1384⟩,⟨(R u42 Z2160 42),Z5794,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨Z2999,(R Z6855 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z879,Z4324,Z879,Z879⟩,⟨Z1553,Z5137,Z1553,Z1553⟩,⟨(R (R Z2425 u15 15) u48 48),Z6034,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3319,Z7126,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3596,(R Z7478 u64 64),(R u68 Z161 68)⟩,⟨Z1119,Z4630,Z1119,Z1119⟩,⟨(R u68 Z1862 68),Z5446,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z6378,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3830,Z7689,(R u68 Z366 68)⟩,⟨Z1290,(R (R Z4938 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2024,(R Z5657 u114 114),Z2024,Z2024⟩,⟨Z2895,Z6582,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4114 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1413 32),(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2221,(R (R Z5825 u114 114) u124 124),Z2221,Z2221⟩,⟨Z3072,(R Z6916 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R Z942 u23 23),Z4367,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u32 Z1617 32),Z5171,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u112 Z2489 112),Z6102,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3375,Z7160,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,Z7270,(R u1 Z18 1)⟩,⟨(R u4 Z989 4),Z4481,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1735,Z5336,Z1735,Z1735⟩,⟨Z2576,Z6190,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z187 1),Z3689,(R Z7560 u64 64),(R u1 Z187 1)⟩,⟨(R u87 Z1174 87),(R Z4685 u114 114),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1924,(R Z5498 u114 114),Z1924,Z1924⟩,⟨(R u117 Z2751 117),Z6462,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3877,Z7730,(R u65 Z430 65)⟩,⟨Z1335,(R (R Z4964 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u112 Z2071 112),Z5700,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2930 121),Z6682,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4176,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1476,Z5084,Z1476,Z1476⟩,⟨(R u42 Z2258 42),(R Z5866 u124 124),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3208 u110 110),(R Z7026 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3493,Z7402,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4512,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1797,Z5386,Z1797,Z1797⟩,⟨Z2660,Z6253,Z2660,Z2660⟩⟩,⟨⟨(R Z253 u14 14),Z3743,Z7624,(R Z253 u14 14)⟩,⟨(R Z1205 u23 23),Z4714,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R Z1972 u110 110),Z5531,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2787 117),Z6513,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4063 u15 15) u79 79),(R Z7786 u64 64),(R Z519 u15 15)⟩,⟨Z1364,(R (R Z4997 u15 15) u79 79),Z1364,Z1364⟩,⟨(R Z2131 u106 106),(R Z5738 u114 114),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2947 57),(R Z6747 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R Z4290 u114 114),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1518,Z5107,Z1518,Z1518⟩,⟨(R u46 (R u42 Z2353 42) 46),Z5986,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨Z3258,Z7093,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,Z7450,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1098,(R Z4598 u114 114),Z1098,Z1098⟩,⟨(R u4 Z1833 4),(R Z5412 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2683,Z6330,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z335 4),Z3797,(R Z7651 u64 64),(R u4 Z335 4)⟩,⟨Z1256,(R (R Z4907 u15 15) u79 79),Z1256,Z1256⟩,⟨Z2007,(R Z5572 u114 114),Z2007,Z2007⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6549,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4099 u15 15) u79 79) u114 114),(R Z7822 u64 64),(R u4 Z560 4)⟩,⟨Z1390,(R (R Z5025 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2196,(R (R Z5804 u114 114) u124 124),Z2196,Z2196⟩,⟨(R u57 Z3003 57),Z6866,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z888,Z4340,Z888,Z888⟩,⟨Z1566,Z5144,Z1566,Z1566⟩,⟨(R u112 Z2432 112),Z6054,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3327,Z7132,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3616,Z7501,(R u68 Z165 68)⟩,⟨Z1124,Z4635,Z1124,Z1124⟩,⟨Z1871,(R Z5451 u124 124),Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z6402,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3837,Z7695,(R u68 Z373 68)⟩,⟨Z1305,(R (R Z4944 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2028,Z5661,Z2028,Z2028⟩,⟨Z2903,Z6602,Z2903,Z2903⟩⟩,⟨⟨Z599,(R (R Z4120 u15 15) u79 79),Z599,Z599⟩,⟨(R Z1441 u96 96),(R (R (R Z5048 u15 15) u79 79) u124 124),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2225,(R Z5829 u124 124),Z2225,Z2225⟩,⟨Z3076,Z6943,Z3076,Z3076⟩⟩,⟨⟨(R u87 Z950 87),Z4380,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5184 u124 124),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u112 Z2499 112),Z6118,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3382,Z7191,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3446,Z7280,(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4491 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5355,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2584,Z6202,Z2584,Z2584⟩⟩,⟨⟨(R u65 Z206 65),Z3696,Z7576,(R u65 Z206 65)⟩,⟨(R u87 Z1178 87),(R Z4690 u114 114),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1936,Z5505,Z1936,Z1936⟩,⟨(R u53 Z2755 53),Z6482,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u42 Z450 42),Z3882,Z7743,(R u42 Z450 42)⟩,⟨Z1339,(R (R Z4970 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2083,(R Z5706 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2934 121),(R Z6705 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4184,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1498,Z5088,Z1498,Z1498⟩,⟨(R (R Z2292 u106 106) u124 124),Z5871,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3231,(R Z7036 u64 64),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3501,(R Z7422 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4524,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1808,Z5393,Z1808,Z1808⟩,⟨Z2666,Z6274,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z268 78),Z3756,Z7635,(R u78 Z268 78)⟩,⟨(R u87 Z1215 87),Z4719,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z1976 u110 110),Z5541,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2807 53),Z6526,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z535,(R (R Z4074 u15 15) u79 79),Z7801,Z535⟩,⟨Z1370,(R (R Z5001 u15 15) u79 79),Z1370,Z1370⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5745,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u57 Z2951 57),(R Z6792 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z833,Z4300,Z833,Z833⟩,⟨(R u78 Z1534 78),Z5113,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R u46 (R Z2372 u14 14) 46) u48 48),Z5998,(R (R u46 (R Z2372 u14 14) 46) u48 48),(R (R u46 (R Z2372 u14 14) 46) u48 48)⟩,⟨Z3263,Z7109,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3575,(R Z7460 u64 64),(R u4 Z152 4)⟩,⟨Z1105,Z4604,Z1105,Z1105⟩,⟨(R u4 Z1838 4),Z5417,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2698,Z6350,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z345 4),Z3803,Z7670,(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R (R Z4913 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2012,(R Z5578 u124 124),Z2012,Z2012⟩,⟨Z2859,Z6562,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4104 u15 15) u79 79),(R Z7831 u64 64),(R u4 Z566 4)⟩,⟨Z1394,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1394,Z1394⟩,⟨Z2207,Z5809,Z2207,Z2207⟩,⟨(R u57 Z3013 57),Z6875,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z913 u114 114),Z4352,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u87 Z1597 87),(R Z5159 u114 114),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2439,Z6070,Z2439,Z2439⟩,⟨Z3351,Z7142,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3633,Z7512,(R u68 Z169 68)⟩,⟨Z1128,(R Z4639 u124 124),Z1128,Z1128⟩,⟨(R u53 Z1888 53),(R Z5461 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2734 53),Z6414,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z387,Z3858,Z7700,Z387⟩,⟨Z1313,(R (R (R Z4949 u15 15) u79 79) u124 124),Z1313,Z1313⟩,⟨(R Z2052 u48 48),Z5679,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2907,Z6622,Z2907,Z2907⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4132,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5052 u15 15) u79 79),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2234,Z5834,Z2234,Z2234⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6970 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z958,(R Z4398 u114 114),Z958,Z958⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5191 u124 124),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u112 (R Z2503 u110 110) 112),Z6130,(R u112 (R Z2503 u110 110) 112),(R u112 (R Z2503 u110 110) 112)⟩,⟨Z3388,(R Z7226 u64 64),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,Z7242,(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R Z4410 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1694 65),Z5323,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6158,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z174 68),Z3644,Z7523,(R u68 Z174 68)⟩,⟨(R u87 Z1161 87),(R Z4674 u114 114),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u117 Z1907 117),(R Z5478 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z6438,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3864,Z7710,(R u65 Z415 65)⟩,⟨Z1325,(R (R Z4955 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2059,Z5686,Z2059,Z2059⟩,⟨(R u57 Z2914 57),Z6646,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4148,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1459,Z5073,Z1459,Z1459⟩,⟨Z2239,(R Z5856 u114 114),Z2239,Z2239⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6991 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3473,Z7333,(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z4499,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,Z5365,Z1782,Z1782⟩,⟨Z2634,Z6226,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z218 65),Z3721,Z7595,(R u65 Z218 65)⟩,⟨(R u32 Z1193 32),Z4696,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1954,Z5523,Z1954,Z1954⟩,⟨(R u53 Z2760 53),(R Z6492 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z3950 u114 114),Z7761,(R u78 Z478 78)⟩,⟨Z1346,(R (R (R Z4976 u15 15) u79 79) u124 124),Z1346,Z1346⟩,⟨(R u57 Z2095 57),Z5724,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2939 121),Z6719,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4258,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1504 32),Z5097,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2321,Z5958,Z2321,Z2321⟩,⟨Z3237,Z7071,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3530,Z7435,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1076,Z4538,Z1076,Z1076⟩,⟨Z1817,(R Z5404 u114 114),Z1817,Z1817⟩,⟨Z2674,Z6306,Z2674,Z2674⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3780,Z7643,(R (R Z302 u15 15) u23 23)⟩,⟨Z1235,(R Z4728 u124 124),Z1235,Z1235⟩,⟨Z1986,Z5557,Z1986,Z1986⟩,⟨(R u53 Z2820 53),Z6534,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4088 u15 15) u79 79),(R Z7807 u64 64),(R Z545 u79 79)⟩,⟨Z1376,(R (R Z5008 u15 15) u79 79),Z1376,Z1376⟩,⟨(R u42 Z2151 42),Z5791,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z6838 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨Z859,Z4312,Z859,Z859⟩,⟨(R u78 Z1545 78),(R Z5132 u114 114),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2418,Z6022,Z2418,Z2418⟩,⟨(R (R Z3312 u96 96) u124 124),Z7122,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3591,Z7472,(R u4 Z157 4)⟩,⟨Z1115,Z4614,Z1115,Z1115⟩,⟨(R u68 Z1857 68),Z5427,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2716 u114 114) u124 124),Z6366,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3827,(R Z7686 u64 64),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R (R Z4919 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2020,(R Z5585 u124 124),Z2020,Z2020⟩,⟨(R Z2885 u64 64),Z6570,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4110 u15 15) u79 79) u124 124),(R Z7842 u64 64),(R u68 Z583 68)⟩,⟨(R u32 Z1406 32),(R (R Z5035 u15 15) u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2216,Z5816,Z2216,Z2216⟩,⟨(R u121 Z3039 121),Z6904,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z938 u23 23),Z4364,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u32 Z1611 32),Z5167,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u112 Z2486 112),Z6094,(R u112 Z2486 112),(R u112 Z2486 112)⟩,⟨Z3359,(R Z7151 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3425,Z7254,(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z4420,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u42 Z1720 42),Z5329,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6178,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z181 1),Z3651,(R Z7545 u64 64),(R u1 Z181 1)⟩,⟨(R u87 Z1165 87),(R (R Z4682 u114 114) u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u117 Z1914 117),(R Z5485 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),Z6453,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3874,Z7724,(R u65 Z424 65)⟩,⟨Z1329,(R (R Z4961 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2066,(R Z5697 u114 114),Z2066,Z2066⟩,⟨(R u57 Z2922 57),Z6666,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4170,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1471,Z5080,Z1471,Z1471⟩,⟨(R u42 Z2245 42),(R Z5862 u114 114),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R Z3205 u110 110),Z7019,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3488,(R Z7376 u64 64),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),Z4506,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1790,Z5371,Z1790,Z1790⟩,⟨Z2648,Z6242,Z2648,Z2648⟩⟩,⟨⟨(R Z249 u14 14),Z3735,Z7615,(R Z249 u14 14)⟩,⟨Z1198,Z4704,Z1198,Z1198⟩,⟨Z1966,Z5528,Z1966,Z1966⟩,⟨(R u117 Z2781 117),Z6498,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4060 u15 15) u79 79),Z7773,(R Z515 u15 15)⟩,⟨Z1353,(R (R Z4993 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u121 Z2125 121),(R Z5729 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z6742,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4278,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1511 32),Z5101,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2345 u110 110),Z5974,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3247,Z7085,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3559,Z7441,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,Z4548,Z1088,Z1088⟩,⟨(R u4 Z1827 4),(R Z5409 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,Z6318,Z2679,Z2679⟩⟩,⟨⟨(R u87 Z323 87),Z3787,Z7647,(R u87 Z323 87)⟩,⟨(R u57 Z1250 57),Z4732,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2003,Z5562,Z2003,Z2003⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6542,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4092 u15 15) u79 79),(R Z7817 u64 64),(R u4 Z554 4)⟩,⟨Z1387,(R (R Z5021 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2189,Z5795,Z2189,Z2189⟩,⟨(R u57 Z3000 57),Z6858,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z882,Z4328,Z882,Z882⟩,⟨(R u32 Z1554 32),Z5140,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 Z2428 112),Z6042,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3321,(R Z7127 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3613,(R Z7482 u64 64),(R u68 Z162 68)⟩,⟨Z1121,Z4632,Z1121,Z1121⟩,⟨(R u68 Z1863 68),(R Z5448 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),Z6390,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3832,Z7691,(R u68 Z367 68)⟩,⟨Z1299,(R (R Z4940 u15 15) u79 79),Z1299,Z1299⟩,⟨Z2025,Z5658,Z2025,Z2025⟩,⟨Z2896,Z6594,Z2896,Z2896⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4115 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1418,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1418,Z1418⟩,⟨Z2222,(R Z5826 u114 114),Z2222,Z2222⟩,⟨(R Z3073 u64 64),(R Z6931 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u87 Z944 87),Z4368,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u32 Z1618 32),(R Z5179 u114 114),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u112 Z2490 112),Z6106,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3376,(R Z7162 u64 64),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,(R Z7271 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z4483,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1760 u106 106),Z5338,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2580,Z6193,Z2580,Z2580⟩⟩,⟨⟨(R u1 Z192 1),Z3690,(R Z7566 u64 64),(R u1 Z192 1)⟩,⟨(R u87 Z1175 87),(R Z4686 u114 114),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1925,Z5499,Z1925,Z1925⟩,⟨(R u117 Z2752 117),Z6466,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3879,(R Z7732 u64 64),(R u65 Z431 65)⟩,⟨Z1336,(R (R Z4965 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u112 Z2073 112),Z5701,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2931 121),(R Z6685 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4178 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1495,(R Z5085 u124 124),Z1495,Z1495⟩,⟨(R Z2267 u48 48),(R Z5867 u124 124),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R Z3209 u110 110),Z7028,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3495,(R Z7410 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1056 117),Z4518,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1799,Z5388,Z1799,Z1799⟩,⟨Z2661,Z6262,Z2661,Z2661⟩⟩,⟨⟨(R Z254 u14 14),Z3750,(R Z7626 u64 64),(R Z254 u14 14)⟩,⟨(R u87 Z1209 87),Z4716,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1973,Z5534,Z1973,Z1973⟩,⟨(R u117 Z2788 117),Z6514,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z522,(R (R Z4064 u15 15) u79 79),Z7788,Z522⟩,⟨Z1366,(R (R Z4998 u15 15) u79 79),Z1366,Z1366⟩,⟨(R u46 (R u42 Z2137 42) 46),(R (R Z5740 u114 114) u124 124),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u57 Z2948 57),Z6761,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z4294,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨Z1531,Z5110,Z1531,Z1531⟩,⟨(R u46 (R u42 Z2354 42) 46),Z5989,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨Z3259,(R Z7106 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3568,Z7451,(R u4 Z144 4)⟩,⟨Z1100,(R Z4599 u114 114),Z1100,Z1100⟩,⟨(R u4 Z1834 4),Z5414,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2684,Z6338,Z2684,Z2684⟩⟩,⟨⟨(R u4 Z339 4),Z3799,Z7655,(R u4 Z339 4)⟩,⟨(R u121 Z1265 121),(R (R Z4909 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2008,(R Z5573 u114 114),Z2008,Z2008⟩,⟨(R u117 Z2846 117),Z6550,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7824,(R u4 Z561 4)⟩,⟨Z1391,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1391,Z1391⟩,⟨Z2198,(R Z5805 u114 114),Z2198,Z2198⟩,⟨(R u57 Z3010 57),(R Z6868 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z895,(R Z4346 u114 114),Z895,Z895⟩,⟨(R u87 Z1590 87),Z5146,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u112 Z2433 112),Z6058,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3331,Z7134,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3619,Z7502,(R u68 Z166 68)⟩,⟨Z1125,Z4636,Z1125,Z1125⟩,⟨(R u53 Z1874 53),Z5453,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2729 53),Z6406,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3839,(R Z7696 u64 64),(R u68 Z377 68)⟩,⟨Z1310,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1310,Z1310⟩,⟨Z2029,Z5662,Z2029,Z2029⟩,⟨Z2904,Z6606,Z2904,Z2904⟩⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5049 u15 15) u79 79),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2228,Z5830,Z2228,Z2228⟩,⟨(R Z3078 u64 64),(R Z6945 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z952,Z4386,Z952,Z952⟩,⟨(R (R u32 Z1629 32) u64 64),Z5185,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u112 Z2500 112),Z6122,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3384,(R Z7201 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3469,(R Z7282 u64 64),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z4492 u114 114),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1765,(R Z5357 u114 114),Z1765,Z1765⟩,⟨Z2585,Z6206,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z207 65),Z3710,(R Z7577 u64 64),(R u65 Z207 65)⟩,⟨(R u87 Z1179 87),(R Z4691 u114 114),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1937,(R Z5506 u124 124),Z1937,Z1937⟩,⟨(R u53 Z2756 53),Z6486,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u42 Z456 42),Z3883,(R Z7747 u64 64),(R u42 Z456 42)⟩,⟨Z1340,(R (R Z4971 u15 15) u79 79),Z1340,Z1340⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5707,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2935 121),(R Z6706 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4186,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1499,Z5090,Z1499,Z1499⟩,⟨Z2295,(R Z5872 u124 124),Z2295,Z2295⟩,⟨(R Z3232 u64 64),Z7038,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3503,Z7424,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z4530 u114 114),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1813,(R Z5394 u124 124),Z1813,Z1813⟩,⟨Z2667,Z6286,Z2667,Z2667⟩⟩,⟨⟨(R u78 Z269 78),Z3757,Z7638,(R u78 Z269 78)⟩,⟨(R u87 Z1218 87),Z4720,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z1977,Z5551,Z1977,Z1977⟩,⟨(R u53 Z2808 53),(R Z6529 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4076 u15 15) u79 79),(R Z7802 u64 64),(R Z540 u79 79)⟩,⟨Z1372,(R (R Z5003 u15 15) u79 79),Z1372,Z1372⟩,⟨(R u46 (R u42 Z2143 42) 46),Z5748,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z6805 u64 64),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4302 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1535,Z5114,Z1535,Z1535⟩,⟨Z2401,Z6002,Z2401,Z2401⟩,⟨Z3292,(R Z7117 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3581,Z7461,(R u4 Z153 4)⟩,⟨Z1108,Z4606,Z1108,Z1108⟩,⟨(R u68 Z1848 68),Z5419,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,Z6354,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z346 4),Z3806,(R Z7672 u64 64),(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),(R (R (R Z4915 u15 15) u79 79) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2013,Z5580,Z2013,Z2013⟩,⟨Z2878,(R Z6565 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4105 u15 15) u79 79),(R Z7832 u64 64),(R u68 Z574 68)⟩,⟨(R u32 Z1395 32),(R (R Z5031 u15 15) u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2210,(R Z5811 u124 124),Z2210,Z2210⟩,⟨(R u57 Z3015 57),(R Z6877 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z914 u114 114),Z4354,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5161,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2441,Z6074,Z2441,Z2441⟩,⟨Z3352,(R Z7144 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3635,Z7514,(R u68 Z170 68)⟩,⟨(R u87 Z1156 87),(R Z4640 u124 124),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u53 Z1891 53),Z5462,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2736 53),Z6418,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,Z7702,(R u1 Z389 1)⟩,⟨Z1316,(R (R Z4950 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2053,(R Z5681 u114 114),Z2053,Z2053⟩,⟨Z2908,(R Z6626 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4134,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5053 u15 15) u79 79),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2235,(R Z5836 u124 124),Z2235,Z2235⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6972,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u87 Z961 87),Z4405,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1659,Z5192,Z1659,Z1659⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6138,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3390,Z7227,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3420,Z7246,(R u1 Z9 1)⟩,⟨(R u4 Z978 4),Z4414,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1698 65),Z5325,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6162,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z175,Z3645,Z7525,Z175⟩,⟨(R u87 Z1162 87),(R Z4676 u114 114),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R u117 Z1909 117),Z5479,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),Z6442,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3866,(R Z7711 u64 64),(R u65 Z418 65)⟩,⟨Z1326,(R (R Z4957 u15 15) u79 79),Z1326,Z1326⟩,⟨(R u112 Z2061 112),(R Z5693 u114 114),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z2918 57),(R Z6650 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4156,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1464,Z5074,Z1464,Z1464⟩,⟨Z2240,(R Z5859 u114 114),Z2240,Z2240⟩,⟨Z3158,(R Z7000 u64 64),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3475,(R Z7342 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4502 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,(R Z5367 u114 114),Z1787,Z1787⟩,⟨Z2635,(R Z6230 u64 64),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z219 65),Z3727,(R Z7596 u64 64),(R u65 Z219 65)⟩,⟨Z1195,(R Z4698 u124 124),Z1195,Z1195⟩,⟨Z1957,Z5524,Z1957,Z1957⟩,⟨(R u53 Z2761 53),Z6493,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4049 u15 15) u79 79),(R Z7762 u64 64),(R Z490 u106 106)⟩,⟨Z1347,(R (R Z4977 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u57 Z2100 57),(R Z5726 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),Z6725,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4266,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1505,Z5098,Z1505,Z1505⟩,⟨Z2334,Z5962,Z2334,Z2334⟩,⟨Z3243,Z7073,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3531,Z7436,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1077,Z4540,Z1077,Z1077⟩,⟨Z1818,(R (R Z5405 u114 114) u124 124),Z1818,Z1818⟩,⟨Z2675,Z6309,Z2675,Z2675⟩⟩,⟨⟨(R Z303 u15 15),Z3783,Z7644,(R Z303 u15 15)⟩,⟨(R u57 Z1239 57),Z4729,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1995,Z5558,Z1995,Z1995⟩,⟨(R u117 Z2833 117),Z6537,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z546,(R (R Z4089 u15 15) u79 79),Z7809,Z546⟩,⟨Z1377,(R (R (R Z5009 u15 15) u79 79) u124 124),Z1377,Z1377⟩,⟨(R u46 (R u42 Z2153 42) 46),Z5792,(R u46 (R u42 Z2153 42) 46),(R u46 (R u42 Z2153 42) 46)⟩,⟨(R u121 Z2979 121),Z6846,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z864,Z4314,Z864,Z864⟩,⟨(R u78 Z1546 78),Z5134,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6026 u64 64),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3317,Z7123,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3593,Z7476,(R u4 Z158 4)⟩,⟨Z1116,Z4616,Z1116,Z1116⟩,⟨(R u68 Z1859 68),Z5430,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2717 u124 124),Z6370,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3828,(R Z7687 u64 64),(R u68 Z361 68)⟩,⟨Z1282,(R (R Z4920 u15 15) u79 79),Z1282,Z1282⟩,⟨Z2021,Z5586,Z2021,Z2021⟩,⟨Z2890,Z6574,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4112 u15 15) u79 79) u124 124),(R Z7847 u64 64),(R u68 Z586 68)⟩,⟨(R u32 Z1407 32),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2219,(R Z5823 u114 114),Z2219,Z2219⟩,⟨(R u121 Z3040 121),Z6910,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z940 u23 23),Z4365,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u32 Z1612 32),Z5168,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u112 Z2487 112),(R Z6098 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3372,Z7155,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3427,(R Z7256 u64 64),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),Z4472,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u42 Z1726 42),Z5332,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6182,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z182 1),Z3683,(R Z7551 u64 64),(R u1 Z182 1)⟩,⟨(R u87 Z1169 87),(R (R Z4683 u114 114) u124 124),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u117 Z1917 117),Z5487,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),Z6454,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3875,Z7725,(R u65 Z427 65)⟩,⟨Z1330,(R (R Z4962 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u112 Z2067 112),Z5698,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z2927 57),(R Z6670 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4172,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1472,(R Z5082 u114 114),Z1472,Z1472⟩,⟨Z2250,Z5864,Z2250,Z2250⟩,⟨Z3206,(R Z7021 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R Z7387 u64 64),(R u65 Z34 65)⟩,⟨(R u53 Z1041 53),Z4508,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1791,Z5372,Z1791,Z1791⟩,⟨Z2649,Z6246,Z2649,Z2649⟩⟩,⟨⟨(R Z250 u14 14),Z3737,(R Z7617 u64 64),(R Z250 u14 14)⟩,⟨(R u32 Z1200 32),Z4706,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1969,(R Z5529 u124 124),Z1969,Z1969⟩,⟨(R u117 Z2782 117),Z6502,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z517,(R (R Z4061 u15 15) u79 79),(R Z7775 u64 64),Z517⟩,⟨Z1358,(R (R Z4994 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z5730,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),Z6743,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z758,Z4280,Z758,Z758⟩,⟨(R u32 Z1513 32),Z5103,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2346 u110 110),Z5978,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3256,Z7087,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,Z7442,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1090,Z4552,Z1090,Z1090⟩,⟨(R u4 Z1828 4),Z5410,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2680,Z6322,Z2680,Z2680⟩⟩,⟨⟨(R Z329 u79 79),Z3789,Z7649,(R Z329 u79 79)⟩,⟨(R u57 Z1253 57),(R (R Z4905 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2004,(R Z5563 u124 124),Z2004,Z2004⟩,⟨(R u117 Z2843 117),Z6545,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4097 u15 15) u79 79) u114 114),Z7820,(R u4 Z555 4)⟩,⟨Z1388,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1388,Z1388⟩,⟨Z2193,(R Z5802 u114 114),Z2193,Z2193⟩,⟨(R u57 Z3001 57),Z6860,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z885,Z4336,Z885,Z885⟩,⟨(R u32 Z1557 32),(R Z5142 u114 114),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 Z2429 112),Z6046,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3323,Z7129,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3614,(R Z7488 u64 64),(R u68 Z163 68)⟩,⟨Z1122,Z4633,Z1122,Z1122⟩,⟨(R u68 Z1864 68),Z5449,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2723 53),Z6394,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3833,Z7692,(R u68 Z371 68)⟩,⟨Z1300,(R (R Z4941 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2026,Z5659,Z2026,Z2026⟩,⟨Z2901,(R Z6597 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4116 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1422,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1422,Z1422⟩,⟨Z2223,(R Z5827 u114 114),Z2223,Z2223⟩,⟨(R Z3074 u64 64),Z6934,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z945,Z4374,Z945,Z945⟩,⟨(R u32 Z1620 32),(R Z5182 u114 114),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u112 Z2497 112),Z6110,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3378,(R Z7166 u64 64),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,Z7275,(R u65 Z21 65)⟩,⟨(R u68 Z999 68),Z4484,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5339,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2581,Z6194,Z2581,Z2581⟩⟩,⟨⟨(R u1 Z193 1),Z3691,Z7567,(R u1 Z193 1)⟩,⟨(R u87 Z1176 87),(R Z4688 u114 114),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1928,(R Z5500 u124 124),Z1928,Z1928⟩,⟨Z2753,Z6470,Z2753,Z2753⟩⟩,⟨⟨Z436,Z3880,(R Z7740 u64 64),Z436⟩,⟨Z1337,(R (R Z4967 u15 15) u79 79),Z1337,Z1337⟩,⟨(R u112 Z2076 112),(R Z5702 u124 124),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2932 121),(R Z6686 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4180 u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1496,Z5086,Z1496,Z1496⟩,⟨(R u112 Z2273 112),Z5868,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,(R Z7030 u64 64),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3498,Z7412,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1058 117),Z4520,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1803,Z5389,Z1803,Z1803⟩,⟨Z2662,Z6266,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z262 78),Z3753,Z7633,(R u78 Z262 78)⟩,⟨(R u87 Z1211 87),Z4717,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R Z1974 u110 110),(R Z5536 u114 114),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2789 117),Z6515,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z523,(R (R Z4066 u15 15) u79 79),(R Z7795 u64 64),Z523⟩,⟨Z1367,(R (R (R Z4999 u15 15) u79 79) u124 124),Z1367,Z1367⟩,⟨(R u42 Z2138 42),(R Z5741 u114 114),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z6781,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u78 Z1532 78),Z5111,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u46 Z2356 46),Z5990,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3260,Z7107,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3570,(R Z7452 u64 64),(R u4 Z145 4)⟩,⟨Z1101,(R Z4600 u114 114),Z1101,Z1101⟩,⟨(R u4 Z1836 4),(R Z5415 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2689,Z6342,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z340 4),Z3800,(R Z7659 u64 64),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),(R (R Z4910 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2009,(R (R Z5574 u114 114) u124 124),Z2009,Z2009⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6557,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4101 u15 15) u79 79),(R Z7826 u64 64),(R u4 Z563 4)⟩,⟨Z1392,(R (R Z5027 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2200,(R Z5806 u114 114),Z2200,Z2200⟩,⟨(R u57 Z3011 57),Z6871,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z901,(R Z4348 u114 114),Z901,Z901⟩,⟨Z1592,Z5147,Z1592,Z1592⟩,⟨(R u112 Z2435 112),Z6061,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3339,Z7135,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3620,Z7510,(R u68 Z167 68)⟩,⟨Z1126,(R Z4637 u124 124),Z1126,Z1126⟩,⟨(R u53 Z1879 53),Z5456,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),Z6409,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3841,Z7697,(R u68 Z378 68)⟩,⟨Z1311,(R (R Z4947 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2030,Z5672,Z2030,Z2030⟩,⟨Z2905,Z6610,Z2905,Z2905⟩⟩,⟨⟨Z619,Z4128,Z619,Z619⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5050 u15 15) u79 79),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2230,Z5831,Z2230,Z2230⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6958 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u87 Z954 87),Z4388,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5186,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u112 (R Z2501 u110 110) 112),Z6126,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,⟨Z3385,Z7217,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3470,(R Z7286 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z4494,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1770,Z5358,Z1770,Z1770⟩,⟨Z2613,Z6210,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z208 65),Z3716,Z7578,(R u65 Z208 65)⟩,⟨(R u87 Z1180 87),(R Z4692 u114 114),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u46 Z1939 46),(R Z5507 u124 124),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2757 53),(R Z6489 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3884,(R Z7753 u64 64),(R Z461 u14 14)⟩,⟨Z1341,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1341,Z1341⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5719 u114 114),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2936 121),(R Z6708 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4188,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1500,Z5093,Z1500,Z1500⟩,⟨(R u46 Z2296 46),Z5914,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R Z3233 u64 64),Z7042,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3505,Z7428,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z4532 u114 114),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1814,Z5395,Z1814,Z1814⟩,⟨Z2668,Z6294,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z274 78),Z3775,Z7640,(R u78 Z274 78)⟩,⟨Z1221,(R Z4722 u124 124),Z1221,Z1221⟩,⟨Z1981,(R Z5553 u114 114),Z1981,Z1981⟩,⟨(R u53 Z2809 53),(R Z6530 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4078 u15 15) u79 79),Z7803,(R Z541 u79 79)⟩,⟨Z1373,(R (R Z5004 u15 15) u79 79),Z1373,Z1373⟩,⟨(R u42 Z2145 42),(R Z5751 u124 124),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2953 57),Z6819,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4306,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u78 Z1536 78),Z5127,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2412,Z6006,Z2412,Z2412⟩,⟨(R u112 Z3293 112),Z7118,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3585,Z7466,(R u4 Z154 4)⟩,⟨Z1110,Z4608,Z1110,Z1110⟩,⟨(R u68 Z1851 68),Z5422,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2713 u114 114) u124 124),Z6358,(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3809,Z7675,(R u4 Z347 4)⟩,⟨(R u121 Z1276 121),(R (R Z4916 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2014,(R Z5581 u124 124),Z2014,Z2014⟩,⟨(R Z2880 u64 64),(R Z6566 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4106 u15 15) u79 79),Z7834,(R u68 Z577 68)⟩,⟨Z1396,(R (R Z5032 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2212,Z5812,Z2212,Z2212⟩,⟨(R u121 Z3036 121),(R Z6883 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z915 u114 114),Z4356,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u32 Z1607 32),Z5163,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2444,Z6078,Z2444,Z2444⟩,⟨Z3353,Z7145,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3639,Z7516,(R u68 Z171 68)⟩,⟨(R u87 Z1157 87),Z4644,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u117 Z1900 117),Z5473,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),Z6422,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3860,(R Z7704 u64 64),(R u1 Z392 1)⟩,⟨Z1317,(R (R Z4951 u15 15) u79 79),Z1317,Z1317⟩,⟨(R Z2055 u48 48),Z5682,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2909,Z6630,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z631 78),Z4136,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1447,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1447,Z1447⟩,⟨Z2236,Z5837,Z2236,Z2236⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6976,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z967,Z4406,Z967,Z967⟩,⟨(R u1 Z1663 1),Z5315,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2505 112),Z6142,(R u112 Z2505 112),(R u112 Z2505 112)⟩,⟨Z3412,Z7228,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40377 ok40377)
