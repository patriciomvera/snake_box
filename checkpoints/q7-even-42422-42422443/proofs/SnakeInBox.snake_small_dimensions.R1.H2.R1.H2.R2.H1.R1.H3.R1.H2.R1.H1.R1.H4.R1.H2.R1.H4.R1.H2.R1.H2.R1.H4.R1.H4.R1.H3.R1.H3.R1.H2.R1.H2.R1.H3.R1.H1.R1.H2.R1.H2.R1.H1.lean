import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s42610 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140204310388927) (lf 1153029267886997542) (lf 155653)) (node (lf 7046832169) (lf 12080021509) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575865450695) (lf 1117005965339246646) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 134705812644005) (lf 124807858847814) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 42334217707533) (lf 3375405) (lf 140752253845596) (lf 42334217707533)) (node (lf 105015240155307) (lf 16912523388) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707800064226900869260) (lf 126457662455886) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 8191147079233580695564) (lf 1941731) (lf 1941731))) (node (node (lf 84023517546408279848181766) (lf 3490135) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104703966975552176150) (lf 918828887084285996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134155184259268) (lf 140752723214348) (lf 134155184259268) (lf 134155184259268)) (node (lf 1153052362330144944) (lf 7305658333195195957270) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 122608365609119) (lf 3359103) (lf 122608365609119) (lf 122608365609119)) (node (lf 34638576082975) (lf 9298122879135705120814) (lf 34638576082975) (lf 34638576082975)) (node (lf 1126020867820241098) (lf 140752723378208) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17114783959) (lf 8191147090228696973344) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597579) (lf 3326211) (lf 972880885416919088) (lf 1597579)) (node (lf 3959808043) (lf 113254932594695) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 17046683702) (lf 15638012103) (lf 15638012103)) (node (lf 135805324288167) (lf 1130525565012131902) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13892837515) (lf 3424565) (lf 8560226107782356140102) (lf 13892837515)) (node (lf 3288719401) (lf 1144052852743716988) (lf 3288719401) (lf 3288719401)) (node (lf 16040730831) (lf 9150621006130030886998) (lf 16040730831) (lf 16040730831)) (node (lf 7315693645) (lf 828744798566531092) (lf 7315693645) (lf 7315693645))) (node (node (lf 3825410069) (lf 3162463) (lf 3825410069) (lf 3825410069)) (node (lf 136901614280873) (lf 9150503889449974857772) (lf 136901614280873) (lf 136901614280873)) (node (lf 135804653084887) (lf 124809468690452) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023669) (lf 891816090379272214) (lf 2023669) (lf 2023669))) (node (node (lf 12013838499) (lf 837756396002066439) (lf 12013838499) (lf 12013838499)) (node (lf 4228325409) (lf 963869282075590708) (lf 4228325409) (lf 4228325409)) (node (lf 16980353229) (lf 140754334023716) (lf 16980353229) (lf 16980353229)) (node (lf 136905775325369) (lf 8560181050895361425440) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 139271) (lf 3178773) (lf 1153043562209460272) (lf 139271)) (node (lf 11068532859376786292748) (lf 1035930177802911802) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13893198019) (lf 9298140900131284402234) (lf 13893198019) (lf 13893198019)) (node (lf 108807751456828358694338600) (lf 140754334302278) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 3691405347) (lf 7896134291938117009438) (lf 3691405347) (lf 3691405347)) (node (lf 1513254010118275088) (lf 138553766936676) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7449927759) (lf 104466221613076) (lf 7449927759) (lf 7449927759))) (node (node (lf 10404224882845061103626) (lf 3228009) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 103916399648939) (lf 125355869110316) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798001593970114710) (lf 1130525562327777302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 8560289131788860375062) (lf 2007157) (lf 2007157))) (node (node (lf 125906229436579) (lf 11543814188) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 8412643138097551884340) (lf 1613893) (lf 1613893)) (node (lf 140202699612375) (lf 1022418282294476848) (lf 140202699612375) (lf 140202699612375)) (node (lf 2056315) (lf 8560118002699601379364) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1253521) (lf 3408159) (lf 1153042463234687032) (lf 1253521)) (node (lf 130303739076749) (lf 14362001413) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827885064449117683724) (lf 136353133035596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712016041) (lf 738667307118788620) (lf 16712016041) (lf 16712016041))) (node (node (lf 12013723795) (lf 3293511) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 139648580960286) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698602707) (lf 1022399588180606988) (lf 14698602707) (lf 14698602707)) (node (lf 16040927441) (lf 1044917583901573142) (lf 16040927441) (lf 16040927441))) (node (node (lf 34636831121435) (lf 3375481) (lf 34636831121435) (lf 34636831121435)) (node (lf 16980091053) (lf 963865983540707374) (lf 16980091053) (lf 16980091053)) (node (lf 1117012018962432152) (lf 17181728794) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2007221) (lf 140749836845082) (lf 2007221) (lf 2007221))) (node (node (lf 127005338443943) (lf 927837189676056622) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687948871) (lf 9371972909123995729972) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 1022421581366280248) (lf 843875) (lf 843875)) (node (lf 141304224522429) (lf 8560081975002093977638) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 286727) (lf 9445881521099733975230) (lf 8191345251910836518950) (lf 286727)) (node (lf 12416524455) (lf 1026919677798285319) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 1035945568885194806) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 120958896332892) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 9887797121270329483268) (lf 3522861) (lf 8117459209618201296958) (lf 9887797121270329483268)) (node (lf 131403519221927) (lf 17046683655) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695823) (lf 9371972923417646891086) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 1153022669072302092) (lf 1958115) (lf 1958115))) (node (node (lf 118208171532435) (lf 3227993) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 7600896322462261133356) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587159) (lf 124805307432980) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153051262549885104) (lf 7231916392896497319958) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 14966841503) (lf 3473791) (lf 14966841503) (lf 14966841503)) (node (lf 69823216672815) (lf 125356003328046) (lf 69823216672815) (lf 69823216672815)) (node (lf 191321265094732) (lf 1022418281489170468) (lf 191321265094732) (lf 191321265094732)) (node (lf 66528305946681) (lf 7969822190140798730272) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 873787397950750852) (lf 3547567) (lf 140750106263600) (lf 873787397950750852)) (node (lf 11611234443) (lf 136348368306230) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 1117019159478976566) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394310) (lf 1022431477776384068) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 113260302041226) (lf 3408183) (lf 8560262142076933308496) (lf 113260302041226)) (node (lf 11215841098488869093392) (lf 810734797969588254) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966972615) (lf 126458467762266) (lf 14966972615) (lf 14966972615)) (node (lf 7315497005) (lf 828750296124751892) (lf 7315497005) (lf 7315497005))) (node (node (lf 5973155865) (lf 3391845) (lf 5973155865) (lf 5973155865)) (node (lf 136351858458776) (lf 9371873825534146887724) (lf 136351858458776) (lf 136351858458776)) (node (lf 135804250415255) (lf 124804636295190) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007219) (lf 7305766419586253045782) (lf 2007219) (lf 2007219))) (node (node (lf 8338730055520019054755) (lf 1144001175697211422) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926021652512) (lf 1116991671687888948) (lf 175926021652512) (lf 175926021652512)) (node (lf 52232909938719) (lf 124807187578918) (lf 52232909938719) (lf 52232909938719)) (node (lf 136905641238713) (lf 6789149506826970382372) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 204805) (lf 3293461) (lf 972880885953790008) (lf 204805)) (node (lf 97318390292621) (lf 1144016568389681159) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 138550948364346) (lf 14698504331) (lf 14698504331)) (node (lf 136904835916005) (lf 1044959922079203408) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456909) (lf 3522881) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 9371873817837565493278) (lf 12148170915) (lf 12148170915)) (node (lf 14027432137) (lf 139653412798566) (lf 14027432137) (lf 14027432137)) (node (lf 7449731119) (lf 1044939574134423572) (lf 7449731119) (lf 7449731119))) (node (node (lf 10404369013426299748362) (lf 3391851) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1126004373065261226) (lf 139649520484396) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1549287205854838808) (lf 124805710135322) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 8389566565) (lf 103364830691354) (lf 8389566565) (lf 8389566565))) (node (node (lf 6641602578041397330052) (lf 1035922481221517356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940561512800755716) (lf 9150548929844295155764) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 140202699612319) (lf 1130507971886301232) (lf 140202699612319) (lf 140202699612319)) (node (lf 1007675) (lf 140750106165284) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1646745) (lf 3244321) (lf 891817192441036862) (lf 1646745)) (node (lf 8707655931444491223180) (lf 1135024762768031830) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 9150611993433217990732) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007725) (lf 5903633720499123699724) (lf 1007725) (lf 1007725))) (node (node (lf 1243006692703223812) (lf 3457357) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9002857885867424759972) (lf 7895990184446622285868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 1022408384273760268) (lf 14698569875) (lf 14698569875)) (node (lf 16040730801) (lf 846764700942467094) (lf 16040730801) (lf 16040730801))) (node (node (lf 52231030448159) (lf 3473785) (lf 52231030448159) (lf 52231030448159)) (node (lf 4228341807) (lf 1116988373153005614) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 1022413883174158368) (lf 52232909840411) (lf 52232909840411)) (node (lf 8121147479) (lf 999903577189629978) (lf 8121147479) (lf 8121147479))) (node (node (lf 126455112851618) (lf 1026916381478387758) (lf 126455112851618) (lf 126455112851618)) (node (lf 98531217821735768226848774) (lf 9372080995515052818484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892579) (lf 1022435875017654328) (lf 1892579) (lf 1892579)) (node (lf 9445872513899808129212) (lf 7231952430489609371686) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 548899) (lf 17249067261) (lf 7010591507102250238000) (lf 548899)) (node (lf 15637749925) (lf 1135006070465789959) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 14630469686) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 127558584074344) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 3457327) (lf 8560280146579838173246) (lf 11611021453)) (node (lf 11745452199) (lf 1144039658134208517) (lf 11745452199) (lf 11745452199)) (node (lf 12322920488879339946054) (lf 9371927891819419615318) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1859787) (lf 7305766414088694906892) (lf 1859787) (lf 1859787))) (node (node (lf 117658348617879) (lf 3359067) (lf 117658348617879) (lf 117658348617879)) (node (lf 8120639543) (lf 8486340038001930223660) (lf 8120639543) (lf 8120639543)) (node (lf 52232641372183) (lf 124806918242324) (lf 52232641372183) (lf 52232641372183)) (node (lf 958515) (lf 1153018271696814102) (lf 958515) (lf 958515))) (node (node (lf 2214846481) (lf 8925921287) (lf 2214846481) (lf 2214846481)) (node (lf 140200551866527) (lf 139649654702126) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353243) (lf 1022421580024102948) (lf 16980353243) (lf 16980353243)) (node (lf 13872496543863466033208) (lf 999902482107449376) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 303109) (lf 3227913) (lf 8560145030894435418160) (lf 303109)) (node (lf 12550758563) (lf 139646432886791) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 112162668904506) (lf 5302231115) (lf 5302231115)) (node (lf 9076870067985174806694) (lf 140752723673156) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 3178809) (lf 1153049062854688862) (lf 1187857)) (node (lf 11879686313) (lf 963857187447685150) (lf 11879686313) (lf 11879686313)) (node (lf 1712209) (lf 8486529214475047567450) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 855775192826560532) (lf 1941677) (lf 1941677))) (node (node (lf 12416458905) (lf 3359079) (lf 12416458905) (lf 12416458905)) (node (lf 1531963) (lf 9150548925446248644652) (lf 1531963) (lf 1531963)) (node (lf 122609976533143) (lf 828744801452490774) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023603) (lf 8191237156723686408214) (lf 2023603) (lf 2023603))) (node (node (lf 55528894341157) (lf 837764092583575557) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 9371783757939645825076) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418639) (lf 1022425978204897318) (lf 69825364418639) (lf 69825364418639)) (node (lf 141303956054201) (lf 6789194542823244169252) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 335897) (lf 3227927) (lf 8191210153817619808312) (lf 335897)) (node (lf 103915728511141) (lf 13690830855) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 9298194943326812946490) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257833) (lf 1044959922616074328) (lf 15638257833) (lf 15638257833))) (node (node (lf 14027202705) (lf 3195205) (lf 14027202705) (lf 14027202705)) (node (lf 837768498751226002) (lf 9298122870339612098590) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107619411) (lf 9371981942711529554020) (lf 6107619411) (lf 6107619411)) (node (lf 1958063) (lf 140752387293204) (lf 1958063) (lf 1958063))) (node (node (lf 14832607373) (lf 3285391) (lf 14832607373) (lf 14832607373)) (node (lf 12685107381) (lf 9298194935630231552044) (lf 12685107381) (lf 12685107381)) (node (lf 1549304248486395928) (lf 15235252250) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16712114405) (lf 140748226035738) (lf 16712114405) (lf 16712114405))) (node (node (lf 8412526040113757855876) (lf 1144008872278605868) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369543875) (lf 8412697181293080428596) (lf 15369543875) (lf 15369543875)) (node (lf 140202699514015) (lf 1022439173015715888) (lf 140202699514015) (lf 140202699514015)) (node (lf 2056379) (lf 8191246171619522560036) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1812045835) (lf 3195173) (lf 140750643232836) (lf 1812045835)) (node (lf 1433647) (lf 14630821978) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 8412679181188222074958) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007727) (lf 1153003977374351372) (lf 1007727) (lf 1007727))) (node (node (lf 1237015) (lf 3178833) (lf 1237015) (lf 1237015)) (node (lf 1098981675520925860) (lf 9371729710346070769708) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14832836805) (lf 124807187365900) (lf 14832836805) (lf 14832836805)) (node (lf 17248919761) (lf 8560009908611962896406) (lf 17248919761) (lf 17248919761))) (node (node (lf 52231030431767) (lf 3219847) (lf 52231030431767) (lf 52231030431767)) (node (lf 4228309023) (lf 9297996778346138517550) (lf 4228309023) (lf 4228309023)) (node (lf 104576584816600607743361050) (lf 1022421579755667488) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8523800631) (lf 999917870841004058) (lf 8523800631) (lf 8523800631))) (node (node (lf 2751782949) (lf 1144009971790233646) (lf 2751782949) (lf 2751782949)) (node (lf 127008023060679) (lf 981896874993221686) (lf 127008023060679) (lf 127008023060679)) (node (lf 64328477483045) (lf 140749837197368) (lf 64328477483045) (lf 64328477483045)) (node (lf 14093884496544902529086) (lf 855787294433984550) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 855787295105073200) (lf 1335429)) (node (lf 8560118009301034123428) (lf 102263507337270) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047159881) (lf 15301640246) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 1022424880303865918) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11745353873) (lf 3260721) (lf 1153049060707205182) (lf 11745353873)) (node (lf 16040583343) (lf 1135033558861054054) (lf 16040583343) (lf 16040583343)) (node (lf 122609573945543) (lf 138552827412566) (lf 122609573945543) (lf 122609573945543)) (node (lf 1663147) (lf 8191291194421656813580) (lf 1663147) (lf 1663147))) (node (node (lf 2214797335) (lf 3490139) (lf 2214797335) (lf 2214797335)) (node (lf 8120639541) (lf 7600977387255553949740) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038389123694614) (lf 124807723646996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 811091) (lf 7969822184643240591382) (lf 811091) (lf 811091))) (node (node (lf 88521290481808) (lf 139646903238663) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650796044446) (lf 9298276001523035996206) (lf 139650796044446) (lf 139650796044446)) (node (lf 16980353243) (lf 1022435873675477028) (lf 16980353243) (lf 16980353243)) (node (lf 141303956299993) (lf 7305793446681575456800) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1613957) (lf 3195149) (lf 1153030368069730352) (lf 1613957)) (node (lf 24741897609229) (lf 12482723845) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 117660227125306) (lf 13893214411) (lf 13893214411)) (node (lf 66527500754985) (lf 1022438074980466758) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 3288604689) (lf 3440955) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 102265185058846) (lf 3691421747) (lf 3691421747)) (node (lf 12396576851988690042896) (lf 9372063002007264231514) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980484301) (lf 999895880608120852) (lf 16980484301) (lf 16980484301))) (node (node (lf 50029859659795) (lf 3506535) (lf 50029859659795) (lf 50029859659795)) (node (lf 11585104749883086422042) (lf 8486484153190006341676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 8191327264458147414166) (lf 1022425977131155478) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859795) (lf 8191291199919214952470) (lf 1859795) (lf 1859795))) (node (node (lf 88255274414894044227608580) (lf 918828887084204039) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13624729795) (lf 8412634130898297126964) (lf 13624729795) (lf 13624729795)) (node (lf 12913148743045081579550) (lf 1130525563401519142) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 9445854497302812229816) (lf 1153018272636338212) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1187973) (lf 3162395) (lf 1153030368606601272) (lf 1187973)) (node (lf 130304812916909) (lf 963883578881130574) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132727140365) (lf 119860458373196) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638241481) (lf 140752387334238) (lf 15638241481) (lf 15638241481))) (node (node (lf 5570207763) (lf 3162439) (lf 5570207763) (lf 5570207763)) (node (lf 11363716797751741530132) (lf 125354929586206) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1761491) (lf 9298276032309361573990) (lf 1761491) (lf 1761491)) (node (lf 17114718415) (lf 103364159553558) (lf 17114718415) (lf 17114718415))) (node (node (lf 14765490316) (lf 3424627) (lf 14765490316) (lf 14765490316)) (node (lf 16980091067) (lf 9372080991117006307372) (lf 16980091067) (lf 16980091067)) (node (lf 136903762043081) (lf 124808529051674) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072821) (lf 140749299908634) (lf 2072821) (lf 2072821))) (node (node (lf 88858040197222780681601030) (lf 95661135872007) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 126455917625396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1144036915530023070) (lf 140754334122032) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 1711436586065756252) (lf 6789194543922755797030) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 13624254603) (lf 3211559) (lf 999913479102775376) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 15301910628) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 8412697195586731589710) (lf 130306155323533) (lf 130306155323533)) (node (lf 811051) (lf 8191075021639542636556) (lf 811051) (lf 811051))) (node (node (lf 47832447049751) (lf 3359063) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 8412526040109193527340) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269854691524) (lf 1022431474018287628) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 17248886961) (lf 8191093041535610290198) (lf 17248886961) (lf 17248886961))) (node (node (lf 105014166282391) (lf 3441021) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341855) (lf 113261375242286) (lf 8523341855) (lf 8523341855)) (node (lf 122610245066955) (lf 1022435873407041568) (lf 122610245066955) (lf 122610245066955)) (node (lf 17114800375) (lf 7305658338692754096160) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288670245) (lf 837768490630152199) (lf 3288670245) (lf 3288670245)) (node (lf 127008023109831) (lf 1144026463994478646) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076771388835266596) (lf 124807321976894) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304358953199) (lf 7231979452087373643814) (lf 141304358953199) (lf 141304358953199)))))) (node (node (node (node (node (lf 548869) (lf 140204310257855) (lf 8191246172719034187814) (lf 548869)) (node (lf 7046897705) (lf 12080685108) (lf 7046897705) (lf 7046897705)) (node (lf 1035945575865442498) (lf 1144027563506122806) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108474179749) (lf 114361826566224) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9887652990688889487364) (lf 3391789) (lf 140752388063326) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 16912449543) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132620) (lf 136353267253326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056429) (lf 1153018271025725452) (lf 2056429) (lf 2056429))) (node (node (lf 87421443301523) (lf 3539287) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407757334) (lf 11543167020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134155184308420) (lf 140754333827084) (lf 134155184308420) (lf 134155184308420)) (node (lf 1071986469257216176) (lf 8191102048734865047574) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12819095703) (lf 3383707) (lf 12819095703) (lf 12819095703)) (node (lf 69823216705583) (lf 9371909855430677545006) (lf 69823216705583) (lf 69823216705583)) (node (lf 1126021967331868874) (lf 140754333990944) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16577781975) (lf 1153018272367902752) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335443) (lf 3416479) (lf 990895283926433840) (lf 1335443)) (node (lf 11745468587) (lf 1089590) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 1035953265466703926) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 1044959920871243838) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13892968587) (lf 3473717) (lf 8117540278809540624454) (lf 13892968587)) (node (lf 3288719377) (lf 94568603549726) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 9298194958719975735382) (lf 122609439695047) (lf 122609439695047)) (node (lf 7315693613) (lf 999881586956746772) (lf 7315693613) (lf 7315693613))) (node (node (lf 5972893717) (lf 3318163) (lf 5972893717) (lf 5972893717)) (node (lf 136901614280857) (lf 9298077842039919706156) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610110881943) (lf 127558583386132) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056437) (lf 972880883672088598) (lf 2056437) (lf 2056437))) (node (node (lf 11476983971) (lf 10604290078) (lf 11476983971) (lf 11476983971)) (node (lf 4228259873) (lf 981883680853508148) (lf 4228259873) (lf 4228259873)) (node (lf 1826911) (lf 1022413883576811558) (lf 1826911) (lf 1826911)) (node (lf 141303956283609) (lf 8560262115688654241824) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 204807) (lf 3195157) (lf 1153049059767681072) (lf 204807)) (node (lf 11068532857727317475340) (lf 1116994971095728186) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698537163) (lf 125356808634426) (lf 14698537163) (lf 14698537163)) (node (lf 13282196222757367775272) (lf 1022435876628267088) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1450129) (lf 3375425) (lf 1450129) (lf 1450129)) (node (lf 3959840803) (lf 8043708244528061857822) (lf 3959840803) (lf 3959840803)) (node (lf 14027448525) (lf 139653278580836) (lf 14027448525) (lf 14027448525)) (node (lf 7449927727) (lf 17181409300) (lf 7449927727) (lf 7449927727))) (node (node (lf 10404368998033136959498) (lf 3260777) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015911276715) (lf 126455380754476) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 140754333909014) (lf 1777753) (lf 1777753)) (node (lf 8389599349) (lf 1153043560464629782) (lf 8389599349) (lf 8389599349))) (node (node (lf 99517413531813) (lf 11543085063) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505183301) (lf 9150512901047276126260) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610245099679) (lf 103365904982064) (lf 122610245099679) (lf 122610245099679)) (node (lf 1024123) (lf 1153022670682914852) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384593) (lf 3490079) (lf 8560289150480558047288) (lf 1384593)) (node (lf 130304812884109) (lf 14362386518) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 138552156323916) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 855760899175251980) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14161207443) (lf 3342663) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 8486529181489698734110) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134467) (lf 124803965206540) (lf 14430134467) (lf 14430134467)) (node (lf 16040927409) (lf 140747554897942) (lf 16040927409) (lf 16040927409))) (node (node (lf 52229017165851) (lf 3408249) (lf 52229017165851) (lf 52229017165851)) (node (lf 1135011022429913260) (lf 981880382318624814) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1794139) (lf 17181925402) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 122058407919642) (lf 2023543) (lf 2023543))) (node (node (lf 127005338427555) (lf 963865986695086126) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 9371981916323250487348) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 1022424879901212728) (lf 811075) (lf 811075)) (node (lf 9445872513900345131228) (lf 1153018272770555942) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 548871) (lf 9445881521099197104318) (lf 1153042462026727462) (lf 548871)) (node (lf 15637749927) (lf 1035926879268028468) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 1117010363385823286) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 122058407960670) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 11610988683) (lf 3359023) (lf 8191246185913173721150) (lf 11610988683)) (node (lf 12819243183) (lf 1035953267547095140) (lf 12819243183) (lf 12819243183)) (node (lf 52232238784583) (lf 9372081009808703979598) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056431) (lf 855787292689154060) (lf 2056431) (lf 2056431))) (node (node (lf 86871620378770) (lf 3277145) (lf 86871620378770) (lf 86871620378770)) (node (lf 31339772813353) (lf 7896044227642150830124) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232775721031) (lf 124805575901204) (lf 52232775721031) (lf 52232775721031)) (node (lf 974965) (lf 7674638250666331865110) (lf 974965) (lf 974965))) (node (node (lf 999903581619609750) (lf 3506559) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 69823216672799) (lf 126455514972206) (lf 69823216672799) (lf 69823216672799)) (node (lf 191323345494106) (lf 103365099675684) (lf 191323345494106) (lf 191323345494106)) (node (lf 66527500640313) (lf 8191183119025716002848) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1089541) (lf 3383707) (lf 7305766433879904206896) (lf 1089541)) (node (lf 11745452195) (lf 136347495350279) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 1135043453861691446) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266394278) (lf 1022435875822960708) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 113261375783050) (lf 3424567) (lf 8191345275000580702288) (lf 113261375783050)) (node (lf 11879702701) (lf 98966650126366) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 136354072559706) (lf 16040714439) (lf 16040714439)) (node (lf 1941733) (lf 140748226035732) (lf 1941733) (lf 1941733))) (node (node (lf 10805780631) (lf 3424613) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424494424216) (lf 117659287601196) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122609976631495) (lf 1022405086409916438) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056439) (lf 8191210135125922136086) (lf 2056439) (lf 2056439))) (node (node (lf 1351717) (lf 783720902088310828) (lf 1351717) (lf 1351717)) (node (lf 175926021586976) (lf 1135006070465806388) (lf 175926021586976) (lf 175926021586976)) (node (lf 69825364451407) (lf 1022421580158320678) (lf 69825364451407) (lf 69825364451407)) (node (lf 136905641107641) (lf 7010510435711887654948) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 204817) (lf 3326229) (lf 990895284463304760) (lf 204817)) (node (lf 103915460059301) (lf 963882479369502796) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 139650460008506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608659625) (lf 140752723771472) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14026940557) (lf 3547567) (lf 14026940557) (lf 14026940557)) (node (lf 12148170899) (lf 8043744273325080887326) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 138555109113976) (lf 14027432081) (lf 14027432081)) (node (lf 1958119) (lf 140750239547412) (lf 1958119) (lf 1958119))) (node (node (lf 12684894349) (lf 3441003) (lf 12684894349) (lf 12684894349)) (node (lf 1126003273486450858) (lf 9150611975841031946284) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1549304248486510616) (lf 124806381305882) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 8389566517) (lf 855771894291628058) (lf 8389566517) (lf 8389566517))) (node (node (lf 8412490009117514285188) (lf 1116987274514333740) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495683) (lf 9298122882434240004148) (lf 13490495683) (lf 13490495683)) (node (lf 140202699579599) (lf 1022424879364341808) (lf 140202699579599) (lf 140202699579599)) (node (lf 2072827) (lf 7305766427282834440228) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1646761) (lf 3277089) (lf 999903583498125374) (lf 1646761)) (node (lf 8707709976289488486540) (lf 1144031961552699397) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301387) (lf 9371972922318135263308) (lf 121510062301387) (lf 121510062301387)) (node (lf 893003) (lf 6493929530858903093260) (lf 893003) (lf 893003))) (node (node (lf 10182836929063844724740) (lf 3408207) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098981675520925874) (lf 95669054717996) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832836819) (lf 1022413881831981068) (lf 14832836819) (lf 14832836819)) (node (lf 17248919785) (lf 7010483406417541988374) (lf 17248919785) (lf 17248919785))) (node (node (lf 34636696870935) (lf 3506553) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341791) (lf 1135002771930923054) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961290) (lf 1022418281220735008) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8121147447) (lf 1044939574134423578) (lf 8121147447) (lf 8121147447))) (node (node (lf 126455515512999) (lf 1035923580733145134) (lf 126455515512999) (lf 126455515512999)) (node (lf 98531217821735768159698950) (lf 12482723894) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859779) (lf 999900278990553144) (lf 1859779) (lf 1859779)) (node (lf 9335178535360133824700) (lf 8191183122324250886182) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249067257) (lf 8191183127821809025072) (lf 77978150488493595035746308)) (node (lf 12416589993) (lf 1144013269854748677) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 1035947767908483126) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 17181409379) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13758505101) (lf 3522863) (lf 1153042463637340222) (lf 13758505101)) (node (lf 12819226795) (lf 1144039658604183652) (lf 12819226795) (lf 12819226795)) (node (lf 114912858300615) (lf 125358687682646) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859755) (lf 8191210129628363997196) (lf 1859755) (lf 1859755))) (node (node (lf 117658348609682) (lf 3391835) (lf 117658348609682) (lf 117658348609682)) (node (lf 66524279136297) (lf 9150422824656682041388) (lf 66524279136297) (lf 66524279136297)) (node (lf 103367511432038939215151174) (lf 12617277460) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 846777895082197014) (lf 974947) (lf 974947))) (node (node (lf 1297054836638023696) (lf 113258623778823) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 140200551768223) (lf 9150611976940543574062) (lf 140200551768223) (lf 140200551768223)) (node (lf 1810651) (lf 1022424878559035428) (lf 1810651) (lf 1810651)) (node (lf 13872496543862660726840) (lf 140750106132512) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 565253) (lf 3260681) (lf 1153025970023153712) (lf 565253)) (node (lf 12550758539) (lf 918836587491065914) (lf 12550758539) (lf 12550758539)) (node (lf 5167996995) (lf 8412634134196832010298) (lf 5167996995) (lf 5167996995)) (node (lf 1908841) (lf 140754334285892) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3277113) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 10603642910) (lf 11879686289) (lf 11879686289)) (node (lf 44535523156041) (lf 9371972930014716657754) (lf 44535523156041) (lf 44535523156041)) (node (lf 16980484325) (lf 999890383049900052) (lf 16980484325) (lf 16980484325))) (node (node (lf 14563942553) (lf 3408231) (lf 14563942553) (lf 14563942553)) (node (lf 11585104751532957909034) (lf 9298122878036193493036) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 135804653068439) (lf 103364160151574) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056419) (lf 8117459187627968741398) (lf 2056419) (lf 2056419))) (node (node (lf 88253503491431971867082756) (lf 837764097616855084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97322144410151951708749891) (lf 7600977391653600460852) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 52232641437727) (lf 1022431475763118118) (lf 52232641437727) (lf 52232641437727)) (node (lf 136904835801273) (lf 846773497975144484) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 598041) (lf 3277079) (lf 1153025970560024632) (lf 598041)) (node (lf 97318390243469) (lf 1026932874152804428) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688525) (lf 9372080998813587701818) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835915977) (lf 140754334449752) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 9371909846634584522782) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 9298276031209849946212) (lf 5839151171) (lf 5839151171)) (node (lf 17114718439) (lf 720658405899059222) (lf 17114718439) (lf 17114718439))) (node (node (lf 12617777292) (lf 3482023) (lf 12617777292) (lf 12617777292)) (node (lf 139100906021045) (lf 9371981911925203976236) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564384969) (lf 124807320944666) (lf 14564384969) (lf 14564384969)) (node (lf 2040053) (lf 999890383049900058) (lf 2040053) (lf 2040053))) (node (node (lf 1368103) (lf 810743599364210734) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 9150566944242804670516) (lf 13758963909) (lf 13758963909)) (node (lf 1144036915530088654) (lf 1130525564072607792) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 2072701) (lf 8191345250811324891172) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2885902347) (lf 3260709) (lf 972886383780364358) (lf 2885902347)) (node (lf 26941189349415) (lf 14630469639) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 9298122896727891165262) (lf 130306155323589) (lf 130306155323589)) (node (lf 909387) (lf 720652908340920332) (lf 909387) (lf 909387))) (node (node (lf 47830836387863) (lf 3244369) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638441930791) (lf 7527082324569524437036) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443482329) (lf 1022421578413490188) (lf 16443482329) (lf 16443482329)) (node (lf 17248919729) (lf 1153009475603660822) (lf 17248919729) (lf 17248919729))) (node (node (lf 10551960982613844549658) (lf 3375485) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 8523341879) (lf 9371783754641110941742) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825607806998102042) (lf 1022424878290599968) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986798679) (lf 1044957166320730138) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288670247) (lf 1144009971319816199) (lf 3288670247) (lf 3288670247)) (node (lf 118211393151171) (lf 13690830902) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731139018789) (lf 140752723574840) (lf 57731139018789) (lf 57731139018789)) (node (lf 14093884496544902398014) (lf 999902482510102566) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 882808892869345328) (lf 1597573)) (node (lf 1400875) (lf 102258474139655) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 15435874358) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777095) (lf 1022431477373730878) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13892837521) (lf 3309873) (lf 8191291225207982391364) (lf 13892837521)) (node (lf 8781505959783715651750) (lf 1144040758115811430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405666967751) (lf 139652339056726) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023323630321834) (lf 8191345237617185357836) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3825410071) (lf 3539291) (lf 3825410071) (lf 3825410071)) (node (lf 8120639529) (lf 112161729380396) (lf 8120639529) (lf 8120639529)) (node (lf 122610110882003) (lf 124807857881108) (lf 122610110882003) (lf 122610110882003)) (node (lf 811059) (lf 8191183113528157863958) (lf 811059) (lf 811059))) (node (node (lf 2617548835) (lf 783713199668314119) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196232862) (lf 9372080992216517935150) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16980353229) (lf 1022439172210409508) (lf 16980353229) (lf 16980353229)) (node (lf 141303956299961) (lf 8560172043696106668064) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 188423) (lf 3244301) (lf 1153035865627951152) (lf 188423)) (node (lf 26941055082509) (lf 12483338298) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980291) (lf 8412679170193105797178) (lf 13758980291) (lf 13758980291)) (node (lf 66527500738633) (lf 1022439174492110918) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436088337) (lf 3473723) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 9371783745845017919518) (lf 3959857203) (lf 3959857203)) (node (lf 12396576851988690042896) (lf 9372081016405773746266) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16980484269) (lf 140749299908628) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738740763) (lf 3539303) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124557991190806554) (lf 9150566939844758159404) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002144061571222) (lf 1022431474689376278) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859763) (lf 8117540252421261557782) (lf 1859763) (lf 1859763))) (node (node (lf 99517145063587) (lf 927836090164428844) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 9371864822732938641460) (lf 14161600707) (lf 14161600707)) (node (lf 12913288357382577569822) (lf 1044959919260631078) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 9187586568371679461560) (lf 846777896021721124) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1253509) (lf 3195163) (lf 1153035866164822072) (lf 1253509)) (node (lf 130304007577741) (lf 13825515598) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132458639373) (lf 9298140910026889052236) (lf 51132458639373) (lf 51132458639373)) (node (lf 15638241449) (lf 140754334498910) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812127763) (lf 3211591) (lf 1812127763) (lf 1812127763)) (node (lf 93091568007182266614972436) (lf 126454441230366) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1794259) (lf 9372081023002843512934) (lf 1794259) (lf 1794259)) (node (lf 17114718383) (lf 855766396733440022) (lf 17114718383) (lf 17114718383))) (node (node (lf 120958896832652) (lf 3473779) (lf 120958896832652) (lf 120958896832652)) (node (lf 12685058221) (lf 810743594062610478) (lf 12685058221) (lf 12685058221)) (node (lf 136903762043033) (lf 124809065988122) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980549813) (lf 103366441500698) (lf 16980549813) (lf 16980549813))) (node (node (lf 88859811084653856798556166) (lf 837765197128482862) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 136351522422836) (lf 1630279) (lf 1630279)) (node (lf 1144036915261587614) (lf 103366441852984) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 1711436586065690716) (lf 846773498109362214) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1400971) (lf 3260711) (lf 140751448539216) (lf 1400971)) (node (lf 11142328850567662002218) (lf 15436128358) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 121509793800333) (lf 9298140911126400680014) (lf 121509793800333) (lf 121509793800333)) (node (lf 614443) (lf 8191102043237306908684) (lf 614443) (lf 614443))) (node (node (lf 84022336846697872777953286) (lf 3408215) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93694038668630720082395158) (lf 9150395803058917769260) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 120960776290500) (lf 1022435872064864268) (lf 120960776290500) (lf 120960776290500)) (node (lf 15638077617) (lf 1153011674626949142) (lf 15638077617) (lf 15638077617))) (node (node (lf 122606352326807) (lf 3473789) (lf 122606352326807) (lf 122606352326807)) (node (lf 34638576148527) (lf 117659421818926) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675210) (lf 1022439171941974048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130791) (lf 7969741125347505913888) (lf 16712130791) (lf 16712130791))) (node (node (lf 3825541157) (lf 918833288956182580) (lf 3825541157) (lf 3825541157)) (node (lf 963883583378350274) (lf 963883575726948406) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 130307766132933) (lf 107764756799556) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304358953183) (lf 8117423167627042734118) (lf 141304358953183) (lf 141304358953183)))))) (node (node (node (node (node (lf 90119) (lf 9445881521099734106334) (lf 1153030367398641702) (lf 90119)) (node (lf 11342766245) (lf 12080021511) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 981902372551442486) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 124808529936464) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 9887797105876965343236) (lf 3440941) (lf 140753059151976) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 17046683653) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 138552290541646) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941707) (lf 846777894411108364) (lf 1941707) (lf 1941707))) (node (node (lf 118207768879251) (lf 3178841) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 1135001672419295276) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 124804636262420) (lf 1761367) (lf 1761367)) (node (lf 1153052362329948336) (lf 846773497035620374) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 14966579351) (lf 3408255) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705567) (lf 119858445107246) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 1022408385884373028) (lf 1810525) (lf 1810525)) (node (lf 1144050661371723990) (lf 846777895753285664) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1597587) (lf 3482023) (lf 999902483181191216) (lf 1597587)) (node (lf 11611234467) (lf 125353251864630) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 1117018059967332406) (lf 14564270277) (lf 14564270277)) (node (lf 131407143297191) (lf 140754334236734) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13892968607) (lf 3522869) (lf 8560262136579375169606) (lf 13892968607)) (node (lf 3288703017) (lf 7895990176750040891422) (lf 3288703017) (lf 3288703017)) (node (lf 13893198023) (lf 9372081014206750490710) (lf 13893198023) (lf 13893198023)) (node (lf 8389501005) (lf 104457765601300) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825475609) (lf 3514795) (lf 3825475609) (lf 3825475609)) (node (lf 101716906541208) (lf 9371864818334892130348) (lf 101716906541208) (lf 101716906541208)) (node (lf 135804250415303) (lf 17181728788) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007267) (lf 999902481436360726) (lf 2007267) (lf 2007267))) (node (node (lf 12013854883) (lf 1035914784640122910) (lf 12013854883) (lf 12013854883)) (node (lf 3825606689) (lf 12080037940) (lf 3825606689) (lf 3825606689)) (node (lf 52232909938767) (lf 1022418281623388198) (lf 52232909938767) (lf 52232909938767)) (node (lf 141303956283577) (lf 8560289137286418513952) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 335879) (lf 3227925) (lf 855787295641944120) (lf 335879)) (node (lf 97318390292645) (lf 1135009369605242938) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 126456320278586) (lf 13893197963) (lf 13893197963)) (node (lf 13282196222757233557544) (lf 1022438075651555408) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1712273) (lf 3408193) (lf 1712273) (lf 1712273)) (node (lf 3959840787) (lf 113260301500446) (lf 3959840787) (lf 3959840787)) (node (lf 14027448521) (lf 136354877866086) (lf 14027448521) (lf 14027448521)) (node (lf 8523735119) (lf 891817184522125332) (lf 8523735119) (lf 8523735119))) (node (node (lf 10404369013426501148690) (lf 3309929) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9224227824150620029098) (lf 136350985551916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426882121) (lf 124805307432986) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131109) (lf 792721498568917018) (lf 8121131109) (lf 8121131109))) (node (node (lf 125905692598437) (lf 1026915281966759980) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953832472922519257092) (lf 9371873829932193398836) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140202699612367) (lf 124807187660848) (lf 140202699612367) (lf 140202699612367)) (node (lf 1040507) (lf 855787294299766820) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646737) (lf 3178785) (lf 1153043562746331192) (lf 1646737)) (node (lf 6936768500368374268044) (lf 14362001415) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 139651667968076) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909421) (lf 990868890009632780) (lf 909421) (lf 909421))) (node (node (lf 115460667523219) (lf 3375437) (lf 115460667523219) (lf 115460667523219)) (node (lf 134702591025317) (lf 6862972516317008347180) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 1022405085738827788) (lf 14430134419) (lf 14430134419)) (node (lf 17248936145) (lf 6493974572352735019030) (lf 17248936145) (lf 17248936145))) (node (node (lf 34636831121431) (lf 3424633) (lf 34636831121431) (lf 34636831121431)) (node (lf 1564735) (lf 11677384750) (lf 1564735) (lf 1564735)) (node (lf 52233044189211) (lf 1022407286104293408) (lf 52233044189211) (lf 52233044189211)) (node (lf 8523817079) (lf 17181409306) (lf 8523817079) (lf 8523817079))) (node (node (lf 95668787273890) (lf 981880385204600878) (lf 95668787273890) (lf 95668787273890)) (node (lf 98531217785703672605851654) (lf 9298276004821570879540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811043) (lf 1022425979412856888) (lf 811043) (lf 811043)) (node (lf 9445872513900345131196) (lf 846777896155938854) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 155659) (lf 9408965512754617893054) (lf 1153043561538371622) (lf 155659)) (node (lf 11879653541) (lf 1116991672560844852) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 1135024762163740726) (lf 7047028807) (lf 7047028807)) (node (lf 9003056068993060733092) (lf 124809469460574) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 13758472331) (lf 3408175) (lf 8191327250706466537534) (lf 13758472331)) (node (lf 131404458762415) (lf 1117018060839911524) (lf 131404458762415) (lf 131404458762415)) (node (lf 12322848423588720623686) (lf 119861129461846) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 1958091) (lf 999902480765272076) (lf 1958091) (lf 1958091))) (node (node (lf 963857191877664914) (lf 3293529) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 66524279136309) (lf 8043618180232095678508) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775720983) (lf 124805710135316) (lf 52232775720983) (lf 52232775720983)) (node (lf 958563) (lf 8117360108436166410262) (lf 958563) (lf 958563))) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (node (lf 105015911243935) (lf 136351119769646) (lf 105015911243935) (lf 105015911243935)) (node (lf 191323345494092) (lf 124807187562532) (lf 191323345494092) (lf 191323345494092)) (node (lf 13872496543863466164312) (lf 1153022670414479392) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 106501) (lf 3178761) (lf 8117423173124600873008) (lf 106501)) (node (lf 12550791339) (lf 138547391594550) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 1144050653250650166) (lf 15638143177) (lf 15638143177)) (node (lf 8781695141208057757862) (lf 1022439174357893188) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 113261375897744) (lf 3473719) (lf 8191345279398627213400) (lf 113261375897744)) (node (lf 11879702697) (lf 8412526032412612132894) (lf 11879702697) (lf 11879702697)) (node (lf 16040845519) (lf 138553095848026) (lf 16040845519) (lf 16040845519)) (node (lf 2072813) (lf 855774093314916372) (lf 2072813) (lf 2072813))) (node (node (lf 12416393367) (lf 3457381) (lf 12416393367) (lf 12416393367)) (node (lf 136351858360472) (lf 8412679162496524402732) (lf 136351858360472) (lf 136351858360472)) (node (lf 118211661586583) (lf 1022408384944848918) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 8560145016600784257046) (lf 2023651) (lf 2023651))) (node (node (lf 29140078338083) (lf 810742499852582956) (lf 29140078338083) (lf 29140078338083)) (node (lf 175925618933792) (lf 1144013269854765108) (lf 175925618933792) (lf 175925618933792)) (node (lf 52232909873183) (lf 1130507971215212582) (lf 52232909873183) (lf 52232909873183)) (node (lf 141303956185305) (lf 8191102056431446442020) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 335889) (lf 3162391) (lf 999902483718062136) (lf 335889)) (node (lf 95119232770189) (lf 13690830853) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 8486529196882861523002) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 140754334384208) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879587985) (lf 3424579) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 117658348077086) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 139654620758136) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2089199) (lf 999907975236206612) (lf 2089199) (lf 2089199))) (node (node (lf 14832377997) (lf 3457387) (lf 14832377997) (lf 14832377997)) (node (lf 1126004372998078634) (lf 9298185928430976794668) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12691900403601495359512) (lf 124806918242330) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 7852564533) (lf 999887084514967578) (lf 7852564533) (lf 7852564533))) (node (node (lf 8412526037914533249156) (lf 1135001673023848492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758931139) (lf 9371909858729212428340) (lf 13758931139) (lf 13758931139)) (node (lf 122609976598687) (lf 1022425978875985968) (lf 122609976598687) (lf 122609976598687)) (node (lf 2089211) (lf 8191210142822503530532) (lf 2089211) (lf 2089211)))) (node (node (node (lf 900812294652559492) (lf 3326241) (lf 1044939579771912254) (lf 900812294652559492)) (node (lf 8707709974640019669132) (lf 1144031962022789206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 8043744299713359953998) (lf 114912724082829) (lf 114912724082829)) (node (lf 892971) (lf 7010438364923710062604) (lf 892971) (lf 892971))) (node (node (lf 1243022085866012676) (lf 3457359) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1098979476296319140) (lf 9150368781461153497132) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564352197) (lf 1022418279878557708) (lf 14564352197) (lf 14564352197)) (node (lf 15906709713) (lf 7969714098252183502870) (lf 15906709713) (lf 15906709713))) (node (node (lf 52228882915351) (lf 3539321) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 1144009971319881774) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 103364831240224) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523800679) (lf 140750239547418) (lf 8523800679) (lf 8523800679))) (node (node (lf 126455515504802) (lf 1116988374025961518) (lf 126455515504802) (lf 126455515504802)) (node (lf 118211393167559) (lf 1135009369000722486) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859747) (lf 1022439173552586808) (lf 1859747) (lf 1859747)) (node (lf 2089087) (lf 8560118003799113007142) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 17249050873) (lf 8560118009296671146032) (lf 1138821)) (node (lf 15637815465) (lf 1144013270325116980) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 1117012562409111606) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 17181728956) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13758734477) (lf 3211569) (lf 8560289153779092930622) (lf 13758734477)) (node (lf 12819226791) (lf 1144039658134208519) (lf 12819226791) (lf 12819226791)) (node (lf 122609573945547) (lf 126458199326806) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056395) (lf 8560145011103226118156) (lf 2056395) (lf 2056395))) (node (node (lf 1253401) (lf 3440987) (lf 1253401) (lf 1253401)) (node (lf 66524279136281) (lf 9297996777246626889772) (lf 66524279136281) (lf 66524279136281)) (node (lf 103367511432038939215151126) (lf 15235252244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974931) (lf 7010591492808599076886) (lf 974931) (lf 974931))) (node (node (lf 10805829785) (lf 117656670355463) (lf 10805829785) (lf 10805829785)) (node (lf 105015844126878) (lf 9298185929530488422446) (lf 105015844126878) (lf 105015844126878)) (node (lf 139103053766861) (lf 1022425978070679588) (lf 139103053766861) (lf 139103053766861)) (node (lf 13872496542763149099064) (lf 8191210140623480274976) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1155205) (lf 3293449) (lf 1153029268558086192) (lf 1155205)) (node (lf 6862972516324592599178) (lf 927843783054671879) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107537483) (lf 9298077849736501100602) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755045) (lf 1022431477910601798) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3359035) (lf 3288473613) (lf 3288473613)) (node (lf 797232803100295312) (lf 1116979577059983390) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523155985) (lf 9371981937213971415130) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676941) (lf 103365904564244) (lf 15906676941) (lf 15906676941))) (node (node (lf 14564139161) (lf 3424615) (lf 14564139161) (lf 14564139161)) (node (lf 11585104751532957909018) (lf 9371909854331165917228) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 135804116066455) (lf 124807187447830) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056403) (lf 8191246163922941165590) (lf 2056403) (lf 2056403))) (node (node (lf 88255274378863047984037892) (lf 837764092583575559) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 8043699249423435006004) (lf 13356277955) (lf 13356277955)) (node (lf 69825364418591) (lf 1022435873809694758) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445854497302812360920) (lf 7010555471708161441828) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 598057) (lf 3293463) (lf 7969885253729721565240) (lf 598057)) (node (lf 130304007577765) (lf 1026932871938015239) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140421) (lf 113263388508236) (lf 51132727140421) (lf 51132727140421)) (node (lf 136904835915945) (lf 140754334482524) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1543675923) (lf 3260741) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 119857371365406) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107586627) (lf 9372063007504822370404) (lf 6107586627) (lf 6107586627)) (node (lf 16040911055) (lf 792716001010728982) (lf 16040911055) (lf 16040911055))) (node (node (lf 14765260940) (lf 3359091) (lf 14765260940) (lf 14765260940)) (node (lf 12685107373) (lf 9298276000423524368428) (lf 12685107373) (lf 12685107373)) (node (lf 16711885015) (lf 124807723647002) (lf 16711885015) (lf 16711885015)) (node (lf 16712114357) (lf 103365904564250) (lf 16712114357) (lf 16712114357))) (node (node (lf 30239724199971) (lf 810743593928343559) (lf 30239724199971) (lf 30239724199971)) (node (lf 15369576645) (lf 9298140896832749518900) (lf 15369576645) (lf 15369576645)) (node (lf 1004422578034032798) (lf 1044959919931719728) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 14020088513050675347548) (lf 1153042461892509732) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1155211) (lf 3309861) (lf 999907981544636486) (lf 1155211)) (node (lf 34637904994343) (lf 1144034161046044762) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 9371909873022863589454) (lf 114912724033677) (lf 114912724033677)) (node (lf 909355) (lf 999876089398640652) (lf 909355) (lf 909355))) (node (node (lf 47832447000599) (lf 3260753) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638441930775) (lf 8043591158634331406380) (lf 34638441930775) (lf 34638441930775)) (node (lf 16443449541) (lf 1022424876948422668) (lf 16443449541) (lf 16443449541)) (node (lf 15906513073) (lf 6789140491931134230550) (lf 15906513073) (lf 15906513073))) (node (node (lf 10551960982613777399830) (lf 3391869) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228243487) (lf 112161863598126) (lf 4228243487) (lf 4228243487)) (node (lf 122610379350227) (lf 1022425977802244128) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986798647) (lf 140752387293210) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825541159) (lf 98964972421172) (lf 3825541159) (lf 3825541159)) (node (lf 127007486173379) (lf 1035940071326974006) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280644) (lf 140754334187576) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14093884496544365527102) (lf 1044938478783889446) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1204363) (lf 3260675) (lf 891816092124102704) (lf 1204363)) (node (lf 3154485291) (lf 112159112134710) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 16643981366) (lf 14027399367) (lf 14027399367)) (node (lf 131407277777063) (lf 1130524465500487742) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13892968593) (lf 3375413) (lf 8191345268403510935620) (lf 13892968593)) (node (lf 1450033) (lf 1135043454465704056) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 9150611998930776129622) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 1153043559793541132) (lf 1941613) (lf 1941613))) (node (node (lf 5972893719) (lf 3244381) (lf 5972893719) (lf 5972893719)) (node (lf 8120639513) (lf 8412634126500250615852) (lf 8120639513) (lf 8120639513)) (node (lf 119311441748167) (lf 124808529051668) (lf 119311441748167) (lf 119311441748167)) (node (lf 679987) (lf 1153022669743390742) (lf 679987) (lf 679987))) (node (node (lf 11208532131) (lf 86870344515614) (lf 11208532131) (lf 11208532131)) (node (lf 139650795946142) (lf 918833285130797108) (lf 139650795946142) (lf 139650795946142)) (node (lf 1810637) (lf 1044959919126413348) (lf 1810637) (lf 1810637)) (node (lf 136905775456473) (lf 7969885240535582031904) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 319495) (lf 3260685) (lf 1153040263674527792) (lf 319495)) (node (lf 59926403915789) (lf 12482723847) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698520779) (lf 9298122885732774887482) (lf 14698520779) (lf 14698520779)) (node (lf 66527500738601) (lf 1044959921408114758) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5436219409) (lf 3506491) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 112160789856286) (lf 3557187603) (lf 3557187603)) (node (lf 1513254010252525584) (lf 126459138850916) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 15906480301) (lf 855785088431357972) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738707987) (lf 3178857) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559987) (lf 9298140892434703007788) (lf 105016045559987) (lf 105016045559987)) (node (lf 9076770979996205891734) (lf 1022435872735952918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1728691) (lf 8191327228716233981974) (lf 1728691) (lf 1728691))) (node (node (lf 99517413499043) (lf 963864887183458348) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 8043708256622689763380) (lf 14161633475) (lf 14161633475)) (node (lf 12913288357382309134366) (lf 140752723427366) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 9445854497302006923448) (lf 7010591500505180471332) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1384581) (lf 3244315) (lf 8191327247407931654200) (lf 1384581)) (node (lf 103915460010125) (lf 1026933973664432206) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344827939109294114947140) (lf 125358016593996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899593) (lf 140753059471464) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5570224147) (lf 3227975) (lf 5570224147) (lf 5570224147)) (node (lf 11363716797751741415444) (lf 136350046027806) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1728707) (lf 16845865059) (lf 1728707) (lf 1728707)) (node (lf 16040714415) (lf 936831191234068502) (lf 16040714415) (lf 16040714415))) (node (node (lf 1302559) (lf 3539315) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 98967723868206) (lf 139100905971885) (lf 139100905971885)) (node (lf 16711885001) (lf 124809468690458) (lf 16711885001) (lf 16711885001)) (node (lf 2007269) (lf 855785088431357978) (lf 2007269) (lf 2007269))) (node (node (lf 88859811120682653817520134) (lf 837765192095219719) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 138550545711156) (lf 47834058006599) (lf 47834058006599)) (node (lf 9371950412022486253726) (lf 124807187726392) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14020088513050675347548) (lf 7010555472807673069606) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1663115) (lf 3309863) (lf 999917877149286488) (lf 1663115)) (node (lf 11142328850567594852390) (lf 16644087928) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854109071898132676) (lf 9371927887421373104206) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133264657432618) (lf 6789194529629104635916) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 84023517438318590189256710) (lf 3424599) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855654) (lf 9297969755648862617644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134155184308434) (lf 1022439170599796748) (lf 134155184308434) (lf 134155184308434)) (node (lf 17248690353) (lf 846767999477399574) (lf 17248690353) (lf 17248690353))) (node (node (lf 12819112095) (lf 3506557) (lf 12819112095) (lf 12819112095)) (node (lf 34638576148511) (lf 8412679163596036030510) (lf 34638576148511) (lf 34638576148511)) (node (lf 1126021967399051474) (lf 1130525562998865952) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 16712130775) (lf 8191102054232423186464) (lf 16712130775) (lf 16712130775))) (node (node (lf 7046766629) (lf 927840488210939956) (lf 7046766629) (lf 7046766629)) (node (lf 1035941177416278210) (lf 981897974504865846) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 130307766132901) (lf 124807724630084) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304358953151) (lf 8191210143922015158310) (lf 141304358953151) (lf 141304358953151)))))) (node (node (node (node (node (lf 155655) (lf 9445881521099734106302) (lf 8191291208715307974694) (lf 155655)) (node (lf 11879653543) (lf 1026919680013271092) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 14362001462) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 118759873077336) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 81000834017446539126980612) (lf 3457325) (lf 1153029269497610302) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 17046741118) (lf 11879702695) (lf 11879702695)) (node (lf 8707854109071898083468) (lf 139651802185806) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941675) (lf 7010591487311040937996) (lf 1941675) (lf 1941675))) (node (node (lf 118208171548823) (lf 3211609) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 7527109346167288709164) (lf 1515577) (lf 1515577)) (node (lf 52232775721043) (lf 15233925140) (lf 52232775721043) (lf 52232775721043)) (node (lf 1153052362061512880) (lf 7010555464011580047382) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 122608365592727) (lf 3441023) (lf 122608365592727) (lf 122608365592727)) (node (lf 34638307647519) (lf 9371927869829187059758) (lf 34638307647519) (lf 34638307647519)) (node (lf 68725718605901) (lf 1022413883442593828) (lf 68725718605901) (lf 68725718605901)) (node (lf 2039929) (lf 7010591498306157215776) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1044938479454978096) (lf 1597603)) (node (lf 12550774955) (lf 126452763508790) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 1144039658134208566) (lf 15638012101) (lf 15638012101)) (node (lf 135805189808295) (lf 1022425980218163268) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 95668115996810) (lf 3359031) (lf 8191345269503022563398) (lf 95668115996810)) (node (lf 3288702993) (lf 95668115193886) (lf 3288702993) (lf 3288702993)) (node (lf 14966972619) (lf 125358956118106) (lf 14966972619) (lf 14966972619)) (node (lf 8389500973) (lf 122052099129364) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972959257) (lf 3375461) (lf 5972959257) (lf 5972959257)) (node (lf 136351858458792) (lf 113261241024556) (lf 136351858458792) (lf 136351858458792)) (node (lf 119311441649815) (lf 17181925396) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007251) (lf 140750106050582) (lf 2007251) (lf 2007251))) (node (node (lf 12013887651) (lf 1116979577932939294) (lf 12013887651) (lf 12013887651)) (node (lf 175926021652528) (lf 1035926877187260468) (lf 175926021652528) (lf 175926021652528)) (node (lf 69825364451415) (lf 103365233893414) (lf 69825364451415) (lf 69825364451415)) (node (lf 136905641238745) (lf 1153043561135718432) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 598023) (lf 3277077) (lf 936852088934760504) (lf 598023)) (node (lf 103915728511147) (lf 1144016568860000314) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 136351925076026) (lf 14698504387) (lf 14698504387)) (node (lf 15638257893) (lf 1022439175163199568) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805715085) (lf 3440961) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 8486430102297896402974) (lf 12550840499) (lf 12550840499)) (node (lf 14027448465) (lf 138553901154406) (lf 14027448465) (lf 14027448465)) (node (lf 8523735087) (lf 999903577189629972) (lf 8523735087) (lf 8523735087))) (node (node (lf 10404369013426501148682) (lf 3359083) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1126004373065261234) (lf 138550008840236) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 66526426882073) (lf 124805575901210) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121131061) (lf 828750296124751898) (lf 8121131061) (lf 8121131061))) (node (node (lf 125906229502117) (lf 1026915279751708679) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 117659824472116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 122610245034143) (lf 138001327194160) (lf 122610245034143) (lf 122610245034143)) (node (lf 1007707) (lf 999902482375884836) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1384601) (lf 3211553) (lf 882809993186279486) (lf 1384601)) (node (lf 8707709976289488486564) (lf 1035945570965700694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 8486529206778466173004) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893027) (lf 675616911664529420) (lf 893027) (lf 893027))) (node (node (lf 10182836929063844724740) (lf 3440973) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 846777897163571364) (lf 7527055302971760164908) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698569923) (lf 1022407284762116108) (lf 14698569923) (lf 14698569923)) (node (lf 17248936113) (lf 6789122477532624715798) (lf 17248936113) (lf 17248936113))) (node (node (lf 52229017165847) (lf 3449251) (lf 52229017165847) (lf 52229017165847)) (node (lf 4228341815) (lf 1035923578652377134) (lf 4228341815) (lf 4228341815)) (node (lf 52232909905947) (lf 1022408385615937568) (lf 52232909905947) (lf 52232909905947)) (node (lf 8121147495) (lf 891817184522125338) (lf 8121147495) (lf 8121147495))) (node (node (lf 1035923583082487970) (lf 11678031918) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 98531217821732469624815622) (lf 9372062981116543303732) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 1022431476971077688) (lf 1876195) (lf 1876195)) (node (lf 9445872513900345000124) (lf 7010591501604692099110) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 548875) (lf 141304359002361) (lf 846777896827027504) (lf 548875)) (node (lf 12416524453) (lf 1135006071070359604) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 1144031961552699446) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 127555966140515) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552835723) (lf 3440943) (lf 8191345265104976052286) (lf 112711552835723)) (node (lf 16040468655) (lf 1135032459349426276) (lf 16040468655) (lf 16040468655)) (node (lf 12322920488879407095882) (lf 9298140915524447191126) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1958059) (lf 140750105968652) (lf 1958059) (lf 1958059))) (node (node (lf 117657945956498) (lf 3342681) (lf 117657945956498) (lf 117657945956498)) (node (lf 3825655849) (lf 102266124582956) (lf 3825655849) (lf 3825655849)) (node (lf 48934106488855) (lf 124806381305876) (lf 48934106488855) (lf 48934106488855)) (node (lf 958547) (lf 8191147084731138834454) (lf 958547) (lf 958547))) (node (node (lf 2214846489) (lf 94566925828103) (lf 2214846489) (lf 2214846489)) (node (lf 140200551866543) (lf 138550143057966) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832853197) (lf 138001327095844) (lf 14832853197) (lf 14832853197)) (node (lf 13872496543863466164280) (lf 855787294031331360) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 172037) (lf 3211529) (lf 8191210149419573297200) (lf 172037)) (node (lf 11745452171) (lf 139646903238710) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 1144052852273938486) (lf 1663051) (lf 1663051)) (node (lf 9076843046387410583718) (lf 1044959921273897028) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 113261375897738) (lf 3522871) (lf 1153043564893814872) (lf 113261375897738)) (node (lf 11879702673) (lf 9150395795362336374814) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297862) (lf 139652607492186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941709) (lf 990882084149297172) (lf 1941709) (lf 1941709))) (node (node (lf 14563877015) (lf 3539301) (lf 14563877015) (lf 14563877015)) (node (lf 1116994424494424216) (lf 8486466138791496826924) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 135804653068487) (lf 1022413882503069718) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023635) (lf 1153025968278323222) (lf 2023635) (lf 2023635))) (node (node (lf 55528894308389) (lf 94566925910060) (lf 55528894308389) (lf 55528894308389)) (node (lf 1597507) (lf 102266661453876) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 1022424878693253158) (lf 69825364451359) (lf 69825364451359)) (node (lf 141303956185273) (lf 1153012775078117412) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 598033) (lf 3211543) (lf 140750106329144) (lf 598033)) (node (lf 103915460059277) (lf 13691297868) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132458688581) (lf 9371972912422530613306) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638257865) (lf 1022439175700070488) (lf 15638257865) (lf 15638257865))) (node (node (lf 14027071633) (lf 3178821) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 9150548917749667250206) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 139654889193596) (lf 1728595) (lf 1728595)) (node (lf 1958095) (lf 999920069864292372) (lf 1958095) (lf 1958095))) (node (node (lf 14832607393) (lf 3539307) (lf 14832607393) (lf 14832607393)) (node (lf 103916399665325) (lf 9371972904725949218860) (lf 103916399665325) (lf 103916399665325)) (node (lf 12691900403601495359512) (lf 12617277466) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980582645) (lf 1044923081459761178) (lf 16980582645) (lf 16980582645))) (node (node (lf 8412526040113556504708) (lf 1144008871808172037) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 119858847760436) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699579551) (lf 1022431476434206768) (lf 140202699579551) (lf 140202699579551)) (node (lf 2056411) (lf 1153025969217847332) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1138699) (lf 3178789) (lf 140750240579646) (lf 1138699)) (node (lf 8707709976289488437388) (lf 14630469637) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 112713566560397) (lf 117661569302606) (lf 112713566560397) (lf 112713566560397)) (node (lf 909411) (lf 8191029985643268849676) (lf 909411) (lf 909411))) (node (node (lf 1243022086067363844) (lf 3490127) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 1098981675319574692) (lf 9297942734051098345516) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832787653) (lf 103363489062924) (lf 14832787653) (lf 14832787653)) (node (lf 15906709681) (lf 8191075027137100775446) (lf 15906709681) (lf 15906709681))) (node (node (lf 52231030431771) (lf 3187075) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309039) (lf 102266258800686) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357895706) (lf 124807187529760) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523800663) (lf 999907975236206618) (lf 8523800663) (lf 8523800663))) (node (node (lf 1384489) (lf 1135002772535476270) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 927853678659469366) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 1044959920468590648) (lf 1876069) (lf 1876069)) (node (lf 14093884496544902529118) (lf 1153022670817132582) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204357) (lf 141304291885304) (lf 1153022671488221232) (lf 1204357)) (node (lf 15637881001) (lf 1144013269854748679) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 1144034160575987766) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 17181925564) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046280383705464964) (lf 3244337) (lf 1153043563148984382) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1117019160351539302) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 136353804124246) (lf 14027448523) (lf 14027448523)) (node (lf 2056363) (lf 8191237151226128269324) (lf 2056363) (lf 2056363))) (node (node (lf 1677910037) (lf 3473755) (lf 1677910037) (lf 1677910037)) (node (lf 3825639449) (lf 9371783753541599313964) (lf 3825639449) (lf 3825639449)) (node (lf 103367511432038939215052822) (lf 124807320944660) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 974899) (lf 7305739397988488773654) (lf 974899) (lf 974899))) (node (node (lf 10805829777) (lf 1089543) (lf 10805829777) (lf 10805829777)) (node (lf 139650796044462) (lf 9371972905825460846638) (lf 139650796044462) (lf 139650796044462)) (node (lf 14832853197) (lf 1022431475628900388) (lf 14832853197) (lf 14832853197)) (node (lf 141303956300009) (lf 1153025968949411872) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1351813) (lf 3326217) (lf 8191246178216592326704) (lf 1351813)) (node (lf 1417261) (lf 981886982274367546) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 113262180548666) (lf 6107553867) (lf 6107553867)) (node (lf 66527500755017) (lf 1022435875957178438) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957261) (lf 3391803) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 8043618172535514284062) (lf 1466419) (lf 1466419)) (node (lf 1513254010252525640) (lf 9298276025712291807322) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 15906676909) (lf 855780690384781332) (lf 15906676909) (lf 15906676909))) (node (node (lf 972878685320454294) (lf 3457383) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 11585104751532957843482) (lf 119858310889516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076798002144061571270) (lf 1022424877619511318) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056371) (lf 1153030366324899862) (lf 2056371) (lf 2056371))) (node (node (lf 88255274414891845003001860) (lf 918828890909671468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 112162266251316) (lf 13624713411) (lf 13624713411)) (node (lf 69825364353055) (lf 1022439172344627238) (lf 69825364353055) (lf 69825364353055)) (node (lf 9445854497302812360888) (lf 8560081973902582349860) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 79791760605869320014184452) (lf 3326231) (lf 8191246182614638837816) (lf 79791760605869320014184452)) (node (lf 103915728511117) (lf 1035940071326973957) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 117661435084876) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712016101) (lf 1044959923018727518) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812111379) (lf 3342661) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741530148) (lf 9371927861033094037534) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6107586579) (lf 9372081021903331885156) (lf 6107586579) (lf 6107586579)) (node (lf 16040911023) (lf 828744798566563862) (lf 16040911023) (lf 16040911023))) (node (node (lf 14765490336) (lf 3391859) (lf 14765490336) (lf 14765490336)) (node (lf 139100906021037) (lf 9372062976718496792620) (lf 139100906021037) (lf 139100906021037)) (node (lf 14564384921) (lf 124807857881114) (lf 14564384921) (lf 14564384921)) (node (lf 16980549861) (lf 999895880608120858) (lf 16980549861) (lf 16980549861))) (node (node (lf 56628540203047) (lf 95666437537838) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369609413) (lf 125356405981236) (lf 15369609413) (lf 15369609413)) (node (lf 1144036915530088606) (lf 140752723509296) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 1711436586065756268) (lf 1153043561404153892) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 11476770955) (lf 3162407) (lf 140750777450566) (lf 11476770955)) (node (lf 61026184060967) (lf 15301640197) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510062301325) (lf 119860592590926) (lf 121510062301325) (lf 121510062301325)) (node (lf 811083) (lf 6789122472035066576908) (lf 811083) (lf 811083))) (node (node (lf 30238650327059) (lf 3342673) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 98967589650476) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443482309) (lf 1022425976460066828) (lf 16443482309) (lf 16443482309)) (node (lf 17248886993) (lf 7010501420816051503126) (lf 17248886993) (lf 17248886993))) (node (node (lf 10805829783) (lf 3416479) (lf 10805829783) (lf 10805829783)) (node (lf 8523341871) (lf 7896134300734210031662) (lf 8523341871) (lf 8523341871)) (node (lf 122610379350219) (lf 1022431475360464928) (lf 122610379350219) (lf 122610379350219)) (node (lf 7986667575) (lf 6789140497428692369440) (lf 7986667575) (lf 7986667575))) (node (node (lf 7046766631) (lf 837768495663366196) (lf 7046766631) (lf 7046766631)) (node (lf 127008023044291) (lf 1117004865827602486) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280612) (lf 104466221916222) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 115457101795695841518534718) (lf 140750106181670) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335435) (lf 3293443) (lf 936852088397889584) (lf 1335435)) (node (lf 3959791659) (lf 113258623778870) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 16912449590) (lf 14564270279) (lf 14564270279)) (node (lf 135805324288199) (lf 1022439173955239998) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11745353867) (lf 3391797) (lf 7969930297422576746566) (lf 11745353867)) (node (lf 3288719405) (lf 1144050653720461432) (lf 3288719405) (lf 3288719405)) (node (lf 14966989007) (lf 9371972927815693402198) (lf 14966989007) (lf 14966989007)) (node (lf 8389501029) (lf 720658405899026452) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214797333) (lf 3342685) (lf 2214797333) (lf 2214797333)) (node (lf 94300641405253634983526424) (lf 8486421102795223040044) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110881991) (lf 124809065988116) (lf 122610110881991) (lf 122610110881991)) (node (lf 111830139851395718072385586) (lf 855787293360242710) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476967587) (lf 837756401035460638) (lf 11476967587) (lf 11476967587)) (node (lf 4228325425) (lf 927840484519755828) (lf 4228325425) (lf 4228325425)) (node (lf 2072797) (lf 140752723410980) (lf 2072797) (lf 2072797)) (node (lf 136905775456441) (lf 8191246169420499304480) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 581639) (lf 3326221) (lf 1153042462697816112) (lf 581639)) (node (lf 11068532859376786292772) (lf 1026922978548154426) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758980235) (lf 119859250413626) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 140752723689542) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1187981) (lf 3522875) (lf 1187981) (lf 1187981)) (node (lf 3959873587) (lf 9298077834343338311710) (lf 3959873587) (lf 3959873587)) (node (lf 1513254010252492816) (lf 136354743648356) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523735143) (lf 140749836845076) (lf 8523735143) (lf 8523735143))) (node (node (lf 50031738707979) (lf 3211625) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559979) (lf 9371927868729675431980) (lf 105016045559979) (lf 105016045559979)) (node (lf 9076798002144061472918) (lf 1022439171270885398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9224480056518695862450) (lf 8191345243114743496726) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 125905692565667) (lf 11543085061) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 113261777895476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245099727) (lf 140754334040102) (lf 122610245099727) (lf 122610245099727)) (node (lf 9445854496202495295672) (lf 7305739405685070168100) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1646725) (lf 3277083) (lf 8191345261806441168952) (lf 1646725)) (node (lf 130304812884133) (lf 1035941172919189582) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344237589254090412032012) (lf 126457528238156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16712016073) (lf 140754334580840) (lf 16712016073) (lf 16712016073))) (node (node (lf 5570256915) (lf 3260743) (lf 5570256915) (lf 5570256915)) (node (lf 103916265447603) (lf 138549069316126) (lf 103916265447603) (lf 103916265447603)) (node (lf 1728659) (lf 124803965157388) (lf 1728659) (lf 1728659)) (node (lf 17248936169) (lf 999881586956779542) (lf 17248936169) (lf 17248936169))) (node (node (lf 18144022454295) (lf 3252619) (lf 18144022454295) (lf 18144022454295)) (node (lf 16980091061) (lf 9371756733043346669614) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 127558583386138) (lf 16711884953) (lf 16711884953)) (node (lf 16443547829) (lf 999900278654697498) (lf 16443547829) (lf 16443547829))) (node (node (lf 88859811120685952419553286) (lf 918829990421299246) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687899719) (lf 139650057355316) (lf 56630687899719) (lf 56630687899719)) (node (lf 827491) (lf 855785090914435128) (lf 827491) (lf 827491)) (node (lf 141304224719069) (lf 8191147093527231856678) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1155085) (lf 3326247) (lf 140751985410136) (lf 1155085)) (node (lf 97318524510375) (lf 16912449541) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117504253868195217548) (lf 125358150811726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 846773496364531724) (lf 1958125) (lf 1958125))) (node (node (lf 84023517546404981246148614) (lf 3473751) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 9371756731943835041836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134154915823812) (lf 1044959917515800588) (lf 134154915823812) (lf 134154915823812)) (node (lf 1153052362330144976) (lf 7010510428015306260502) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 14966595743) (lf 3539325) (lf 14966595743) (lf 14966595743)) (node (lf 69823216705591) (lf 9150548926545760272430) (lf 69823216705591) (lf 69823216705591)) (node (lf 1126021967399051466) (lf 1044959918857977888) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 17114783975) (lf 846773497706709024) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825606697) (lf 963869285229969460) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575462789314) (lf 13825065014) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 134705812644037) (lf 108864268427334) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304358756543) (lf 1153025969352065062) (lf 141304358756543) (lf 141304358756543)))))))
set_option maxRecDepth 524288 in
private def p42610 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43041d3521b86da389290cc13500d9485e2d58c72a42b1ccc39587550cae1edc1718608a427087c19b520b866e482c2b9450389c20eec1fd44fb89f61c9c28151ed8f9e15fc2be868d23d948468f185810d3613a42738229044a00a2907c3bb076a13e2867c355219d483616782cd22f9464e3e686db2325482e45f88cb123548263e6877f0da6201a903c7c906fe46aa8f0c77723c143663e5875921b14816066819891fb259c47e50b389b642ca477c92511dd480e09a82132403034403651ff919622fa8fec8ad23f7254c49b48918cfa224445d515f8f920dfc8af51f9853e09ea8fbc7c9057e0df419951f587f218a28f9c981116a47c63e287f10e2e0cca8f7d10312e547b6397880ca3d71f241b3915ea21f1f241b5813b23d20cd433d910ea3d30dac862517b8fa20e3c36d869b0892111c8bd834ca2cb17848b251e78eda1afc3f751e5818602a28bdc2cd22f5478e34887390b01478607c8304a3bf0f8430a51dd879a00a28edc213065d0eae14f83aaa3b3109c03651d7887a136c2c78580a3ab1f4485b834b21720b341679180a3a70d643e8859f0d5a42ea42cc96f10b147468a98056a16f1f4434c8231046642da8e7c42d00d947362688514a397188c331482b905622028e4c6af0dfd25364a6867ca38f1b3440251c58da20a6a8e1c781100947063e1876f0fe545fe3e8873d059a0b3c8bf858292eb1f442be873d0699208e4118974a2e31f1c21a86a522e146fe3a491bd905625cc3eb51bb845a1a6a8dcc7290e7a13f28dac6bd236946de2a184fca36b02541354911930624423fac7c50fe946ce3e88233069546c636287f4a35f1f0c353829f0fb60eac8d6c97512ee23128d5c7710fe546a626c853aa34f1d6427e51a589ba137c01451a38fa20e4440651a181360ad229fc215056914e629f872f0a71467e36387c50ee20e243f844458d9e1a6a220c445088200a28cec89323371f143b686bf0fe118662f08618a33317a436a83f90f0618c28cbc43922e546564088806a3270e3c403519184160814304518f8bd217b40f3518d86521fba4a3c82b128e19f24a4c67d04f225244bb888ca31719f44b98983128d43262f3872921924464105860892331ac47d082670556079a413c827123146263528587230f16ac3e291850faa25cc4158911130243ba8c2c5ab086e1b143e2870b0e1e1fbc87f856aa30725dc4895181889245fe2238028a2fb10fc21d8028a1ff43fc489517b859e00a249ac935130d45e62f585ed005145de27085c30b0545d63b785b10fdd23a64a988e8a2e71af489b5171930a208c4898981105625cc2c387d50e1e15aa8b7c7c50fe145b62f387570d6618228b5c7d1069945a60d281eca2cf02541344893a2b62602414c829112520963e28824911f223c49ac967126945961f08618904b08741bb8824a2c719f448b889192a62532412c7f713122094448829f04f1458604a826ca2bf0afc19947ef8f8a1fba8aec91122b7260c4b9515992a622428abc89112a626228aac1e50dae07a28a9c951106545461da83fc8513187414481e6a29f00e403c846f012d0bc601b8205033a0732173c2e70e520bc28a6c207050a07928a5c843229325c4433414789c215f20a2c147001a05128a3c2c706894516398873d0a6d146e28d85210e7d44a631184212251450e2f486250d3545060ce81caa27f1d84175513d877210e41fd513b8bce17ac1ec4fa1840e08141334f9b9aea10246bb4f999f323e842038f9a9f3310342098f988947128c1dc83faa273068c11a51378fa2089c34d5135826a10b48985133806a098423c8096a2630824036512f872a1b6c1cc512d84461af4895c43d0d3544a60f4852f804e0ffa295c52f0a561cfa893c42100d944963e88398a24717a43e6877f0e7d448619683250eaa0bba88fc14b05dd44764b88870a233081488c511b8262066288cc19d03d1445e10481e9003201b288ac20703d523664b788d8a2271f0c888856f066a2444388882b12e61f72888c7c3116a22f4415882712e624642b6856f0e1e19ac3ee4173870205ca887c71d0ae14436215806ca217441c3ee910992e620ac45a8955066619e438f51078cce19b438f8333220b25644b388b8a207260c45a51018f8a0afc3b8833b21c21fc287fc823130942d685a8582a1ab177c3a686a321a943f618483a8a1f70b1c17750d78f960d8486b50f98516062a87bc5e70c0d43d60d5829d047d43ce14e8240a1e31f3c21e8580a1df1f1436284370fde1c542b548c990522322876c4250f6943ae09d833aa1d31f6c33683328b7f1f3c27085bf088615ea873c7cf09c216fc2218582a1cb071c871c5e707ae183a86ec74b0d4e1f5a869c7c521c522de3e290dd105625cc86988b710462614871c7f30fea1c2c33287d6a1a70cd438890d2a1c3261486fc977116d43763e288b513020cd438b87f2a1b70aec19950d98b3e1f8a86bc59f0fd543560d885f8a1a70cdc33687d6a1a31f1448889131056208c4b989850faa19943f750cf844e0d22866c7c50d8e08743f883298cfa26144bb8948864f0ca40338326a1971d0c35287d6a1930b340f450c78e8e0c643c850c58f8e04ec19b50c3853e1b1c1bb83a70fe2430646190bf9306260285ec6a70fb542ee3ac87eaa173160439e834aa16f160485ac4e709d200a2859c5910af5) (q (ReplayFast.packedGroup 6 0x491601a80370556088c13448858e9a177c351829f043a17dc11f892b12ce2212438c29f10e148c615c830905f948b63478704a44f1cf427f5105a2b222ea800d1050e3d222e4c1888a9fd307c46dd4fafa48a015a72ac28305160d32729c057248a0222726c35514891a5611386949c67016402e82b49b431b344034d83806e00e47d48fed0be63fa26a1c6cb0c55349e2e791c69a07440c4614b718bbe00dc01c8faf0c2e17cc8004871843a09e2418c4db0b2614023eac5e70ea2195c303469586aa09b20dcc1b9006a00e434a8831090200d401c87d5149d20c60dc8035006e21c434b86fb04d21bec41849098aaa14da418c9c1006a00dc418486d92a624b2418cdd91b4208ec68147d59c9a38cc22b8d028f83257c41880568d1723dc0c988c110d9177625f922700ad06e62ee87230e5648c443886610d161f5438281b916e2494c31987c10e6e360c48487b31c821a2c3828d430556349a6dfc0571b7e06ca720c7490d3e177c17681ab0bee1f5c6fac92b12ce25e26a1c7d106c6385a693cdf50f9a1f441cb83a11c49242672687230e56494c6c180bb0f0e394c20a8127097e23cc4af89090aa11776391872b246221c4330868b0faa1c14929864d0f0e12247268d83017648b43dc8e53082a049c72a84011c82030c01f848b00da04b46938d430bba494272ace4d1ca6105424487350e5614142a7890912be23cc2608e550a7a030c91ac12d00d939568a88e3308ae11546818e5502a2385a916d22d0ab648d2916ce4d09121f3c3e684011c82122c9165255850a079a929ce5f24661ee2928c0d50a1e153c07e9243920a21364b7884c8bbb1f3c3e687d102ba17741cc8d4102ca3882919c1312465255e4bb89570e3d1f560dc8b7110e218cc91892430e461d2434f85df0f821cd427f84fd078216142fa892b12ce25e43ea48339066015a647c193191e2142927d24901d24936483884392e2210a925c58718c949262088550a48f015c0419245a47220ba921c6fb0f6649140678df524863762922c7b30df619846fa8dd900da04cc921c3a51b05490606a80fca45f48bc64385a5193548be2d385ab18dd31ee6578c5198ee16c46464b7190e21984918872b0d161c8c5b8870518a21ee463d92410e561c8c3dc87cf0f9a131c9174c7b8e561c8c3dc8c7b098e49062af806c98f71cac39187b90aaa31ea8a4c12f021520e68a4883898a331443e687d117da314c617c367185d48fe15d82bf175548de17f89871917259c4554c5190e21ecc5b88661246248dc036812d18a2322c14a8e24a46f1a2c5b8921b818a1c1290bc74d12b3259c4ac871e913f25dc44f4dad92be24226c7c909191f257c4344c8b8f9a1cd439586970d161f4414d83990312029429d8e5b18f71f3c3e68c7b1976322c2d28ca498f731ec90b8c8e98f7169c2d88c7a98a31f343e88dac96e321c43268661037248c43e6872b0fa21c8c91b87b91b1e2dc40308bed18a20aac6d6c3971c4931463e88bed18a20ad25f6c36d06e62fb2628c28b1c492dc63308b71055e01b25b8c6610c9a1cac39187b91b1e1f4490d8c5116e22fb41bb8daca4371f343e88397243548f68ef923ba3f622ea6c7cd8f0f9a1f446298b9b06d2336c6d68c2e9b1f1f343e885ef055e0aac0368b5906460d8c0e88be90362363a91cc971107148de43886612462157c91a4e5f826648ca438c1b924621cac34587230e021bfc3db88710426034403680370072397c6d085f31c6548c6395868b0e46197c37f84290f694856067806c9ac7024413541b98372385a438c72b0e461ed409a87b683731cac39181b90f7248c443881331b0521c691887230e5606e43db865f0cc248546608d831ac61a2c38288712467033403652318e461cac0dc87b7242a1a2c6fa923124661c14438872b0e461edc330865f246b030c03652338df60e946ec4d639ac6488a918c7230e5606e42af87b8a45f1554916c5d31cb531c62d385ab18e1488e53c806c9b5b075c3e687d1072e36b26dfd11d105d36b60f58dac9867437c45441b98372193432f92150fa230cc9118dd90df621c49168363055609446d081f1222a36fa916c32305c636840f88dbf22620abc88a522383e607e46df8da105c60bc26b1c7cf0f9a131c2658c7f198631748c48ca6986706e43d9865f242a30cc6b18d83029e488a6b1cdd90172394c093868b0e0a488c693802f1ca61cd439184ff007211c41ec83b51c8200fc2058d6300ae035c419c83301d22544423515380ae454c48552238e6a1c8c27e4c3383721ecc39a87231866054427e4c33a42a06e437d88710f66394c726829d0c9a197c18386950f0e340c05b8c33244648b42415227a44e20c2916c44d2456053c6c1522b882a049c2a884c124532424913c95f11e54896159806ca44702dc016841507b20ed4720803f1a4e048c633c0571066254448585509867340c72687cd0d2a1f442408e3308ae319c6198c6b06da48748cd48719c9a1a5401c8035090238cc681845714a506e690a872b0d161c8c3c387010dfe1ed410980d1085204d472f9223046e095c1288d031b4200b40fe92250c8a24fc4b8887103720b4c1925225882638cc01c806ca4471f3410992210fa20ad41458e2500da0db451f5221952601b290ac7330d161f443918657242a1c04304825106c5487e062806ca43b) (ReplayFast.packedGroup 6 0x1dd449648bf870622fa496c1d70c2d22fe36388b58f86456a415c82b11691fc63a4869f0faf1f0c3eb446b8bd249f21a6c7791b410a1623592450da22a043e180390faa06e41a6892d050a28fc4e2821f06da28943b8915f117e232c4c6919b0fe22a2c36285e90c9a1dec315927514ba1bfc314827f0926450a142ca81125a11ac922834d00721f5434f8749050a26041b9836d143126063e1869f0e921f5c4b98983116a00dc01c919d1f9e26043269086850b49143e187d712e6260c45a80390faa0d948ce89810bd21dec142498193fe27249288a40925b00e43ea805b00b2017402f92231502177c2359245069a06e44c087791b420e4c8e386d11446268c496869305020a1438086331a4e17142e08a3b138229ec52d8a6324a21dd4360923c925b2a042359245069a06e401c87d5125a27dc4c08779238e36841c983651346016c3688059006a2a6c39d869b1b0615dc0cc81549b07288c4d18d279a4e270254dca230eaa00dc17683071382349c2e08a3b14c60afc54d9250915722ac45c4d278b4629c402d8059006a28ec0cc9251027605542c29110953722e43bb80f91157259c45582fe93031f0c01c87d5148e2a4c4e88a2f0d3e1d244c049f78f86281c4fb89ad0d3e1d244fa8981a37a49421a6ca9b150211ac49689a9250a00e43ea8a070d3e1d241a6877b141649c44fa434d950206e4235892d13524a1411687c300721f5450387490d3e1f5c4b989831302349c1a6805b00ba1ca44fa832506e61edc8cd864d1415349e1b2919b141617a414249a98ef2464a496c2d308d6491449689a906c638524d4c92d0e5a17a4540874b05a611ac92280390faa016c02e919313520d941928d82935324b4349873b03720d3249bc379233924b6169846b248a016c02e892d06c60c947ff48a39146221e4a98886925b2a04169846b00b601740dc822d064a26a44968731069924b602d82d300ba0c9423580390faa464c4968a93144a0c241b99052925b11ac8c9805b05a60174192822d1502491401c87d50372349c49687b70e520d32496c69f0f861d2c3eb897b12a624b42ef86330c9a17dc49b81b106e626ba693c05b05a601741928d2693531d2c92280390faa0d941c6838f237e1dec3be9005002e016c0858037126e28bc4e889a914da0c240d880f91de946fe1b2874b248a00e43ea82851b07360c802ca9324f227126c1c9371a4d0a16368864d0c560a1493a49378e961a7c8ce8037139224dc6c14fff806e3fe67e48ec305aa413a693c037145e274449bc30903623f0a235c93708d527f66458978926f01748c785e91b7a279c51181d714f511ae54080390faa06e423589fd126e1fb400c805d24de07941cb927d1ffe349c36387c313fe1dc40eb87f11516260434f91be95370d4454d4fab8d9e1c0249bc9fd00721f5400c805d03ca49f449b837306ee275a49bc05d0032079449b8d2793d227ac5b8c69f0e92467249bc7c3006e24dc5058a270eaa0b1c54d877105da0d3c18390c313912a6e01b875521f524de8cd898912a624dc3b686c713fe075c5b88ff706a2281a4ffca250e92360a4fed26100ba00640f2927d00721f5454d8779238e1b346d083951a4e17440c089e700be006c1ff805d003207945118a7b03ae27f402c8035002a006402e805f1fee0d6c0aa82b5046a1c14936869a93fb27fc4fe83e120092a6e02e801903ca00dc01c8a2f13e22a4c54d8397148e0dbc2ef86c30eea075c7fc8fab044217cc8f5923b0c2d498601b926114054a1601b8a1524c31d5492c446b950200e43ea801900ba079493e846b24c24a12860d0c107514a163f6805b05a6017419283970e9649bc6c1830920a5498602d82d300ba0c94930528390b20502930c05d003207943a5926113d2275c4f5869f24e30dcc8ce52618e961f0c1bb8d830ee20c2482790c31fde075c1aa89c89b072894513869f233911ae02e801903ca49f401c87d500b601640dc846b1b061de48e38da1030206626c1c05b05a60174192801903ca28bc4f88a9312772a6c1b782b90612177c361877503ae360c17e8633115e185c465893a88d7017400c81e524fa016c1698325150206e42359271145e0e5c4f88a9b06de49827f3c1d71fcd49c63bc91c71b420d941ca8d270ba2017c00d83ff00b60b4c02e832524e2275c4f589e313c20c241f09058a4e31d2c3e1803524e21f64940c58502a949c64b992711306289c52088b524ff08848f547d98f861f62938c97912e6259c4c188ab116a436c50c877503ae48c286dc22121b511ae02e80390faa01640dc8695056a49c43bc91c70d9a36843828035002a006c934833f02aa1a6c2bb849508d6112a938d271152549f6326877b1a8549ee123869aa4f31a9c8ce8a8aa4ef074c14e8278a4eb1934939c6cb0e0149c602c805d056a00dc4f889d1053e06c47dc526d88d613328f9c7530f6d456e3eb915b23e54266936906ca10f42642f9908691db254c476526f86ee0db44ed526d8be6419a935c5a70fdd49a601a8152a37b46f445a526792fe23241d3519d8f8646743eb451d8a3a1cfa932c1d30535495e0d89256910b06c4442526385760b5a930c1d706123f9a92fd1fd2461497626d85008d2b00d401b8694a4b700dc92cc2c706a20bba92bc6a30bbe1d3415c83090bee0b5c929c92d12a6228a928c21f23d5))) (q (ReplayFast.packedGroup 6 0x18fa972c4db09f14b8e44987d6a5c3067430452df83a60f6c31852dd85764b5296dc3b507f54b662c784db25af0f5c28051dd8592477428052d58fae4b4e8f78334a5a3136427c52cf821614f2966c20b03c94b2e8c1856aa5931ed43aa8324a58f0f1446b8056a58b1acc3ab87e2a5870d641cc52c18e8a17d295fc93112c119762ce847c8c0f197430352bd92ae261295dc82312c54ae6096810aa56f04d42b052b58e8a18d43c752b3844e0d2a958c351069524e6109832491df10dc49c88ef09214abe2c2856aa527144c47e8914a16308b41a24fa3a52615ba7bdcf7b0c263e8a843d087208142be85790b0a55b110c26d8582a557008405352a981aa4a9e07f884d10414a9636d92a38ef22012950c43d0b1e15ea94fc58f0afd4a7636d91c2a5371b6c40552998d4a1f728efc6b523bd490635c875924814a5e3a192958d4a161c9199293a2ba1f72948c0c5015949e636c91c2a48316843f1523389a2161c915c4350ad5484e10681d0a42310dc2b5520b886a15ba8efc75d07ae43da8d5c5390a6e1394085519584420cea8bdc77922c31b64402510b818602b2857d0650f1642ba883c3b507fd440631a878ca1df00fc9484e53805a394a720c7c31c8143b63e79210a1d708b48bd50e98f92482a86dc7c32215430e3e190e8a17b179c87650b58f9e42d285cc669220d39563e290c28c0f179c30349ff817648aa4c1c77323bd2096363882492ef1f4485c49718b5643ba4b7c7c921d5259e1bf910092cb178493c495f8f9e27fa4aec7d11ca9256e3e490da92ab00ec9204953842648ca4a8c7c92425253e3e190bc929b04b4192494b8d7a45824a1c7cd232925063e291aa866f1f2419b45f58bbe17d230ac5e10c2906d601881b4836f00c40db41b3806206ca1e2c03307890f1e01983c6810f00b40434083805a020a042c02d01090226016808881ff00ec07f40fd807603f2080c03b020103ee01d80fa81d700bc07541db807a076a0eec03d03b9076601e81d881df00bc07743c980660f220efc03d03bd03b601780ec81d300bc07443e5807e0f921f3c03f07cd0f8e01f83e287d700fc1f543e9807e0fa23f9c7c50fe5185e2f08616910725dc441492992ee24a241bc983106d24c64c1893091f3260c47c48a79306229a40ec951103923564a888d490f7254443d487392a221ca41ec951107924964a889429133254444c48f592a223d246fc95111bd23764af894091a7257c469485192be2142422c95f1089232e4af88dc915f232c45748a591962292444c8cb11112406492890090c72494431494592a625321d9c967076524ae4b389649143259c450491f92ce24aa460c8c1123d235e46088d6921f230448748f7918223da471c8c111c5248e49189449137248c44d487d924621f243ac92310e9206e4b8881a91a325c4468485b92e2216a40cc96f103124864b7892090ef25bc43b471f92ba1c7a466c95b0e3d20de4aa871e8cfb253c33e4835929619f21d9c8cd0765015e41b8056905f20d402b482d905e015a410c82d00ad004e4108012903b2074009481f903e004a40dc81b0025244e2d7838502760cd438e87c5066e19ec38b86750fee26144bb89130ae546c63e291b086671f24199433b8f920cea19ac7c906690ce63e483388fbb1f0c3ee47db8f861f6a865c7c321951fde3e287f68adf1f1c2b745738f8e15ca2b5c7c70ad515b63e3856c8ae31f1c2b845f78bbe17da2fcc5df0bf10d363e6834c9b431f346d04d438bd2350a4fbc6af13ed06e63e581b8a19f1f4486751c78f9a471a8e1c7cd23850a261038288a1771f2c85d51918bce46428bac6c522e945de3e79176828f1f3c0a351478fa2451a8a0c205228144a61059128a267032c89948098f9a2022403c7cd100d202e3e6880a900b1f34402480d8f9a20320e5c037039515fe3e7857e8afb1f3c2be45838f9e160a2bdc7cf0af516063e78580a1671f3c85947e78f961f9a0d4c5ed03510efe2f583be8c6317a43184097806a025a304c5e70c1118362f3860c8c5f17a4317462d8bd218b2315c5e90c5518a62f48628839300dc0e441d1806e07420e6c0370399073e01b81ce87b300e41ec43458fa20d121a3c7d1068d0d263e8834886971f441a550dd8f864372305c5e70c15183e2f3860e8fd71f2c3f547e98f961fa23f2c7cb0fc91f8e3e587e298831f0c6204cbb8f8632ea8ebc7cf23ad1f5635587d4a48b1ac492251e38f9e478a89dc0392275206640c8012a52310242ee528f814e01ec946c07d0d35039e02b80e7108620ba945c2f71e214a261ff85eb07761cfa943c693046608c439f928589c61394014524f824600cc927527d9fb6403c17b8f049f7f3e4c82783a520513ea6184925703623efc3098fa8a4f31afc30b5271818a125c91d526d892649861dc83fca47b1c9439687b4a47701f40544c418f8e1f2462052238ea2179c30487b7041e29728fac7510cae1ed28dfc6a3036208fa8deccad0b5e2b7a65dc7c70f8a32ea8adc77d0d9e17a432691f4a1db17b434981cd04d1421e83283a51f4d401664285b11931181e3a890ed0c0d3ffe3be87531deb15543dc4d8389b213fa3dfcc850b5632b23dec7bd0e421efa693c12f025a1ee254dc7310e5229763da87b7148304d419249ff8ea6136c39f49f78d9e130c38249818f8646f2496c5e10d86) (q (ReplayFast.packedGroup 6 0x2fc053807f04361abc9e88365060e0f0423d857f12da205c3ac90bb09fa093c19f84cf06be2bec5968b4d0cd21da45c18b05166919a63a285df0f1e25a44b1886d0bea19a4351895715fe0aec58b4b2d99861d945ca8b7d1caa2cb25cac76517264eb44c3892b0f1e1d1c5eb4b938b4e329a5a6c7450eca1e3c4b4896110da42fc2fa8b4b8cca45ba57dcb4d15f62d2a5a6c7c70f8a32e25a5cc9d169633545c9876f1ca92bee2ef8b8d160a2d5c5988b1315f61dbc4ad82bb0e9a40024b6c29300f6086c1b2830710220c9c1c8876109fa133c8d28225187625b45aa8cd317322c16351919092db2c544b68745198125b63c7896d160a23245ca932916992c563b5876918192c164b4896310da437c2fa86a3162a47ac5824c3b988230ec62393d5183a32fc3bb82bf23d6177c3a49000a7ab2dfc59893d523230a7c8c853cf8eee4ef615f90daa32309049de83a698771d0c9e78c3b0ed21e3c62189690d3e464261dd3d518761f5c6fa85f4a7b31c5c19953cf8e864f3c3b4878f12c6437c41183330fe20afc60c53cf8e862cac6038c9325e21dac15f85df267d4bb6149807b27a21204241859b09de13dc40b873f064e4bb417082df059209bc11a51258d9e130c21c8595095e0e6c35786f90426030c9eb912527b21a6c11293df229a1ff431593cea7b344948b9c7cb0f9a205a892c6cf08720e6c10993d722e60a2c4098396897b036c07d44b7896e013c25e459583121ffc1cd86af08721b3c892439b88721abc26186cf0bd2179c39c872d07361ebc10b8663084212bc0c4859487371cb42f485ed09861abc21c93d10d9e1c0c109839b27ae06240508183095e1e1488393d8a6e71b1c11088b487374dcc1cd53e3882a39229b9c72d0bd210e425480c305164f8c053910700ea12021cdc213087212bc14593d70ffe4dcc1cd4db59c6e36d43098e508b2b1ffc3d782170cc61f7c213853d08fa205c2ca85d6a24b44940c487ff0d360a4c1ce468b8b2e175a25dc68b09754fae6668635198546a63ef91a8a7d31d9c3a1878f12d2258c8fd88230c2a19943eb47df825a0cb23c2d2850a7514ae21c852b0bce4f44193832d0ebe04b43c283f30fbe1cc439e853a8fbf1f7c395872f0d3601ec149839704624f9e07280288fbf14ec39a869b05264a1c1cb4785864e1d7c88387850c1e0b843ef88168a57179c21c87ff102e1f2c3ab869b064e14ac88387850c1e0b843ef452b8b9a14ac1a18398a79f084c21c87cd0ffe1ff414593d727c6441c240824900ea1a6c05393cf27cb01a419651078836441a9f1c21308724f441f6806d025a46a29f0c92b130d4f7e34d8281072e44dc15a53dd833606ca9edc25303951f7e3e59289220e1f7c23e53d9812a12029ebc28b01860ad29eac69f0d4e2cb29e9c59d09f94f4601c803509014f3e2f5873907fe17340c1853aa6130d2c9848346a79b089c1a453cb825604429e4c0c101594f1e07593c59086213a9e1c6c70fed4f0645082d8a77f1d6c1a982c70fca1a1c1a553bd910623129d5c37127554eee8b582cf02254ee68d690fca76f08b49bb53b58e861f629d9c34706921cc43478806a76320f442353af85760cd29d4d1d127514eb63b287f2a75703e43bb93a4a753242c2a65111827644429d3c6a50fb546be1ba91aea74b0c249d1c2b905fd4e861ba821d04f54e7e116916aa73b089c1aa8344a737262c4be87f50fe6199438587dca73303e417f51e9844247a2888c36b22214e5e0d583c10c1d4e563b0873ea7271b543c183f90c514e460d8874d0bed4e3e1c58940a71b0ae44ac538b8cf60cea9c4c7170fed4e1e1c0822112dd4e1633687dca707088c135538184461a6a9bfc0b301114df60d882d6a6f71b6c1c7880ca6f3071c177530b86a20b1c9859374a6ef0d448a3537586a24d2a9b9c355044e1af489b93718e760d2a9b7c4370d9212429b6c6d30c614dae1888790a6d3110434d53678fba224c3f95365a50e0d2a9b1c7830e7d4bde36a92f6a6c31d7c87b462f8ea218ba9afc6770ad54d763a5935b8d4e1f729acc3db09214d5e15c874b26994d560e38608a6a7075c13c53518f0618aa9a7c1d7125a47f68fe82fca69b17843ba8958a6970b1c1a353498ec213fa9a3c233069143963ae90e4a68b1d2c3ec5343843e47da13dc6c904f54d0633387dca67f20dc4b951cd81f21ddc8e6533d886e1b24247533b857e0cd2888d11106694ce60978110a66f229438f533588721752999c20903d54cc60328198a65f1d8427e532d8eba0f62995c67b0ae54ca614f83a6a64f136427e532582620cb2853c50f214d4c8e04a815aa6430b1c175531f8b6e0de48d852b386aa4aca12fc25f0d354c76095810aa637210c4165319838e1adc3075317887a4bca98ac92b11714c4e27e8501026610942b05311844e0d12987c43d0b2e1602986c2c70e7d4c2e1a59309845a0e72983c7650e864342982c69f0e921f72981c5a10fd54c0603d80aea5ff089c8a352fd84624bee11991a4a5f306f4133462f8ef618ba97bc3f9095d4a7e21e929ea5eb1dfc3698804a5e71af404a8482a5e31a9c3eb50d1a1a215ac33586730fba224c3f752ef86f21fca976c343046208cc8d29122a5d719943f752e1a17e15ac33987eea32321b42fa462f8c9218a4317867f0dae464497081e4a5d3150c3c652e79246) (ReplayFast.packedGroup 6 0x54de25a94eaa48703f49218548aa6b02cc038815f1073020c41c8192aa671024416553186222e92a97c5e70bd2085c3318069065d54062f385ed2a0154b6881889caa5735346a382d51a0d54a624e83fcaa4f17cc6b95525823203f2a91c03f007634e2a90c72d0e7217a42f5853d0a7612641fe551f86322ee2a8ec5e70bda08440e6551b893e476289dd241227542f602c80630196034485e5519924620baa8bc5e90bd6147c1ff525f8eea0dbc49681d724bd5456238951388460f62a88c2b1042e1c02a87cd9d1a460b546f7550d9bde0e946ea550b83ae36aaa84c0cb0999541e43b8820aa0b16c456255038b6e31baa80c20f039953fe3a685f305ad31463f6922f18a153f66b58d6505aa3422a7dcd811be60e946eb54f99c76393c2878d3ea9ef0aac38054f5842e0c92a79c91b23fe0cd2a78c811238d53be1b087570fd54d563af9354a9db169c61c51cb8842472aa75d1530a9153a60d282d0a9cf0bc4a6e94e58d6e43da9fdc12f27f5472e10591caa9c714b429a873ea9c3219c42180eaa9bf08240f454dd833a07221a2c2cd04620d12966c631259a18a2a6dc60f042243da1e7c6b5079e183a7e3c6bd04d93a367468fc704764092a6cc0c901a21202a6bc79b0f4a1cfaa6ac6f50dd21a6aa68d17f29a1534e1e6847ca9a3533c8b5517f8e7a45faa67c699046208cc85a54cd89a215caa1dc217026250eaa65c77122dd532621e857a83a3083c0e854a588d649d4a6382072949531e365864d0dfd53162f487832729530e27f847b09f94e5626c9394a66f4b8c3f7470983624cda383c7090cfe1c1a4c1c5e11305530639e8575216e45aaa5fc7dd22ba4842a5ec6d90ba2468aa5dc3f9272652c42a086312292082c01181e4a973170440654b7825a0442a5ad2bb0f2124c64988972a967150c29d517f8b0611248bf54b187f21e0c29b526b8ede49aaa57c8230fad4bb6112822925d952b68ff898d22dd438e3ae90e2a9570dcc8b754a9841a0ad295fc083055248e444a46158f1a4afc30a54a785960bbaa52c0d10569528e8b786750665498e18c9262a9431e0c314549f8c8e1b2c37f549d8d9a470a9f0d3e122dd526e18c82bb12ae258c3c7533796fa0ae499b549984220742a4bc2b9106d525639784dd0f6a524e21383d8a9230f84845548f82764ebaa46c31106ce4944681cd03074d4e5e474888708ba4e5c11f548b843e0ccaa44c3d70fa9521e1b39052a90b06740f25483842e0cb297dc73d28a24bec1a550e58d7a4392a40c43d088e0f62a3fc3cd077d519e14e9466a8fb180c27f547b838e1adc133492992521e3aa3cc4d90ac124a64948962a8ef04cca3ac0cf033151ce85f916ea8e30b2c175546f84de09ac0de8229005151b626d8593265d51ae39787baa8d31d2c3eb54678356099a9aac6b726a951960bc9148a8c71984142806ca8c30384071945f8f4e1e7439f545d804600740828784a8b70b540d95459821e515e07180e10e7d4e0621c86dd2701515601181772639514e09785270219121e06a80ea88ff121c342847e897702ec25d5451859a08c41a5544f880e0ec407494230789473e10b91cea89b184c0ed544b8d6e1822a24c0bb10d223cc0c984b902ba12248ec5447825a0824195544585f2184c0ee487f8c26076c1f488e310fd510e21384970d3651062fd847307b150fe30f852507fd50f6059802d0076035441951cf803204d48e746e18dda1b8434d543b8f5e0cbaa1cc7b3085a198c30787b30d56198aa1bc75f0c1d50d647188569e6b0ec41e249f3807e00ec79a49dd8da6203244dc82f11360aa24ecc9f313ba0dfc4ec5407a80e21ba41fc3c511ae20faa19c0670ac14b26215842900d601a4964832ca86301842b0542fa84603a2a16c4db2857164c2be53178b2e4c5aa14c4210801509e390872f09f9509636d839310154e0635e9380a847235c425542182661582a0fc12327e95076881941b91860ea2a0cc40d0f81505e342869904cd50563ad87eaa82711b423c869aa823048c06a850f01fd503e2b087530ef61cfaa06c4ed09ea1cfaa05c49d01555026165832aa80f21dc0ed5405817e1652a01c0d501d150060d081cca7ff18040e653fd81d6003404153fb8a4e043a9fcc61f0cc54fde3d9832aa7db12749f653f581ae03a29f9c95527e3213c9f7c84301d14fb632383fca7bf21d442453d585ee066c0ee53d181d64f1407e52ed859600a28f8c0db028603f4428885ca3b301d405f80a8a35342fc88191f0a3231f248b98945117626248f851738e261c6c892d16f19a743841994cb98886171c2c14c9d844e4acc1aa82c7059a09ac1368c3b841a07325cac76105d60bbc5c1c20f03952df615c830905ad2d36066911a965b066c0db81dd0bde18443314669807247622eec415017617722cac075012d0e6e36784c30d5e449438187af22e60e6a295c397014a0e621cdc6cf098610e42ca86af07361a6c14984af224a1c0c3d78217084219a4331852b169a01ec596910707fe1204013809504692d363fe8396965b1b3c26186af0b2a449438187af042e46a2582c94f12d747bc928452b88724f441a183270a561d7c3fe9287251119a636784c308721654357839b0d3612bc89287030f5e18cc1fc861f0c8e4bb4334865c920324044b54afb8b4e4c1a4b6c761234a13fa334c07b0526)))) (q (q (ReplayFast.packedGroup 6 0x58c6b1580e303de37146e381fd04063ecc807812d2c5f0b943bd832cac5707bc011962b204e07dc54d562b85a63ad402a8051009a07bc069801d1b8a371cb1594570ebe1d543318065084210ac213901d203e406c075884711ea235479a845508ae408c73f814d1efe452c25f962d82ba1224054562b81c207bc39082eb025a1e7c196562981c6008ca2b82e527fd2a6e0f48fda8637048c01280d301d2212c4878055009a15248a585510a0a0c6c8079587203a143c782812d15363d52b12c1332c49589e06a81170a0a4fcab12c0c12c3b05fc0cc561b88ea1332b0cc0b708ae0212a32d4650a0a13cc810850f0a163c14812812b2b6b05ec08854659b8a371cb0e90212c3613cc78285230a52409424595b52046586480d84f528ae519480c9023204a3d540a3856502ee05bc56a561d8812587475a8f552b164fd2b0ec11d2c3a3c12b11ceb52b223d52b10c0b708b2587e0388084ac3b587481081231d6958762798523204a122cada961d204556d6278814d203639fcb0595b4ac3b13cc294812b1b8a371cb0c901b09ea515c0bb810aac373ad408b8eb501aa03a4420884d12aa0574b06561988120ec422a9619078a122424588d3204a20ec060817f015247640378e7f016e0212b0cc4552b69585e3c085cb2b5d585620483e2991f04640af8c8f01f9584e10b806cac23164cb07c4db0b015836099954581820662279c4f301825512b05c45908ae408c278901aaa8b5514279960382660662aa2c4f32c0605fc81253f1822e4fc4aa2560389e605747aa96031e0a036cb05814d1d6a39fc08b807101d2210442688592a8a05041b3817d2031582e279819702ba3d54b018f0501b604cc0ac80351d6a045cabe80e90a22210480e884d083e55140be901905ea0be480791311fb558260bb8198ac0f1154a27560584120c92b01c4f32c0305dc0998110abeb0a5480c55ed8cae1656355870089e7055c7bf85952bda40940ae84f30b26175c7aa95ed204a05746e28dc702be05847829019100604bcaf1d45702192a6e0ae815f02223c122cacf7f2bc6055c2788eb52036165454d901f081e57d2affc06b065957d67bf95f52296034c06a810f1e0957d609781351e0a403c01d80d5106603a4420884d061e551254dcf7f02ae165475a802f09e2406c27584f32bc610a4afa95ff1e0a00ec06a80e91082210c42695451536158409a900f1f7e1bdc1879600953703a4421802f1b8a371cb0187b30f62409c209883303de07f47d987a10e7e0b9454d5603a01e3efc18787ad2c0320b42099026abeb3dfc0ab85951d6a578c069914a8b2b13c480d8eb509d616742798dc51b8e02c402780b3017639fc80f8035085201d42ca8f552a121b3c35895c3093e125c24e8841108e409434d901d077e236446a824d044a088c1d895f51f6600a405383c71e0a040c2f994570ac21e7481355ff825e043aafec13522610d36409834cabf71ecc3d68fbeabf3107c1fd55f781aa452aafac489093a40741d895f38a220f8aaf8d1d9071a54eaaf7c211224d57b60b18f54abc348e446895e0abd7136c2be55e98db2202aaf3c217065d57962148560abc7047c75a55e188b60f140078084a83300fca0c55df802e01b2aeec01500d90b9617282e10e7d4ff691c93fcabb701840329478abb300ec08b8832abaf10a406784ccabab0edc1ec55d392ae24cc30c55d18852126428f83faab9f1df43bd83feab9b085c33155cb98ba329c2c38cc0ab93059ca9255c78daa18aaae2c0cb08ea570401083b7012e093437050ef83f600c409280bb21dd570e08f93f480ef01dc03c869aab83180c1ec54dd840a5372419c02f106556fe0178123082a20caadec3b10c260f92addc4d90a8156e601a80c700d956de24b84a10d3556d620383b107c656ce1e295b191a2236aad7c6d9101956b61b4895aab571d0c3eb55a98b964dea93cc5cb24f1569e3b88373061248748b755a5894a12ac34d428385060a3c34d55a381ae513aad0c84101d1567e28780fcab3b035cacdc2d501d54986210862324c1363e0c98d8f0a91566630082f0ab2f04bc291810cab2b066c43e887503660a7c0ec55938232036c0af8c8f01f5564606b958f82465636074958ba49a1522ac4c4a72475561e25483faa66304cc9989420ab0b007c053558383e2066c0db558189b21554abfc75309fd55f608b80d502da4fcaabdc8df23a2000c1f15579899a1abc242557780f60a0c055514b8326452c0745575883612a496d510d81a24432ab9c28703ce007c0555571806610448e8556f874237e2ab6cdc5074a3772ab3c6932acd55ae1b6956986e62faaaa4d5491bb9559e136954d04d5559668481231af1435e35d872521ad558e22b80b7011155860a68d44aabf045caa2c0d501f5550e07291789fd3550c717840f1c913676aa28fe91b395576093811f1a3d556e7d081e8aab3211c0745557817e555603a80a6aaa700dc01a826caaa302ccaa7c071010555362f385ed1875552e2cd83d8aa93345416a8d8caa8f0bbc193554583fa07dc6c25543882e104c7144dbf833636faaa0c6131c0154fea9f882c99f302cc05d8cf8a7fb210c9fe553f908603baa9ec02f00663462a9dc07501553756a9d8dd503e636eaa9dc20103ee368aa8bc41f2a2d341668d850f1a0920e60598071107154e6034806b065d) (q (ReplayFast.packedGroup 6 0x58aa132c2650d0e09ba18dceb506363c14b149639281e3dfc09586010616034c00b88cf1066406c058806d224e10ac80e901f289f513c05b964f88aa39fcb26c14d204558a66e28dc702460484810900f28c258a4b22c5292c7558e60119638919f0c6c782940f1efe04ac3008eb50616034c6e28dc7119e19a480e80b12c6b00fc419540f9d6a0c6c782811f031a180418580d3003a005c0118dc51b8e503cb1a901f085601b40819639106602cc73f9133014e02a493881570dba1a6c23b824d012d58e601f803d203a590c7ed5635a81e18047aa8eb52c5b02ec08f830b01a60074419914b007e05740b1901d2b1758e4812540f9d6a0c6c7828f55023e180418580d3004a01940588833229600fc0b1901d204a14c4ac3460186363c1407080e3004a37146e384052b164074467901b08224084097832b8a4e503c1ff431b9d6a37146e3831b203a233c80d832b082240840698025081e407cae89025084217f47bf8167009e045c8a545fd8266033caef432b863640742108eb5022e00ec017830b004a17f4a1f860100c202c4410884d06564fb49ffc0c11efd0cae00e8017004637146e387b32c764a14172832a8c03045c01d802f0616034c00b8023004a449c9fc884f10a6210c8e8860127fd4fe60998f7f026a4fb621080d3004a4fb4812851f2b0d4fb607881672b9203ec282912924f918060998f7f08424fb22fecdc71b8a0c6c80e88cf1d6a045c01d80f10616034c00e801700464fe42fe8601039258b4b1a9127026e20ccb22814d09f5591673f826b016e088ca05901eac6b045c01d830b01a658c60588832ac5b045c01d830b01a620cc2108017004a02c489381311efe4fb605d93ed203d18069fc86010bde3ad46e38dc506364074467901b022e00ec017830b003a005c16982cb038e121c175884711aa47441e480b1089a449c04b81311cfe02cc7bf53f98636407475a8117007603c4017830b0046073416982cb090e211c8e893f905d61c9c07253f9802e02c48938023039a10840128dc51b8e04c41918f7f0cc602ec30f901f05ca127427283fa92db007400b802312d9233e210801d002e008c30191a5039a0b2c3b0913f0e7e1e7c9fc431b9d6a045c01d802f0616034c00e801700460094ac5831b2042233c80d84270c0657048d281cd05a61d8407584fd2986211c2388e7f23a2531605b901e919f143c08b803b005e0c2c069801d00460ec4b15848705a607342f783c7119e234446c884d298a20b2b15c50f00760c2c069801d1082211c46c884d23a253161f1959f016258b2a04c15d01510c6eac5831b1d6a008c2169409203657d4b1594c5039957d60788017004602c40368135201e49f417a95f503c958ae2f783b1022e00ec017830b00ae235c1e3558b8816101c810940920350c6e75a8117007600bc185831b204210b4a04901b076258ac28890252c62015c46b958b0bde0f1aac5c0232b160732b18c017016201b40998f7f016602ec73f901f093e542422695a31ea958ae216803b0616034c00b80ff10a64744058806d02663dfc05d901f0dee40a2ac5ceb5063653148105435a86a0f9aa62c2cb085a007400b80231b8a371c8d2876128be0bacb1d94c50cc550260118603039a0b2ca04913e8637045c06980232822213c421831b2036180c9ffd63103990c6ea08884f1086045cb1a84870bde0b4c0e6430b804607bc02a962b1e0a0c6c80781fb04063ecc81393ff084210b4213901d2042406c75a958b05a60c2c0e685ef2c6b0ec4b1a9410ac8304ccadc53ff86364ffcb19c2cb227d4ffe00b8023003a469475a831b201e080c81381fb1f6607d47ed81ef039a4ffc30184ff03d20c6c80781fb1f66080c8138603203617bc0fa8fdb00aa18443118649203a0ec41e38f55119e235c46c884b07ce570c28294211efd51f6011822303c9187630e86d103cd0c6e75a947d204e07f47d9802303de59140e6875d29ca0f54b19832502623dfc810962b1e0a014406980e906362104812884d2c8158ce0f79645026a58cc195564583de008ca3e902703ee3f6c0f481fd1f66005c00e91a500a2034c6e28dc705a60b2c17294c51d6a189c075901d1096243cb22964989e64082b22d62b1e0a01540289648a8fb005c011801d234a07bc0128dc51b8e3ad4b22901d0842590c7ed81f11f6659343b082e50c3e1e7ca1f947d0cc559369fb81cd27fe51f2b22d62b1e0a07bcb2282d327ee408428781ef27ee408402a805101a60c9c3c3964b8a9a4fbc4835645ac563c1402a805103de034c075884b121e591480d9409204259262878548a813109c6e381350f6658ec27a93f728120bbca6296478c06198ab22c0d300a203ac42388d52c563c1402a81ef1b8e0ec4ac583c7204217bc09a87b32c7610b49fb866328125312ac5c50f00aa0144ac58486a7ef04d49fb55b187ce56c41e356438c4607a2a70d4e10325590628695c8ac7f04d4196563d88420ffab1dc135085a1582b1cc4a9015158de0748eb4ac6b213c46883c6a9cb0724a7281ccac671ec4814563185a603aab15c1ef2c62403c096962b064958c60f780231b8a371c0fa81fb04063f6c7d9902703d21884a2b95998ec25662b17c7ab28ad58ae096962b01c607bc6e28dc72c623f6c0f8962f1f6558c60969631204e58ac07081ef1b8a371c31096292241) (ReplayFast.packedGroup 6 0x211c47a8a41016204acaef841d203e02dc73f823d02ee476424484b694830524813826f2042106411c8eb50616034c0128f05007620cc52085050a1a143c812901d2b0e107480f80bb016e3dfc73f8a9b895205fc8ec4a4181d2212c48784190a91239e47180568c3b406417a900e8bf718443098a9a84df0524813861d203e105c1378f7f0bf6407420f82391d6a2904782812f11ce577a520c0bb0616034c01d883291cf02fc0a948cfa3a2187e43581928c3b17ec80e841f04de052400e8017004a5744062849d00da0fec1fe80a9015604bc29286d70c560a540c5432b81c6038419545fb847205248138eb50616034c01f840d0c3e407c21485fb1e0a04bcb1895de8bf7007475a826f1efe187c80f842904720524813830b01a6005c0118dc51b8e233c2fd80b1016657d40368e7f01f604d442a884f201e21f442180eb05a60b547d9913303920934adb953b04e2239c14b861c91cf10a4a0984cc8bf709bc7bf861f203e233c75a8149204e103401f8239005e0c2c2fd48cf82ba00740b39025107f127c06280a88c3f0524813840d007e09bc7bf82391d6a0c2c06980bb106518767ed861303bd17fe81485fd8f461e64a2b45fb9042213406980fb007e0c2c0a49027081a08e475a802f23a2211c06980eb05a60c24520900e84df08e40a490271d6a0c2c00b81330bf6407c20b826f1e0a00ec2fe901d0bfe01b405880d32bb117fe06984252036513c20b830b01a620ca2fec26f1e0a00ec0a490270bf6407c20b813304723ad4017830b002e107c03680b123a2211c9fa8f5484df04cc0128dc51b8e038c070826f203a107c195426f8292409c2fd901f082e04cc11c8eb50616034c00b803f04de406c212963100d909be01f8f55082e00bc185826f1cfe134e03880b71f5e5862137cf55047a568a11cceb5022a014c08f8117024604847bf8f052042403c7aa82391cfe01c4269901b0a9640741d8826f203e17ee21485fc8a9737146e3841f0a4e0c6cb17856089a703846e28dc7084a503418dc7a10a521582137c457107e586211cceb5022e3c140919021023e3dfc02981150292409c00e8023018e56e420f84250852407480d901f076208e411e95b3076256f41f28fdb0c2207a211ec4552c9908e6244848b204a061405441499d6a052411c811f02463dfc46790208473052418d8fb31d6a005c11c823d204210b41378433817e01b2137c8cf1efe10b418580d3004604bc09a900f05aa03ac420884710ee21cc1d0901904de0a540f2426f9fb649f4596423d84720524b1c8eb50616034c00b80e91082211c43b88d5086609bc226823d20361044ab88f3507920f1480e85ef0022108489391cb0cc63f6c30881db03ba09c42698f7f0176407c24e953a89a704ac098927c84df3ad4b1c81490866034c074884710e6150c18584d3203e56fc05d8f7f029a408c1378421084e4074b03901a84df052400e814d012e0c6c13784fa89a70c6c0a48eb52c7210cc00e8097282e034c074884710e6150c21595df04de007404b8017004637146e391a509fe1ca437080e50446040c053426f804a0f642f785fb04dd10ce18580d30162032cadf901e84df3ecc185823704ce06d4a3e819b1fb508f606980e91096243cb1c830b08ea407cadf8415016202ec2a486691efe14140958f050a1a143c8129575203908e60a482392042233cafd423981a63ad4074884b121e1e1c0a480250472406c21385510a96102c20a8505203a407cb1e84750c920f6211cceb501a603a4425890f0f0e49220a4ceb52c7239fc0a4826f2042048c30e80d301d2211c390830b004a10cc2698239106656fcab8840b203e406c80e85ff07f6130c1ec4239abbe408409180b3016e3dfc80f812b026208e411e901c8c3b0c2c06984050856531441944d39cfe3ad40a4826f20421ca439384332bbe0414072443381a6048c07488472c720c2c01280b12b7e55c480f901b0bfe132c1ec426fac720c2c0698017085a1e9c27a901b04de3c1408b80e910822134219806d0ac202c42828833080e103c80e901f0a3e17f481295c91efd10ce08b830b02664fe47bf901d080e50f2137c42d2c720c2c0698017025e01b4058826f1066101c80e83b38a4e1582137c017085a04bc036811f27fd052675a8dc51b8e052408b812302423c14810900f28c25914a2b41499cfe3ad40698017004a03a40a480b1016602dc7bf901f085617f40369021025604c411e901d093a503c11c423d9e0a2104426802f01a6007401180251b8a371cacf941104de057493e83b10152029c30e82912886406a11cc01d002e009424e83fb015205fca2e41499cfe034c75a80e9108e20f44208859109a58e418d8fb3005e0c2c00e8017004600946e18dc51b8e20cc2029629089a4fb42a195bf0822102c80f901b203a0f648d284fd0bf6161430f94571e0a3d54b2180711fb6020c0cd823d04722074219845d272e239c45d83b309a6135407e80ff23ee052230fc61f2a514fb675a8e7f2c5258e4069830b106610140748841109a40849f6901b2c1613c480f85fd02b54fb620280d3004a37146e38407081e407480f943f0bfa5744a2b8f7f204a3c149f695c90f661414b1d43c3889a10142f783c307b2406ab14c0d301d2211c41e808500e23d52a07c61f07f9233e21696408c031e1c193426f8816))) (q (q (ReplayFast.packedGroup 6 0xec424595f28207045ca0140e39b8a371c081806b00ce041478281490a0a038c81085ff0ac1038e11e840b01c6407211ec149063604147828eb50206019c031830b01a60ecc80e803f0a164094419823d22650ece1d9810306363ad418580d301d220cc425803d121e3f6c2a882090416403c3c590268767040c0a48505020a3c1403383b3203e02ec7bf817702210ece012810300d605242828b2c8293052481084f3203a038c18d8eb501a65632195c6ab0c110526279901d020a3c14081806700d600946e28dc70655038e0828f0501c2040c033806b004a37146e380e3204e106420990212036149c2b095cf2819038e01281051e0a038c0708149203e013c18d8eb51eaa040c031830b01a600741058211042e3f6c7d9900f05aa0ecc81080eb108e20f443993dd2b0608dc1e1961f082239fc80d854b88ea025a1d9c1051e0a0384071810300ce01ac6e28dc728be0eca279c1051e0a0384071810300ce01ac6e28dc709e6102c203840d2042406c813945f09ea1584294945689e704147828eb50206152c7ed8209201e08147d982d50416409c18d8f5501c2019c1858dc51b8e5674420884710962364439890f0a9e0fa41f18011076206dc80d863509e6153408890210a5250322a7c10300c6007424484f30151152e18d81051e0a3ad4081806700c60c2c069801d09e602a4053848904e221fc807854b249a3ecc10890270c260fa446d88e111b2210c43e890501d6077c18681110a46153c810524d807e13cc0818063003a02a42a5849f203e21fc8078489063604147828eb50616034c16a80eb108e55ec11e94651efd152e43f900f06363ad47aa81030a9608447d9959d0206152c1088fb303363ad443f900f05aa018c00e84f30152029c36e827109120f6c035830b004a37146e38841108e236443b887307c60764ac183b105e617bc80d901907b20a4c21c9443095d152e0818063003a13cc0548489204e184c2a583e8a49308dc0e751cb81a603a243fc01d0206018c27980a704e202a4244830b041e085c7d99027033621fa279c1051e0a04240bb8f7f06363ad47aa84f32042152492695c2a22f019c03181988a970c6c75a80d327de236a18dc1051e0a3ad4081806700c601ac185801d1b8a371c02981230242408480782090a960c6c10782171fb64074a2b8fb3204e066c3d585610a0a0424871c0a9014e1224138887e820b04142829649020a1434812850f203a0094081806b0a0a561a1f6c6b521c50416082900f02360fb47bf810300ce018c069819902ba03f442788432c6d04161f68f7f0206018c08290190c3b05f488d4105820608247ed820f1f66066c10b9027020a01ac185802505f2187442a887d03ba5114308952920391876069861d01fd041680f81050c3b045c75a4105820a3ad2126c24d0d3504161f68f7f0206018c035830b01a60094082861d016e39fc8ec953b02ba05fc0be827101fa3d54812901910aa213c429887d1086237c8e58fdb05f2077c0ec861100220ff480e8a418916585230ec03b1482213c4298843005e0c2c30e91d0948304140818063003a50244aa461d8206034c20b861c820b00bc01d81030616034c88b8105148247444278417108618768138211042e3eccacd900e820b3d5488b88df10f61224082861ca397040c1048205201e56747d9461d81a64fca082c04f0206018c185801d02ba05ac08280a72032407413882950c3a58547ed801103b1445e06995589483034c07f8955091200bc7aa815d0076040c031830b003a041480e80a70812239c30ec0f107d2184430e8fdb24fa184c10b90268c3b019c031806b222e0a5430e43ed9eaa034c0af9525109e210c1f645fb833607621f6d5c31d6909be019840f23a108e620f806c8293101420b8409204e40746e28dc7081e105480d902109ea50fc39f410582ba05b4ac541038616034c00b8eb50292409c11c826f204210645208105020604ac1f6901f019e01b420e963520390fb65208103025604140a4902704de408420c82391d6a0c2c0698017106603a401f80050016211c80e883d11aa0304036841b20365864b2783c4820704145208f550292409c1379021083208e475a80d31efe040c80f83ed203658b492780610f0e1e2c196900e87db3d5420c830b01a620cc8a5803f02c6407481285312ae9040e0a98eb5148204140a4902704de408420c82390616034c00e8017019620cc01f901d083a12740368103015108f605d80b3203e408c73f4105820a40740588a410292409c1379021083208e475a80d3002e08f4036812d0256403c7bf878b017602ccb2591cb203d08f6082901d01620524137902100d20fb480f823d0176142c7bf961d20490fb6082901d0292409c1379021083208e475a80d30046108c80d83b12b4223641f685fb07cd0fb600e8eb5047209bc8108149204e10645208f55020a40741d883ed239739fc2859023204944ce7bf817b0331408e0c2951a87db02c405993f51efe21040bb80a911b2122424f83e30a16409211ed02720421064b1141058162290400e823d020a0424aef83ed015108f611c8eb501a603a40588a410292409c1379021083208e400b884b121e08f480d841b00da04b4807878b0aa108f60588f550292409c137902108323ad4012823d1efe58b480f8f35883a2cb624e83fa847b) (ReplayFast.packedGroup 6 0x214a9dec76b27795b1603581e6ad8710d423156c1a20e12bab5fc19d03cd541e078830285830bfc18182c1007a541c0ed56bd8a861e429e3d3c701f5538606b80ea9623035c08f94e096132c2c58893931611223e2f0888ead77231c1d3422b845e08ac01456b98f920afc928877720015ade1b48221066d5ad6928931529895ace1b3933aad631b044a356af86b61d7a2d0c6b90b415ab644382409a07340caf856ab8cee2562447c77312b1185e13c888f0c2d207e43a881e837b0b240de56a98da61dfc31556a78f92245448d895923fe19e419d54498f825122477c3e111de260a0dec22503795a96342869904d95a8e01b803504c95a860e9862aad3f24aca62569d8872120a9bcc09308fd1d7e3af9378ad370e349db56998d0a1c0a895c6af22554e363b5938cad2f1e0c6a1569580ce018415a4f458192025a772cf811e8a05b477256938d522512b48c21305690ede1db844aad1f3d1c7c5816d1dcd4bfe1a792feacd3057c78a4c2b80c601841964be5acd22f941848c2aacd30c44b34568d871e5a2e1168348ad13533c8bf834aad0f45ac3478699101a5a163978582ad070e3c9cf56818bc21dd40eb9416acff1df429d567d914e2582b3dc213065959e63bd862aa28f0e348a35677885e1a6ab39c63303561822616d67317ce0c2461643f787ee00a2b3ac68d0b05417682e8f190a224152b39c31906222eb24bac9750d3215fab38c73d0b0159be8f2829aacdb45148a48540acd70084054566986322eaab33c66b0ae1536e30794db039159968fd8618acc70de42da91c0acc308b41c6916aacbf0de42d787f2acbb0de42d787f4acb749ac26885a725974b2c4c256598d621c12b2bc221057e59560eb965385fa09e4b28d159115949de365870324ee350a97cc22525f1451e1169146ac9f1b4415586b10e02099c319964d83565922b25c771217e440c8b7867523d5592634f87490bed591e39e82cb2302160ab22c7650e8623144618823217e2d2c3eb44e989ce15f42bf84e9089200a2273c4e7088e15eab21c43d012a1af424254c58ed65312aa3d54705d106f60de81a8ac770b1c95956398fae47bc8fb56378d62089c1335631836257c4b17d52d24c558b614f821d237d58ae1848367208958a6184836f2089588e11087f123de47aab0cc1d723fa24b631a892cac2b1f5c4b9910306da1dc48f586752be9252e4b986751295582e11386b11f41581e11186b10d3557ee2d7813b0fea1fcc33a86730e2a43a27e3c42107f530ee35e8fc7187609aa7d1c4350b0e3e8aafbc88912fd57d6971916eabe751a48f7895aabe30aeca4555e5861a1dac3c755d38bc2574aa31c65f28c54d963e8936486531f14194559583f65652ae2c4292b89363e0938d8eabc30464afb55d98246592aabdc03f2af5452e08f914aa92b13b4a4a45dd824e1772477c5ad11dd4a1e3e89286a95b1dc4a5643cf86b60f3a647c0db191d0c6e3b2831aab8302ccaf054eda9da30faa1ec119287950e610b9438ab7b15d48ea55b9884613328b9c66f22e54b663ae92d8ab170afcac55409881650229cbc121272d5676090959cab67104cade5535823254d2ab9c0c32ae554463589510ab53047c074544d83ee5132a2dc1fb28b54ad63b392b4a8230844a085403893e500a9f6c21127d9510621594408c37108430d4473884611ca2d0c35f0b41568609995e4ab3f02fcaf853f7842e4fdaacdc4272b8156361059642aaef1e04ad453dd83e24f7285ec681217953be35994eeaacf1a04ab349838d82260aa4fc6ab293d4f6e10693da92cb1db44b24955822e255292ac20724a9250e3668942a81f02fca075485840a5212a9dc0c32aed4c6605f953a93bb1dfc4ee52db8ebe4c62936c41b25b51a0e20e926c83731a0c0dc5151883645428a0c037228152b61bf94ad22bd562e10f837f06650ca62f08329233518161658604aa3748341a554cba5c6532aa62c3110f1d498e3a39262a8fb1064ac75465887a43b2a30c3691a0656b2a2ec2ab27054cf62d6933c8fd30d843f4544fa3fe25fc3ec4dc78ef2371aa22c197032a01b24a5d10306650f3e3af81c712960f3c1148225294e00a2a21c6650cda449290cc213243150fe1ec8021012d50c610681c8a82f255c45482fc8c1b1d743065411884e591aa07c07523b21b7405354098a16122c1f15403830a4a429b0c1c926c2072a9ffc19b03694fe63a88608a7e3030c055957725194fbe117829725194fb630181cc91a71ac4381400b8066234c3e0800b07894e5e16a80eea61b0a4c34d467f8cfe1a3c133527d819601b2926c0c50155152e065854aa21b085488652158eba0caa30dc61b09360ff2302c2c9005111ce239860507b144ce01381caa04f03442665021893e407e06284cca03b1b3c21c901b8d5e1a6a7edc2bb2b5a3d56a9682d888bb1a9421a858708b93ad609592149cff0afc1828c330665371e40991c699231f449864c7d8db60e4c4034c7586321fc495d92b48b431684a0a4b2d8d5e10e456bc28315a7030c9474ac9886211724b3c7270e5e1ee243fc41d07f917fe2ff8ad31592169456b45ff8bfe31d42d68c908bff16cc2d48c7c8a9f0194a18454d8fce1d3c3ad8bda89e706fc0d443c392f621b42fc43b389c217042bd431b8e864cda185c22112cd08f63658628829303549f84105881e)) (q (ReplayFast.packedGroup 6 0x1d1cbee54078336501c0db40dd86be037244cc5912bd5037644c80dd0e8e5d6244cc37f057e1dacba28c8b01ba1d1c18882ff2b1647fc4c692072206230c1d48167043e52b4362912506be2262bf1c4db0886160244ccaab16ba141e0528bbe81bb0dfc15f876b2e8a24acba384cf0eb2037418687910a86167c27e435d8172226206ec0dd0ed60dfc15f97472e8a24ac64597e306ba270c4df8506afc71dac1bf82bf2e8e5d144958c8b140a2804283c3112c964daca6282ff05fa230c20c81f70a1204741d383a9017253aa06ed58b23fe440c4c688c3240e1dac1bf82bf2e8e5d144958c8b06224daca6283a905fe1064283811902ce037492157e190fa21d40ed92b503695f7e8db8790afbb1dac1bf82bf2e8e5d144958c8b11420c34af282d90f220bfc06a84190a12563abd7d7af11755f6e1fc8540afb31b142d587f6afaf1b142d887f6ae9f0afc1bf974e84ab1a143468700848b091412a869a8c5b49b431643f18c9e1e0c36583f10c510c2e363830aafab04240c557d3811a10fc24153a3861a4e8abe8c22705695f3ea2195f48af7110c2bd57cd84425d2a457c8af05fd4d8e2f49362af970ae45e757318d9e138ab42c5c508865a14b9857c981c2044abe3c6b10e015f162159508ae975d2c19957a5a6865d2e8f787dcad431b2cbd24b4b9696199c337974b0fb91b4e369877f2d414c0e45082d6a0170be480546b98d724c0abe1c5df267e4c12be0c039006a12129e0d3c112f15efe1c4974ca6c713849b157bd83623ef2bddc21f295919fe107867f2a215ee60eb88b919160bf29afc97912e62564488935eaf6f515c0895665acca23fa9c2d0df10464e1419957a58d565e92bdac42b09995ece11097a2af63088ca3d57af8f92087cb49c4312d255eb610581ea8cef19ec33b900112dd2d2e3e1895712b226144bc8b4aaf571724a6857a986fa0afc09d96a6af4f0aec3b2912587061b1c1109124a82b0d7ca0a54b992b224542b543b3a9721a341d957a58c8e1c02bd1c6c90862251ab66c4372d9943de35590f6af431ac41344b4b96961f72a51d0bf2206528abcfc4490b05259631a8964af3b1ac4135579b8c6a4e4245fc21f0d4e22fabccc5a71599590e2cb9642af2f0aec99f9468aae7081cab95795818202a2404c78118fa2022bc7d78f2e5922de1b688b6ac9f088cb275793a0fe42143c5904eaf231d5c304578f8d1a5deabc6c7810e7d2026404912f2e595e1e2219786af171ab440887e2af1306ac16b57878b8e15fabc2c5c3028d5e0e3629736af030c643b28e54aeff1aa4bba577d8d9a20329a9c21d053e4d4abbdc4e10b82160abbcc6990b015dde3639736aeeb1b142189190aee71a9cb0a577186ce3082bb7c6db29715db68d69328aed70a7ca4654b385fe4dac07894b2a9731e04a5c576981e214eabb3c5df18b95d961fc87830daa4b32bb1c37306ee2d92bb0c3772e995d7e36395f4aebb45ac398880ca7430a7c9d049498bc21b0c0eb8948aeb71ab43f5575986c22bdababc64727255b26b6482e8aeab16d4646570786325c1aba9c5d9209918660eb8618aea31b3c2618702ae8f1f14ba3574fa8865852b95c7c921be5caaba6c6c722dd4fae9f58cc8aa0b16d456a5503aa0616d4a825503aa062b32b9fc6c72e7d5d2ea398972a25b1f3c368912cae930de455c50ffa1fe4842ba2c8b92e895d1e8b9871f12b247fcba2c987294545ce33c9172ae6b5cd4625974386ee2dbab9ed73d2e835d042db85af18ed5d0665785ad190d5cfe3628b78a89f513c4ad573d95c22b542d58ac4ae771b448dd57398b5630dab9bc6a72be9581e3689606ae6b0db41b48b90ae67081c15a56b18bc210dcb5844e3965a27da115c53b0e6a1ce427284e3045520263c085c110115cc62e29160ae5f173c404572d8b82470ab43c5c907225a1ab95d6d712ad523e1b5948eae53191c381572786d60ccab92c7810b9e468ab91c29f16c95c861ad91b4866f0dac19b422b84561a6ab8fc6af09865a72b8ecb852e370b1c1a890b0ae3330acb485717898610e424057158dfa12028dac2ab044646d2b89c43702760dac2d690e8ae23130c21c92f2ae1f1a9462e53c781aa045c9e3570d87265c2e2e895aea6230fdc966435786ae4c42b84d31526d55c1e14f9460a92f4daca4b8960a1630e3c85854978ed6525ab82c6d30c515c0e1b48319283a56b2b78c7810db65bc2b80c5cf10195bfe2e889dcade3173cb7856fd807200dc30756fb87224dd2b7cc18d02a55bde3c08536adeb0e448675531863254c2b79c6db2de30e4c406536b8ed64daab77c22d25615ab635392f1053e0874b56897aaddb17843608437128943d6355870321ea18229dec36727795bae4bc92f0914b22944bf532986de4ca2b74c6d107395b9e42288f2adcb02e4b71c201119d5b8618894c5074e18cc14e8702a2131f0c1b382bf0eee42e488487d6adbf440cb6b56ddac8e5b6e348873e8eab1df43aa82c7250e4ac2a33d467074d591e1649646adb3181439f56d78cf21c6c19956718c660c1c3dd5181845a45ac16682cf230259c260bc03502a92e1e60b836f170d51ae393946aa5630b1c95853998eee4e62b6ac38d06915b4e3bd8628ada31ca439887baad9f47bc97848998552226442956cd8d922512b65c30905b15b260d5823ead8f1a64134487b90f6) (ReplayFast.packedGroup 6 0x1abcb30873b241a5ceaa8dc6bd044e0d5404a83d72a3612129dec76105dd4c8606c914aa6074d740d8930312f14bb62d49294a3930d448dbc761264143ce26186cf239132ce26885a524212cfeb58897294eb59246fa930494db104420a845c939f01fc879475f87ae13ea000d243000253aa1aec5a525290c2e2c291b6838f0d6c96d81c70ebe0f44976430586161d0c3e9833106ba0e5c06e82bf0ed61e1c1b383112d9e6044c0988a9118a258c18282ff05fa0ea41d394c5023202e40f9841914d629d41938a6d139e2bc441796232f724b9a53ac81720a529b61b3835b1d8129ae06a883286170d7406e82bf0ed60d9c1888a6b0e8e1d141858a6d302e29d2185d80717d20c2c66b4a6b86220d9c1ae80dd057e29ac536981714ea600cb1892512d6a5c1c45c86332f122e5a53ac0dd16be5dac57f4a6d81ba2e6cbb58b5894d71e1c06e835d06ce0c443b598070d622e6c93f97b91172440c66d892b11861b2ca6283a70c660a74509c8170e010d76bef874304e2037415f83310ed60d9c18898132d9e0d74c0888a9118a258c17f82fd074e53140e981f308325f741d4811901720aa444d88970002273c50988512fce29ac1cc850902ba03f2535c3670e860afc3e4876b21721f5c4bc89732dbe4e321aec7432d9e604c2a1827101ba51b41ae8a6b14da44242688b3f14ea5f5c6594a6d94da2cd4beb8c9e94d71d0cb67981306220d9c06e82bf0f921dac2ef87f112f225fc645892b12b2232418282ff05fa53141d483a7023214240f98419017229ac44d435d8e865b3cc09854306220d9c15f876b0a0a13649978585277a4b4c9c280df1152231417f82fd07520e9c0af952503e60d72b67d6cf24a151ee11182ab06b651eabefc0dd30325f7c3a38bdeb01b10d44a257dfb01a5f7cc07581ba3b209a2befc6d10b3e601cc0d84cf2fbe600ac0dc7590d5a1f8c188836701ba0afc3b5972b115223144b182fd2dc2074c37b8c9b30361784c0197df19921cbc6a1581b81ba5ae45a4581981ba333cc0bc35f0b1560562689108af1345b44509788b0271d0c9b589633023437c41191eb0cda1f5abebc223038d244e1c289128cff0ac433f540783e2501abcdc6a32f355ac63e396b0ae771f44b9d57ab87225eaa895c7cf22555ca63559728ae5f1dbcbeb53638f9e4d8ab8bc7812e5d4e46357971692ef1a8c9c847eb8b320d641a587290fd625da8eec72923b9438e0fb90e2b01b6034c0741c78d6e0d6c96d81c704da1d7c1e8808b0c09603e06e8cceb01b60342cf84d92fbf0c443ac876b2fbd603606e980bb00e2d22c04c6af0e01601e2cf83610d7642eac02c64723bd600e06e8b48afbf4944bef88b8b003047c41957b9857e5ee493f48918442224493f57ff80fa0eda9a7c42909990c2e9aa835b0c66191c66d934f06162e6a3f4c6bb0fd15c163bf9704affb245448d895923fe19e419c57fb898612babd2c6a72f49199e3339468aff3068c0f656fd8d665bf2bf8c05d006e016c19682e68c17191c30547eb8d0a1faa498d305126224b28a2c7cd0f021cfc2a09145025e515c08557dd8ed600f401d8a17061a0c029e8c0d527a15f6e1108332a5a74b4c3ec57bf8f065f6a16dc4192485037616d80dd0b171d642c557b18d0a42ea957c5992f09481e20c94ea8f7f322cba242dbafba0dfc3b582db22de1b14bdf9207255e46f43df9759814a2e3a957d7f51909424e6fa87dc86170aacbd842db85b60374185858b8b3e5d6a185c75905b75f742c5898705b6424c4c290df24a232642d384d1230624ac06e8a81168e0c2c2a197590e8a33041e7875f18c61cf421a92af265d5d661bf876b057e5d1aaf2c3b507b14e2e86f91832715424e06e87ed0f0e0c9c188891d902e413a16dc5050b16261486f9183130e24ac645898910da03741bf876b057e136416d831124a20bfc17e80f117ba1d845a3830b0a860474997934927a616141e08c63086a2474a628633083207dc9aa854919822434bf886a12eb217e248ec70f0e8a15ac66085a30ebe1cc429d430b86221dac9b587930e8a18cc9aa8cc085b7261486f89871256322c450837f0ed60afc18687472be2579417f82fd0f2210640fb811d0a9224344828907109a210c08182db2eb20c2c9c3813d01f9162e656858b130e322c1bf876b057e0c4417f80dd0b26326407c8adf2bd605fc0ab458b995a261c645837f0fda1e1c15f83312bf6164c1cc88170ed6424c2c5891d1d962114188810305fd53de35886d129ed5fde615911aafeb164cbf157df92565f7ab94c6cb2e514ba63ae91df07ae18cc97484f8a6d31b3c9b45243823a490a40fc031103e560a182c03d00760c129c5d38b0ae55fce0ce93ecafe3177c35087e6afdf0f6428047e78f921b1c11089448eb71d6c3f357ed8b9a52c2bf5c7472bc9433621a90ccafc324acba257d9884a140287fd7d90b5643fabacc19b2fc15a868a8853cabf7164cbc240dd81ba5d64bee8bdd2bf60afc3b5837f2e8a322c06e97dd06220bfcb2588c3075204641d380b905fa07cc14e87870fda205c5418a7f1256087cac594ad23fe1afc4c68cc7240e5a840b38cc103261d14434936b298a10643e055fb86b62d1a489c91321c257eabf4c31105fd5f9e11186d105560a6abf2d1ff131a22f441384d10b4e1fdc3398572afbb1dac3a1974eaeb3))))) (q (q (q (ReplayFast.packedGroup 6 0x8440e542fb859a08c48b540e3a8ce2d1453e80e305f608b41c6966106921cc41638bdb12860d64665881721ba5eacb7996f12a4a25cc65585a3192e3184488923292870bec60e80e32cc20b1c5ed8309064e0e34c48905285f72e3417d8943183a33343639467168a0a7cad391ae9287038cb7d8bdb064e3074071839128ce2d145c6829f31220c2480889430efe331488a8fe692870c244a18ccb07571d2cbb642fb971a519c5a2829f01c6624460e82fb07220d1c80c82c72d2a476cb148bda85f73074a338b45053e333436382fb2b4e2f6a17dcccd0d8e30743b89467168a0a7c10e98910ec20b1c17d8ccb0d4e45bc72a8989060e221cb6442fb858e0d1c3b08ccd01c630743b89467168a0a7c10e975b30b639544c48307110e0ba40d5823f0d52624a071c2fb01c60c1c60e8309236e2f6a071c2fb01c60d2c11983ab2d1a2b4c61580a695a71f44a338b4505f60eacb468b8d053e038c1a586870d1e1a4c569900e81c7519c5a283ab05f65a345c6829f01c6307456e82cf058e2f6c19383091eb6403c7c2969502be042c78942fb8756038c60e8add3122519c5a2835117b60c9c15c830906b2332c9df8b8d045a0e3c36d8f8721ba25e44bf8c8b11920e9c14e8f5d02be499417d53bf86a22f6c1ac8ccb0e96519c5a28c1d123b0c24bb643ab923a0eac8d7c35117b50eae48e8ccd183a2b74a338b4505a60c2419391af102e0eac7b08163314146be1ac891d81c6307456e98910fa229f4a2893090e760b3c1638bdb064e0c24822891d1eb63e141a187eb0d5a058c9b4975281c7307456e9467168a0634071930b17b6474c1d5d8511995038e60e80e319960d649df8bdb064e0c24408904e81c7063460e8add3122519c5a2985117b61d84163971b06a24ac45c68233053e46bc1d58585313e51c4b8c80e2b0a362648d690dca8e71c2ca394ef784763bdaad7d5af0f026142c52c76105de0bac1079324b1470c245ed53bf90224efa4a4c21d053e2522c4fc76114fa1d2465f82ef038200a48d2989eb143519c5a28ccb0d4e62441a88bdb0e964b8cc4d589f87a21402c4ecb7d1839626e4a08c1cb123626cc488b8d045a0d9453e8c1d06e60dc46668add2f561b6cb788cab192e0d441ac8bdb19965d743a585a3252a549463051658d824592c4dd891171a30741b896b115b962461b78c1cb103169c3b790d0a8cf62441aa8c1d31362b743e99467197e1adcb1d8bdb044e0c9c1848371123a41141c798810efe191c35b8d43290a1822c40cb8d183a33140eb98811fc9626e3e9963b17b60d54b7a8c1d064e0c2448e546786aa519ac4cc37121f9616e1c6985aa8cf519cb1d8bdb183a0c9c18498071239625e4508b7cab5f168c2d695af1905519e1138c1d2c762f6c184874d2dea2b741b8980719961ac43f8897912fe2284464946716f9625636383770fed624e2cd8c60b123601c665588f8e3a1c3c33a866513020ccac46c71d0e2a1c3cc45c36d1297510cbe7894b0fad62264b987d6b10f0df460e529b86ca4a6c5c6837b183962163b0803705d9620e8f797daaff710e4bfd58819f4207aac3fc03d1b7d21863e48860b0a704ecc295675acea2032c3ed6b330f70dac3b582bf06225fa40af83a8b0f3134409d8572b0ef1af48b3538792a246568f787f090c316b409d843730aa22ec48b93870e3a15ca0b9c13b086e05cc430918321be15cc38e91948c2b1da41f086c10c290eae97891ad07555176358945caf671f24bd95875833e08d2c39c47d02a21202b4fd69f12f1409e37f90270e0161c681a85f31f7161be06182872e6525964bd897923f624ac4b282f32569185631a8614af070dccbc1586d8d9e12bac35c3730fe54b8648892e0b0cb1d94c32586987e612babbcd779256161963f88973217e6192c33d171271d4bbe3b292eeb0cb0db43f9586386e62502c30c36d27b1617e363985d86ee1fd2c2dcb8d233e3072c2cc373233631129ecc7f50fe619d49ec58578b925bcac2ac2212d99614e2b6871d222161462d48c96ad4f5a9c2b950998ee21fda7e2d0991f894e263e286c50862251445d898927120ccac27c87311655996b328518a0031f1415f900122bd4b7e96f8518b09b224c3f8584b843e58e2c24c5a92465611e34f94bea2c317448b052cd87ea4b32ba7c7712e9d5db6bb692f0b08b0e0c9b956b7ad6e47bcad558438886160aa5dc6d529756106377869aa5074a0c420583f862259141d44b1d8d5e1ac458e583dad2a4812303c7510d9a1de43035519aa32190ac1dc6d9095d60e62579837883e0ffa901c77d0f7547d640a98248c0f1aac32b95ed23ea181c37f92030f6d358e3588d62b06b0de486093acb0674ec408151b18b6e46c2c18c75d2ce560be1e984faac2710acb09582d86321d1c3c7582b8d5a436640890d8a167110c2e390b2b053136c65c58278eca1fba304c75d0c111976355843907ae130c32e58258d5a4362c11c7712955608626c85550a75607e10381a304fe0792c0ec7791019124647684909b7f07c46df5819807a4742c07c0c315a61b3c05658038222042c3be9456afbf1d3c3f157dd884a00e40619218afaf0d54b5856738e8e22844958b7d2ce65faabc4c3a320a5039e09180d701cd284e3578a12ae0f10e4b6ac4c308f91fae3f58599216d5ad640e885f02815ac611696d4aa4b) (q (ReplayFast.packedGroup 6 0x164c2c045998ec21f3c34884492db115362a68add14fa0cdc6558147079e332cb8c8599192e038c62387e90e5e1ff43bf8583198a3074221844706fa320c20185b329211fa653e83371956591c3b084db0bf31f3cb6d85828b331d843e784e10b821e04b6e977a8a9b0cdc655859314fa0cdc65583cf19965c642e4964701c6311cbc284e90afa325c00f8023099e3074c4f9108879f0cdc6558599079e2f6c3569414879f4044b6483cf18c2051c0718c472be247fc4c6854d066e32acc4d85a3253d0f3e19b8cab0b3240441e786a90d422d14a778cbe879f5b2419b8cab0b32051c0718c47043e57c48ff898d079e15364088ccc879f0cdc65580e3188e5dd4bd5985a828f0cdc65580e3188e0f3c56e914f028e332c2cc87e9258a2d1465f86a30a9a1d34af881b1117621b42fc83c10eb249722a6c3371956051c665859917b60d7c2a64147866e32ac2c983cf066e32ac94d868d113e2f6c3b0814706b65c64b96946d2662055a44fd29b079e2b7444f8b45229e038c62395f11172322c15d833719561a34b8c972d192e307496bc0f90eee0c2417f489f866e32ac94d868d079e2b74b8c972d192e30740718c470e960aec19b8cab088610f434686990d0a453c07c877706120bfc45490df113e256c5be8b8d03560aaca7b82692f8a1c1294dc3372c1e32aa8a7c0e3310e311a0a3cb450d4e038c623821f079e2b7419b8cab028e136c8a74147866e32ac0718c4714fa13842df8147261e160464185a30b8231842238449199a18141c293632712178466251f78d4e612a8a7c3371956038c623821f15ba29f4987857d0b02318422184470892320c2ed86052246307466291f70bc21b04bd7475b866e32ac8f187cf14fa1d2c3a48bdb197e51b426d95eb0b021404223844907aa181428d854f229d0f3e19b8cab14fa0f3c3a0875b19961d2c3a48bdb197e164ca3684db2bf6071c2a785810a020f548a7d14f284205523adc3cf0e820cdc65585990d5a1f8a1e7c33719560f3c5ed929b199616641af875aa5375c6419b8cab01c6311c2e49685284a4bd460e8c83171a331415f86c90eea075c94d978f192d4a6e19b8cab01c6311c3e483e12ba6133ca1543cf866e32ac0718c47079e33342e4929b284a4bd460e8b8d198a0c24932c7752f710f3e19b8cab01c6311c3f6836d2e32332c2cc92af0fd25e1c64b8b45190657c4870972e866f038c62383cf199a0db496b8c97066e332c3e592650b4616ac6418759300e167c26c8b452eb60d7c5ed95f123fe263498b919b19894c5e2f4878307f21b54bdf873f0c62515ca74526581c6311c1e78ccd06da0cdc6658759300e167cbad8b4506be2f6caf891ff131a499296bc33719965b240718c47079e33341b685a7066e332c932898521be57c4c0b8bda879f0cdc66586ad079d44162d6856e84f7088413d9105218946563ac978aa1b31344b5c43cf866e4364665433794fa5c648ca8c61079e161419b87410e961d245ed8cbf0d6a0f5c1f685010382137c8d2917d011a121219bc3371839462e3e487d712f625ccb6f98549303177c34f918b0fe10cde1e78585066e2b74b8c919518c2038c6239815192e5bc426c8b8d2c4632fc35cc75d25ad0f3e19b8add2e32465463080e3188e26043ec83cf12e6325c88186b89303038c623874b0e922f6c65f90e5168a253c4b99103277d0cde0718c4728ce209c09d8337221e47fc4bf87d90fb61c3cb33433781c6311c1b5813b2e3246546308981168a0cdc5ed82bb0e964ebc96a88b90d3e228465f83ed035662724c0c58501c6311c1b5813b2e324654630821f0d4e25449c388bb23fe32fc443897f07da1f5c0d5870f04865c4c03f971f19050ce64c08338a36b1c6438687130e36436a8cac5870d4a10d4a33882701c6311c8ca8add027615bc2b895af0e1e1c741b292d4a32b46d48ca43cf89a20f3a8dac5870d4a038c62387110e961d245ed8cbf2ea62d1410f9011066647fc4bf87daa32b161c35280e3188e1f744b99103232a1c742688c970b9e1e04b78977d171a0d94bed51958d4a038c62385870fba25cc88183cf192e1ae6b788b8d24fe30721e7c0e3188e40449e78c1c866f0d6c0ae83cf19560cdc8da8b8c879f590c98b84230b2e0d6c04a946d02b650842ab9474866f1d841ad86b9199629f41e78cbf01c6311c110813b232a0cda233c5f9123e25e43f8445f88ce19ac22f585b95ba5e1c64158518bd2179c33156c38d4a161cb6157ab81c6311c1c2989b0b6e16d464185bf192d5c660718c472e3219b43328ccd295a3072b8ccccd01c6311c1b68ccd01c6311cb8c86750d7e623c3628cc51906307415f877122be5d1c8ff874912fe263465f87db21a65d5c2c28c970b4e16d4655978715b958563a49614ae3333340718c47116a5c644b98ccd01c6311cb258c1cae33038c623821f168a08845c694692e31334e10f836d116b22d4bd5871119a55eae8b7870b11695d4e53e81c6ad93601c5a25467ad92332cc039466ad9322f40718c472d9247ac60e56c981c6311c1108b8d28ce25f4b64971997b651ec3f88cbead9319b44be9468ac531a843a485870fb9519e45e8b4501c6311c9dfd251183949960718c4706da626a8d7c6310c560ee47e3501181c6311c1b38c1c9fcf0dec93f81d7220a09e2569c761290a079410482e89287) (ReplayFast.packedGroup 6 0xf0e90d83c31cba48f49f543c3a592179c2f583c308360f642ce8db58e7227fe39284fc87a70f4c20c84171c850f4e9f18e5087870f0c2f48cc88787577c90d87390e4a36d41e984fd081600fc40b87872bbe486c1e18d9d25921a2439d86812a2a1c0caa0821313fe01a4890814f1c72049c05d8551150a454a4ffc0390bce17ac1ec8953089a27fc71c55158bce17aca8a55419c92184c6d94e399ace184c6bf43d3a592486c34487390bce1a042f5872507a601ac10983d9315e1c0a1e9d21b102e1e1c96480390e72179c2f587252a820f4c1ec844d1c7262be23884fc9c731a2434087031c6a254c4ff8d7487a70f0c6ca80312bbe36c401e921b1c7a10646ce92c90e7601a421183d3064a38d492582d31c72448468d815119ee355c05b80e6aa835504034946d0649550639c85e70bd61c941ec858f09f90f0e396873b0e4a4b24aa084250e6617a41078135065a155494483c32bbe486c72e8dbd1c7e184c66455418786179c10792c924361cb439c85eb0e4a1ed4196806924fb4f4c1ec43c3841e629c2f685e70396435ca8081ab25920f0440b832324fa5504667869f0e920f0c98255418e721c942c284fca4fb17b42f3820f0396540417192c92bbe486c2f48cd124fa106caa08e10b15b104c20c8e2ab157364cac18daeb14f04d43d8832cabbf17a42f694dea5931ce439295df259213fc3d898a7102d62a671385f31b294b26aef921b0d021a2438094e90dfe0344109872d2592179cc2581352a164882aefd84b24361a2434098a92bbe10a437f55df826a486c34486810bda17ac39298a90dfe1c043f2821301a259ecaef95dd050a00a2c54c1350e761c943d88327065a083c17758a78fc25b6a93ec6810d26554c344806d0566234c93e8266b13f1cb43928a5d064d5506aa08da8aa4f1ec4193550b9cba38c42f98d9ea7cb549c6bf53718d264dc292bc367148d486e9f287af0c661cb42f387252a162a1c6618c2124364d0c1918d272a3a2f7c92b8b4905565e4290dc6890d020abc90d550bb13e17a42f6821703d2542ac50c6930e762db41b3916b16e5627e31983970d2617a4958989eaa1733245c88c2106de542ac4fcbdf19922e4492f8c20a7cb17a410b85e727ca198ac4ec8890485626e2169890b127085ca155891842a61429f5c5e70bd24faaa64c5e70bda5322c47cd9719ce115c6c9588786325182c2dd0d70e76179c2f6835f1729615e41187f0b037179c2f4821730355f06a6183d896af179c2f48b57169e5f045a9584b8e721c9427f582799e237f422b8e04b037109c33157c1af821fc2bf2d24b199d5f0695d92b4af7333946b4823b1ac9352e6a58d4d074a351263ac76718e9079e10581e6af57351c6a5823b19c55e4639c86930e761a042f685eb04d2022c9f3426d811609b2bc7c6f91be55dd62048832aeb745ac1b157539b82362411d8cec9b0f07ec0ff8d86a20b10dc88257198e5a1c943dd86f70f715c4eb6f83a51b9a184c6d156df9b4a184c6f2527d806e1a4c340826b038649f2b6ec47507b15b6e39c87250a0148962f385ed006e083491281caadb317a42f5852707fd5b260669642ad0f36142f98daead0b179c6615675a4ce1fc2b36d2f12bee58b2a93d5271ac9599e349868104d20aac158918eaca3335c0d88b58a497492c6575093a12617d2b23c14d08f9375e6cf8dd704763402b21c179033157be6cf8df305aa3492ae9c20b231d56be39d872505d953beab68d6ea9d3179c2f68251299308340e55491884a13f2a3ac11f01661f048e8883b108e020ca33c00d2b5150ae215985097cf2f9c5f0863517c54f3e343868f0e01487e214921e9d3b3f5c820823b1d394efe35395aaa71313648d35387a7821f729b1c5550f692bee2688afaa687197c330806ca62f1384a64530face6261a880c76722014b5e3629826a58b0f8462251a1814a468294dc41f085212ba92ec64d2da547e601b95eea2cb107c9fd8527004a0fea8a7c20903c9434610e86a706ee1b1c3e28587086a253c4bd8973128a42fc389974ca02308748fc4fe78ee20dcc9184b4b85722d2a666c7312cd924763a5891c99975a1c398873d2ce93316141928e997f0e8c837493383ae0cdc49990df24fd32ae34c86872f81325e8f0965104f920aead6882b2c59223e15c84d1111d320e1e084fa98c31b0c7f34c47843e30761c18b8d8d8e22d2194c6bf043e1aa41944b458b4e434256ec32720a5227e2c39298828f136c0a3433b8b4e1344bf2938b06761fa64c286750fed1d6e32397908a9b10741ff43cf8e221f5a19bc77322c9038e19b8cab01c6165c878833709b632aa071c3371956136c1e78ccb2e320cdc65580e3028f110c2e2858281c70f3c66580e3188e3184352854d17b651a44b991032e320cdc6558c1d24fe2e343ad98570e421cc40a3475b879e332c0718c4718c21a942a68bdb28d225cc8818c1d24fe2e344bc88a10e965c6419b8cab15ba58e49a1821b168a1d6c64b977b0d0a2df415581ab30351d6e1e78ccb01c6311c63086a50a9a2f6ca34837d12f2322c15d92d6828f0f3c66581472e320cdc65585930f9e478c2be87fb0e7d15363b0854d06b630745a283cf19960cdc65580e3188e5b3c2c9875a8a9b0cdc65584db066e32ac2a684470fd1153619b8cab028e0f3c66597190a9a1fec53e85990fd3))) (q (ReplayFast.packedGroup 6 0x76443c8877223a22c4c55831f0ad221bc410863b1c5d284e169954d17ce364a437c6f91c61215620298911fd115a60fa8abb1b26066c5b98dcb142621546b988770ad2076469b82f302565b2470c485590de2aec6c9819b10aa08dca2d8d1890ab284c6b9886f10aa22c455d8d93009607d45d88e1905e60c7c5f3c2d51a312ec60be828b3079284e05d8a1297371bf471448559576364c058831910aa4f7469b82a71b962e6c6b983a10166386467a818305165552509ca131c512e6e095817724092aee55d8dcb16e702e405a8b579ae633d458bc14b1bf92aee18388978e761c94a7482eb2a992156188831903ea364c0cd93dd03b208dc153887d1b96215444b8d73142638a405b8cf50d221a04b23940494271bf471848978322557c68c4645823e03aa2f8d2891c4d15a60fa82f703b109b6349868104d90f0eab78ddc84f318d407140df81be0d94349827918421cec8b585f084f3037c610856924ae225c1b298a10c8a0f0c34486930bd20d9c5d8830904f20aac14d8dc122320e8cbc881771ad52376349873b22d5225e610836f01bd191661080df06de191406f83653141191606f83650d121a4c2f4864522320a6c15594c88be30dc41b38aba84f32c5c2f38c4f078617b40e78279176115a6349873b01be0d948b542779a220e9468740df81be3082139c5e90bda081c0f440df84ee15a406f8309112d037e2f3827304ee17c406f856911ba0aaca74829d07860e9c6c488c5112e330c41187f12ca1237614e8b97173659d4184835116bd15a613b80df0be209cc2f3856929d219161e195ae8ad30a741b182ab172e2e6c5af83092ce9037e1e187390e7617b42f58b7301be2d5c32288dd142615a25f1c73b2cc119163228a1381be09dc44bc35117bd191613b85f116e6037c39d83c316ae191431983c30e5a1a2434985e70d0217a42f5872517c60d8c5f387bb0e0610a444b9119053614ac1cc83fd02fa5c4c5094b57b10a2852322c3c30e761c9432282ec96a703bc01f840d2635191634986890e721cec2f485ed0bd6446414d85698732027c0c193e681bf17c413b83c30bce17b4169864501be335c6298355039e15a45ac40df96a6037c1e183091bdd2d4e39680df07861c942f88b530f761a24340870308521d2c15c86930bce17ac18496850fe225e44508b7d29fe06ac0d88de307b2459c5a44b53902e2d3e34486810e01037e3198d3519b609dc1aa82d32a3a18cc3a583c30bce0c246c480df16ae06c4978969f19a9037e169951d0c661eb43c3874b0f860ae413b83c30bce0d541848b531a9a36246f48d03169e1a7c3f8897b12f221b4450934d0bea0b6406f924e9a0706c46614cdb87860c246f948dd8d121a4c14d8cb51c45229634082848c8b0cc416985f104ee0d8c3228d02912f1a4c2f386810bd609a40a8809507b25b6a322c3c3061237cc19883c3061237846e0863305a617c413b8363046e0c14349868916e609cc396873b0e66179c34085e90bd61c9440b87bb0e0610a42aa9289112e1d2c3228de307b20254664826922325b7a44bc3c30bd2336c14a96de8c8b104c10083090572604446283a901720aa444b88dd0c8a1fc445294fe9a6b0b4c2f8827706c6340e184869307861a046f08def07325474134803503065e42668c21f2e952dce139827716e633441a88af10bce2e5c1e185ed039e15a45af4cd196e60d5413b4b7384e617c45cd85e7172e1d2413b83c3072e2dcc6f0830916be5b3c1ad8af08be309dc1af85f121ae2d222f8c5e721ae0f0c2f681cf0be236241398bdf19a2378413b85691a6a368c14e92c3071a340c6274da3878637bc34486810e0220549f54d358bce2a4c2f690d7039e0f0c39c873b0bd634d4ba9807506b200a41cc818301c934d61e1978e99a32e5c0d88af08be3167c34087250be21f8a65ac5e90bda2bfe10581e884ef0f0c6ee8df904ee4dc439286810fca435c1e1873b073217c417494c902fa53ba2f8c815185909de9b882771a6a060c1cc427784ee0f0c6ee86930e76179c34085e90bda1c9417b8da903d244641058fa105d236347088aff17c22fa45d885f12d9d09de1e183091bb909ce1388273072e37e42f485ed04e207b413983971b56075c1e18de106122f8c13b835f19b509de2f485ed04e207b413983971b56179c0eb8cd12c46454a139c6930e7609cc1a594e904ee075c5a9c5e90bce334439d869306960f0c1a892b317c62d4c2b4c30904f306c46c442778e761a4c1a58273053a17a42f6827103da0f0c2f38da506120d641a892b315fe2f8c5f08be9043a1b0c13c9857111909ce6d185e903ae09c41e186930e7645ac1ce82731b820c249588be284e71cec349916b0bd2179c0eb8cd107861cb439c872504ee09cc14f8b5321ae58ec66d8be30f860c246a681891bda17e42b48cb49b4717a42f6827103da36ac6d1839d0bd217b413881ed078636941d2817d1acd15a62b48980a2a731140eb8b729ca301a4aff45a180d201ac19243c387861684034806b30b60c922d0c3c325921ce42f385eb0e4a44ecaa585a1064e1ec427e45a1a5920f0c2f385eb0b420f62177c73b0e4a0d7c17743c38786333a71cd5411c69284e71c8d748787486c34486810786284c37f87b1102d284e2f385eb25920f0c21283d90072486c34486810996486438087b11425) (q (ReplayFast.packedGroup 6 0x3b46f1812103b234dc06a886f19ea0974075817b0c8909760768de30bce17b416982d51b2637f412e81ce90df076469b80d5063e38a40768de302421a2434080b70c8a03ac16982d51b26225ca8e87028c8b035401d8e2901da378c090802f0bd217ac4208847109a47442028fe90812389c1ff850501fe0bdc65a8dae83b30c7c71481d9112a211c43780ed1bc6048401785e70bda2c446e58ac71b26355406b80eb05a60bc4a8e81cf1bfa36bc717823704ba09e467a92390c892b1e44a884701da2b1c6f14b1181da378c44b8d93158f56746aa41d981da378c09080b1017a02dc05d8dcb19ea35cc0ec807502ee36bc14380a6912b0c7c0bd889495770a1c8c74895863e38a443780ed1bc60484017872d0e4a474401f8e27112a107c2108e2b1c5e1eec459c78b01c52256017831f1c5221bc0768de30242474401f8e27000e17a42f583ff2db21414ac78e2a90df101420a840916e638aa18fc0ed0e761c9418f82ed112e372c1758de30bce17b406283a5073e35cc70c817d03320d6c03381ca863f03b46f1831f10de35ca18fc0ed1bc6048418f81d904e636ba18fc8951b26355406b80ed1bc6048418f80eb108e20f46e58b1719ea22c611d8644912b355406b80ed1bc6048418f80eb108e20f42f385ed112e073c6e582370c8a33d412e8dfc8c8b01c405a8082863f35540768de30c8a048401785e70bd217b42f582d51b2637f444b81cd2a3a073c12e8dcb00d638bc11b8cf5016a553c41d9419063d21be1d28e310dfa372a322c20303fe38bc37d8dca8ad3210c081417984025062076c56902f2355406b884301d915a60bc92391aaa21bc67a85690c8a372a2b4c0b50ad2553a322c6451ae60b4c098893890df2c5c6b986459aaa05e42f8c8432b8515a62f385ed046e08ec5c18d928917035c32243df8d221a0412b815108fa50120bdce29016e02ec5ab4179abbe05ec67a803502f20f7639c873b00ea550a18fd5291c4d0aa610b87b3285505ee6d781791a6e045c437803d005e1cb439d87330bd21c9418f817b00d204d40988e2b1ae602cc41682a9081654842f8431f80ca02c441680c50553179c2f485691c5105ee6d781791a6e045c43780d5007a213c017817b1b960c7c1548e18863f02d44168405109e1cb439d87330bd21c9445980fd0a0a22c49448e2d1c4e062420483df07ba38a424f8ac682f705e469b80d5022e213c2458e19063e05ec07e8189116238b2245cdaf02f234dc42782a985f2557c0b58d5482f7084c145832527ae58ec1ca4179825a05ec70c81791b96030c0c1828b014e0074085417982f638640968daf007a00bc2f485eb03e605e40c18abb0552019404e80c1018a0ff46b98e291c4e047ca9942a9825a05ec70c8183157636bc0f9848b007a225401785e70bd22c446b9811f105a10145d882a916ed2c46096817b2c86386255dc0b1017206646b9417982f6386455d80b1016a02e467a8d7300ea05e40534abb9b5e07cc245817b1c3204b401e8895005e2aec58882a9105a047cb218d7285530a740968405176238bc10b87af00da00dc01a8dd705512c460bd8e191b5e00f401785e70bd22c44416840517622ddeae68e2e96231a4c08f8d7302f20e549588326957704b4031832d1b5e05ec70c812d005e1a2455d8e2f176209e408f81231ae638ac0bc87b102220e7429191c295771ebc718448b82f638640968daf007a00bc2f385e904e2122c6e581f30306042c00e80a700ca02c406080c51ae638a408f882d0ad310547f48e2b0f665732245c17b1c32084c4a682d3091615a43ff8e308ad3084c6e387de891709c41ce815d02ee35cc6aa8569162105ee1b286890d022aec6e58b7702f6122c381417b874635cc09687390e4a05ec088852309fd2dde7188daf1576372c0f986890d260d9414d812d007a00bc39686f71c5e2ec4a01880d16ee20b405880b92c1235ca5bbc1231c561ec4c538327102e083c1774abb9c62084c0968daf007a00bc37c8be71c5e0c94c5381f71c56048c4168b9b0e76179c2f68725017602dc6b98cf527b6447a509c0bb0325122e7168e190e5a1a247188daf0d221ce434985e70bd21ebc37b95cd0df238a4210842d1b960a6c71384af0a6e38ac13a850b09162dda437c1f303ee372c4378e2e916705740cc8d7302be3552458c5050bd217ac28685111c5660dc713431f82ba030c6aa815f223635ca13cc03d03ee20b20ecc0cd03b20bdc1798d37157638620ecc1d910de38bc3c58e2b0266284c902815d02ee34dc9e38d1883b322cc4378ba91c5e364c0cd81f5060e1cb42f485eb0e4a076403582790f76284c902831f02ba22c4426887703ba184c71383ff2db214140808d3684f3179c2f48c2904f230920ecc8b31b26066c06681d904e207d415a823714260c7cc2781b29753364c183872d0e761c9409987bb1a320bb416a8ba8916707d401e85e70bda4f6caa68cf505a60c7c4598e31005a1be437e8e291fd202dc8e84569816633d40c1828b00ea02c405341d9860e225c0ec82f71a6e34646c9819b024254f40fa803d0ad20c447188be71042015c43b890f03b61be471786131c4e313c20f85511c55313e2f485eb07fe5b6428293a91c552f9e5d886f91c5d2ec620298ad081a2dceb6c8e26957704acb2141d99a320484a9e81f503a600f46c9819b05aa) (ReplayFast.packedGroup 6 0x36ea44ac087016600b439687250f762be40768db52a2a0f4c2f485ed112a37bc0718d230742543418c8e2301de495442398191b7522560768db52a2a34dc04380b30e5a1c943dd8af907a62ddc6f280e31a2234ac44a4d378e5a1c943dd8d371166347a69bc0870e5a1c943dd8af901da36d4a8a83d316ee22cc69b8e3696ef179c2f5841b16ed34de1018087016600b42f385ed007e5064416883b108656a40779397001a0b4c6cc9249010534ae06b96348cd3085c3344cdb882a12e4914854899ab0e946764c5b82be30a2612c0b9016633aa5abd5df1b392c4601f803d1b612be609381251bd12b1e0f7918f1b3927fe01780311a15039e0c484ae8113373c1d28de6810f03b44ff80870112039c6da80c10266066409980390182109403681ef16e6478c39686890d221a042f485ed0bd605f40bb817f19aa33d4406848300523554050952316221bf471d8d3f1cae348467e8dd1157f103405a8a6a957707b410c48959ab6357c3c58d4c81cf021c076951509e202240a68c5b1a6e01a4035841b07a6030401c872d0d121ce42f685eb1a7a0664014817d02ee05fc04f80a12a4614f44068abf231e037c5888db716ae391c7278d3f1cae387c69081f705f200b405b81232551022607684270bce17ac1ec808700721a4434080c10112039c2788133090633540cc40e79a7203b2044c6f713fd021e4ff80ed0e721c9407386f91092021ca8a808909f921263d7981a810f03b44ff8d091ad604846bb802f0bce17ac073842707b2113431987390e4a35a405e81ff109261443d688151af2225427e841519ca336c2c28abb1aca54741698ac71ace00f441692391086021c00680ea958f35ac6b495d3052a0e7c6b84abb8d261cec2f386810e4a06ac16a82ed04d22bf45638af8909335ac6b481ff1aee02f46848121005e17ac2f3842707b200e434886810bda082c1088d671aca53f401e8abb1af213c424180750052034c075884710924744aca8f9b05ee5b646954abb807a35a405e8d09005e150c20a889519b636fa073cc2501cd10ce1b68c4481cf35fc6bb84171a1210cc67280b717ce039c09081231ad65f746bc40e781ce35941398d67007a35fc0fe8031105a210c9fa8d44886734243448681086604840918d6b1af25f7438144338bd617b401c80750052034c6848d771afe039c6b281fd0e721cec3928433017a35a41398d6703362aec1388d1912ba35cc0758841108e21dc439944d036635d411b841b2db2530ca024d7385a653f46b78213025a095c197881506c5346639c873b01c92aee2f585ed007201d401480bf0e721cec98c80a701ca1a2434885e9030a0424b6044339afe039c6b281fd1aee105c21985eb0bda00e403a802901a620cc68444338e72179c2f58725007e00ec6ba8d2b08365b64be040e79afe1a243408d1901ce225c38140e79afe34646bb84170bce17b42f5820f2a02072c16982e31a1200bc2198d79024635cc55d847b27b60f646b4841b2ac202f41008d75007e039a55dc02f046e105c349868119ca09ac05b93fd04f22aec6b34d738d224bcc5b9443380721a442f386810bd61094278813507b210cc2414d1980721ce42119515018a3464107950100da04d49974d198bd235546ba840d162e339401685e70bda35ac68c82372992073c8a08d6905a6359c05a8d09024203bc42182789a3335ac10185e91aaa35d4206803f0bce17ac21183d9089a2c5c6728d09112e04846b480b51ca527fe4ff8d8081132c5c21186fb19b633946b480b50bce17ac1ec844d055234246b58121011220ec42280ef05a65474a7e4cdb8bce17b411b89432f7133562f685eb00ea35ca4ffc0ed007217a44ff842519aa336c6c98555220e34626c9ccdb019e04ccad081990e5a1ce42f4817f02ee15046aac49d22a1336e66a842509e22dcc01c86910d02120c66d8d549ae733d40144d55818e1a2434887390e7617b42f5942100ea00a467a80a901ca5b6429184ae99eb1ce439d8cf49a7b1ce439d819919eb05dc0724cdb8d0213c45b986910906031c09986890bd2155469e8cda99ab33d466a4d3da20e58742574cf589e22dcc06781330e5a1ce42f48d3d2b42130c8a88cf49a7b1094067913b02661a04a3149ff81da27fc69cc4271a6d27fe4ff8d349a6f1ce42f385eb0e4a49f269ac6810d121bfa4ffc0ed0e7254544ff4d198266033c39686890d021c9438092190f6e5684681c72d0e7233d60cc817f02ee150266dc68109e22dcc34884830e5a1c943db8133018e109401c91310d121a4cbee91d9263205f414d4cd5884a32d434084f116e61a4424180c7026600e49a14cb58d121a04c48870498b7164c8f14c5386fe037a628c35b0395313e08b93d0986b12246284c2981b6490a612cb172a2a05525f3c6890d021c0a535c11714d52ec62b2851123e12ea6067911a97371414a5b4b838bce17ac2138b778b3a0f625b9c7390bce17ac392949107b12d5e6288cfc962f179c2f584232db92c4606f872d0e7217a48a8854118a12b1e3a4869f21252afea7c8abf0a16143469c4abf9c6e144469e48958e72179c2f58725084e5f02437c41f2db1191662d8c3502762afa076c0ed1a3115360598c8e863f172c40b425d8d221a04b6a41d9830a14f20bdc5e90bd61532076c17b01da378c0ff81fb1b96225c6c9417b863e)))) (q (q (ReplayFast.packedGroup 6 0x2ec39c873b184a373c03a803522f20034076c0f101c9021e00183c12db5003600183c10e721c946978501006a01d48bc800307821a4c3408477280a0544ab68267025a083ca80921f12d9000e043847b023e00bc00680ed000613c45b9844d09062c5c61282a911e621144338869098233ac0bc8cf6908b021c076800309e2120c58b800d184a11ec08f8b73089a064c0ae8849108613040748103108a034c95c8ce09093021c23d811f01da000c2418b17001a309447982a90c6600bc2f385e91092577c6ea88cb105a103471f87b101c618ec31b8cbc91e7120c076800309e2295c5b94849810e11ec076800309e2120c58b800d16e611340c68845112a352a422c00d010e335467542a9810e120c006818d0552211437b94fa908b0aa4043800d2a190aa604380ed000613c42418b1708f62dcc22682a913fd130691c88431a99120e3408689001a1c0c00180ed09061eccc0d44839092021c23d811f005e00340768003084a1a242f386810bd21c143d694110cc607bc105848322a22c4426088450f8223cc2048de7272e365a479c47b1b2a4e5c6f244c19092021c00680ed000613c45b9844d11e629dc26084091b9a0e946f24a77810e00340444849801a021c05d80b91b9d120e043800d01da000c2788b73089a122424188f3096e0222241c8450d0203b400184f116e61a44241808708f6047c01c8075239645e223dc0ed010e11ec0068d0f0d021a241d28d111a4a2124381447b81da000c58b808709e206340aa400d81da000c2788b73084a00e4348868108f6120c06886fb001a348c53b8d1b15f2080c0fb8d112bfa343257cc087001a03b40018af91a22049423d8cdf016600b434084f116e61a4424186fb1a461134a0c883b2c3e341a57cc0ed2fba000a006c0ed00061a042788b730d2211ec24186fb010e1cec2f48725001a02cc67f8d5504e65f7467b8ce9112e0bb4676861319ce0b545ec400d810e047c0768003084a1a042788b730d2211ec24186fb01a200e4006883b108a03bc169954d15f24864a874af981da000c006883b108a29dc043811f01de0b4caa684f116e600bc340869108f6120c37e8e3f1b3e07f4a0c4a7781da000c34084f116e61a4423d848314af17a457c400d8d0203b400184f116e61a4423d84830bd2295c0068a7719ee2be6261915094ef295c006808701da000c34084f116e61a4423d8483089a225407685e91aaa355a52bc0ed00061a042788b730d2211ec24186fb089a021c4ffccff112a357a006c03f010e047c017868101da000c2788b730d2211ec24180d1089a109401c840d13fe20b44198843001a03bc04282d32a9a339c90c939719d927fe34080ed000613c45b9869108f6120c06884250072080c0fb89ff19da57f467449ff81da000c34084f116e61a4423d84830df61134043937f046e53241398d9c912b02ccae193b12c3d11ee0768b17000613c45b9844d010e00e439c873b08f602ec7228d1d1ab201d4ae1917910960394460812f0b1215947238523030a044223dc5ed0bce4f6c076800308f6342c58b8d1d13fe13c45b9844d084a021c01c87390e7601d413997dd22f2343468880e5007a07c409296d91a361024a24447b819203b458b8003084a021c01c86890d221ce439d807522f2034c072914b025e5b640ae80a9095e148c08843d38812474202bc40d23a1000e6da80ed1706000c02b81f7112a577c6ea95df1b3a53a46d44057912a000c5ab950105c63842001c0031a3e021caae889516ee232c0768db52a2a390c05d83d31a79000e44a80ed1b6a54541e98b771196021c09385e70bd6000c22683d91a56015c53b87c129d621a4282847b1a0a064c47bc15d296d11ee465812714ee319c3c3882d108603bc169953880af36d4076951507a62ddc001844d1a56179c2f583d900d62254465808702a23454093802f1a6e29ac6338d290f0e1f7a001c0ed1b6a54545bb80870bd2000c05d80b919f2373c23d82731c72317a001cdb501da54541e9889515f22ddc00188cb010e049c69c8a5714ee015c47b95150982347252bc087024e03b42f4847b1ae2346c4348dad0f8215241f08a569ae3122404391d91ab705740c94d399b6a03b4a8a83d3112a2ddc4658087024e00bc02b88f7098234e26a6d467010929de017802d19bd232eaef8b108007021c09385e71a5634e425c88f3108a36b42a880031a36570c6ab40039196506400183e50c6a29da69cc087024e03b4a8a8e35007e356469b8d1c9a5703b4a8a8087017633e40a88e0496ef03b45bb8db495f3021c09380ed1b6a54542f385e90bd6392405d8af922a2106c883848907b214142268cda95f338f401f808701da36d4a8a8e490176049c1e98d23005e353244ac0ed1b6a54541e980870bce17ac57c8d2b112a34e47248cff017611ec69183d9005e106c71e803f1a9b20b442195c31abd34e60768db51a5622540438af92a2a0f4c2f385eb1a72379c6768d11017611ec01783d90836379401f882d1086570c6a64d399b6a03b4695872d0e4a1eec0438af92a2a0f4c69c88b31c86347c05d8d3d9066035c6ad4d3981da179c2f587390e4a4f4c1ec841b0e5a1eec01f88b31c6d34de06b88329a571a4c2f386810bd217b40f78d2b0402080c0fe81f71b8236246d281cb29d2556a695c1ef0bd217b46f781f503d2) (q (ReplayFast.packedGroup 6 0x30c031803d1e0627cc0f586250c461c0a1dcc03d1e0627cc6a08d3f07720f7cad281a303ca27cc01e8f0307ee188c6a083b907be12ac24e82070e050fde4f9803d1e060ee46a083df1a7e5fe4ad243df8156008400f807b00fa450cb6283fc877300f478189f31a8234fc1488287052a0a5c9f795a51e561a6c054842f24c20ee438184b1083a1a0c1fd862703c2078c4ee83df133201b43c283f702665f521efc9f307be28844c9837f07ee0f7451a43df807e123436288ed13121fbc96b8771132228ac036855b0f090f76167966087930a1cad295730c4a4fc2177d45b02f34f7cace41018ec21e94193404b8b9652c2009c3c901da004c05a80b7001a02c439d81791aee373c09982ef07ba107c02582132432066401b912123420d6c192404b8e5a1cec39283dd0e6617a420f92890a0a004c05b817905de02d46e782731b6634ec6f382f7016e00346bb8133009602c4396819902ba05f40808e1b2e16356442780df01b601c442d836d02810f761778013016e05e40068d77026602d46e786890d2212bc0bf920485df05e400980b7016a373c1398db3001a35dc0998d3b01621cb434487390e7617a439282ef00d610b420f8e491c720f7430e81991c3605fc2fc82f9314e391c2a08805245e304a1eec013016e02d46e782731b6634ec00183c10d221a0424085e70bd2379c17b8c2317ea17cc44b988e85df09cc6d981331a76000c2f385e90bd60ff4177921900da379c106821505ee365c7248e390be6308a177ce351a761cb439c873b0e4a005405580a902fe5bcc723854101be17e42888c3514b105e6058800307821a44214817905de575c2ce957885df000c1778013016a077c6e683b11a5e013c244849f1ba214441f188db1086040c68742ef816205e40ef82ef0df604cc214872d0e4a1bf43db8d0328410bbe21486fd0266084c3409219244a4c9419282ef050905e600980b5001a35a437e8d8080270034672817902fe05e40098cf719c20034672872d0e7217a42f583dd0a76107c1fe800d19ca1cb434486930e7617b42f5817d19ea02840528cf322d62034014926f01bd0f7667e872d0e761ccc2f485eb0e4a100c94480a500d6107c0be918f19f633cc674850d05f2301a0bcc73900060f04392801319ee05e467e951709fd05e60098cf7001a3394058872d0e72168c0bc96030a7505e600183c10e5a1ce439d87330bd21c94944841f09fd004e670872d0e720f6c66f80d50026168c2a081790a22338c0b68acc82f314442d1800307620034672872d0d121ce439d872502ba05e40be880d0bf230d406f40ed80060f04c254013801a339467e817f0026000c1e087390e4a04cc27f4013801a33940588198801b03b4059801319c2013c67c800d04e633a437d8cff03be33dc3098ce302be0f7400183b101621cec2f4872519be0f7c2878cfb0852486444b8ced05da339c16a82f7174d0f7ea1a895487bb000c2f385e9006e2a2c2f98ce6802702cc0768ce3001a09cc6748cf90df633fc0ef8cf70c2602c4001872d0d121a4c39d85e70bd25be4a748ce70be6004c2608cf322d605846228ae3030a20346298c22802703b4059800d04e633a4673819b000633e437d8cff0be6337c06b81df19ee184c1d88041009e00cc2f385e9003a01bc1ee8cf302c2004c40e8ae311c6217c0c295b307ce050c2d28cfc87bb000c37d8cff19ce17cc66f873b0bce1c94145818328064ae467e8ced05da058c16a8aac81db003405d8003078203b41ef8e04879300d41ee404d8336013c026887d10ea248c0ee9583061a19020bcc04b009e05e20efc49d079105ee3b882bf067503b601a807522f2003413985ed0bce4f6c058872d0e7617a407691e501560a2c4ae81df07923464811817b2de636146ca8d9101be184c21943c98bd217ac43f417b8006077c2f98075016203b4055800d23ca00d48bc82730e5a1ce439d85e70bd21c9481181090bf25bcc0bd80df07923484686847b1a350f2603a91e50e5a02c405596f301be1cec39287390bf2000c2f982730bce17a41e48e0d1b52380423dcc710c2632c21e4c0030be600d403a917901a6012c02780b104ae025c226942f0792000a0efc00d0df6077a076c00d0df603b40efc6fd1cb903b62f6800d0bce4f6c37d8075006a45e406980ed0912127c24e847b0162120c0b181de890709cc001872d0d121a4c39d85e91a92351c6948d572b66066c260861311c220348b58d53188a21f406f83832899077e2f6800d0bce4f6c03a803522f2122424f849d0e761cb4139804d0162000c1e086890d2617a468c84c1101a45ac24180df014e09c442296870be662a4ad98d910c262384622887d06fe077a422c5e715b113060c1828b014d120e052800d0912127c24e873b0e4a1cb439c85f90d121a4c406916b01be120c37e8e3e890700d403a917901a6003413985ed0bce4f6c02084830dfa36f2241c003076217a430995b3188a236c2418d9107060dfc5b34483800600cc2f385e9033617cc40d813f196111ee39d87250e5a1ce42fc800d04e60104058800300661a4c2f385e91b6e366c6ae8d3f1c76395c0cd847b076217cc30995b315c632c446d8183103645ac09f8c4c88f705740b080a70516387a076c075006a45e439c873b01d905e60bc80fc85530ec41f1417990a6237c1f1400d8172) (ReplayFast.packedGroup 6 0x5d348b789df0d8a4e444f04a23802e49bc3638a3b044246a2510c6b10d29182e01b80390c1527fe0eb8fe693e71abc35889b6934b00e43ea846b1515268e3b0925a932700dcb5182e7053a0c1cb3a44bb8d5a12ea479c9410fdf42fc44e431ba6ba37d486a4017802e0c6c53c46d79fce074c235431b863600e43ea456f80721f54547456d807629aa1dcc77b0c9a1ed200bc017144600e418d95810ada298c1dc8585260a2a044798993149e27fc538843509a215ac413898b30c50ee601c831b2b02298c2b687710ea613ec2808543099e136c4ff83b911f6261428987ef07b61b5c92e43b987721fc454043b9a1be15b401a815907720d644f989c0802f15bc4b990bf144615b400b85a330c5005e18d8973217e00e4ac08a230fde15b402d8017021e268c2b68039063625cc85f803712820bd47988ef90c9a17cc7a0456f94460c6c01c958112e642fc2b787ef8ada1fbc4d1c625014a298c2da89a28fdf15b43b887ef23ce26943628a5e93ff27fc53149a58ada4e3c8f380a5134915be2b78a2293e7562c51d456f93e615bc18d49f3863611ac0e9877b0bd215b43b88973217e27ccc3589ff8b4e29c24f9c56d0ee20c6c4bc8c8b12be0adc1b982fc937311ac4e449918ee240022fbc5a725290c6e18d85f7149d25a601d92a692cb06c453a45f78bee29c44cf80e31322264c54084db0ada296c511924501ba270451d8965130a208c98290dd0b0a5de450149658ada1b143b294aa8bef267c35080e30e8a15b43b285df06361f1400a801b0ac610d44b285430bee120c2258a5b0d8a4b5c8c48989130e2a0436886ad128a24ac3e5821b0f1a1a6c31a85e914f517de02d805f133e038c4b2856109b2150c35087450ada1d944dc878d12d2258c4b0886d104642fc2fb889f15021d644f98a7b0bd21e0c511924501ba270451d81b11922280a4f9c56d23ce16bc05289a2937318cc31a939314f525963a2856d007213ec2c289b914b627cc94c8afb12e6298c85f84d909fe1c844ff8a7b2336259451149ff80b6005c1fc97ed259d27ce2b6803909f6161421a876515021d6427f84cf09b2298c2d3856b104e262c3f989c786e6288a4dcc03909f6161421a86c52312596c5408a630eb2360a4cfc99d14f1166e1b98311074d0c6e2b686d1248a038c01a80392722166c01b83ed1502212452d86c50b1e269c65587252256120c18d458f8b0a163c8c38a708b37016c01c805f0eb2166c4cf49a780b600e402f899f89f651e4280499d806e00e43ae89998d56183a4c9c4db00721d644c949918b26016c01c805f09f616fc2b048f3902a49022b6c56d150d21f62ef92168adb15b44c888f310fa5c344d1487d80b600e402f887c932323cc53e899f0e5e15b44c885a32de6268a4c8c99115021d0c01c805b11e6017c4cf84d90ac213ec2c28999006e298c538899d252e0fb4527499f933e23cc2b6805b0072017c27f85612de2268a4cfc99913222a04479856d00b600e402f87210e821d744d196f12de615842d184fb0b0a26765318a7114b629e426898469333264454088f30ada00e44cc859309f5266602d805f0a861584b78976f134e0e3c4ce9813133d264e2c88500932315b44d188f300b600e402f96f10ac2167c27d48f391e60e4c1a648f38ada268a418c0391061203e3528fa28adb26442b688f30b0a057440780e314762a044a88a229323167c4794951857e0dc43a1938525a622a4462987a9237246c5068309145123ce0ae856d101e016c02c80350072017402f84fb065a23cc0cc856109b214043ac924506c6056a48dc311063227d2479c0390ec26214452c73d0a0121fe390872f0a01203e02d803900be203c9bd887d8e421cbc3c0856109fd203e1c78039273e1ca4913805b00b2005402f85610b9602a22b6c7790ada204c8c9456f80725604531456d947615b4407805b00b205740cc80392b0215bc5388a2314c62a0415f85a9182e1614888456f80721d4c418456d80721de43a986db0f9a4a944038365106229c451d80392b0205742ea85a30ada21f409d815d0b46016c02c8199138221fc2b7891b23fe4ebc934835b267627d243ed241114a4e044e0456d8276057402d8059033200e4ac08951117a209c43e924111e6614c2b684d114d123ce0ae805b00b2066443fc035250121f601c9581006a4a042b7c56d0ade134421a8a4a90bf399411d8eae90a728fc23d8a4490931a7c35389c4908b1a9c66846bb8bbe251c44091be8c4b296c2d88a628907120c53844bb902a5f7a241c5ab14b511ee3ab96fc87730d841dc4433870a0aecbe743b984461aecaa9404587721abc1dc89f30d5610cc2418f39007a3c0c23d83b90d56450477c80451cde115c4dc8a55047617cc78786ef1e81120e01e8f0308f60ee435591411df2011473789f3083a1bd437695e51e1e3d04798823b0be6271a23dc6b10771011679289f3008a4c6424e8f39017e55540ae84890772010c0238263280a052c22684bb1ddd011601e8f0308f6446477c82871e1e09c41dc8685000a01040228d411a7e581c35794051cde08ec95f447b807a3c0c1438f0f07721a144f98d411a7e188c7a096070d5e1aac8a094051df239bc11d89c70be610ce79883f7883657921dcc03d1e0627cc6a08d3f0772030c06283f705220a5c04e869b24c21c0a1fbc3b9018a))) (q (q (ReplayFast.packedGroup 6 0x53144fa405988a6005400d801713a60b9c50a8813050a1ac471989ad053e410a00dc2e7002a285400b89d308a600dc01c8633035e281c00d8a0d10260a143588e33135a0a7cc38401b802a18cc0d78a0705ce285400b801900ba18d450581e52d51005622982e7002e016c02c805d00be006c197801513e22a8454f83190c1618cc0d792210c4a1fc44e889730d62440cad68695148d182e1738a9f0c1a2a4c30587cb035d183622982e715421d2c3f889791256531451741af806e00e430640158036017402d832f0d7600544ce8a8d1236005c00a89ed0c4a272c35887f112e6440cad68695148500563a5805d00be0c644cf85ef0d3e1fc44bd897912fe21b4450892b11921d3c31986630f1e25dcb2485f50f2a1c5c3b481af08220b643f286f9102a0ea41b289dd002a173c5314015802e016400a80a6902b048c0158815006a00ac73e80b9132e53aa40ac0b328ea00140038083276256a23f2c7f112fe232401a802b1d124bd49048365075250f4a3a8f1d007e265429890588e9f0c644cf87f112f224ac95a874f14f51f2e02e805f133a198a35dc4530d76267454746bb8036114c54e83190e8e017402d832f002e27bc35d8a452b5a22e44958453256a2a643a78633298a28b23a7c77f002e006402e81e51a851aee229801713de189451089cc8cfb0aecad6952d05ad189600b8037046e0a7c0d88e331f61006e01c95810ea61f54173801700b6016400c801b00ba017c0f2832508d60ffc312867d145e24ec910467d80ba114c4098779050a2974358863300ba005c00c81e500721f5433e8885134a497c512467d80ba005c00c81e5135e497c4dc462580ba005c00c81e508d600e43ea845305ce00dc4f889e913ae27ac4098fa9050a1ac44d5458f85ce005c4f886330c6a5aa44f5456f84423182229c59f23ea114a241c59f0fc511ee3a6937c88a71d644d3435985ce2a1a1a9c6a30d750b9e4f383770d8e0b9c1a9876506b10d4e4f3837705ce1b1c1a98359aec226248ac901086a7120c3b88a2d0eda1dc41738237002e1ab41a98815294a289a1a9c6ad08f61f2c1ac89e706ee0b9c10e82370d8e005c00a8019151a2a5c50686a30bd21b2c2c78353148608d4b3b919086b30b9c11b80171c66279c14f8377043a1b1c24187c5006e5e041ac876d08a61f2c23d86ad0ade2a3454b86a3105606c42f486cb0d76290c7d98fb5085e0cfc34d456f8d5a11ec11b80171c6600dc40a94a51f7206c45454453953a2a642b7846b2c5a074c440888b10e10d664f382e72f020ddc24197611312261444390df2c5a256c42983590ade2a721acc47b151a0d6422942e793ce120c31282e70cfa601c4e0467d939a2a74b5186b1053a554cbf88227141e621c52242e78c4a120c22989cd2d461ac414e82852aa61be437e82e7044e2912173c45313ce1b1c2418017003200dc02e83830cfa283c17381e5145a0c1c23587712cae2a6233ec9e704420e0c3638483057656b489288bb0ec61db48ac92771531114e356874f08a518964f386c7090618944e6867d044252b4516467d89063932312c36106be26b435689e7002e0ddc33e89cb102a52944e48625233519f64f3837706be26b43b297610c4b261486f895b06b226ca2c7c6ad0ec25fc4229c8150fc9113e1c1858e84871a942ef81b104864354227935d12f6221c45f8944889f113c22d989d0cf9090e3528927125e247c4a3888912f2090c229935c8907267431289c71326120c00b8039138a274c4d589e9136e43744bd886d12ee18cc41889e5231217dc4f089e32b024e4c4f6979b13d520c600b89ab13a643744bc892b002e00e441885930ea613ec4f68543218d27164c989df138a1fc44b990bf233e26ba4efc625138e277c51590dd12e642fc8cf8a2493bf087436384830f8a1fc44c0897b12e621b485f919f2d5a114486a89f4917f114412146259326005c4ce89a30c4a26ac4f489db0e925dcc4eb46259326120c4ce89a30d4a1b1c45f89c5147e087431248bf9326120c4d186a50e9222fcc2289b2917f1d242ef87610d4a22fc50c88310ee20e248668a36932700dc4ef876113260d3c87d499393be00e496d86b109061a9400b899313b628fc36383770e9257d43b88a189327120c352801724de0d6c01c92db002e554c4c9821b171a27a24efc9c713ce120c35287d712e6288451149c78e921d2c51549b7802e00e43b2876f13da56044f14483802e120c50f89f3138e277c4fd89b706ee2674529869f002e277c3638035006e57cc519822704d20a74ad38a1c938f271c50149e7802e279a501ca030d3e267a501ca030e9628ec9718a28947700d401c93910eca1dbc3b680e32b02006c02f83fb14ce28d6365925c943f120c00b8037007227cca1b8a1f13be294c4db83770e921a7c4c9834f26e628ca50fc037007227cc3e9803513820d6cbf896a32d4a5c54142458f84422e32241c4830ec200dc92c8a3b0d4e087c60e858e8c4b0e0c45a458f802e00d401c89df24de4e4445a86c513c1120e501899d002e1d2c24189e925e206c44bc88a116fa275a241c74b133a120cb368a5289071b1c01a8039272243744b990bf233e120cac0862530b9120e52790dd12e642fc353803500724e440718a1f22ea4b5c53185a30906163c98b4a2b933a281a305c6ab0c1528a600b80350072) (ReplayFast.packedGroup 6 0x298e10296be94bf01dc04b4a5d8e5e4cba310c6212231296e3e3980c94b3195c37f4a57886a596a52ac7790f71294e32b9354949f083c1924a4b86da45bc4c290df10461f6438890c2934f0d444d34a4786e643fa4c1c373233524d64c1893522e9275e1c489d6948b0bdc9e34015802a487a521c0152685166600a8598947f0054a224239802a08e251dc015299d181e00a8606946f0054a9247eb802a1faa519c0152a35071e00a81c6945f00549b44a2d802a4c42515c01529a128a600a9688845700541154a27802a46023aac0150ea913a600a84e8944b005475a4605802a1812511c0152431288600a9464943f0054a604a1d802a51ba50cc01525f9285600a92fa941f00548bf4a0d802a56f2505c01526c91e1600a8784940f00549424a03802a47724fdc015250d27d600a8e5e92a700544a949f3802a42da4f8c01521d927be00a90ea93db00548ea4441802a11024f5c01522f927a600a91a493cf00548bc49e5802a42d24f1c0152261278600a913493bf00548934029802a00a2036c01500d9275e0eb89d693b71b34b7449a7a6e2269a4aec7cd2f1921d600a8737059e0b341139368853708b43e8966f053601f4379895d0e7621d24ebc337126a5cba4e9c5df0e9a0ae44ab49d18ffe3c524e6c7390e5e1cd439397b69397005421492009393046c07d43d3807e0f4a1e4c2730791090e3e1824280b30aec02c433b8ede0cea13dc38104f5271e39e8ccc82e70e040b949c5806261fa30ac7450c2927063b597e8937b1f1cc2a49bb8e964c0a40fc03d103d267e3a4899e93731a7cb0a461d818218724dbc68d235d23be36088ee936716a48e649af86f64992243c117090d1aee06286ba8553101c1544037883e00da260c0c3098126b61c88cca93571aac58e49a78ec23242174c76105d1011601d8044934b1d1ca4b49a3881a438a40fc19b103d267e3e197c2933b1f1c9af49978eea58624cac6cf1659264e3c194ba931f1d8472049818e96513a4adc7c72d99251e3a3938c92770dccb25492f962e5712493c7272929006600a842d042a397a005c457001620ec0428005001e00621e9c0bb07a5246e7c983a1209d242641190df057651a43368332890b1adc3ae83d707da06fc280808f802a0f5c26f91a522fa023c24248bf8ede622a44dc4d90aaa1832445c6b32829222609381250f21221621884b5091d1a2e21383d70cc5097687989f709861abc21c86cf0bd617a439680032c7a0f04257939129b20974aaa828b1b421a2a43ac283301d138e00a90f313ee085426186cf087212bc27180c30842449c39287390e5a61442ad8d270a7511f687989f7042a130c35786cf08725c7c23e80c90782000c8cb973b0569214e0cd82ee909312b4253869a85db1d8417648318a464ce2417c7a50f36515a299c12d02160444299945680371abc51a846b0bd206e493a94c70036607c89e94d4905719449394815a4e202b405484cd00f61b4480d47e5802a584a3efc1f30076047420c889a8bf7057c07e427583f209d42fd47cb8762101c1e3474f805a02dc41746d3881e00cc05d812510591aee24e80a88d2b0c64077464f89b21df448446258b6216dc565460d8ea613f2305c0b32c3d163e4958c8b0ed60c34bf582fd0c661b4a229c77d0ea64d8a228c0150e6e48348dd43c5843e5c9a1acc2b9061a11ea197c32f1f2e0e7c7c6432f874a5e22175c0c528150b9e20883c4858b2b84559837f15710b0e09698030ec20c92142c94d0fbe1d84c0141b38ec2529a0d7c11d01f903ae4889103221d017e00a806d243208543db405d802a034488692190f6d016e355865727f100e600a9234806f149c9fd802507fd00d617a955e805700542ce876105d651c439e91dc80371abc36584c90c9e1bfa00cc03308ae103c9634017a4fe47bc8654015802a005c01b80390056006414289e8803300ac00b801913da006c3a485df13ae06bc4ed8359069a016c6e383950d62173c2e489ab13c643644f2401980361d2400b802b13ae017400c81e5035e276c2c7981112c65312015c02b035e00541978035136500ae00a802b006b017c1ac402b865e0d640d780170032017401589cb069a371c0f289af072a173c2e889b9137a24cc4dd402b806a0cbc4c7802a806b006c00a803700721a74a1b88488057006c3a1836904420cbc00a82d3006a00ac01b95ab2d6e25e44b9897f05ce24ac88188c905460a8419982b70e2e0b0c1629885060e0ea43c787910832049c8e8882f105a211c43a923901d606ccaa88e60865f06bc197836906de2862197c99d002e08dc719829f003606bc1978a3f2cea28641888a4300ba005c00c81e506b206bc1a688131b8e0e540c3928b1fc50cbe4ce821d053e006c35380170032017417395ab0fe22a340f28a250ade2692173c01512e625fc88188c906660e9c15b830731090a163559436835f268c00a405f8d62016c1ad97f080b7114c409828480b31d2cbe6401b88a62a0200ac05908a6005450787c3002e274c1738a150072006c50687d510261934503828514161d2435786b10dde1b0c4fd89ad043a0a7cb56898108a240d200dc01508a6283c02f801508a6283c3a1801b00b656aa02fc69f1455016e4bc892b00b5016600a8453141e06bc503805930ae258a02cc453002a283c02c8a0d035e281c3a4801b00b7)) (q (ReplayFast.packedGroup 6 0x2b52452c7291149388e2c38ade93cf03944f3461fab86040c76e426f817600ec08c826f0c3d387e05c914a9ae702fc03a8d7323b106960d280289c3713642804de58076379270cced502c63c3a702c15f02ca059c7b44e019e36058c76b4dfd81ae452a2c6c84b118216326fcc20103f207fc6978fc09b37047c6cd4df582363aa26f3cd2f1bcd313662681cf1bd317b439f4d2f83de539c6974de783f6080c7db4de5807e00f47804de3840e01b26e7cf0908ae3c2a6e6cf8302be3c426e5c60501c936fe017953e9b6f048408f81171dcd36d620783c69b670be40a44db19ed6015c7b34daf8e9260526d1d12f261a0e525d8c16d176116262b285889b37049408c8ea09b3302fc0364d9785ea4f1a6cad0171f060e8481943fd884e0ed41fb864907f9364e09a94829aff0a747df422f845e4a326bcc40921492b8e20d806c92db1d844b68ae328ad2d4e01782010172047c5a940ff81aa03fa1fdd26d07f635d61dd85009ae75bcc0554d718c0a00a40ce93bc8bfb17cc11d8b4080af00fc02b410d8bfa0432369c8430da5357e09580c12c11355635797069a9b1eb46a04c35986a2f7a6a5d6270ac1351e4aa93c50205350620f85271a7f04bc2b044d3881e134a69ec7ff102d34ee3408691090134e601f803d1ef134be6978d39040207cc7f64d399a5e3f640fb90149a5f07d410181ff1fc134ae7f781f3202d34a6a1187ca9a3f0a1c10381e49a334d1c01449c7859e271a687c7830a790c5618a82ff023a1e42682c17d2791020ec1980829a0704844194945900a0604403400b881e002a1e6c3cd005119ee0eb85b307c219ea48bc6a7043a1f0c21b86c91a06251448b897b24221c3c9ad4d038e321c34a5f4cff89a24a4c65943cf843e1a9c1e7833299f704ec488910326564312303c8130c0d05ee09d817a8fcb04c406787e488a31cec2284cf9843e0aec86e897322060ccc4bc88a112f6221c23d839f237d311e3538c46992f13642a984fe8cf71b248f08c97115a19ec2484c29882a30a267bc7290e7a13e2123c24704b2569267ac419024e53aa301c6032266566a679c0c102fe561c254966a99d7032c211961a99c3031466ac1350fc90a260ce8289084e180c8a0824513d65752668c50f01aa5762666c7c32f2d22fe15d874b117d0b4600f82d0999706940f44cb1960603e45954b77a5122ddc1ff4cab96f6169c5c24c098ee21db43b78c089923062c05285d298c30aec6304c7b818601b2638cc1315c2326c2d48cae91570afc3b888ab26750b4600e82d098c30ae45f54c53841601b2626c1a1039d30d65e785a7178d304e609975515a9304e2d79798870b0b141c28c12984b11ec92990d498470a1c7fb4c1d8efa6082609cc131841305e0b88ee298270df46254ba783a62e363b882fc970748bc63d4b77804a009c16844e3852649c434d425d89c60974b984b738e965d3a5b3c63316af1d94c164b4b888e11240144b45a83a4eba596c0af015a007c03181e4963b3d0ca5b9064962f1724a164afb85760cca2ccc4470b312be610094ea95c70f040014a8f951e4cba565c06106492ab61b882b90f8e134407c895711524e92550d0c7262a4eba54fc1cb05d12a7616783468c331b0c30c4a8b861a1dac3c8499f86e61dc415f893b288607764b987da8023184c321893d11b221dc1f2801103b9262e108821705d913be2cf898b09de333a279c30705d913be2c2859f0b3a133c27785931976262c4cf84f3151631946258cc30d4a177c3a48a9d12f2256415f8c209517319462586a5153a25cc8818a8b17be4b6c5a4925118412a2e3a582bb2ee2436a279c98b0b2632bc2ce8c651432167c66786a518422a2c4cf84ef0e7a161454e897912e622846458911196661246438ae125622854959916b17be2d241b2874b05720c24050847b24622df44f48cc303a606ac2794a9d8fb6333a545c98b15152a6620883c69517136464d499f9316136464d87771842262e54c898b1516164c27784d9099e16740718585133e2f1c603874b0ee20dcc5a5499f8ede1f5454e8749133e6204be58c1095332a6426c8a8b01c62a5c4c584ef099e16742c985850faa2a743a4930512e642fcbb08a9f168a304254fd6631372618c2d394ed170a5a6c56a4a9d994e317460c8b9322e261aa54cca8b01c6262c27784d9180e2a643ea8c92953313644dc8a8f18712a5e3b8876f180d262e2cf859d0b261364267873d13152a3e1a88a149317161464c8cad18c61dbc5498435151e209c4c5965b0fe61b1c1b28b8f273e2fb2546c64721ed2a2e2c9859f15161674267873d09b232645498585151a26148c18a8e9527169c6564a8f995a48ac6314a8d8eca32b42d3926b0fe61b1c1b28b8f273e312406e8c1e9517164c26c8a8b191a1d9439e859d0b2616145479761170a2a349cf8365071a54143f94a8f8e862614411929918b12a362c98c3f01ba3042545c7430eca136439e84cf0b3a16149838afb0b5e2b3462b929912e642fc5458c392cc25d845bd4a8b81ba301a3abd7d909f9183e2aa80e289e713cc0d48687067e183c3ab836289e708942794a878696514439d82cf145d2a06339866f297129f60ce84e894f7060490245fb81b614342fd4a7987064f0a53bc41d093a407a53ac71d066929c62a1851294d7371c0714a6986d2462a533d5572e3d) (ReplayFast.packedGroup 6 0x17e20d4c231059a06a2898d05122623caa7b8c73d1ee117e639d85f8a27324ec184941aa2630bdc7fe4f958d0a1a3437f4f4b8e621eda7a4c4411be93bbe2c891309aeb60dc8838d749dd33d240b68ee88f533bbc3d48f949da741341d2902482e33bac7a581711da544d60fa81ff1fc500460fb8010a11b1d84bdb4d3b80060f0469d4ab586320c2455a4f71943245aa50fca1f0b011bd61fb81c515c5196e10781c88cb3196c32c806c81cb51441a1823301ca00a2374d2710dea1ba456b4f3d8d0a1a343814eef8f523bba76fd08d1e7a05ac7b8459589861b3c2ca95129c931aec0108f348f5339247028edf02d23b6a3cfc7a90f3e1cfa7c7c6870d1e1c0a775c16d02de3baa68ccf8f1a323e1265fccbf205139260b0815f1e5511163e784431c9211124e4c2f5139144cea818c9b15c216cc6434f9d8d3e5c3a7bdcc3118ca03745f94385870a5d2462544678d3e1d242334f4d823a04a47734f19824a046478c4eef9e9a05ac777472b9ef63e72391c7230e561eea898d7b12c1d44be34394daa13f103484f4eed82363bb2674c6a719d1449e3a2878ea243524ca898702a1771ab485d511f89b613f2888c2bb2e55443e3a992e4a21b06fc02d50fb8d7e334e3538cd2879f437c41183ce99db0c8c67650f1ada20ba2876c7270e5e1ed2875ca430f69132626584c900d9433637290cca1c7136c74c857ca1b308048e850d789b61832866c6f10196297a862c749266d430e3588227150f1f445434ef19de23122860cec720a20b547e650b7818a4d3a7ecc6e51fb111163588444a16b58bc9d750ab8d0a1a3438250a580060f046cf8dbd2bde542cac1509d8d9e2b5c4fb509b987e0c146084dcb9b960f32849cc4b20c70c14610501f9986310c06e8c18a0370ddc8609760a02b5ce461f501385aa08ec579500197fe16ac6084c69aa3e31a265ac6890d0232d437f4ff58eca0db415d97e1218d205606288149dc33b846184fed8d9a59627f0c13523b53f66378869a9faf0fdcb9491509f831abcbe98a0286731a9c19c4fb7885a10a43814339843e0ce2740c0b901663a02723c20103fe418a71ec4292041357621684290e0d33f60018413080e38f244ac00319fa35ec6908d5d1c8e115c44a4fb586d6242446298989f670c4418c8b9e9f630c445f54ded9ba20e946f64fa9859e0d045174fa58d9a5c92194c43506513e8e15682af00d93e6e15882b300d9291e3b88a469f2f0dcc8cf919b17153e2e3679699095d3dfe32b92229ef3221cb164f778f8a1db495e91e69ee727dc3d68f6b8d5e5d427a8d1031e9f0da4bed4ced864201b24b8d1850fb225cc48890bf12e133a634f8b4099cf33b46718cdf19ce214c6744f41a4760a0a771c5931dc50a362a985572bb90a06140828d0d3539ae06e8b6487630ec420383e69b9f373c7354f39a2820d6c1784f319fae0b547684f1389c243c2785c49f093a56ea43ac73b10e9002e05b800a946716745194ee5a6663b920bdc37f02f53c263e396ec9e0b16b49b745fb824e17ea312c5ab0c493c0e0f893d482e716b40b94e9780f63a5a07fc11701fd1d6e356875a8c0708443014f0183e24ffa510c6cf2ff526b62e489ac8003047400047df80621f7a02ec42900b91ade35b8a2094071cf450144338e9610ca77cc74b270d25261b78948945b1e0c5164ef7a0663d640b790409cef3ddc11d8e769cdb3bdc7364ef389c217042be4ef1860a307a1b0c3612809379e3c097009b2b17343c0970b030656ea197c32f1b2934be6978de69d3702ec8a54e998bae5f8c2ed487fab9e0ed443f445588aa42ac74d845721393a5e14891389c6b38d4809905107463e2a5c9cc931726330a719d60d02a9192e1fb864b220d116e2f585e90d221a24c1c445588b63a5c22a8e9888b7116422d909a838b07147194ee5a90a07b416482e89dc72d2cb074ee1987e161c62441a5ab8e0fd40d24e7399862d246108cc91f522f7a734ce731cd205b473c4edd9dba3d44779816d1f4d3b7676e815f02c63d0a042c0b301092aee0e78aba9c87138c9474e2b9c56390a0adc47102b53b7677181671ee937e66fc8ee49d6b18149de4eaf971e2e142c38b748cf70e1c33d4ea9887a4cd2750c15702aa02541b14e9f83ea3fd273ec30928c13996145910a9cc300740544cc5894e331272fd1d902a9394ec38904280bf030c02f4dcd9b9a3d6232ac65500d9393e91d85829c9b40947bf81671e0934661cf8f7e879b27ac1e68df4868b0d1454e8d1893cf1cec39c89e69c9308944f24e458c0a44fa721cef11f4a05b47a74e1985920bb26fcce1902ce057c7ab425984b249ea6f3cde71bf23ec40fe90149c8301aca194e3f9f3235ac6818d089997081c66544e789b6139c94f97ee9c73092412d869a9b6f1a04349826a9b37366c6db44018e962f6a12fc41f0801092e125825e980310941ec4795861230023c9c7930e161e5271bc07d015d38d671a839f074a3e5271ad02f07423e02719c75d28950986789904505f23f92126c261049938c634296c69c5f0fdc2804df5805227a41df41cda9ca1d740e6425782aa095c0ab4d37823e34da6f4d4e5280237a26dbcdb71bea3a7a6f3cdf91bcd38b60178031005a3982715ce2b02be058c7a04e2b9dc2059c7b94e29a7ca5ee45a04e27aa62038a40fc5f30762207a711cabd1c46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc1e086930bce17b46a98f391baa2c4462880630b3a4d3c6c881cf05a64ac468b8e571af6374471d8b531a41364606f86910e72160c67e8003078217b42f583551b22345e63880a1014a279c014818301a6496c71f98011a2d36466f68d7a98a3000c1e0872d0e721ccc2f385ed0e4a31446f44d5397ce1f8407686910e721b4c2c181510f5a1554269800307821a4c39d85e70d020bb41348e2906c645ac6f68b8318e2028493046d397ce03b422d855510261b4a5f3c4d329f51b4e71e849f0b2e174a22dc4d30e5a1c9436987b71026134c5f3872d0e4a1b4c3db80ed0aaa1f84348873901be05446a98d910b06116c5c188949b23164c0c485d69aa71cec44b82ed0d2645ac1b182372cce0aac92d8d171b5636446a988531bc12f9e3698be69ac3000c1e080d71a6e38fa692c11f024a3442369c4d301da1eb436986890d02225c38246d389a603b43d692750bd217ac2aa983704e6000c6c08e4b1b3e34946b08df303f61b4cace527589a603b43d694faa26b1a4c340826900060f042f3913489a703b43d9926f026a1ec439685e90bd61c9426995df0aaa60dc4658cfd02a2017493a52778e9a4a52939d2731b0149d66ce800307821a4c2f386811ad209a471492739a4a34dc6b044d381da1ecc93787b10bd217ac2aa983711960544aef8d9d000600cc6c08e4b1a4a3584680811f09a509ce1398b108bfb17f46e2526f80060f0439687390e66179c392820f05c637a22fec0030bce33c46c685fd1c2135a60068d69016a3392935c5d50722174a6acc0032a9e558c6ac4dc180060f0434085ed041e4d826d4cd9f03e236f24e2cd9f138a36f26c4cd8d138a36a26c3cdc11b0e07e46c452698bce17b4a8e835b12854996aae9564a4c3060c4f34dc19b0e3702696c03d007634b2129c2532951497e6ae85609c6f129c0508e36a26b542c6eb8b409e271a243408f129e8f1a24340870131261c1256bc6cd15ad212636686af1e8e4c044244f47894e1b3c24f8ad795ae1c1270cd17901c51b8e3719840846b61d470c823490571a1c0d1882a9e27148c92f4ee793d213f271bc4a91be934ae89a8d2a956b176478985da955f5c8c58148498d36212471b4aa9956a2aa41888aae9daf1aaca6d41659dae05ac0b28f469daf3b9c0b08ed6a4bf3edc69f4f898d9e1a6c24a87049e9b1f448be86f30d3508a600f801d045228ba12cc6e704b13c6623b95089af3105c20a8d789ddb3d3478c8eed1f1148b621c909ca41b1b3436785d89f671c849064f3d8eca4f843c848ab86fe22aa77ec4530c9a1df426c95810aaa5a82179c9bd1175098617982611e3e0bdc7f84e9f87ae1d7427f482b905607925e1c687245920ae41581ec96d31ec47f042f584063a7a179c26105ea0bcc77e41e78c46079a237c46f076d2d6e5bc8b850b562e42240c65923bd115e22b8cda84c71abc79e8480849f093c131869a8a6f2d6c18c8b68800300ec00041d983b214da292c10706491476292851c8f2b2f0c7d98794a46f07b40f5801f00c602aa7a6c1271e99156e05582352b4915662ad855900d919561b98771246e608a329c6530ca949760718bdf174a03745d7525b86da5d0a8aac20922a9496620a94eaa4af0e441a65253a0fa143c7924bc997420c445e44bc39f662f0a565c0631595493e0959458a4830c2418c8c0aa1eb195c87a52258eea1b0c920433785720c2419b425180b60944af64a3b8b8e110c65c86cf0e7228ec34d518d8eca0c6415d836d2946506a791c25f24490d5e1c894bd0e620d5a545c74715151f163e286c7043a463252cc6ab14b1100e28585111e450eee1dd8402a49314fc37f52458622491260ac3772e9a455c4384a5b8bc21b0c52d4bd3982a2e8c1888bd2a48b0dbc1d352438bc20ae40eb830906de505a5b1c37706e62d8a920c1d706de0ae41849652a47b1d0c3a58bc8a46b1d0cbb652298ea61eea912d20f0805488e1b786c326a54886353921f853e087411f44918d820f842484c158632305290dc94f276a4e9c5904c1597a60c2460a4f77964203745804c2f8bc23dda5f6cbed185d48263b09208a4331b541f786532da5485ea2c920d8e5e13fa0dfc367037d1e363a1878ca41333b43dc4509825a51620dfc7430a11023e1f692e9037e023a900c7652e9947f645d8f4e8a130afc2849812a0e747bc9d34f21a0ea41cc2868f20a3e3440c1b496d72f65023e35e808ea213177c6664509a212604428488a91381479ebd79250a3cb1d1ca4d4f338a1a142c79951e3a722441c51051cb8eba43da2c7c2b90b1d1ad635a91ca866f1ddc0eb836f23fa0cda8f0c4cf09f947760d583ed194d476e36a9678a37f46fc2b951d5904e25f49d35163886e458c6594be38e96203a5a5cbe307ba0e345a5973aa39b0c2472a4b4b85f62d2a8e5c3d70eba536a3f7c7ef30c5470e83f8f270a1a420a8dfc7c92ff946ee3a180e2a35f06ac19547bf857e1efc5c651a5904646428d0c1d32fcd46463f887d70d4e2d028c7c2bf174944be1e8912e999b1d2c666518b8e961d245eb518797d60dbc5b7479385fa074cb5486330f2546166638b8f23030c444d7517f893e062a8bec22d2fa145e6ab59092a2cf0c2415c836f2d01454ec4b8978a2874c1466151418fe2330a89ec7f1188501661b48058a277246c8374ed39da63e422fcc7390e5a) (q (ReplayFast.packedGroup 6 0x1a4c340801304d6000c39d85e70bda250c9de80330dee50ec2c1403380161cec3498681002609ac2f685e712864ef402e8f47063d004e0a680028017053c001c0df000602246808e150016225c006c6fd1a760ba2005c08900ba084cb1f80ec80070224680800307821cec2f394e900260bb400587e12a1657bc5eb400b811253a439d801305da073c06f8d0100ba000c1e085e90bda0d8c46e925504e6077c37e885501da002c1e18ce4801709cc39d82ed00ba0034692800b10de03bc7138d108017003400180331a5a337c8e8800b108e187c68e41df800600cc6c08e5d1b7a42940068d250826447413c4013839e0224a7480131a02084c2fc95df1b3a077c3f0835f313d077e3968689101a017400188171b0239746de800d082600f493941cf811253a406f8003046e073c68081df0dfa599c6c08e5d2bde003469284131389077e04480df29d2073c680823700ba000c01983c110aa0aacb338ac719ce1b4c1e1800d1a4a2d4a0e7c08900ba0d6c5f340df81be073c04485e70bda4f6c0a88d0100ba000c1e0885503be552439d93bd0bce35bc6c68d151aa2116c6ee800d03f6282469b41df811205442f385ed27b6345a06fc73b0112179c2f693db02a234049de805d0d2617a411b826d13ce03b44378cfd12323f8406f8d451a1235946b588531acd037eaa4800d1a4a3622044c6930d02022406f81df04d609a62f585fc83bf037ca7780df01121a2434081df0bd6083c045809113ce03b47db803883bf1a4c34080df04ce1a240448703039f11dca0240df81be09a426981511ad21a0434480890e0601742f385ed1e7231440e78dd500d6018c16980ed0b3a390426685050912077c67e8b1104ee34942f94277800600cc67e8b11104236fc46c82a91a35037e06f87e100ba205c13484d302a235a400986810d120224381800307821cb439d85e70bd217b471482ed1b0e34941b1937b03da09dc0ef80ef800600cc67e8b11105a210c9fa952b01dd09a626981511ad21ce4340868901121c0c02e800307821cb434987330bce1c9411b835b04d237a417890bd1a5e01ac076859d1c821334282848903be33f45888cdf0a8217ce6a28d611a11150600180331a4a1f04410883b11b255441548d5689a7054434086890112004c06f87e10e060174396926f102e5df465a82d309a6060caef8dd50d261a0413480030782179c7148d692572034c0ef8cfd1196337cc008d071a1a348c6858d1b00e2207a269c6810d120224009870300ba1cb439c81df0a8203b421492b6811301742f385e901120844331842d01d9022604494ef0e764ef402e952e8113017406f86f70bd2004c00183c10d261cec34087250fc20544934826901da2254216943930a20bb41058e4101125ee4ba997ab02c6017440b83631f4a2aa2044cd870006339c1e18d25001602221e1c0031aee34246b581210015037e70a80df02a217cca7d40df81be017439d98932856262c1088151063f1a4c34082692bde375c57b40df8d121a043824013802633c407640138026053c0a6831f02fe2d3444b8d3b019a066426986f905d1004e2cf80df0026017418f8ce31a6a34f41e142e980ba000c1e0873b0bce0ba422d982718d23772671c6f91c29037e18f80df1a6a084c6714d1780ba1cec9de8be79fc203b206fc05d3136624402e800307821ce49a495388027167c18f80df29d20544680873b05da017400183c110aa34d45f382372cce09cc0768013030a20c2009c6d3000600cc0098d9b16a73ebc5a94d0180ba626c07640df82a20c7c10980df1a6a338ec5380ec99bf33946718cdf001a34da06fd5df29d20174c4d86f924ca037a65ac05d064d2d3e068842914450c7e2cf80ed2c4a03b402e8cb51a023c4c18f85eb1b6e022c4f345eb8e76179c2f685eb039d0c7e07686810d1234043818fb7169e32d434982670bfa3c64a77805d026a0c7c2b04b4f969e340665a80ed00ba179c2f4842d2b9a53ba65accb501da1a24340870319e3167471e4cb580ba03b434485e70d0217a421698512b9a08440a8859d1c7a1c14349873b0d0209a41768be780ba1a4c39d8d3d2eb52d4e6ac8ce68da700f40048da51b0a34341778d488bf3084c9eb45f3a4de44d22f5cdc1227d134e02e80691969037e0018e4b1a0236a4005405d810e037c2f9872d0e4a17e409984d30dfa0172269c5eb01be134c2f6873b227e179c0a69567039e17e436987ad0bf91b4e2698e148bf317acb8c85f28bd7134c2f580ec8be7021c26980df01da04cc39686890e761c942f986d3227e225caa4920502fa05fc2fc880d1c1a155461a46d381be1a462ae89528be7037c0a685eb0bda1a4c340826b0bce1cec89f81cf0b0517ae3d88e148b071cec89f95671a76000c1e08dc51a2a3634678982720263772269c087029e037a22dc0031b1a17cc708427384e6080c0fb8da484e737bc0fa8dba81bf134c22d86fd01da116c3d6800307823fa42c184d301be56042ae855f0bd217acc1b8273112e55247d18d6f1a2a2b1c0068d251b7d0f0e1e18d6e8b07134c2f385ed01be1cec2c193bd27b6054a2c1c4d301da04d449c44d381da116c06f87b129dd116e70a80df810e1cb439284d308b6037c37d86fd0f6d037e5f3881301be1a4439c86d30b0605446b485e90bd603b422d8555306e2f9c3d68cfd09a6) (ReplayFast.packedGroup 6 0x3260648252982b15549014b5395fe537c3dd4b238e521b8c3da4afb90ca152402781928a07140c2be40fb81b60be407d46178d86075c30b478985fe1e2428a4ac9936e584255ac73b229129d615587cd0ef2204c63e834d0d9a138c38249c59a4e271213dc1bf04f50c76444831d075129a698a982c847f1a9c97895f7047d255e95c96d091471cec08948918b662de2445d62d114611ea3a8c39d219d1a4e3b989568c934a7c2cb8ab48c5f440c09d836b14ea33ea2e6c22114d21c34388895b23f9170e15b86950fa231848c78bae8ad71d443be86490c5e147c3da430587ae16749684083860a17342e185cf0b4630846578083199e038c2cf889a81070afc1b38c87086e038c26c860f0d261d4c5ef874b0612222cb59925115f604fc336946912f625e44b988e91142322c48882d90c1a56049e98585078231942b58ac908ca1c5425a808305fd222e3a588b923fe22844bf8b7d0356016c3068cc30b0a4c12349cc8709b210dc3b0932f27a6161463286a5111622f48ff882712fe1a4c2b5488b8ec213649e99349057e0d9c3be925106663d3c5a4821b17220d6c0e382ab2f3a1b441fb809119d6234c29e81071485123e3e48890860b173c831888b0b9e170c2e683050eb205743b29817091e2efc2cf896986da066a247d8170a0a168c06e8787066249746088e19086e4b5c4c3892b131223b436287650632463424789689643191c6a194dd0655222e2e78331212603742e68bff01ba13642e185cf0b460cc496b8c1f182245c47bd859d0d72619480f43058b9e0cc43a18ef10e8e1e1c2e685c30b9e0cc492e87450662407c385870f0f0e0c1484d90931c322ffc87f8585111525a679e8c150f1d123e05d848e87172c8c5908b01037e2c1a0dac4e10b3245da0cdcff50a860aec3a391e12e8d03de1c587710e960ae4184886312d24bc43f887d70cca45bc32a8987131a03dc4508c8b11922df416c8fe721fa07e40cd81b527be56a24b4c38b0ee225e44b9897f191642fc46493a5271e059c87e486386121d2cad383a70cca52bc462427d82260384662427b844247ac88188c3117224ac64582bf06d249143a19813298a069415182a1240d05d69808b53015d05ce2d684370d9247a41108381027609ec0b988bb117a43a405c915911da218c26b827d1e0a4cf40ba81f3081204644b44ce38efa1d4c26c869492af0f842f087c909a2255c475936e99bf5da44e04ac189a216a467d48b78e964f0486e43ffadfe585c1ff47a9827622da312c11d01aa4fca2ffc50f0a1a415a0b8c42d1f2a4a6a0b4c7a902d205c2008c3e1002115062ff85410bfe18942d385af158133463b0954685030a043824cc5a96e44fa35bc6b10d6d32d62ef874d01d931b62209869005131a61b8831105720b645b580f72b1d31462d79866982b10646c74be7861226ea5e4c1df25652dae3b593a2940f1df450389a696a701f434d4b119eee2c1a201cf210806494a57cc4d92ded2b5e8be881e8a8318942a04299a5220a642714ac78276444a001c00315ad08a600182288dc3000c37046e380061b8a561c00324592126001884884b3000c12c4ab780063d32556c0031f111476001851c8ab7000c2ad424f8006093a540c003249d1426001850894bf000c90b4445800611123cfc0030f3d1ba600186e89477000c8464a2f8006427250fc0031c7128260018fd89407000ca6b49ef800643324f3c0031f510a060018280938b000caf1499d8006390a4ccc003198926560019458849b000c126424b8006092a086c0030219262e0018da2845f000c11744e38006138a123c003048d0a26001828892eb000c52f42c380060b0a142c003050914ce0018532905f000c41742458006091240ac00310292576001895c92bf000cc0149438006603a48cc003228923760018a2e9197000c8cb489780065cea44ac003225921d6001912a90df000cb03485580064fba429c00327e120ee001901c905b000c4ca4077800601da415c0032b6d0a0e00182829043000cad242e580060b9240fc00329a91f0600194e28e7f000c9ca473b8006515a39cc00328bd1cce001940c8e5b000ca09472580064a3a37fc00312bd1b4e00189ee8a37000c28d46b7800644da34dc0030d351a56001873e8d271c3c3ee468986ee5cda340c76103822662338c99d0fb9198e20b81f729d5187e343868f0dfd17f60898111003a018405445f98db22774bae91070d3260ea2f9c3d1039517b66158e612571022638e80888bd7267cc2c45e9aec2608c5b545e78f1e2be43c845958d561c0a2c1d69312f5150663685b51585134e3a58749177111be3b4831101f24b7c18141dd86e22702075c0eb03b906f66b881bc88b7442c00180c31e810f0e1b68ab6863f0c44071431580060b1ca6b91b684d33ba40b181671db105c63d4826902e2381476d416982d205c2174d24117910a6e3638c1484f3287c4ba42778b2a1c1a019c59d006509cec0f882a84db1f4451d426982c63baa0efc6b110e9073e03c846e834b1dac18a40ef8da20a6a076c7771559037e3388a8081131dccb324087823e1a5202ec5970d6d00ce1658a0280271cc40d240118b4a33fa006c40b19a1002e20680108007021c0058003002600cc0a7805d112e003470a405d80ba39444a940339a02002e00586930d02004c13582690016))) (q (ReplayFast.packedGroup 6 0x3a0c938940f23b217fc07e8157049e127481a8ebb280a40e422695a281fb11dc158406b93be37f475d403590ae21344878afa802b3d64102903b01fa3e0c0358e83006a48e400a903d03023c44305844d14ee40e4287854c80d701ac102903a80d701ac2828015207a0604788850d2082143c81c9575206a00d44688a771e6a11341d782e680d701ac42b890f002a40f407e8f8303023c4408c815d1eb230a481d85ff206a10442a4406b83023c440ae811a806b0604788815d109e046c427806b20660604788812505f23f8c01a8867002a40f407e8f83023205746ec850d0a1e410481c84a926320a4414b8217142640ea10bc72d14ed049607e8f8303023c440ae81251eb101ae00a903d03023c4407e8f8303123d642fd9040806b03f47c18e830166219c0c08f110232356a00ac1811e2201ac0ae8dd9040a40ec00a81351d76405c10b80352abe40cc17b8fe3052a09bc4aa818920721444820426f818a29dc24e86af07bd085e75d80fd1f06213c42195c31eb108160c08f111d76035407e8f83017605748a5418183023aea0f3c50b1b1d060607e8f83030202ec059903b1d0617fc0f3902902a213ea0f3c0fd1f0601ac0978a328303060407e8f83023e356a0c0c0fd1f063d642f88866825304b4b024125823212f207ec0fd04ed041621081e70c4614ba07ecd5f1e2201ac0ae80fd207a04cc0608015047201b481d9039084a144481a810511c6215c08dc9551d7503f67ac8d5f1e2214340ae80db035e0814427406b9eb203f4092811b042e05740948f11060e019c031806b1d76352c2ce87530aaa21fc6ba865323e504a609280fd0236019c0358dd90a4e35042ce875310fe265207ec217060e03f467e8f1081fb40f4102821701fa3e0c06d815d109e17ec4e48ce481fb036c094815d040a213c07e89c90a1a0602102c843283e3aea0c0c1812065049610b815d040a3e0c092826f1d0602cc0c988671086570c75d426f84de085c102886a84df085c1028f83024a046c035815d208209bc78883d3207e159428184b3280a060c05290cf206657a4b9a44b394de29cc62c81ef00d6542463b903b096a12cc4674503af0e140a137c2051f06046c0f7806700c6057453b9405207602ec647826f0a0a325c81a4205842e05746af8ce71e2205fc0be90331392213c42d88d519ce21445c3411b840a3e0c08d88d59d06052c814411b842e40e41028f831eb2357c788811b198a41045d888d5207d2ec60388bb0998b08140bf8f8291ab08146628f8283030604820420583de085c81c8f59040a3a0c46a80b3007e33fc82182111f723404059802d024a4744423959d1d7533fe10b818d060e07bc206832f030633fa46ad03f040a3a0c7ac8071042e049481c88d51e222ec41d08ce5a082062481948d5842e06341838ce4840b063410b8307040a339478843d3831a0c1c0a88fbe840b085c7ac903902ba04940f78ebb005e570c0a4884705ee23541e98fe32076082c10285ff1ca61f2c81a4d018816101c81e84f1206933f66af8ce583060cba435c30703120cba428cf5900e2339213bc17f2081085e80b88511f06340481d80bb042e33f413b820f1f7200c4031806b00ce278c7f1803d03de05744a191d110d6284a680d017042e33f40358d012a12602436893189a03405c67e89f70d9e5444a0245ff99d61b3c2ff4277a086105c209840d207640d481c8ceb076a09da67ed01710a23e0c74180b3041e3ee4018806300d6019c4f18fe3007a085c82181ef02ba33ec81e8cfd082640d4278815499fb05740f7901700c601ac03389e31fc600f41078fb9006221447c18e83016633f44674cff9e2215b475d4cfd92863e0a67dc12710bb1064467485199ce357c788806300d6019c4f18fe302ba3d64814814b029e3aec741903f022e01c40bf90410aca050c0be885d2066214407d4cf1893e2052673cd5f1e22035475d4ce59eb2410477b856502852e1e814814f207d2d8e5b18b8698a710ac6294cbf830632fa662c14f2051325e32586f48973116425c96e701d12c8e24c926c948b3c442868624946702ec00a903a93bf06344ef8dcc8a3f12a428f926c93bf277c7ac8a45146614c481c85051d7640f42059590950f108c40a4087a3a2211c0438c66946705740898a4502ba00740698f5902c240cc5198b23093e12a481d9039007e2a1ca5b81111d7640f403080a7052a34acadf4a87a07a105475d80d3150d2c8e75d80d3003a291481e815d01520184062903b082a0444543c5052b1d29160ae883113bd28ce05880bb0152127c81d49dfa082058c7ac4943823e3aea2ffc4971bb2032c23a84230796093c81443cb92ea1aaca1f42b1aaae49c44379404839f1ac411441cd842e277a0cac7bd215e038a083c6b1020e0aac3e88942826f17fc82e410794660d54a288ee3219e0ac43588227150e4acc3e896f5039a04dc7cd8a3f020e13c412b413786aa514451983cb07aa00a40458c9c820f1cc40ca8153039e287c3738b23064e04dc08381871706389c83241cdadea0574867835528a245345198ee325661ca43588227150e2854c0384ff039a0654acf8152839b0ac47cd8939192e10b42ae810f0ba62e0c0e68817201a3d0c8328f31148a3b4230bc35528a2185a61dc069240928ce16792b28c2f089c1aa8095146630ea129c7750c2d) (q (ReplayFast.packedGroup 6 0x17e42f7839306ca120c22e85d11b8e12f43c085fb2c4649fc5a091ff2eae25fc90d85850b7e158c2c38b1a8bf70afc5768743302660442a188a909b2337a2fcc5ef0726120c22e85d1097a1a9c14f8b6f24a247fc4bf95ab14d517c64bc897f125623249b594c5063a21741d445ef8726120c2f7829f171d17be2418b468bb350140be81528ac72c3459c91811675120e40885d129e21c8435684828a9b10e436c87cd21e6202c4fb9279042a4f5c50f91e2897b60ac25e452f94d256b225ecc1f0fa612f40528b648a0702e420c96e2897b117425e84b30e8630645f5836904421d7413881470cba30445f986a5113e57cc0a1897b174a0adc52d96af18362abc5818647235e08fa25ec4b304e211743a4869f17d60da4af995ab02862e944bc82b70e2e24ac2818c1b0efe12f43198d43290a0bb49de830706b62abcb3a44bd897a449a281c635256a12f6183898e8967174453544818ec2181434a4465983613442f08ccc88bb11742c286d92e4a0e442e896f508ca0554a0284c30bf23552232d4bd072211742c2872f0e42174436c981d2e4a4c4a22ec39108ca11742e886d92df652f439896ff2dea5a0cbae821b171e307c6638b4717ba0a7c9124465a97a1cc41c896ff0db25c942e8843909862884357910730e60d1a22ed4bd0e5e1cc439085d10db20e44c0e972508ba0d1c0a787572842509a22ec3910ba25bec25984bd297a1d8c39787210db26074b7f9725135a5bd40c580f10136486c4bd897911d24564645892b01c6389c3a1879108ca150c24084ff09620f0422e850315ee488c5ec445d982211745f9450386de4e8a25ec5d107221b64c0e96ff2e4a26b4b7a921b12f21f0c0718b7b16ba2e2c5c28b650e86223a259d4bd0e625982240c6d92eba1a64af48f8f0bf261b46a684fe88cb1b64c0e95e90f9a5a5437e82b50bf2390452f44459c8258fa114c6b10f9e08a422244638886171c4f2432582620c921efd67d27550f4e2ce971084bf097ca1487b486c31aac7bf435fb092161c8ea42c5917626249ec42b19f1a3d840b19064852f167c8e991950732474c8ca90bb09761d649c4835f052e148c35687e30a0a549c1628aa905610a5e8ca91d3073242ec3ac938906be148429186ad0fc60a5c90691950bb20d845b493f71e161c0a1b0d3892c1a42ec25d938906be148c2828e2702ca0ac2173c0c703310ac675e8f151eba351c0af960d1f0d0a5e26c859123ae469c777960d06c20552148c76512d109de792815f1f21085e3c0873a840b2ad4294933883371d940cd4143b1061f5a083c14323ea050c2cf8759020e5e2c570410782861d642cf80e3020e2ae41b687650b160d7c0cd8aaa8287041c55c814315c2085c5538adf040a113a10bc14315c22b7c0838ab9042e2b644dc8ab2842f2b7c10b8abd0d4a1b440a18ae1020e2ae413b80e30cae016c1488adb2cf22acc4cf8b730b0a388c555946d14fa155474c42918d7e1db42f08107157262346698ccd154651ec5554277820e2ae406e8ab284df164c88f421782862b842ce821715b21d741f691df07ae1974c0282110c662b1456d8935159a4b442ab84c926f2120210bc14315be041c55c874915c25d3c559414395be041c55c8ab302862aac10b8ad9038e181c551824f81c61d0cb67421782862aac3b085ef042e093c2c984db0eae1404aea960e849f085c55e8adf02862aac5598e2315aa10d43a4869f0d9a041c55c962912f625e44b9897f10da23a44959103119249fc553836724a22a8c358835b28ba593c03f881308c6038c25896e0842f050c555876115662b7c0838ab90b3a475c10b8acd11364c9c07185433025085e2ef810715721f243bb82bf0e922b54268871f23fe49fc55397212d722a8a0a1cab315be08140a18ad90d56085a0a1cab315be041c55c8143040a0c243a582bf28d24b54484967512f2231445090fd05b202e46fe42178eba181ca3480e32ce625e2102c6a50d4e1a7c55e8aa315b206062ce84848287041c1b38ab8824b1d7401483d11dad041e3e88143020e0d44163963b2562472450a8695154608b41839817154e2b7c55993090ef246ecbb64107820e474c56f41079556049456a87d303020d54113861725662af471182b71566041c86196372f3a2b140d5807f086a1a943a587dd06ba25ec4bc8acd11d2228423282d707820c34ac080e283032aac3a581431546081456c92f112f2060455981ab00b61aacb3980e2840b06c40c0c74b15662df445096ea82871ca43b087530eba1d649598aab01c62b6456f8aa3277e25e44508359156504962c991d709b61fac4f69779157a2b7c1aa86a50b02110c3428ab3158a2b7c555874b024a2a9c3698a2715c20d9436294ca824b2aac1848adf0e965db4551411d8ea615743ab84fb21da19a44b3411b9a5203a208cc409119d01ae3679508802b01ac7c188d51d7601ac7c18d5f1e2204647ac816d2082030400a8dd92052053cb01903f033240f4a0f8069108e33c441e9621207504667ac806b1f06357c7888119207a04746738ebb01d2210442c81250a1e40e4282811b2082005425485d50ac6050c0379794824b3aec0358f83023240f46af86251e21046e75d8119207a01ac7c18d5f148904660358f83002a5832035c06b1eb103f605d95e080d700544a1818d1bb201ac05d80b32076) (ReplayFast.packedGroup 6 0x69425a86628a7b14f407183fd187e202494b85a5014a30da29ec813052d13e61ae8c3e88df0dc407c81dd0e3a11ba1dec3b708960ef427c44b789fa249c27d4297852e1de463e8107096e49e461c86db052e4a8c25b85c5187e0a5c3a9853d096e0a5c36d8779100e0d94951886b111e157c2ae8fa3013a127c383488f89a21f1c1dc8a55188a0c1c3b98beb01f22ebc15c82ff1152274c621486b896e0a5c3bc888f0f6a295432f832310d5223e25b82970ef2157c2ae886b9f46027438387b70c23131c676409d813a290a2b5d20900d243aa29ec607052d12de1fe82970a7a311436d8779100e31f495187cd089a17542b584d90ea63ffc2aa84b71a1e0fdcac0453d8db60a5c9518779100e31f43e68611111e21ac2ea84d91ffe155425b853d22a25602435c86b0db65cb461c488f8ea60a5a435c2970ef231f43a985050c221de43e688a304be30dc1f08f37020e03e45f54297852e609462442978fa60ff461f80e310d6312461b874306ba0a5a435c0e3189230fc052829710131d0c9768106852f30e494e96f110120a5c624480981c61a943e986db089a1d0c61c96f110121e0493c929d100e168c1b28ee1147a28e45f58c3f1f62041c61b92990ed610d4a5f84d912f625e438e88ed191624ac17e81a5298a4dac0fb84192a6e1232273d339022604444e684fd09f60094034932c891b4dac0ee854301e214f41ed848c87fb0ff4624859323290ff626d8593162e1f341fe886b0ec251b43ab8205020e038c5f584e70b8230e42b080f9026a2fac7d8837113a23c72273c59309b61d843ab946d0afe13a42738599059207043c0844505d921ae4358b17020d21ae1fe886b01c62ebc3a18beb219625e44508c8b125621fe54597eb083231a2435c3fd01c62ebc3568bea87fb1a940a38b1707fa30e4083886b175e1d2c3eb897919164eac5f5486b828e30dc58b810707fa30e43bc875309b6164c3e68a3b17d61d5c07c83fb102628d49628f3690bb1d0ca5a92f090af224c977485189a2169c61746d58daa4b32416c021003a022c50e480b9dca4464111826719963342402c5ab18a91fae062899c8fc70d444f6472d8ec20b1c4fd92b08e3f04ec15d94f329991c1610f823e8dff0d343588a7507291b4e5e187e5279d1ab69d589fd2195194e97f8adc8ca31d2c35295f483c31b2c32881e126a118967408f81016a39e230cc41508324282305c68f0d0e031439245ff825e272a086c12f0219146e15f8332885710ac28d87ff0ff6269c50c93768a371b3428d91a30d5e4dec3e6842b1026472461587248a37167421587811026297472098a7239110ae1a882c70f9a10ac2ff87810e7d10ae163876108561e04505442ba7661b344fb86af0e021c1421584cb0a360b1c3b083910c16448c30c91b71d3e573230cc445227d182e39791c7141a182a28dc2c70ec21f343bc8dc7069a269c904851b141a49aa2ffc6af26ea0e4430c87791b8e269c7548a0d0bfd186616390b12c765a54b3d913e8c171abc3e685d51d5228ba2ffc7cd1b8e204c51785d48bf71b3434d45f98b3a4cba2f8c2971d3117763b2894a8b7b161c563448f8bbe123a2b1c21d14b5156e40980e28a9b1b146694217a96e4ae410b8398896f061c29944838f3e579a1fec5c1253e1e043e785550ea61bfc60e864f0e76255c1fe8593221d10b63ba8618873720b47b9438bad1e38040b3815f1ebd093e9c9842d2332082c26c97bf025e01b404d809d132508d6241845d03e217446e38017097a1b644029279284a1cc439787631972038c11a9185189108d6071823523fe25fc12793b521963b845288a4d04f5093e75793b4846b038c11a8b7b037e2dba11ac743188249fc6228c391dc230fc49884d11886490cb578bae83e30f4c00b41a78c8e5aa200bc4bd0ba2057424487cd0fda005c226809b1b8e029426186af10762884050839b1022117474b855b30ea009c0d3838b046a0d8c2598fe5208e3eec01e81f1006215347c284b70bba1dfc8248733049d15360be817704c112de823904d1f0a177425b904911e260dc49085050b7912ce18898a28717005c05285d101421f3404d8a210d5e0e6c408845d0ab6009c6e396911ca20e2c7b5439b802e174497a854c87170ffc8e7839a863f2884883824f8b3a355200bd82b07161e04b7884bd049e0d9c2e88dc7002e12cc2b1910311860c7c1d3456386ce494493f85fa89670e2cb78824f0ba2371c00b84bd09660fe46ca44b3896652345cc856f19b112ce577856f16a10e2e05284bd049e0d9c15f85d11b8e117400b84b3062252341c585ef074e2bbc46290df1e9d093e22e8b0f097a117412784b30e860c44bb685628bdf0e9c8d690ca849f117462440178906005c5a3801709060a7cbac40178ba2371c25e8017049e005c14f848308ba158e0528b6e802f17442b19617090611746e3838b002e2c3a1c5c38b18ad005e25e85632c2e12cc00b81bf014a2ba22b1c48308ba17446e384bd06ca0e4c2f785f90ac60e2c2f881bf096517c625e877702ba2c4c57289b1136a0c443a190cb05460a842f845638bf217bc1c98365090611742e88dc7097a12242b18b1316162b94583876b06221d0c865878112f2322c495936b298a150c31984d9161214ec0eb95068ac717e42f783930ba2371c25e856318ae2cc400b8ae88ac7)))) (q (q (ReplayFast.packedGroup 6 0x45670180511a9e344c20a959080a30064699850d1c1601346fd80191a66141428795751bfd01360288e070bbe178c0268a9880a301342f185df078e04547018429024235b409980cf00da07bc6898413080e01447078dff10f21f948fc911d1bb606dc6c5412180a6344c08a8e030852006469981211bb604d46a587b11c250486689804d003234cc2f185df078e1f2c0a48d47082637fc17b85051c1e44a46d34115809a178c2ef8db481c333740ff81f3040207e46ed8da71c1e362c9fb819d2b32188417089e90d29014e00c8d3302be353a028c0191a661784208840f0826101c7038e031c1e37fc09980cf18a61f948fc8da71bb63c0c6c5404d91ae212c00c8d330206344a00ccd13009a05dc0268d4f01ae00646fd80490bc24f2c282805111b60ec46ff85271c0e50bc3204051809a00646fd88d10c82014c703404d9a9e00646fd804d1c0e10446b68d130472508cae1404d825e0144689810f01a6009402680191bf603846ff9165083e060c0528df7153a0ffcb9a40e18092177c08d4051803237ec2f185e10bbe14142938dff080e56c2026cd6d009a381c4188d4f1c16058c083404d9a2600646fd84110472235c4258050803304540268e030032370c2f085df040a04ac9e5931d01c204844928873040e383c10084170c7d081e00e8023004a344c66e82071bb639140ff81b727da362a090c115040a4c74070801d004600949e5812b1a9e344c66e88470242383c1038ddb1c8a4fb4ace8d8a840f13943cf848303660b943c194108243242c08a820527961414689802f0032370c0268e03017a012410084170242152470342059a9e045468980191b8633746b68205108e122c1d282d31bb6384c95c882f064d081608a804d1c06178c46f8205267220c428285271c1629046ff420591be04546b6804d1c0600646e185e30bc2381c20a82051bfe0e941f38b9b1bb508160268e031c0e105447a80191b8602f4102850524da122425f42059c0e344cac88d4e822b353c68980d702ee35b40ae80191b86013470180bd2295013666e804d1c0e04546b68177040904560268e0719ba0454102c4f50409076e2788e08822b344c00c8dc3017201240ae819310ce210c028d5c31a9d013621180191b8601446b6804d03b604b408a41db80da068e065815282f300bc68940cd876a186ca20958d0c46068c341869a809b00646e180511ada03340264115874a376a066c183074637da026c06700c6108c085804d02210146211812b144a033c0bb93cb263a0136282801d009a376c33489e31c1e369c2f286bb134637fa026cd13003a17842ef804d1c1e08446298d8b1b4e0b54a038271014d01366898d4f0c0224fc421941e803300640288ddb1a26033470385ff03de08346a7804d1b15033600c80510a86376c37d86fd1c1e1ef4459405184261e2a00cc0cd19de00646b684051bb601d42608050819b006403f8152809b05e40db4019880a376c0668e07084a00644fa82071c1e0bd41068da71b16580401885e10bbe0454090804d11c10336066812b080a376c70180490bca178420a841b1bc601b46d381ef042a00f47078601127a248c43b874f03b633bc138807502ee029a20dc4150256178c2f084270836383c6ff8601127a23641f394090a0a56d4705440599ba04b410980c30cd200e45718e0f084a37fc2028d6d065a05dc1614405842600e4202812d11c633bc2f2807511ce0444aab8505050e268c6d348e79c0e380c05d815d030a079c70548e380fe5be23c5c42301a200e20dbc5e50bbe0b540db46418bc6177c54c46018bc2177c3c582030832190211cc5e30bbe0f1a103c20713e904862938dff007e012408a840d11cd04562f185e10a0a149c6ff840d07cd014e09785e30bbe0f1c6da87cb080a104c7018dff1c1e033c2938a43284101461d08df6809301246b6811f1a2501260248ddb0242344a024cd13022e34cc0918e0719ba01243b081770409012668981171a66048c7038051022a012467780c700a624f443b81770472238c6d34053a7ee383c02980510bc2177c30040499a9e344c0918e0727ee383c06b80490086014c02885e50bc617842ef8071103624fc300c6010c81238e2f285e103b609c4053801d229108e60bb80c1041251544f082392796537c8aa94a091ab3b1c753816b1d45232e3e883848a671d4c2998ffe91270de41b88c2090af215c9df488f8356488233dc1c300d9022633d80f90b660f84044486ba63e455c9d048618426253238cc36d043e5dfa1c0c381086e16b409d88610e321c34389871b2d4d207636c88ca902329b4ac74809b05a4aec86542f1812a5f9c17886628fa7130c36786af249227da331c2ab04465e822b8c0d901ae15c22cac81d2ab1156e2d498788a7b0d54b1b453ba672509a25ac18b018202aa246c4df059e1a521fec77123990a5e2d7810683bb195c2ca41a5834a0a5c4088c48834b1f3429e8c392de21e0408381a517d612343a184d907fa30fc44f89791142322c49594c526d610642a18c690a762ebc078873f056e0772246ca6b034b14f461c96f1020e1e043e98297089a168c2e585c1186e30fc770855b0d4a1d0c94c94bf12f21c5449581a51f621e420d2c743253225e44958c8b12f623b435294bf0e3a1c5461c84d9147228f45f5843106220dc4a62848d05fa) (q (ReplayFast.packedGroup 6 0x41ba05fc15d0852033c099806d001e3c9c7618117017e2d3c4f18ced149e00547fb80c71f9102fe0078f271d86413c6cb8ff9041a02fa04bc0bb20f6127c0904087964641c2007c0fb2106357c7c98ec3001e3d94042c1631bf9003e0078d5f1f2602ec059907b1d1e01d423a8096801f003c6af8f93025e021499c810f1d86034c8a580bb0172060c83d902920de2d3c48d40859abe3e4c07d812b2105003e0429071001e41ec07d90831abe3e4c08a907f01761414208812b1b1d003e007907714ee021c08a8085012f11dc27d40879abe3e4c08a907f024e1414042907108221524483800f20ee05e474780b32b82420422b907b0b3a29da042cd5f1f26045483f850502f20214226808720f611d40ad4087824e02ec66d4085801e41dc29a8d5f1f26045483f81270a0a385c1fb875d0e76021483d84150a92241c6d6884310d210546af8f930176049c76195a91426001c0ae92b9010d02160078a7720ed003e6af8f93022a41fc09380fb0a0a05e41ed840b0a92241448388d924720aa41f19071001e051483d8085012e193c07140859f26113423a80851d1d025e0a2907b0a0a045483f840b02f2357c7c981270a92241446c83e3075e0aa483883e91216025cabd80b9016640a40708e8e812f07bc31c80970f16421400a959b03f23f220a2c50502f2045483f840b1abe3e4c0938549121623d405d84be822b357c7c980fb210604ac09785270aa6045483d8d5f1f26051465f8106828b357c7c9907702f231ec109820d209e43bc7e441159abe3e4c08a8145017202cc09090291d1e130c07041159abe04547c941458a4e41dc282814502ba05e46af8f93030a064c840886509e223641549070830b05740bc8d5f1f2603ec841819310ca24842dc85651ec905e676184891abe3e4c0a2815d1eca035c0bc8e9b20f505e67618121229505166af8f9301f6420c083812b82c63d92090ce17017202cc8148e8f00ea4c642368479050504665a6902881f7357c07d4115823e3b0a07dc0fb20ee12a40c291d902a503ee7c981191eca045482780fb02ba0584acb906f003a13041d2801481f73d9476180d71f2603ec8a541159eca3b0c06b8f93022a03ec0904119a0fe102c7c9803f022a03ec76181191eca035c090c8f722950466761808720fd025e82781fb012d021e7c9802f209e0e948148127010e413c0fa81fb1fee3f240ce914d2275025e04b8fc8822b3d94761852320fe14c483b840b0a0a564207dc0bb016641ec8118e8e817f0e7c00a407580ea02fc07d80a701560bac0ae849f20ee420c08a81771d863c9c2888d46822b0384a0280bf00ea03ec05582eb20ee029c0ae80151f2602e424f908309425f1c08a907f19c235fa08ac40b03cd03eea0286b1280a088c70b882b2f8a53da070d4051c2e092412d882b05564c6204bd04f1c2e07d40ff82031fee40a404b9084818f05740be906f1eca0be407d887b04e9025ebf996330511022e205841120ee0ed4838406b826a33b42b040538a521cfa028c0270be5013610080b90ad9012623a8423019601ac1e54019809a381c68980970116014c6b680cf018e014400c8d3301aa05e401d80490bca178c2f081030b2a210403788d90d76048405440c782ba022e00c8d331a2603540268e0700a206bc42780191a6615a4689404d812e031c070808b009a37ec0ad90b6818f03840638dff011633bc0268dfb012e108c00c8d3300923374aeb881508e2353c0bf8e091762382a070c097018e37fc0458cef003234cc68980d502f200ec2f285e30bc2122424f8e0b0a220fac46d881b00e2353a063c115009a37ec1da808b19de025cae88e0b018e57e428280191a660314adc844d01c205b46a74115811633bc04b804d1bf6031c66e80b1016a56e46e184692a76207a070cd13003234cc4aa884f2472587c6a740c7893a025a045c0191a66344c06a804d1bf6025c211804919ba11d406581150a0a33ac03584890796022c35880e901c2210470788d9023237fc1fb80c70c1104662f185e1081a0f9208ac097019601346fd8475003234cc68980d50846012466e85e30bc233ac03584890796022c0748d4701c2210402988d91ada0fac09986f51bfd038604b804d1bf6152c11b80cb1a2600646998cdd125e362c0708873108e121c16a8cd51bb5038668985e50bbe3c04a2d8da713c2376a06dcc8f009e316a063c0cb08ea0ed493684730936124c1268974812f05e404b8d6d003234cc6a7815f1c0602ec0268dfb009219bc33c80db00de01c467780c710b604ac6478a132b261414432892101c237fcaba926d1c1612242b285bb295a0512070ce03012e35b40248a1310ca236405d804d1bf604547038425003234cc01d85e30bc2102408c83e503de03842448d991b864c6409a828b050e0982095c04d1bf604540ed8e0681b7006469980db007617942f1881b018f219c04b8d6d003234cc0af8e030092284a04bc0191a6600ec02485e50bc6353c06d809719de00b4038881910824fd468940979a2601346fd81151c0e053470484252c82031c00c8d331a9e036c01d80490bca178c01780e90b2a212c03788c102561414b128e0b0a2216246ff844d07ee025c32581c482570064699803b0092179406d802f0bc61654074884111b201bc2f08d472afa057470597951536048624483eb1bfd) (ReplayFast.packedGroup 6 0x42d445c81ab125645b43ad863319921d9cc16445788960c6408387470eca0a5c48983792cbe60d42138a3d1472261c4c28191031e22844959183305a431c3198201083253ac8ef916d23a230c40d58847086a0b74ae194cc8897041c22587651226597c62189871142601c587835917d5112ec1581071986312c1b59631301510ee1b58b4487f31f1c1fc42818da20a021abd29106ae20fa18bc18f062e0ea21e1c3790785109e90e87f280231dcc00844258ed21344b55855a8847053c27e44218182393a20fd0f910a5106e05b860c882713bc27d440ba672044c29d896d081510460e38c1880031d0c15f836706221dac0df9813302222a4462896305fe0ea41d394c50172080420c8000881f161c075440ba7963a842734409a09a1ffc8224407834a0e52202c1a516dd0fe615f837d07f10ffe48488a916d50fe626886770ab61344bd443eb827616a456089732b5619b433590e887d32ac41888ace849f0d4412743e78e8e1f1c2689166826f04dc82e8f1b0a163c5a1f2cd19208a0e8c807416582ca3d74b348f8687c74dac48089b2878f04a471a43b18ec20b7c34a43afa932484c380416782ce399a1cfc32316910d5e368822e8647038c18acb0301ba2c3a189cb6f1cd62e42187d2f3012a38c2043cdc70b9e021a17cc6df0dd61a6a17bc4ef09fd0326163805101922f0c1a541fb858e46cc3b087d1068e0d2ca288a290d3207ec401869481930b1c9de834b045a03240a9405180a20b1cc5292b1044e1a3c343805102ae1f448db8c2b02a611dc4ba40c58fa249c406288970159093e16398a483970b1c3b087d1142a1a520d1c7d111ba08cc014413590262952028c05101970c8c8db405180a20c848db4051858e1f4467180510ec2032c06886fd00da43ac2118fb281970b1c9de80cb0992068c0368a43084613143ea8135279e4ac20d1c0cf034504d63e88a29026a58ec0e54135804e007c0cf844b1411032e16387610fa204d40368423098a1f540728a0d0d2a1de42ed9147069658ec15a823101962a7a09ac4c701a2039450680cb236d03962e9926b0699032e16387d10f3e280c0654051858e44fc5a780510f661ec4065d3cf0695014621482c7227e04d49de820f00da032c5a787610fa2576c2b080530a3a093c17b869900a203949a5405180a20efa17bc2c706950bd634c8233046237d2178c20d27ad0bae06894a885cb313c79742e194861c1a154c59d0d5e0f5c8ef86b90d021bdcbe989e8851324a496042859f365962141c4d912b909fe2c885f12bd509d60988a4e84c33cfc80482f720bd096e3bd9118849f089cbce42498f9a17ea122c0c31bc508e635190c4846b1dbc26892e112e61f6c332866b2cb508468b0877f0469082e02d81dd033e0914a1842078e2a4d9a102c363001d080e36480e083ff18c47e3862a83f715d44f240ad815a1b3c39241f58d4a10d42de41f38e523d2a0f3c7610ad5076e3b89782838b5c84178411d80ca047209bc0f1026d06de3e88314835f0cc45f640fb8ee203ea072c33f01c9067639b89e6819b0b2c06640c7895a031a058c75d0161064e3a29100830b0d6c416417986e6218a0adc0270da9051621d947e8257102c30c41278d2e182a090c7d1091904661ab845c822b093ca584105a726466410583f9049e0a540f2878323560184ac240ff93d2372a07ec7c923c903ee1bf87be81c31f1c8b140cd8b3a3f02063c0c3133102fe0968284816f15742af806c81630f5432c90f6812f1ca4913408b8eee39fa043c5cb0f9a204c2998efc80eb0a1c88540558942138c305882a806b1df477a400f801e3c9c761811701aa01d483f8055010e3e4c04b9083238657240b38034810f01d483f800f1e4e021c8e1850f20ee05fc54d80551c2e3a3c05b80b520f61ba4814405580aa021e03a907f001e3c9c76180d5022e385cac780e91a8e105420884190816022c420815d20f641c484290772882213430d80ff019a3fdc17c87eb20dd015603a907f001e3c9c76180d5022e00ec28291c30a1e41dc074884700aa56fcab8808720f501560078f271d86035408b80e91096243c03a907f0a1e41dc8e185051c2e01542a880b11f2602fc0a480c7209e5e4c0ff81f5084240a47fb84a3020a09fc37140c782ba031c84282010231031e2108cf2817f1e1c0f78313264a413a058c00f1e4e3b0c06a80e1229501d60589083001e3c9c7b2816d020e003c79380b121063d940b6807520f63b0c06a811701f63e4c09980e91a8e210442385050a22213483b841f0ac202fc82789c9018d03ee0ae80fc816301d483d800f1e4e3b0c06a8f6501623e4c05d815f229502c67b280b100ea41ec09980fb02fe041a07dc00f1e4e3b0c06a8117007605740b5906f2aae341453d861d1d1e12a400a904f016e41dc0ff977481633b0c0078f270162015407d96251f263d940af8149061e413c3d99085009a07dc611902881f758940588f931d86003c79380e11a8e0524282830f088a413a070c00f1e4e057c7b240b1816201d483d800f1e4e3b0c06a8117007620cc204840f20ee147c83840b180ea41ec05d8f93016205fcb0140bf801e3c9c7618117005e00ec4a987b3002a421405e841721b101d607080bf031a054c23b8074817f02fc7c940e182ae02fea3b81330852003c7938ec302ba352c05f80c782fa))) (q (q (ReplayFast.packedGroup 6 0x1852008c3df00221de407182550ec6064c28780f906220dc44d983e312061c44457419384aa00442d4877901c61dfc3b18743252e0f8c60d8bf307c21e340c9863307cd0f8612a877901c600442d492970e860f8c5f9877f183613443b1896312c2208c47c93bf0a262c0c1f0881d17fd0f7e3bc80e30efe1d8c39883df09ea306c188885d25662d0a1efc51507be18560a3852887bf00443bc80e304aa1d8c3a1861501f20c441b883df26d62584453830303ae051cb8e8bce8c2b051c608451580221de407182550a2a143c6088bff0b66185460c92d917e61a942188255092225ecad545158cce1454329466784aa004407c877901c61d8c29484bf0b660f8430a85170ac223fc96c84910862130228ac01106e21de4071831104aa03e43b187430f22258445388f9060627040eb871d0a2a5c6c44846538ec609543bc80e300220f7c18887310a1a21749598af687bf0f7c86340118ef2038c3bf8731020e26b41c881192dea5becb41916b1c4e086c25a82b5002214a459b923517090ad627a8b8b246a2d0a008c25509a21f1c3bf877901c61cc408389ad02325bd41c8916b043612d4b7d85e1002226945df40118f021de408396fb1c4e0c9cb7a811904aa1dfc39083e1002216147919055056a416225ac50f183630445ff8b030d4e2cfc9df43e98b2609e21f3d1df18310ad63bc87fd0ff21fec3c0873102325a0c8b5868704660ad425a40c986a2032215ace410a9e34fc15a8fb6869f14341f384ba84ab1e041f48b2b2dea1cc412a87fd273909563bc80e30f02301c18883e916561dfc64a810706e2194c400838f16f6075c35b82551fde0c9c615834f2236032212ad7ad222a09521f4c66707d25bec3c0877905d2301c5bd84c90bff48f4bb643e98cce1de43c083e90bfe0c1c8e482e88bff1e04264877f0ef21e043348c0b19422dfc1b8829f043a17fa334c7810e8619a45b0866f86ea192a334c7430f0214eebb68b7a87d314ec5588aa5159e0fa491a46678e625a0a332c59313d911a61c687d1064e1d4c234464ba5e20a7c9334579a8da50b4b0887990af119163b28979130e4bacad54641946a1d4c2aa855d07f518b636586ab0eba43dc30494852d2e18b2044c1d70d86022231fc7810f9a136424083f31b2918c63dd826f0f6918a64bc858f188914f61848b7d074e06ac14e853c8c470ae4b6546218c423cec7998f3e8c43188485685112145188679990a68bff17fc388976c8c37158c007456d8ada139230cc5d31ee617941bb85f08c230b8492f408d845a4c02015c59d005602340ac460b8306042a06bc0d72506538213bc4c50c2109a613482771ec5180600f8023037917fe36187752ca915e62bc8598862b1f0c9ab419b83360c52205c19b081517a60cd85e8835f066c0d745fb83363bc22f9c19b1dc117c60cd8eae8bcb066cbf245db83363a822dec19b1a7916ee0cd8a928b73066c322459f83362f922c8c19b2b95162e0cd8b148b13066c8de4577833631022bac19b197515b60cd90048ad7066c91f4569833628422b1c19b102d15860cd8cc08aa3066c66b454b8336303229dc19b15a114de0cd8b808a67066c639453183362d52294c19b1959149e0cd8a828a47066c53f451f833630f228ec19b196d143e0cd8c1e8a1b066c5ee44f58336331a272c19b199d138e0cd8c488993066c64c44c18336318a25fc19b190912ee0cd8b8e895b066c65144a983363292251c19b16b10d8e0cd83628943066c5d5449f83362fa224dc19b1795124e0cd8bd4891b066c57e448b83362cf2243c19b1665059e0cd8b4682bf39a40af816302cd057e737815f1ce9112605a924684f327cc17d827922d6111c22482cf005109be3d287b104dd105e20b8419213d120e1009518826f04dc29c8c5688ff0aec3e18987130a2564411866688f345640e9887081c3134436485a501c21c3438d867088eb1b14c26965c88e712cc29b44518ec227a4280443f9aaa1abc44b843f08a211fc0498a370151114635786d10fa211441c687ea88a308b436886af08a245aa102c19b040911c63f9898510464e9c4a78b1a88db315c58c8ae7163e2c044eb8b2488d304b44af445d86123d548f542f385e63d3a22bcbf90533177c14c40e981ae4a0c074419b8b3e12ec0cd42998eee0a620cdc59f01c6066cc0b919523a64972225c6a90ac50a663a6870880ab015414c4427a12e3e9c1d1801487cb34641f283a1074a4062202c40518610f0e501913e825f04bc4ca4315902e1e04bbe427f93da4acc2bb8a0e8027004c314425186fe562c8708940833f016caf68251033e50c208cc119002d066ec15827f02ba1d1c1e187650632066c15d918d06da528cba3889d11860b641d380d91c3d066ec03819b23a60c541e1419ba3a6066c1e1844b202a109c3ac8beb203e618c359930e88970f0cbc08b6f014a09fa213c3c32f022dbc13f80a50786066c61f8beb2e721fbc1ac43c3a3a6424a148c47b1985066e13f87590b3e474c95790b31132168c1489179063209fc8e9980702ba1d1c0cd8a3d189628e45878c390eca1b1496b84271e7a263415382a50a8e151446488cf0751066e8e9859f0eb2066c8494291990e0a4461b427f878660ac13f43c3a3a6162cc1287e130561d642258caf187e0f0c0cd444bb056041c225845718960aec1b5813b066a) (ReplayFast.packedGroup 6 0x1246ba83492e6a3b0478f90671f8a41a406a8117023519fe02987b10cd22d3c36980cf026610a4036820f0cfe052cbd042e58cd2014c3d887e508a5014e33b866908521874a1080530ac61b946f340538cee19a42149421019e04cc4f18b4f0c3a1b4c8e28683064e5c5c282815d05a64dd416f97351c4a3b2c02982e48d075c5c30d4677a8ee19a63418669026619dc90287068cef19a434187070cee065c2a98a228cef111433486830d221c1a334c61d02661ec42b186690d9a19dc0cc440b8816059a341c7b31b251a062ce8e1a865b04b4104832c809b1064026403b807a00ec7f881291e3d19de6f384448c2b1a9c382921f0e223d4444045b38d4a47c4c44458189b20452270c777119907ee26181fa8967191c0d39485242911c6b8491ea885b2d245b88b42881719dc58d44098fe22d021afc36f06e62bc2191c59321c50a86c1690c7063218cc20c83a9074e48540c88201035620cc16e428192fe2634869427b842e041c13d8b4905020a8430d835106450a8626c877d0aaa269ca368b0f12262cda140cb4915ee03dc581427b842e2d240838b2b2cc6261441187f1168216d43b7837904f62c6c23886a52196161433b87d701c61d2c02d8af703823a64274427b9656477c96c98050c662cdc5a1865d11de2c9a10bc04b0112041c595835f1636085c587842b15ee1d2c5818cb501da2d042f098051685085e04484d106d62b041f5897301c61fc43038b4083f71f346e38813069a1abc7548280831f12cc581404b8f0213640fd89a715ee021c071804b0a86063c10b8b1a831f02242c393a712f224ac5458b0280971e0426c810703f6269c57b808701c60c643a585050112085c58d86a50b0e4e9c4bc892b00962bacabb8513164e168ca5f87150e3a135c3c790c728fa3be2025c0890b0e4e9c4bd91fb0f0213644d38af7138626fc282818f164e172c0258af916860f6c2168b02831f161c9d3897f11920c641ba83a9031e17bc15182a112f224ac4bd88ed0d4a1d2c2d694bf267a1c5492c90c6842f041c0fd878109b2269c0438af701c6085c2ce86af0d9a2c0c1b8876b04f60c2c53387cd02e90c2eabb838f01dd09ee3a581d329ba48c41f691a51151085e3c087cd293a464c42441fb820e0224587813b03f6021c07141fb86d613640fd8af70ec22c0cc09830b12a107ee3a182bb216a4b540d586a519d20fb458d41639a8e188a044cb370d02058c10b8aeb020e02240a38b26811307ec57b859313e62c0c3668875163602247798b2a811310c436485b32756022435688ad1686038c4769359146907ee3f1835103f5085e0b18b03072a26fc4e18aeb161e09ec1a741638f9a041c20584e10b821e0494e976f0a264a845818365161e2c6c15f86a52ef6166457b836306121d2c7da92d5031a058c13484090203040410b440b8d06102c40989a88817041c581837119621de459587cd09b6164c0a3840b164e16cc30a83630b321602341d1d716362cac0838147164e16cc07186db219610c44bd8979191623f42488b430efe11bc5814681962e2cda33bc587166d137e5db8587179d0ace1598d62837b137426f81bd13d119c604a859d02b10e7e540810f2d2a0f92189c0e3062617ec1cf8beb188e3082334c7b11855199e11d82ee8ca7070c05b42358b4e08d2316c70d268118560078f1f0ffe3c9228ac6c70a2a292c4b9870b0fb1180eb0b87cd034a30c4149883a8bff242429fc98527b247bc869451584420e0c36391a88a2700449bd450b8a160d346f396fb0966144c2ff96f51655144e1a680e32dea0d3491e84b3023226b43b58c8d18de2f1c5958b7b086e0ae4978885d146e22dc4bd897318ae23a4488858714da15c4ac7450b9bce13221efc50f069a0b4c193810706321d1c6f3858b0a16144c28a83df0f8e0ae416984c909c612fc26883672c5642e46ef836305e6505c8d084ba8a2b0c6400887fb09c60d9c82884c90b4a12fa289c8070022138c18c94868a17041c58b8528882f0cdc62243df901a1724294880d0b92379cb7a82fb07bd0f9e26882990ac10f863ae8b2087bf059c26487c709a20a642b084bf06221aac3ae96730242231c48a8125265232cc04f85f0869f0d3407142b18c8e18b212ac74b05761a4a095cd79082e04ac8544193978614fc30f40118ef21cc4158810702320e448b5872f0022150c390834708465bec19381930ff654ec19741938efe1de407187310562041cb7a96fb1c4e5a0c08c89ad072245ac10d84b5056a08cc34786870e5e00442a18721068e108c193819304aa54ec9268e350e06142c31993e88563064c3bc82550e620ac49ce834f0ff628ac1ef91c91c4e4e7c071874307c216a4828837106ea2d921f0cb85166e30441c3864a87bf1de41a787f90e620ac49ce80110a861cbc1938c2b2e364ddc1a885f92692014466896910d0e180c381434f856200442a187790e5e1c841a783df26ea0c9a1efd1c91c4e3e3482981611ec10d3e211800e85631c8439787790022150c40187fd001e0d4421183271c4e0ac20c9c50f0efe13d43bc80e304aa1cc40c98107135a5bec2949683069d064e3bc80e30a1e0c440c982550f02057407c837107be1fec51585290b524144a5b8f2a87bf414ca5b8f2e8327143c3bf84f504aa1e0440187fd071e0e4408384bb01f2022458e84bf0b52)) (q (ReplayFast.packedGroup 6 0xb94b3087312fae1f44b4d873d0e525ac451b838d05f60954626822d02ba01c41a68035012e076c5c185d30482549c09780731fa6423c767905f1e7e0b546cb4073871a01c41a6807303b605241728a3702d61792120c38d05f60f740388035014a0b9404f802901325f5c51b87d1045a5ac4b30969b04aa025c3988729048247145a9920f1469090636882ad077a2ada0edc0712d621554b3087d1045a0e3451b82fb2fae5a6c12a82e5014a00d404b87310e7a07641fb8cf6812f1cf4398814f012e1554ac083f703b1025e1a687310e52324404f812f0a125b4404b83b705f100d61c68071069a029417296610e621ca4b4d96b107ba076c0a780351922349c0874035806a114c77e8d2729e9076e1c68071069a01ccb3097d72d365ac451b82fb04aa09040ed816b11360522120d7d72d3628dcb589661071a0bec12a87310fa21cf43948c4d05ca01cc038834d1f9e3f542f2816b06e6226c2a541db8aa2128c0d8849e835b134414c407180e60b94b3087312fae1f44b4d873d0e525ac451b838d05f6095462686d1066201c451b969b071a01cc05286d102ba158c28683df069d01c62cf832702ba201c7e190531ec206b4830814f02a23e3475f8e8900e2047c07441ad8bca102c1b984a103623062039c0a5035a01cc17296b12fae5a6c51b9661071a0bec12a82b70e5208b4120824d0e920a445de8ba303b62bd2148c74905d21fc45818bfd12f625e44b981b110da228485f964905ae45d4319830717a63054602424d983209345e8424184823064148824db0c60c241264291977246245e0424184826134c314241960609045cf9189173909063f88979114225ec436874912ee11ec319824123122fca120c30717de1e542fb8c1517f506b603996b12fae5a6c51b9661071a0bec12a82b7045a06b405282410b560a445ff82e986e60c240bc87f1053a25e48e28c8b174d0a462d58c7e84830e3417d80a5035a1d2c03982e52d625f5cb4d8a372cc209541208b411832076c63c4241871a06b403982e5045a304412091c503a63f9c4fe87f084830a740bc41ad80e65f5cb58969b146e59841c682fb04aa0b940d68ba315ea2f443a481db014a2ef20d6c0732d3616ac2834073afae5ac4b4d8a372cc20e3417d825505ca1cc436880730b46468c5a481ad175a10a45f041adafae01cc36896610e62168c8d182e5195e0e3417d969b146e0adcb5882550f8609041fe8b49035a25e4450822d0e52112414842418b4a13440528c0316522f1414c8c8880e75f5cb58969b146e59841c682fb04aa33a4172807312e61f6c8c8874b09bd06b6beb96b12d3628dcb30838d05f6095467482e505d2492c3ed407392225f5cb58969b146e59841c682fb04aa33a41728731056e01cc0d68c7d1026090465387f112f2228460880e3166e0d645e742418f86134491984d30fae25e4120976712b109063b4877717ed06b63e18caf09a248cc5928bbb08ae31aa039c2e52d625f5cb4d8a372cc20e3417d8255056e1ca4116833105d232bc1fe844900e62c0c5d6840d184d01ce6748b49195e229c48882b702ba10a45f08a95152231ac3a5858724161f749158ef912f625e438a84d709aa351c44388a106020b5c0e981ad238a5ad414e807100e60902214c42917bd11261838c2d182a00d437c864d15fe4712214c309081b0adc2f289ba87fb315c5e68b35181e327c2c38be685d35f5cb58969b146e59841c682fb04aa33a439882b70da231f4b7988130b9e48f417487d712f222840dc8b03174211ec60c42e5871a0bec1ee8ee282d714140b5850e84ab1ca476b86ab1696225c0ce97fe82d71fb41b996610e7a0adcb4d838d045a05ac126811b128105ae184850c829312a40a482550a6d0526254814909360b1c2a587710d8e09c42f4898922b205ac1a8963b28a2121c569922308d612b20a4c54b0ee21b1c13885e9130e322c1fe89ff090e052425642558a9608b4b30969b071a0adc24d83090a960934c1186c5014a14ca126c373130e263464588c9171a0e9c0e9829d238905ae2a584a906e6038c188816b0a6e5a6c1c683270ac6414a0b5c4a90a961dc4138976102d6261c2438c8b2c76052424d89ff095906e61c8850a82d7152c07183110b16395425441498d964acc1aa8bc90d6e1cc416689b72c160792063c0c708b5050627a8bd9063632f2099cc1b1822143c5d28c0717fe2d9412a8bea823713242b68cb90b75033e12689ee816b3dd40b58f4280a7232c7104049860e04cc30e8669019e10a43f28b4f00da278c0f7820f0cee057402987870f621eac3d08ced05ca06e41a6805b0da611ac28491c50cfe012408d814f06c635d413c8f71066245ac28082b70782013c02b80b506be050474e861910be402c0a4414182ba05fc0a0435f986a30945c941419fbe36cc75c40b596c602d47868ed50c32159478740b580ae39c411d8efa80af0d7c581404f9bca013c7838f2d1dfe39b479486131685013e716804f1d4a3ac475b8ead1cc63b147648613047601c42068b2f160603d4224404f82ba03546a38117020621044238859107a013c8158fcb1d2222c47b3404f924a05742888057009e02d48188fdd0c26190a02bcdb100ae05040388e94816b02d40bf8e9282370d2401dc5092e6a2ddc8368ec11e3e3a2c80c803b157e41a2024c14b029a) (ReplayFast.packedGroup 6 0x16a438f407581a22b5a001c7cd0005019e2c3939b104e48aa031c373307d01864c18987191622841b987710e960ae49d2862310a2351a023c2bf09c1011635383772e6e1c343e2404392d64e9a020c8a91916437c4c3915f0cea426201fc585133d00f6183854314a900e63ae83d70d01008e2e58580803f60a4564401d86aa1992004c0112325001e0d784e2800b007c0038005008a002495c85ed296e04a401c8b2d0046007450387cd052a0e147104009800e001400f8b2d000e001400f8075008a0a540048e348073082416185ec803f001c02281770306007c143803d008a00fc71a842702520cb409687610f36010481b8dd300724092020c761008a04b401f83a32116388401c906a807b001c00f8287008a060c0bb803f1f3e35f471a842702520cb40968f910ec21e6c01cc2df0071007e0028045030605dc003923713ba007c05982fb229e022200fc007290a00f40029319008a060c0ae8043007e422c7b48e211d263f3400f902f047620e201ec04502ee35f401f8f9f000a4c640c18007003e054c71a8129266604b43b082df0c4e00e63e08994803f54ecc3786b10791001e0028045000e007c0bb93c8803f001c01e8db9000a01147be801f03063ff41d083a31fd640347f98fdf018602acb48807d04b1007e01e8f7d000a001c88580af1fbe007401e80452572018a003c03d008a001c0c18ffd02ee3df400f83a107463fac4308fde803f00f4022800703063ff40bb8f7d003e0e841d18feb201a3f7c096879b2cf5007e00f803d008a001c0c18ffd02ee3df404c803f200636e400283a107463fac7f98fdf025a07341d8828f0c560eea00fc03d008a001c0c18ffd02ee3df401f90031b7214d429683a107463fac7f98fdf04260ec42924007800a0114003800982225e52003c03d000e3ff46dc80051efa0e8c8068fdf0de6116a003c03d000a36e4022828b1fbe01847be8007074a3fac23485ed064202fa003c03d00c23df414580411fbd001601e803f0912001400490031ea61274803801f014a001c7fe828b1fbe00e4020c03d1b7201141d28feb0202403201cc03d001201847be4007807a001c4d081611efa00e47f94007807a3fcc1b580391efa3acc0038041229500e600380410086011c01e814f02963acc80484b91cf5007e01e8009008a007c0b58f7c803f00f4004801f1ffa3d4c002816100720d9c0598369097a266a01cc16116de2684059836f0979007e0228183000a0e52004c04500120a5400f400980ce0294a4280090f9a5bfc00b86d92ff24454bd686b11056234a004c009000a019c052809b007202840228177007e02cc84580a7222a38d2053c3f50c0a0bb201cc045007e0824999803901660fbc845400980ce026c0528045001208249999447243200e2004c067014a001405980091ed241447e68ec721820bbc2b489f9142e311c4ea4067800a00fc033908b014e585c1c240a7807e0114a5b93cb01ae415a033c04500ce52dc9e581130046022668f8e3480cf129424e92f700ce008c68f94df00c238d2033c4a5093a4bdc022931d2572042c03381eb050e38d2002c045000a0294051822d01120a5417d916b059e5f2401483f3138d0226002822d0dba028c0528045007a00fc801849d01120bec8b582cf18da5f22044c005045a00f41458fdf00c23df49588045007a11a4031c3a51fd501866af8044800b0114002801f1abe022200fc18300c2029c00f801d03da0414089406180c601840f280230c15022602280050306555c05d833f0fa200f401f90031cf612ac25288210112018c03080c31fbe02fc01e8f53008a00247f5810b00463acc0c786671f59063e3e8824b23920722044c03d1efa01140c1803f2006029c00e92b928a63fac04486ef0de60652002c0bb0fa2011401e803f02d600147fe90031efa0e8c1d08fdf1fd6030c1239690800b02ec002818f008a4dd41e3418f8fa2030c123973282d703040bb80a70223007498e4005807e3dbc17d83310009035e1d08f9e800b01140028043007e07940f6948500ce0824bb28fd120ae0444766815d05aa035a05dc03f0176127483a40bb808a357c01e80bb2d160a547f940bb808a02ecaab8152817751443e88183014a028454e8347279a0d2439487310d1e31b4284839e816727640598a1b070628c2059c9d907120dec5244089874a3f7a042c01107225df2038c089006a16140388563135a0464b7a96fb1f4a00441c8977d0b460214366815d016602ec0dc84d102d6253c4b9897f12222324908932916f105ae366834f0b3a0f7c28640bb980e143c26886a701c61d0ca5f8bfe8167022401a858500e2158c4d681192dea5bec00883912efa168c042815d1822158c2c280b3129e25fc4649329170902ce36684930a3a16741ef40898b0a01c42b189ad02325bd4b7d801107225df42d186cd160606e40598089091502ce26880b324222c9a059c82712fa02cc5ed93b5091902ce413897d01664d1429840b3904e25f448a84d10f8e251c3168166810b11cc2cf8bd30f2a245c0c7407180e205f40648e27006a01c406483271f1a02cc1938189010a4192059c0b301763a2482d847726322f24a0240859f1a3d840428ebe80e301c401a9375219e025e1938e2720a6015cbb184e517be30841d58b9080e713c471b407180220e446d04035814a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a54056816d162e041c2c9814725b2181c273805305a20c9c713979502c9014e3e68b1700a61ffc05a961080a705b458b8593028e031c96c87cd09b61d7434a86070d9a20348e3979f0afe13a4be480530b32068479183271c4e0cac37b8d7301520304742854f2096411c22c813682db164c77940c7a85a031c0b6416f86c6055a0b6c5930b92171472f412782aa095c7a240c7a85a172436684db0b26049c3a980c70a01049e2c9942d0b921704366933109f6031e8eb96110d0a111ca408c3b2241030619e81a106c6198c1ca40b58d0a031c09340ad89b61664b08405389b61dfc3e681a70d56191c25991cb07a2014c42a848080a7191c8e597050d5618240d3877f07c2051c2c98a7d29ee49b43ff83b2801b158c84b400b809e02d42b1800b018202d4b01819900d200343cb86570c9a1b7c37580530e6a02b4117979502da0234209416d8a7212941154053818206ccb3f8c7100a602b411797952afe023688384af14425752006c0c1033201a488d9603020e51acb6881b32cfe31c446a816d039a0034046838482db030488d960328d655fa006d46b2cfe06cc6388f2b020e3b7c3c381cd001a422a005c0c1016a580c93881992236158c03487870dee1bc4372946b0e4602b4062869b036659fc40a886f1d2e31c47248385091244c47fe908b0016425205ac107016a3db4797816d212d02d605a816f041108961fb986c841f1c9c39e872f09b24a22104cc171ed906cec21842082d74eec02741698de203120a4cedd020d049e93890aa8237168c638857b226502368b5868f0d3202341168127095d01f603e849724990466126822706aa5bd400886b104920acc08c9589238d046611383552dea1ac415987d10232144c05641198b7a433a031c03500c501fe2ce932280db312c61091f716910156bd38209097500ee03681950c3a130c0368bc9280a00ec2618055020e01b42638bc901421b3c1c69691064e57b40e8849d146a4ccc0d484630fa208440aa84ef183a1d4c2ec833d00fe1e8434a407f820e08441b2811900fe2d0208cc21109de161427f83c104fe3a7461a8b930636046a067c5750292059c28783e70a5101fe216816680db00ec02a8107042201b202ac15d00762ea476e403b8076158c3e686f10dca130c2588365064e05ac99298a700aa041c08c84bd002e073c24e8497105614e410d822506b6055c0a9858500fe033c4f48eb502d20efa02ac15d00a905ae01d832702d606561a8805082d700ec19385630f9a1bc40b580550f9a05c600b81cf0c7d05ae01d8563064e1bc410787cd0dfa130c2588365088a127424b861d131620ac05084bd002e086c112835b04ca06cc03f81570b0a3d240b4c3c10806038c62b845f11ca23a4881897b0a364ed428f403b80761f443e6852a829b06a44f44131886a118201dc813007614aa036c0a5072d013e0b4818b020d00ee26384c30f361e94027822713de05ac1a183410076062c0b8404f8de220aa01dc4c7098a04c44f18ba90dfa029403681ef0f5e476c3d282770986204c3cd87b104de013cb9a8c1d16ee09d40ca814f029a00ea13ac18d060e17942f88c09203506567fd8621211242443098c94809f131c262813113c62ea437e80a500da07bc3d791db0f4a09dc13a86f10986204c3cd87b104de1e1c18390cf13de12744158539219e0cc419581211ee20bd40ca869507820adc1468057009d0a361af8e8c850f11ac071427f89ca2f7c5a4831b1985096626d946d285a584419185210b310956265828c849f191c9aa424d86aa186a125c319114224ac16b8717218d091e35887510186225a120c7cf0b2e19244f9883a84634ee49a242138f624722106c1cf0215082615d874b06da17720f6c21f053e18540d5897f119225cc8818333074e0adc27940b181621aac32c806d0c12083438141eb8b3a299a0f2c2db05fd076e12780c8839b0ed4ae7922883931d0c20041bda5560f620c9c4bb00c6495c0c9963b15d61a9c5c882c70ec24ac41a8937504361a3c118805115a60d945b2846b17163e5c5b889891712221c87a41b98b261f8a0d7c4c31ed6273cb4e4193835e2d740c984bb16ca5d8c57587711792185cb9f865116e906be03192571721064e25d806324ae06bc5af8b6d0e9643744bc88a116fa06ac02d8192835f2d7425d86a721ba25e4645976309761d2c031919d16ca1b5c5c54193972e06c45af40638976018c4d683911f4a0214b7d96f505f6168c0718b5d16f62bac0d783190ed24efc42e859d0d6a25ec2a18b8910da320c86a4097ac764ac406481970325018e5c8809706ca158c25d87c302ba038c5b287650e86591418880630b36186c05c835106aa0c9c5ae8aeb1be2437415c8973106e4c8445b4097a6ea433c2b18096835f12ec5c28b7b252e2dd20cfcbf31822161c287419d856e1ca44dd967112c905de294850f099205dc28641959ee2108a0c7c27b02cd05de65a856082e3446c0a9416b94321a520b0c15d2a8a39320a5c2bb08b905163a5847e80271cc4009412d8d1e067a094c36b03e90476367817080830dfc02041138eba0c12088c4df0a19042e1ad81bc820b55dc301410180d2047206bc2cd0339032e1a880ca81870d5413f40b180d202c205fc4dd028902ee3a58c68805f00bc2ca40b38d5e2b0a057c3732271029e3a984b68113) (q (ReplayFast.packedGroup 6 0x604400081bf302622a4462896305fa0ea4a6281f7032233d201ecbf3007a495c618808718ae181c0018c591b5e317201ec0031b8e021c2ea810718ae1d4c40986070ef2316462e803d196a30c45db80e786a2072a03cc6b11fda5f1c55697b4801f039c08381f906f201e400784c10fda0e7413d8b75032a168c2d78a2b18b107e626080e7020e003c5f980f72dde2eda0e4c1c925e209ea0cac28110521b1c8084079801e0d5411382b301ce1ac43e8819510de0aac9c18079218602a20cac7ed001e1d44073c00f006a064c36384c104ca261441181f901ce06542c289ed2f0a5e1c1aa8c570fe21dbcb08842f008a1fb45a082b108d906560ca80e704ca2614411800f098200749a2894f15e5065607381b9001d039e3f68265130a208c00780350982039c12b8351058e4ac4b1d809728a208cc0ca8ad3140e11ac236894f0b0a084c547425784ca263446489851046261c450800f04b60d94260825704da137c3a5853d17e509b613289851046039c26087d909821c3c3a58b9d176a291c5d9425784ae1302073c265130a208c00784c11792039c12bc2570e962eda073c00f006a096c5e481950d9e0d4402882c725621d54a28869915a6039c23591070faa2e520cac265130a208c00780350fda158c1368097832a025a136c4c10392095a0fcc265130a208c00784c103f2315c2d385b118b231543f8826d0d5631720fcc00f04ca26144118bf30b4626248ac8035032613043f88c5d285a07e45e497571636488c62f4265801e00d40c9919f17e5096e12d800f006a064c36383773046617cbb092012336168c3b78a2b18ae2fdc5fa8bf122b6201212dc4c1001e433c9ba8035032626244c288871046096c3a584d303922bcc447805a84b7003c86784c104ae1f642c2827884af1304978840b0fb109361bb819284971d7417d9375219e0d14897834883f3201462c41e98ea6164c3bd864d0c8218c2007cbf3186213040078b73176d003e5f98c3103d203741bf84c1001e0f3c12897bb133e26140fc400f8982267c06e80e30982003cba787490af2102c5298c5c83d330c4260835b03d22c44581827b133e26e43b882bf224a2d0457389ab0faa195c368840b07aa60a42bc902683d330c40f48bf306fe1304ac591ff131a0374353821f116a267c0fcc6c50b0a1304071889b18ae598c2d38c5918aa60a408341e989820db41e7853e8387088c35882ab04ce070c97c818505661df42ac81f903d25f9c1cc818903061e120fcc76107e211ac3268ced03f108be4f48f4909ee1a52115c7b905f21eea104c6cd10261de44a241ff8e621cdc2aa812e83f742fc49d919f16dd07e63dd825b21e1009e0138600839b326c2648c07133e30e20d9caeb16ba12ec4b28b8882e710f435e89f082db16242724147854e0b0209bca350c9a1dec1ed8a710c610226253886e806305cc09b8147015a143c08380e318221d0c018816d180d00c6287813701c61d0c0a380ad182205cc01887cd020e1e04b0b873f06ca0adc1638beb011204ec0cf92d282e704dc0a380ad0a1e00c40838e2703922e94608817317e6067c35292ed01d6301c5f59617020a04641b28b650c9609ea0b9c59d07a619746aa827b18320f040d88466828f143c09b81730392389c193803124f2041c0718ba5180e051c3b48df1182216a426880c70b3a197460c869f199a11f45f54173806249e42878137020e038c6038743000630440b6c5a909a2031c2158beb06d60faa044c4390d5e262a018c00318222ffc09b80e30a1e00c408381b30b5a18bc4b987f1277e104413d40318006041c0d9836b0f9204dc07180310a52143425f85270a4604eca4782bb06321d1c2d68437216a22e445e91031256209c46184250ae61c5421d83a7154260b418e819103f2481a018c1b3026e038c001810706d607245d282bb12120c6446288eb074e0a740b681cd02764b7496990b5067219ac34f86a50b0a06ac018827b011207ec5ba817318a907ee18783ed09622e2499e8c7e839b31dc5c295f30b6619f434f91dd18b105b608381b3000605b409b80e3020e06cc1b581c9174a0aec96e90b506721a940d5827b0cc602545f941b3800606ca077ce27064e046400480ef04f653749df897f11920eb4b4691d91cee58340a791b92d0506ce2878107026e038c5f58bff0022046413d93bf12f645649d08b650a260e3c00480ef276e17545d285050332306435583e10eba432414141a198ea310a0ccd3bf12f222844bd886d0e860c640d8847b12ee092c16e82bd0c76563a0b6c13b182105961b595f0826f04dc0018dc7010e175209bc50f0c0e30646e385cb0b4602cc0018749018f2fcc6039295182102ce6e385d110261f3405940c18422041c06080c70eee00f43a083f8818f084493c834d06620e540fd917b0b46143c3038c19020e04ec3a4880f17e503061089279069a0cc41ca81fb22f6168c62b84c90252041a01ec4d10422041c09d917b0b460d341b282bf271622a447d9399007a26ca05ac5a9027613443b482bf07f203e41be938b115223ec3c440ad8006158a03ec107027606942dc407b8efe07fa029c07d249a01ec504400380a6000c401942c8007031c2c991ed00a61aac58b87cd028e1fec1ab80b50005014e3e684db018e1d7434a859300a627b419e827880a7031c3e684db0eba) (ReplayFast.packedGroup 6 0xc40838003191a2f3c6538c3f27560e3c0ef88ad170a3de459b40138062371c00185d5020e204c19880c10dfe323459b8165179d001600581df0ea6004c072803b27a65014005801301ca371c2a0802500921d4c936839d045a041c3e88e650bfa0a543128a8700420194034923b05c2057c6fc8053005a00141154021804a1d4c0ef800b002603946e3803b13b639943e88049150e07749e983d9004202a4aea839d0c1a16149368a35078208b41b2930b159608ac3b18107031e050413f86bf006e05da002c0050f0e1e6c3cb8eed0716391c715812b09060e94633872a80931d4c00980e5001613fc01dcdc709de397a012c01301ca17f402740138016077c00980250076104cabf403b8076077c0058013004a175c02487530fa24f4c0b5805f01920d440db405f8d9e1a64105822480933dc401dc1df0016004c01285d70ea600ec8e4839d009251ac02f84ff220e0a2c7c540498d9e1d4c32686570cbe526404680a3052a053427f403b83be002c00980250bae00ec3d7805f0fa20e7400580530091017e1ce829508d5014e98585a080931b3c3a9828b03ba3e2c046820f09fd00ee36787530016032452c83b90b42023417b84fa804b1d4c08387d10022204c1a68607001202cc09a89c50f6a03241dc8365001e2b2c2d086332d2206f405384ff0b0a28540a88031031e06cc10e829f1b9e094c07c8c9480271d4c00581df0fa2131426384c30026371c0088813069a181c00481350932125409092090f6a0ee40e893330dc206a40538233068608ba009cc710bae002c3e88169018a1ba437687bd296e00ec213400b80de0d3400993390bae002a009c06f069a014c3e88013004a1ca4398812f0e621ca42af855d009245fc04d805f0c2101260cb8049024d004e029806f05f61e8c3cc812100ea1f4409781df002602c4039818a80eb110435784c30b3a534c0d140138aba1f443d1879900de3dc434a81210f621eb417d9375069a014c0ef8013029e092c01a819303be01d2009ca3f032e00d436787d1114a0f2c0ac80d70de60284009809c816350140aa406f80a602c4067879900de1aac3ea87d109e21ccc06b815680df077c0378035019e1ec48e4819324ae01d2067c06f24ae0342058c17d00dd02760928aba80df014c3e8809d10261e643d1839b2c1a077ca028e330fa213bc037409d80a6027426284c32042014c04e8dc718e21314b06855f2672033c01d9086813b014c0698dc7023a157c1ce809d0161034e02981df0bae02cca0285d72c1a055400887d109d61d4c037c153067a1a52029c0532c1a014c03780e526720522067cfa3073902c67d1870680df03943e88053021a01bcb06804e80df15742af8813170603943e88053021a1eb43d18799020e1f4403780b10d2a0cf4b068268816313b42778e5f05ce51dc1318455001d01be7d1910a80a7077c3e8803524ae064c07280532d2a1d4c03787990f621bcc37e86e7025e472420f8197016201d2037c05324ae03440874053a4ae15740678b8301ca00d43e887530abe034c3cc80531da638d419e93190d2a13bc0aa40538ea61f44067855f01a61e645c1803503be014c34a8d051ee1014e51f87530f3204843e8812f0f5a00d416680531f1e04b4037814f1a0a0d22037c2cd0e7a1d4c09091c901ca00d40c9815d0fa20cc41fd8a3522d20864626812500de06b414f8f571d723c3c08b80e8835b2c0c2058260825b1abc2ce97d307f60f32029c0350fa2014a069cb8301ca421c0cb80d3024f290c0f940cf806a1ec43d0809706c2033a087c03503be15743a99695004a1cc402f40d3804a03460ef8035012e033c355836100b6195ca4480d10d9e3eac1758a5881a31e840728b8305e21c1caeb9086819f077c01a8097032601d603a8081a31633a40558a97010102ae2ba8caf1986308464d8b49035a2f7a012c1df006a025c0c987d122d60d1c343868f04e604b4a5283af044e5a5449c87531ee21ce434a8763004a053c6ba807519d2462c7398081aec65d7a03ac1df019e143201bcce9231657d2012c7d103be089c34c861f00ea07bc06884b1006a025cb4a8939053a1a1c09694a504e608cc10d826b021e00dc01280d301561f4c00781271802161401a8097032605740ef8179019e0204352874b051a1f748a5897b12f2221c4508623160658b460c417997be14345e38235179d020601a819303be033c352874b0fba25ec0408caf02f23042040c8e90d4a296cb61808116850a367cc8d391d56340c7c640ab806a02aa135c18b22fe174a113c7d1279e2f0c6ae86610f3a1e9c51f812f22fe03940c541dfa56604641138dc703be021c0724227851a0a3c8678bc9044e0d5435882912b3e09aa148cbc9006a1ac43e886e710a50a3e5e490cf0d624acc39881192c760d84acf8c9c851b4acc0ef822706aa0acc35887512476225a13bd2ad097d09d648984e282cb059461993aa84db14347f3850e84cb4f4c007425b89c639f4287424d849a496a12bc36d0669084e0c98b6e83f32e445b98b6483ef2dbc10e8b0e83972d942e68bea815b02b4a4f403d8b5a14a2007c4c1007a003c63241c386b6070a01ecbf3007a293452880e30e860c443b581951862046458d92f12eda21744bc806316ea2284645892b020e5c6ca628bb708324eac05d41958ed60c443a182bf06ce))) (q (ReplayFast.packedGroup 6 0x12c39f89a7056e014c2e796f11bce0d94a4580251f6201fa029c10700620f141b8876b06224daca628a3d14720c741d38419054e179a025c02300724efc4bf88c912f224ac3a180090f0e28045028e27174a5db43b5819526d653145ae8baf08325bc4082838f020e03bc1b888890322179c1d34039804600243c380391402281457b8119175e06545d2403989b21e044d38039020e00c402580730d62013c00790cb12f225cc4bf8c8b22062324c3e800f0d9a1f340d2817480731e043e6873f05920b2c15b84d9134e1d0c366815d2de2379c1b2802500020c4458782130d62013c0e3800f188617bc4cb829d188a0614516402597d6022c0a18b648047301c2648009178e1d0c5328a61000606541888c3903be5c6c29d8b2a8013008c00487470006009461c81df16564bc40cc897919261aac3ae9673180d00960118a6514c200240ca8c06804700e4004802305761d1cad683691172050c4508c8b125600940ae8001011500e6004802300720574b78800116c900e63a3800900460c64083803106d61dacc0996cf07fe60447da80db115223144b18191216a48c41d387df2989008e01180090e8e1e1c01c811916de2fac20282ab0446060404a97a1188606ac8a987f08073008c0298beb00721012029c0090e8e3e940c792f112f22284645892b004b041c3a3887f0061008e00487470006008c61f81df1f4a0c6413d866f020d008e1388023001e00940048787007204640c09187188631d431487f080730ae4186876b00121f0c3a3803919d21f5c4bc88a112560b5c16c97eb151607f409184192b1e152406c890d062a21f4973402597d63e94018402380121d1c00186a50b0e009401181df1f4a041c0c787dd043a25ec4bc8a5b006209c41c3830d0b1e0ad2011c4350b0e1a9451e8beb186e0c64ad5876b05720dbc011897310123be42f78231188a244431c86370ae20a8cc0040258012161c3a3929912f625e447488a1191624ac0128beb0c464dac1b78b6b01aa2042012c00303be3e940c781070b5a245a004c4c90a46149c3a386cd0632143c3b5800909760094083972509c6096c7ed82212e0614bc238811f0a05009600484bb00f2003c012850f05720c6425f800302ba014c27181df031e00e4445856080130b4c3c38079001e00942878327063212fc00196f1020e0dc402984e303be0e3c004830b031e00e4a6e97bd0ac1014e1b88003007a14a43a3948f027618bc45c88bd113a322c413862316d644142c68102804b172c012805280f313643c080030a5201e4b0b85cb00460d9427a87670a1e021c25d96f1020a041ca47813b11722a8464585432ed22daa03cc44d05a61e1c18c850f0ed60ae4193808709765bc4083837100f2063c03e838f001250141858e8703a6537417e8fbd191608ecb5d407d85a61e1cb7883270632000c294807d06c63d6a03cc003097e041c01e83190a521e1c36687cd02320aac11184e300fa3d7485a8f5f035616f4331809100f1021e18c87810f0e0dbc04381670232138cad689af1172163c27a40878572000c29484350f8e0b4c11b86a91292222c27a83e10ac101fe3a1876b2965004e043801280571bfc1ad807f2fee00aa046d3a722ba48aa045c6a50d3e1a9c0078c1903022c0a03dc77f0eba00ea03ac3932fcd01263bf8017014a056c02440738ec21364b0b85cb050624641ca82cb05920fcc051802880df1dac645892b0f2501a635880030f9a0aac4378185076e042c9a4406589ba27a40f1807a80bf16741f683d703821142012c7cd107607c4012825d0526066c4ee831e80a707c40f5404f86b619c2019c4d90f021f3439f85f9019a095401940498f9a073c10684808077191c546926d047900966e385cb0025008661c9297187d006e27c8c3880270d346e385a30c0e204c366800306ca004c92b8211072608240c3801b009e003c010803b0d3a1ac40128c39187e138c5b78beb186e17cc0fb877701c100ee3268a35298e10748134021801e04cc0248025004200ec02f858500a500ee15f800f2dae49fc01d8b7b16ba49dc25d405f917a47fc413897f24561c3c268889f0991014e053810102aa157ca848284809f16742ed404998722dbc5d78417186d006e00192570aee082440982111b8e168c3038049187230fc2718c4316de2fac61b84370e921a7c94a800f00361674622815712920d6c58740498ec2082440982111b8e1de430386cd00061f34024800f0d5e006c12f859d017e04040aa8077012600cc07f81e719da0bb40dd80b68093168c226802506b6054c04881e70abe15749a782848077158463f8b891f3a0bca012c44d004200ec012856118fe2e242c88f9d236a0bca01dc711057e00b6063850e804b1a842ef8025097e0bcc25d40258b0e1d244229295165500862268c770a52329c6088b8508621b247ce848e8027371c2d186071026000c1b281070baa00c4059800f00261d8401086ff080e03046468529194e2cdc3bb80f91f3a1d242ef821f24a25ae404597a5117622e426781d30b0a21b447e84fd0a0211ac2a183c11952145c30985f480431d844098003071e077c002800b058e0d44c1e8a550da60d2a009c607002600840098dc700061754059800f0062041c2d1860702ee462c7ce85870fba4a544bc8c3919262f1c45081df06120ae423d82168043) (q (ReplayFast.packedGroup 6 0x4ec449875300124cec45c8c8b0022168cba08297183a456c5ef80f119921dd49d240118002224c0fa8264801313642fc800f0d4a103a001c001195e14a407b8bcf134e4cbc01f8c3e8003000400980e28003000401880170002041c0048003002214a45e793ab037e22a461f882303be4efc0c74011802e1e1c1938e270002041c00485a9016a00643a18011175e03b41b88deb1be216f46ef40118032002400081070b52134400b87871c4e000c0ef8011031e1d0c0008107001203e400b87690d9a0dc49df8979191623f4495830308de4eac28c94c50c262f6200cc001020e002405a80170f0e0c9c71380f90a0a000c3e6850d09c61d1c0768177002234c43ae88a2802f000408380090006005c2948031016a138c00880e6802f0004018874300120004083801725da003c215859d0ed20fe407c8fb114720f8c1b8802b0a86151c2a2818f09f61d7c35393bf2eda0f046218979051218f431a96751916051a00bc003000230443a18009062206fc61f81df2e36063cbb68b84800300640048769000600040118017037e30445d2808b1832134488440178002008c3c38017023200643a187c300121da40018baf187e310c63084d10bbe4cfc3f84001804a1e1c00b811900321d0c0ae80090a0a000c0278049001e00b4000801b186d00b62828003005a3042012c787002e046400c8743001214140018025009e071c0178c11097a00b65ff85a5005900be00c815d001e432c4bd91fb00023114621892d080900963c38017023200640ae8023004a000462281a1175d00963c38017023200640048769000630445d2808b08ca2faa011c01700321d0c00480030302003c0118c11097a0d745ff402380321e1c0ae8181001e432c4bc875d02321ac40009673175d005e00c87430f0e00242828003004a389c00b802300c60e4404282fb0b4600cc35a800f005a00bc86540338f0e005c0118063004a389c00c8743232225ec436802f174a2c0c60d979b183100be0048769003205743a1897912561e442a285470f1e25fc464932906de49144e189bf2dca0ea200bc787004a389c00b80190e8600243b485050efe01ec8c88979114224ac3c8878f0a8618cc11e926d005e00cc03884fa80672ebc5878c4318c211ea017c025003200240df8ba5160633e460c4025802e00643a187c300121da428286cd00061f343b096fb00461dfc03d8ce9232225cc01281bf18222ffc0e58c1909a2177c41b82b7013e019434a402580321d0c0048505002e5bec011807b232225e44958ce90efe1d843b480031f6230fc5878c370036310c42e912709a21694a5f800f0a8618cc2c2982f07f608f2011c017003200240018023187e2c3c62293bf12f630dc21b85a50921008e00b80190012000c0df84b5043e2c0a00cc009000614a4268801900221dfc28784e309ea178401184bb014a12fc360802502ce5ae48f387470e8a003c2868561013e017a012c0230976029425f839300321dfc3c386b12fce00941ad880a8047006400884e30a1e0c443bf89af09e9006600480030a521344282802302ce005c00c80330ec25bec01c84e3007600bc2b0403badf6138c2828761053e00ec27a856f0a1d00ce011816700320a7c10e8017097e1b240018529086e1f1c004850d06a615841f084f5066e143a00cc02302ce0024001852909a21f1c3b4878700c6138c019850d06c61d1c18c82bb003220dc07e889d0c66498c23d81ab242a1582019c017001214143b080330073177c2f08561007613d2019c76102ce1e1c03184e3097631f40048017097e14140198561055200ec00784f50d82479c287403382ce0024001852909a200be3a296b90a1d008e00480030a5213443e387690f0e1f3408c84e3004612fc0128761009e071c1ad800f0ac2009c2ef86a10e8a00cc4f486950a1e0adc1888367008e505c4de81d3005d00ce35880030a521b343e6807728ba056425d85850442080a012c50d0a1e000c29487870232138c15d8747086e00242d2876909a246fc09e813f0632149c1b39111217222a491882ff03a603d4012802f80ea12ea012c2bb1fb60bcc0ea85e3005d008e3c3811909c60024291852702ba1da4b8584bd014a0d9418884bb0442008c28687471cfa5c0c2978471040202e467d4023814a12ec3c3811909c612f415f81c7009215844cb84f480131f3400480230f021364012850d134e00cc0b880728067009401187cd00121434287876b0f0213644d384e30e7e0adc00185290f8e1b3425f843700660574b788de709760d9418882210d925dac0b3804f038e003c2b085df0d421d144cb97a312b620d44ac84f512c222b426b806f03ca449a019c025097e008c004850d0a1e1dac3c084d9134e138c0838311007200f4019821b043e059c358835b05660aac3c087cd0e7e0b24165824913d601a413385530aae19ea019c0030a521e0426c89a709c604ec3e6850f06fa1cfc15b876112de22ec45c88bd1e12322c41384f505fa44140f081d30b0a00cc0d38e2f26d900f600180250a52008c3c084d9001214344d384e302761f34287837d007a10dc3b5873f056e19b44b788b9117a24ac41391050ae6161438796bd265d00e6001852909c6041c25f86cd0f9a12ec1c0869d02e900963a1802309b21e0436687cd00724efc4bc897312fe322c49591031192) (ReplayFast.packedGroup 6 0x38c3a180132e6a1d9400a802316de5ddc58740238002001400980e32e6a186c00a80dd062500563b2874306b60054afa86c716de01545ae40158d4a1a7c0078181188601545eb40138002001407181df002a186c1a880130056008c6579201170900ae000976317220dbc61040158002077c00280e30ac6139425d81672f020a7c2868015012e60f406440238002077c198800501c61d0c30d83510026008c5c88b4917be0c643254023a75a48041098296802700043a18987130a24ac41193b525e246442058b4915ee2d9c8ef40058002004c1989735000a1e1c0018023004b139425d850f0d8e0884a5640238002008c5c8802b004a30841589623198500960008025172100ae0008b9122b6009666480010442020c60e8c2101e2075c3ba8e7e8047008c01586bf004a5cfa015c00100462e143c384d90c1e00ac5ad87f522e217fc00785f916b900ae6698aeb07a62d942f8899e804b456c5c540238442113c36394ad0115004e00080050a0a1e1c001815d0426004c62584e30d8e13643078beb004607ec5d789730bf2003c2f993a680470004271874b18962fac630830903f6195444e81628027000400287870006084c3be81df0e5a008c5a4805702ce2bdc58186c70ee21944009800e80470004002878700061df43968213053e008c272850d0a1e1b1cad340238002077c002878700061df4396821300462f7c48e8c2080471a9c14f821d0d8e0934011805b0356487c11f94731101008e01b918b0ee208fc60c81b1174900163c380030012093401282130d8e001400881df02ce2cac59b876f046a008c2059489006d0046a768c39187e138c00891c0804b00043c3800300120cc4b9a8001004a00bc2278515005a1a9434f85850056003cb888b830bfe52245eb402f96f62e146558235238217c44c2948910461fc45c4402d8d8e113c110869f295a00ac5298c1880571a94007948919d1009626485bb09761dbc53c8221130a437c8f5850e8047008c00440058012084c363824d000a14a46468c3f0d4e1dbcafa8e550e9600aa002c2130012001426485bb0ede6254412898903a6456423584f50017488c287400580020024109800b046e4344002800e8017002410986c7004a002c27187d1058e0d4404b8a150785002e8688235001e30e42ce800a804b00242c2800b29da30e427185f30ede522411c8c428017002c5474009800232bc64d84d109ca00240ef8c4b18421ddc15f8367004a179486d800109ca1d2c3a48bdf038e330a012c00119361394a448daf198500260008caf09ca2d2400485a3245e006c2f28025006a312c5828c20804b0004657801b001e2d242ba802d199211ac90c80252d2a0912016c001172210d427286a712923082012c0011722006c2f2800f09ca2d2465780251992298c225805b12f6450a012c0010136006c2f29219004a0004326877b072e00045c8875309ca002c3dd948519da016c0404025800219343bd84e516922e4414f86a7004a312c9ba83e101010096000875309ca0da402c902d203237245ef84ef0762053c34a87bb03fe062a00dc0a5063e026c235864d2e663daa004c00109ca2d246578c9b09a20024625801b2912330c2ef87492d72308200dc001195e326c26884e5001e17940464009800232bc64d84d109ca00d40c9800900360234007401b8002002c2ce9489151e02aa004c001001613942c285e5151e0016a44808080070004071800318e2175c00481df0016001400d8a8909ca32bc5428c9b169200945ef874b252a003ca4480aa804b041c07183510196014413e90791e4a41f49028161017a105407982a518cd006e000800301c60024002818d03be31c4083801b004a323459b83792cc60a044c288c910460ea486e802b860e47245e740258002038c001801b001200140c68c71020e00941bc828111920ea418391c9178e03dc603402581c6000c00d800903be041c012818f046a598c2c38985001e208ca44918b25e1009600d80090047002c11a8585151d006e0008009000a175c63880170a1a132488b81070a1e0c949e580f906123c6a00bc001261500260838009002e14a426484e302f6143a00bc001001231c40838017191a30fcb3188bf06f226145e78823079e1fc40c781c7194d005e3d48c392cc6004611a89850be6208ca44913c80130004638810709ca32bc64d8c4b06d604a4560800f12e652248a040038002041c071875309b2183c00180110012005c62584e5195e2f7ca47874b23fe25fc44f8264801300442878beb0012304200bc1070006004400c801704ea14a200ccbcf12262eba00bc003002e0064a44819e8033041c0088c1106f2244c62184750031005e3a581070006004400b800f022630441bc891312e2310c00ccc3716e2456c62240179822000435287dd12e642fc48881070b5e48ac38a88930fe5004600084d90efa269c0098c210a1e224c0458c11174a003c0cf85af00ce1d2c1034003800213643a9877d020e224c00180110fa2077c4d38ce3031e170c1668013001e005c9938585003216bc628850d0ac20c24479847a803300042728bdf033a330a00bc05b0cae196c90140138b3a226a008c001020e1df426c80030022312c27185af01ee618c5d791710bf2003a008c1070efa136400180110002244c27240118002041c3be84d90006)))) (q (q (ReplayFast.packedGroup 6 0x4010401781c6001400c8035002e003c00e90ca8033000407186451256186c0118563000a041c42b827b03be53dc1ad863316ae0062011c00b01c60014afd810725de2614411802310ae432c13d8895001d008e00080e3001657ec08392ef131a23244c38c8b131223b41bc85930b7e14143b28563000a12fc362802304825bbc007850d0b3e143c193888507524e946478f60804700042fd80e280170004071800b001a008c08392ef130e261464591830646000426485630a52175c72d802b086e10d425f825d001d00ae00081070ab6138c985850f27561432011c001001600860718005002700d42fd400d800213242d185bb255a15b2005c0e3001a003c8658973217e002c009810718264bba009c0010016038c006800f000a00d400f90cb12e6440c85f98610041002e071800d001e432c4b99103217e00142c984db0016004c01a857d0b464b5cc308c3680270004083811b25dd002e00087cf088632e443781070236002a006d1d70002004c002800d002e007e0528b82802f0004002809f01c61d0c3b285630c8a005c102805f232200764b990bf2206618cc308bea802f0004495891f0b3a038c3a18563000a0aac11194f7011e61dc319964d203d00360008013020e304c2eb837907320032009c00101c6001401a82410232041c609800b90ae09ea002c001000a002c009802b002e0074365801f002a008c016802f130a208c3f88b410d5600c432380ad0ac61c041759214806311aca42805a805f467c581402d86ee1b1c01d870b0071008e00080050056005c00f802d0062008a016c36507d1008e00080050016004c0158017003a1b2c00f80151692008c2b180e3012e1d0c616864a804700040058005002600ac00b801d0d96007c00a8b490d4e11ac0e98871111a208c441921f0356016c8a0401f8002001400580130056005c00e86cb2e6a008c625801f005e00b4661800f0e9200cc2d98c868067171c114401f80020014005802b002e004c00e97350046007c018c6c93052321a00fc001000a002c015801700260074b9a8023169200c462580010d4e0f3caf9888d17be21c40da81d3003d008e3e186c7004600dc623821d23ae003c01d870b0e261dbc9788583006500ee363973705361d0c0e98286806f1b1c5878221295a2c0a011c6c70d96008c016800f0d4a00dc32895f5175e1d241278c42806f1dc45f5402d8b2e05ca011c44f0a2a1a942c28173001d00760008cc9003a31142278c470a2a1a9434f8b430b0a003c65e978521ca325445f8bd8803b008c016801d168500b60008cc906ee1b1cb9b8e550e960c1c8e48bd88047000466487711835005e000802b0026002c0028107002e33240118c45048e09ec43597f51901008e0008cc90d8e0884a568c1a802f0004015810706ea002c002802d002e312c1108023005e330c3a4869f2c723082017c0010d96093c02e8bdf001e1d2c15d86a50285008e002800b005600b400b8031005e008c1f0403180021dec84980e2805f0004002800b0056005c016810719861d240364023800209640024017800200b436580150482005c13d800f17be087401183e11986090c36497f5190d00b608383750d8e00b4017827b10d600c4019801700460f8401b918b00731d9497880e312f611e423540238f06008a019cc3721ce30e2018d6630b6a1dbc4c388572e6e23f407187410e1e04da017c6cb002a00bc621824f175e03dc5f5402f8e921a7c3f895f512e61dbc85f8c392362439c61b402d889e1a948eb800e80570004009800b000a2e445c5802b2e6a2dbc0168b5d0062041c019802f15d500ce0008b9119a60f3cb9f898521ce598c5bd403180020014005802b16de2e440188aeb19a660a4b9f40318002002c0098b8b00562dbc0168b5d172200be1278b8913722d92016c00103f100ae000801317161b2c0058b91000a00540c9827b020e0de400b8b5d21ba25cc85f966323622dec8738b7880270004005800500262e44016810706f2466c4c2882300562dbc123827b21ba09645ae402b8002004c0058b91005a041c1bc8b7117121db435f90fb086600ac575402d8002004c5c8876d0016064c1099735311a43ec5b8919b15d62e240a2802b96ba0d6c529861a8027001400995fb000a004c87387cf2c221a143468174804b164c44d401380265fd4002402380020c8a009c001001600140099735004a008c00986c30bc21db48b7898923ae5844007842f0d4a19443f38bae804b004c36185e1004a1db48b78989130a208c3b0859309b6475caf59611001e168c21784470a021d5c35290cb008a1f9c1ec80e314a62c3a012c0010026008e6258c9b190e24cc61040138372000400e801317be2f1c5df89d71749004e00086c30e96004c64d8b2b0eda1a22009c0010d861dcc2c991d704f2003c1b28651190e0cdc610400b800212ec27280050026138c00580e30232164c0b387e32f021432005c001000a004c27184e509760ddc01184f5233626244c39159191600940058166804b0004272963b0a1e075c136402380021394365846b03a600540b3829b0ee2143a00ac0c30d6d004e0008024800b000400280e3002617ec00080132e6a001407185630e86186c00a8b911896008c1ad8bdf2be6260434f85850bca12146614023800208145a481ed25e1005600080050c36) (q (ReplayFast.packedGroup 5 0x16740058753002e1554002803509ca312c6108bdf0e96020cb67864f183a360c5a483f7076a042404f910d0051005e000800b0ea6001401a80170af2008c2aa84d90386226c9e98585001e001c2728c4b1842010c5a440078002002c01684e3000e14a40b38719065212fc8ad84f4805b002c9d38973217e00b40198c3f17d625c42f5915b186d00ce005899f21f615345ff8031a2b6306a016cb0f133e2c0a011c00b002e15e40028035001200740108023005600bc00f840b160652244dc8b40803f0004002803500160024017801f005900be0059569002100b6353800b06da0b1487d854d043e09444438bff033e306c357864d035d00ae00684e30a1e09440b340238d620aac111835b01325f9c0c28fa10216106a010c001003a0014011876f0032003427180070a1e423c3f98e1d057e174c4c2808921be522c0b3401d800216142ce8023001e1dbc01086730032003400385290fe613449654019846a30fc4cf8c10802f001401a800b0032005c39787630ef60074a3694270bf200242c2800f0046008435f84f5046a32a2011c0010399008652b8529149630fa00ec6d10abe15743d0879d1f460cbcc048707014a575a00bc0190ea6005c2af855d013201ac52187b680331df42aa80178132079a009c50d09be05e2005c001000a038c0058013006a424a00ac1810389004e000800b09ca186c07187430ac6041c0098015193600641918351195e175c5ef8e5901da308200ac0010016038c84980010016005465785050026041c272861b01c61d0c544811906a2005c13d8bdf0392003c2f2819917c625e44bf808d198604e4450892b11921c5444983170541005600085050016139407180050da2475c00790cb12f2006400a96ef04f62f7cb08819918421a14c188cc280330004071800b2125005e000859d0016139430d80e3000a04641a8843f04f62f7c1eb81991985004e00085a3003a00042d181070016139430d80e30ac64ab46388caf0a0a136408a8cc90ece004c00785e50d4a432c075897b12f2312c47488a1191624ac1a88bdf218e29b405d8c208027167487989f71aaa0854345400b81c61d9400584d9002e168c00987430032041c14b837900424ab408a8ca90d7e24dc5b897370d4a329c13d8181001d008600085a3003b50b4b9e40198026005c00580e3000a00d4afd801900021d0c84d90010b565d3c61b4019814a0012009c001002e038c00280130002168c083816d0b6e09da00bc00101c61d942b180170032041c1bc92ef130e26344508c8b1256232400e850f03b6167c28683a707521d1c31190c716ae01349d2401d8002038c00b85fa8033) (ReplayFast.packedGroup 4 0x267a009c001000a007c11182ab046e003c0058015002e0d9401a86d111360024010802f00321f540ee83c10962004c6308023117e2dcc603402389920034294850f0ede0cec1628041015e510c47493a52a6a04c200cc0010016226c00282ab0446008401785750032132429485610a1a15ac3b784d110fa5d12010c6b10ea60d6c0c2802704ce0acc3298ee6803f00140058015002e0d9401a801f11360024017802b0033003cc4680211372067c00c8c06804300045c98067194d007e00280350016016c3ea865707aa007c15682af147e02dc0ab860d02de0b8ca35401f8016001436881dd0faa0f5400f8197014a133200fc0a52a12055200bc593031257aa00ac00b0ea60014368802d003e1ac415597e7002a029400b84db2c2207a4223911900b644842804017800a007cbf381d3002a008c01a801700160024010802f0222067c18480fa803f00b40118005006a005c00580292912475c0048021005600bc00f918b2e9e2c0a014c005006a005c1028363005a002c014826f2bd600cc2af855d1f4605fc1f24033805a00a486b800a805b008c00280350016164c00e80088053008c002803500160024010802b003e102a011c00b113657ec26c800b0aaa1df400280350b0a16740078023000e0aac05281d914ee3f5cac040238002))) (q (q (ReplayFast.packedGroup 3 0x5400b8035000216140058005003a070c00340198002004c2778585001e00140058015002e0d9401a815d0032008400f8c3f09c600445f586a50e961dc4030918926ce311461b85a30229007e0008021000a00d400a8017003231840098585001e15d41b2815d003e14a428780270ee2008c311814b113a19d433c90bf220620dc3fb856704ad009e00287710e1e43fc05284be80471dc40118d470b4e134406f972b130a4262011c3090ee222ac9d288a90082159c88840218002001401a800b002a005c62580090106060c60e401f80161a942ff874b117e2dcc800919d0062301a00cc00117be14345d78ba509be) (ReplayFast.packedGroup 2 0x1584264800d0ee2177c3a684d12e561fa44c8400f8016001ca44859d000a005400b8365006a5c8444d80090022004c015800f0a7d004e00085a300362e0a007c823079e1022003c001000a002c00a801706ca00d400780130b0a006400384e51896002461081c3057e2d24839948a800f0064009800f000a)) (q (ReplayFast.packedGroup 1 0xa002c00b000e167444d8005006a003c00580072912005400b836500120044006988d231645ccba7808b180e2e943b78ccc801b14a4287850d0ad6) (ReplayFast.packedGroup 0 0x1000a002c3c380030646002c3c38005004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42610 : (runProg 6 (evenMask 217) (s42610,get4 s42610 0) p42610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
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
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h48 h64 h71 h74 h77 h78 h91 h96 h106 h112 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u7 := (R u71 Z281 71)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s42610 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3255,(R Z7611 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z989 4),(R (R Z4285 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1816 u67 67),(R Z5461 u91 91),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2601,(R Z6542 u30 30),Z2601,Z2601⟩⟩,⟨⟨Z244,Z3527,(R (R Z7765 u30 30) u64 64),Z244⟩,⟨Z1157,(R (R Z4666 u48 48) u112 112),Z1157,Z1157⟩,⟨Z1973,(R (R Z5733 u48 48) u112 112),Z1973,Z1973⟩,⟨(R u117 Z2738 117),Z6826,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z518,Z3722,Z518,Z518⟩,⟨Z1365,(R Z5090 u91 91),Z1365,Z1365⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6026 u64 64),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u120 Z2907 120),Z7220,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z741,Z3880,Z741,Z741⟩,⟨Z1567,Z5283,Z1567,Z1567⟩,⟨(R Z2346 u77 77),(R Z6346 u64 64),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u121 Z3037 121),Z7431,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R Z7647 u30 30),(R u65 Z30 65)⟩,⟨(R u53 Z1038 53),(R Z4327 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2648,Z6592,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z322 71),Z3566,Z7821,(R u71 Z322 71)⟩,⟨(R u32 Z1187 32),Z4730,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u71 Z2013 71),Z5808,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u53 Z2759 53),(R Z7042 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3750,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1435,Z5135,Z1435,Z1435⟩,⟨Z2221,(R Z6158 u74 74),Z2221,Z2221⟩,⟨(R u121 Z2930 121),(R Z7250 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4067,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1612 32),(R Z5318 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u78 Z2394 78),(R Z6400 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3088,Z7472,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3412,(R Z7686 u64 64),(R u4 Z144 4)⟩,⟨(R Z1100 u30 30),Z4402,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1909 117),Z5564,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2690,(R Z6652 u64 64),Z2690,Z2690⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z3613,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u57 Z1250 57),Z5003,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z5841 u48 48) u112 112),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u53 Z2818 53),(R (R Z7128 u30 30) u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z620 u14 14),Z3795,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1478,(R (R Z5172 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2241,Z6224,Z2241,Z2241⟩,⟨Z2946,Z7290,Z2946,Z2946⟩⟩,⟨⟨Z899,(R (R Z4162 u48 48) u112 112),Z899,Z899⟩,⟨Z1712,Z5367,Z1712,Z1712⟩,⟨Z2439,Z6450,Z2439,Z2439⟩,⟨Z3105,Z7520,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3462,(R Z7729 u64 64),(R u68 Z168 68)⟩,⟨Z1121,(R (R Z4593 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1947,(R (R Z5690 u48 48) u112 112),Z1947,Z1947⟩,⟨(R u120 Z2710 120),(R Z6734 u74 74),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3649,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R (R Z5041 u48 48) u112 112),Z1316,Z1316⟩,⟨(R u121 Z2121 121),Z5962,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 Z2891 120),(R Z7186 u77 77),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z708,Z3858,Z708,Z708⟩,⟨(R u78 Z1546 78),(R Z5213 u91 91),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2293 u112 112),(R (R Z6290 u64 64) u77 77),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7352 u64 64) u77 77),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z950,Z4210,Z950,Z950⟩,⟨Z1782,Z5407,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6498,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3200,Z7576,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3260,Z7627,(R u1 Z10 1)⟩,⟨(R u68 Z1004 68),Z4291,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R Z5476 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,(R Z6553 u30 30),Z2608,Z2608⟩⟩,⟨⟨(R Z254 u14 14),Z3534,Z7778,(R Z254 u14 14)⟩,⟨Z1162,(R (R Z4671 u48 48) u112 112),Z1162,Z1162⟩,⟨Z1977,Z5742,Z1977,Z1977⟩,⟨(R u117 Z2742 117),(R Z6838 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z532,Z3727,Z532,Z532⟩,⟨(R u32 Z1395 32),Z5104,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2193,(R Z6110 u74 74),Z2193,Z2193⟩,⟨(R u120 Z2911 120),Z7230,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z751 71),Z3884,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1571,(R (R Z5292 u48 48) u112 112),Z1571,Z1571⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6358,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3068,Z7439,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3339,(R (R Z7651 u30 30) u64 64),(R (R u65 Z34 65) u67 67)⟩,⟨(R u117 Z1059 117),(R Z4358 u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),(R Z5500 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2660,Z6606,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R Z329 u67 67) 71),Z3574,Z7835,(R u71 (R Z329 u67 67) 71)⟩,⟨(R Z1205 u56 56),(R Z4937 u91 91),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2021 71),(R (R Z5818 u48 48) u112 112),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u53 Z2763 53),(R Z7071 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3776,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5147,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2225,(R Z6170 u77 77),Z2225,Z2225⟩,⟨(R u121 Z2934 121),Z7258,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z859,Z4118,Z859,Z859⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5324 u91 91),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2414,(R Z6410 u30 30),Z2414,Z2414⟩,⟨Z3093,Z7490,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3418,(R Z7692 u30 30),(R u4 Z149 4)⟩,⟨Z1105,Z4419,Z1105,Z1105⟩,⟨(R u117 Z1917 117),(R (R Z5570 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2694,Z6666,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z372 68),Z3619,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1270 121),Z5011,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u120 Z2068 120),(R (R Z5846 u48 48) u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u53 Z2822 53),(R Z7143 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z624 u14 14),Z3803,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1497 u77 77),(R (R Z5177 u48 48) u112 112),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6242 u77 77),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u57 Z2951 57),(R (R Z7297 u30 30) u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z911,Z4170,Z911,Z911⟩,⟨(R Z1738 u42 42),Z5387,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2443,Z6460,Z2443,Z2443⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7530 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3471,(R Z7734 u30 30),(R u68 Z172 68)⟩,⟨Z1125,Z4614,Z1125,Z1125⟩,⟨Z1951,Z5695,Z1951,Z1951⟩,⟨(R u53 Z2723 53),Z6749,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3675,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1336,Z5064,Z1336,Z1336⟩,⟨(R u121 Z2128 121),Z5978,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u120 Z2895 120),(R Z7192 u30 30),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z715,Z3862,Z715,Z715⟩,⟨(R u32 Z1555 32),(R Z5219 u91 91),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2310,Z6302,Z2310,Z2310⟩,⟨(R u57 Z3002 57),(R Z7367 u77 77),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z4230,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1790,Z5417,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6514,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3208,Z7580,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3292 120),Z7634,(R u1 Z17 1)⟩,⟨(R u68 Z1012 68),Z4307,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,(R Z6562 u30 30),Z2613,Z2613⟩⟩,⟨⟨(R u78 Z268 78),Z3540,Z7792,(R u78 Z268 78)⟩,⟨(R u71 Z1167 71),Z4689,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2003 u7 7),Z5795,(R Z2003 u7 7),(R Z2003 u7 7)⟩,⟨(R u117 Z2747 117),Z6849,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z544 u67 67) u91 91),Z3733,(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,⟨(R u32 Z1401 32),Z5110,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2207,(R Z6126 u74 74),Z2207,Z2207⟩,⟨(R u57 Z2918 57),(R Z7237 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u32 Z766 32),(R Z3915 u91 91),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨Z1595,(R (R Z5297 u48 48) u112 112),Z1595,Z1595⟩,⟨(R u106 Z2380 106),Z6366,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3075 u64 64),(R Z7450 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3353,Z7658,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4367 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),(R (R Z5525 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2665,(R Z6626 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z334,Z3581,(R Z7852 u64 64),Z334⟩,⟨(R u120 Z1221 120),(R Z4957 u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2030,Z5823,Z2030,Z2030⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z7098 u74 74),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u68 Z589 68),Z3784,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1447,Z5162,Z1447,Z1447⟩,⟨Z2233,Z6189,Z2233,Z2233⟩,⟨(R u121 Z2938 121),Z7269,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z882,Z4133,Z882,Z882⟩,⟨(R u1 Z1663 1),Z5339,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2418,Z6422,Z2418,Z2418⟩,⟨Z3097,Z7501,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3425,Z7702,(R u4 Z155 4)⟩,⟨Z1113,(R (R Z4487 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1931,Z5579,Z1931,Z1931⟩,⟨(R u120 Z2699 120),Z6682,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3633,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1282 u91 91),Z5027,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2095 57),Z5856,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z7171 u64 64) u74 74),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u78 Z698 78),Z3823,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1532 78),Z5185,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z6254 u30 30) u77 77),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z2974 121),(R (R Z7306 u64 64) u77 77),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z916,Z4186,Z916,Z916⟩,⟨(R u106 Z1746 106),Z5391,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2447,Z6482,Z2447,Z2447⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7549,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3489,(R (R Z7747 u30 30) u64 64),(R u1 Z180 1)⟩,⟨Z1129,(R (R Z4622 u48 48) u112 112),Z1129,Z1129⟩,⟨Z1961,Z5719,Z1961,Z1961⟩,⟨(R u53 Z2727 53),(R Z6763 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z493,Z3689,Z493,Z493⟩,⟨(R Z1340 u74 74),Z5072,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u106 Z2173 106),(R Z5990 u30 30),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u120 Z2899 120),Z7200,(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z724,Z3868,Z724,Z724⟩,⟨(R u32 Z1559 32),Z5233,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2320,Z6314,Z2320,Z2320⟩,⟨(R u57 Z3012 57),(R Z7389 u77 77),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z973 4),Z4250,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1799,(R Z5446 u91 91),Z1799,Z1799⟩,⟨Z2575,(R Z6529 u64 64),Z2575,Z2575⟩,⟨(R Z3233 u64 64),(R Z7588 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R Z7643 u30 30),(R u65 Z22 65)⟩,⟨Z1018,(R Z4314 u91 91),Z1018,Z1018⟩,⟨(R u4 Z1838 4),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,Z6570,Z2639,Z2639⟩⟩,⟨⟨(R u71 Z315 71),Z3548,(R Z7796 u64 64),(R u71 Z315 71)⟩,⟨(R u71 Z1175 71),Z4702,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2008,(R (R Z5800 u48 48) u112 112),Z2008,Z2008⟩,⟨(R u117 Z2751 117),Z6871,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3739,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1407 32),Z5127,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2215,(R Z6138 u74 74),Z2215,Z2215⟩,⟨(R u57 Z2926 57),Z7243,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z3971,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5310,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u78 Z2384 78),Z6382,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3084,Z7461,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3373,(R Z7672 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,(R (R Z4393 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u117 Z1900 117),(R (R Z5552 u48 48) u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2675,Z6638,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z351 4),Z3593,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R (R Z4972 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2052 u48 48),Z5836,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2787 117),(R Z7115 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z612,Z3791,Z612,Z612⟩,⟨(R Z1472 u30 30),Z5167,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2237,Z6206,Z2237,Z2237⟩,⟨(R u121 Z2942 121),Z7280,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z890,Z4143,Z890,Z890⟩,⟨(R u65 Z1698 65),Z5357,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2423 u48 48),Z6440,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3101,(R Z7511 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3441,(R Z7717 u64 64),(R u68 Z164 68)⟩,⟨Z1117,Z4518,Z1117,Z1117⟩,⟨Z1939,(R (R Z5680 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u120 Z2704 120),(R Z6705 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z396 1),Z3642,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1311 u30 30),(R (R Z5036 u48 48) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5866,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 Z2846 117),(R (R Z7178 u30 30) u77 77),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 (R (R Z703 u74 74) u77 77) 78),Z3837,(R u78 (R (R Z703 u74 74) u77 77) 78),(R u78 (R (R Z703 u74 74) u77 77) 78)⟩,⟨(R u78 Z1536 78),Z5192,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2276,(R Z6270 u77 77),Z2276,Z2276⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7342 u64 64) u77 77),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z938,(R Z4195 u91 91),Z938,Z938⟩,⟨Z1761,(R (R Z5398 u48 48) u112 112),Z1761,Z1761⟩,⟨(R Z2451 u112 112),(R Z6492 u64 64),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7567,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3500,(R Z7756 u30 30),(R u65 Z208 65)⟩,⟨Z1151,(R (R Z4650 u48 48) u112 112),Z1151,Z1151⟩,⟨Z1966,Z5726,Z1966,Z1966⟩,⟨(R u53 Z2732 53),Z6790,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z512,Z3716,Z512,Z512⟩,⟨Z1358,Z5082,Z1358,Z1358⟩,⟨(R u106 Z2183 106),Z6006,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u120 Z2903 120),Z7212,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z737,Z3876,Z737,Z737⟩,⟨(R u32 Z1563 32),(R (R Z5261 u48 48) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2332,Z6330,Z2332,Z2332⟩,⟨(R u121 Z3026 121),Z7416,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z982 4),Z4259,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1808,(R Z5453 u91 91),Z1808,Z1808⟩,⟨Z2585,(R Z6534 u30 30),Z2585,Z2585⟩,⟨Z3242,Z7597,Z3242,Z3242⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3256,Z7615,(R u1 Z7 1)⟩,⟨(R u4 Z990 4),(R (R Z4286 u48 48) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1817 u67 67),(R Z5463 u91 91),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2602,(R Z6545 u30 30),Z2602,Z2602⟩⟩,⟨⟨(R Z249 u14 14),Z3528,(R (R Z7767 u30 30) u64 64),(R Z249 u14 14)⟩,⟨(R u71 Z1158 71),(R (R Z4667 u48 48) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1974,(R (R Z5735 u48 48) u112 112),Z1974,Z1974⟩,⟨(R u117 Z2739 117),(R Z6828 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z520,Z3724,Z520,Z520⟩,⟨Z1366,(R (R (R Z5095 u48 48) u91 91) u112 112),Z1366,Z1366⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z6028 u64 64),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u120 Z2908 120),Z7224,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z748 71),Z3881,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1568,Z5284,Z1568,Z1568⟩,⟨(R Z2347 u77 77),(R Z6348 u64 64),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u121 Z3039 121),(R Z7433 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3331,(R Z7648 u30 30),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1857 68),(R Z5494 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,Z6594,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z323 71),Z3568,Z7823,(R u71 Z323 71)⟩,⟨(R u32 Z1190 32),(R (R Z4914 u48 48) u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2014,Z5809,Z2014,Z2014⟩,⟨(R u53 Z2760 53),(R Z7050 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3756,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1436,Z5136,Z1436,Z1436⟩,⟨Z2222,(R Z6162 u74 74),Z2222,Z2222⟩,⟨(R u121 Z2931 121),(R Z7252 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4094 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1614 32),(R Z5319 u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2401,Z6402,Z2401,Z2401⟩,⟨Z3090,Z7481,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3413,(R Z7687 u64 64),(R u4 Z145 4)⟩,⟨(R Z1101 u30 30),Z4410,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1911 117),(R (R Z5566 u48 48) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2691 u56 56),Z6654,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),Z3614,(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u57 Z1253 57),Z5004,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2059 120),(R (R Z5842 u48 48) u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2819 53),(R (R (R Z7136 u30 30) u64 64) u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z621 u14 14),Z3797,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1484,(R (R Z5173 u48 48) u112 112),Z1484,Z1484⟩,⟨Z2242,(R Z6232 u64 64),Z2242,Z2242⟩,⟨(R u57 Z2947 57),(R Z7291 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z901,(R (R Z4163 u48 48) u112 112),Z901,Z901⟩,⟨Z1724,Z5370,Z1724,Z1724⟩,⟨Z2440,(R Z6453 u30 30),Z2440,Z2440⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7521 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3465,Z7730,(R u68 Z169 68)⟩,⟨Z1122,(R (R Z4594 u48 48) u112 112),Z1122,Z1122⟩,⟨Z1948,(R (R Z5691 u48 48) u112 112),Z1948,Z1948⟩,⟨Z2716,(R Z6739 u74 74),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z428 65),Z3651,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1325,Z5042,Z1325,Z1325⟩,⟨(R u121 Z2123 121),(R Z5966 u77 77),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2892 120),(R (R Z7187 u64 64) u77 77),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z709,Z3859,Z709,Z709⟩,⟨(R Z1548 u96 96),(R Z5214 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2295,(R (R Z6292 u64 64) u77 77),Z2295,Z2295⟩,⟨Z2999,(R (R Z7359 u30 30) u77 77),Z2999,Z2999⟩⟩,⟨⟨Z956,Z4218,Z956,Z956⟩,⟨Z1787,Z5411,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6502,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3205,(R Z7577 u64 64),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3261,(R Z7629 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),Z4294,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),(R Z5478 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,(R Z6557 u30 30),Z2609,Z2609⟩⟩,⟨⟨(R u78 Z262 78),Z3536,Z7779,(R u78 Z262 78)⟩,⟨(R u71 Z1163 71),Z4674,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1982,Z5752,Z1982,Z1982⟩,⟨(R u117 Z2743 117),(R Z6839 u30 30),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z3729,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1396,Z5106,Z1396,Z1396⟩,⟨Z2194,(R Z6114 u74 74),Z2194,Z2194⟩,⟨(R u57 Z2914 57),Z7232,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z754 u77 77),Z3885,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1572,(R (R Z5293 u48 48) u112 112),Z1572,Z1572⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),(R Z6361 u30 30),(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3072,Z7441,Z3072,Z3072⟩⟩⟩,⟨⟨⟨Z35,Z3341,Z7653,Z35⟩,⟨(R u117 Z1062 117),(R Z4359 u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),(R Z5506 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2661,Z6610,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R Z330 u67 67) 71),Z3575,Z7837,(R u71 (R Z330 u67 67) 71)⟩,⟨(R u120 Z1212 120),(R (R Z4945 u48 48) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2022 71),(R (R Z5820 u48 48) u112 112),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z7081 u64 64) u74 74),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u68 Z577 68),Z3778,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1444 u91 91),(R (R Z5158 u48 48) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2226,Z6174,Z2226,Z2226⟩,⟨(R u121 Z2935 121),Z7262,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z864,Z4122,Z864,Z864⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5325 u91 91),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2415,Z6414,Z2415,Z2415⟩,⟨Z3094,Z7492,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3420,(R Z7693 u30 30),(R u4 Z152 4)⟩,⟨Z1107,Z4478,Z1107,Z1107⟩,⟨Z1919,(R (R Z5571 u48 48) u112 112),Z1919,Z1919⟩,⟨Z2696,(R Z6670 u64 64),Z2696,Z2696⟩⟩,⟨⟨(R u68 Z373 68),Z3620,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1271 121),Z5021,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2072 120),(R (R Z5850 u48 48) u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7144 u64 64) u74 74),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u78 Z692 78),Z3805,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1498 u77 77),Z5180,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6246 u77 77),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u57 Z2953 57),(R Z7298 u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z913,Z4178,Z913,Z913⟩,⟨(R u106 Z1740 106),Z5388,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2444,Z6462,Z2444,Z2444⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7532,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3472,(R Z7738 u30 30),(R u68 Z173 68)⟩,⟨Z1126,Z4617,Z1126,Z1126⟩,⟨Z1952,Z5697,Z1952,Z1952⟩,⟨(R u53 Z2724 53),Z6752,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z464 u42 42),Z3682,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1337 u74 74),(R (R Z5066 u48 48) u112 112),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u106 Z2163 106),Z5982,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u120 Z2896 120),Z7193,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z717,Z3863,Z717,Z717⟩,⟨(R u32 Z1556 32),(R Z5220 u91 91),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2316,Z6306,Z2316,Z2316⟩,⟨(R u57 Z3003 57),(R Z7368 u77 77),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R Z968 u67 67) u91 91),Z4234,(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,⟨Z1791,(R (R (R Z5424 u48 48) u91 91) u112 112),Z1791,Z1791⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6521,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3209,Z7585,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z3295 120),Z7640,(R u1 Z18 1)⟩,⟨(R u68 Z1013 68),Z4309,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),(R Z5483 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,(R (R Z6565 u30 30) u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u78 Z269 78),Z3543,(R Z7793 u64 64),(R u78 Z269 78)⟩,⟨(R u71 Z1169 71),Z4690,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2004,(R (R Z5796 u48 48) u112 112),Z2004,Z2004⟩,⟨(R u117 Z2748 117),Z6853,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z545 u67 67) u91 91),Z3735,(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,⟨Z1403,Z5112,Z1403,Z1403⟩,⟨Z2210,(R (R Z6129 u30 30) u74 74),Z2210,Z2210⟩,⟨(R u57 Z2920 57),(R Z7238 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z3931,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1599,Z5300,Z1599,Z1599⟩,⟨(R u106 (R u78 Z2381 78) 106),Z6370,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R Z3077 u64 64),(R (R Z7452 u30 30) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3355,(R Z7659 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),Z4374,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1877 53),Z5526,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2666,(R Z6628 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3585,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u120 Z1224 120),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2031,Z5827,Z2031,Z2031⟩,⟨(R u117 Z2784 117),(R Z7104 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3786,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1469 u30 30),Z5163,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2234,(R Z6193 u30 30),Z2234,Z2234⟩,⟨(R u121 Z2939 121),Z7274,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z885,Z4134,Z885,Z885⟩,⟨Z1680,Z5352,Z1680,Z1680⟩,⟨Z2419,Z6426,Z2419,Z2419⟩,⟨Z3098,(R Z7502 u30 30),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3427,(R Z7704 u64 64),(R u4 Z156 4)⟩,⟨Z1114,Z4490,Z1114,Z1114⟩,⟨Z1933,Z5586,Z1933,Z1933⟩,⟨Z2700,(R Z6688 u64 64),Z2700,Z2700⟩⟩,⟨⟨Z387,Z3635,Z387,Z387⟩,⟨Z1288,Z5028,Z1288,Z1288⟩,⟨(R u57 Z2097 57),Z5860,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2843 117),(R Z7173 u77 77),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),Z3830,(R u78 (R (R Z699 u74 74) u77 77) 78),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨Z1533,Z5186,Z1533,Z1533⟩,⟨(R u106 Z2270 106),(R Z6258 u77 77),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7329 u77 77),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z917,Z4190,Z917,Z917⟩,⟨(R u106 Z1749 106),Z5394,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2448 u112 112),Z6484,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3158,Z7561,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3493,(R Z7749 u30 30),(R u1 Z192 1)⟩,⟨Z1130,(R (R Z4623 u48 48) u112 112),Z1130,Z1130⟩,⟨Z1962,Z5723,Z1962,Z1962⟩,⟨(R u53 Z2728 53),(R Z6764 u77 77),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z500,Z3691,Z500,Z500⟩,⟨Z1346,Z5076,Z1346,Z1346⟩,⟨(R u106 Z2174 106),Z5994,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u120 Z2900 120),(R Z7201 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z729 u7 7),Z3873,(R Z729 u7 7),(R Z729 u7 7)⟩,⟨(R u32 Z1560 32),Z5234,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2321,Z6318,Z2321,Z2321⟩,⟨(R u57 Z3013 57),(R Z7395 u77 77),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z976 4),Z4251,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1802,(R (R (R Z5447 u48 48) u91 91) u112 112),Z1802,Z1802⟩,⟨Z2576,(R Z6530 u64 64),Z2576,Z2576⟩,⟨(R Z3234 u64 64),(R Z7594 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R Z7644 u30 30),(R u65 Z23 65)⟩,⟨Z1023,(R Z4315 u91 91),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2645,Z6578,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z316 71),Z3550,Z7805,(R u71 Z316 71)⟩,⟨Z1177,Z4706,Z1177,Z1177⟩,⟨Z2009,(R (R Z5801 u48 48) u112 112),Z2009,Z2009⟩,⟨(R u117 Z2752 117),Z6878,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3741,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1412 32),(R (R Z5131 u48 48) u112 112),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2216,(R Z6142 u74 74),Z2216,Z2216⟩,⟨(R u57 Z2927 57),Z7245,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4055,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u96 96),Z5312,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u106 Z2391 106),Z6390,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3085,Z7466,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3375,(R Z7677 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R (R Z4394 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u117 Z1903 117),Z5553,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2680,Z6642,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z352 4),Z3594,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z4978,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2053 u56 56),Z5837,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2788 117),(R (R Z7117 u64 64) u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z615,Z3792,Z615,Z615⟩,⟨Z1473,Z5169,Z1473,Z1473⟩,⟨Z2238,Z6210,Z2238,Z2238⟩,⟨(R u121 Z2943 121),Z7283,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z892,Z4146,Z892,Z892⟩,⟨(R u65 Z1700 65),Z5362,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2425 u48 48),Z6442,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3102,(R Z7512 u30 30),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3443,(R Z7722 u64 64),(R u68 Z165 68)⟩,⟨Z1118,(R (R Z4526 u48 48) u112 112),Z1118,Z1118⟩,⟨Z1942,Z5685,Z1942,Z1942⟩,⟨(R u120 Z2705 120),(R Z6708 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3644,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1312,(R (R Z5037 u48 48) u112 112),Z1312,Z1312⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5868,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2847 117),(R Z7179 u77 77),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z3839,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u78 Z1543 78),(R Z5193 u91 91),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2278,(R Z6274 u77 77),Z2278,Z2278⟩,⟨(R u121 Z2979 121),(R (R Z7343 u30 30) u77 77),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z940,Z4198,Z940,Z940⟩,⟨Z1765,(R (R Z5400 u48 48) u112 112),Z1765,Z1765⟩,⟨(R Z2452 u112 112),(R Z6493 u30 30),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7568 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z213 65) 71),Z3503,(R (R Z7758 u30 30) u64 64),(R u71 (R u65 Z213 65) 71)⟩,⟨(R Z1153 u7 7),(R (R Z4654 u48 48) u112 112),(R Z1153 u7 7),(R Z1153 u7 7)⟩,⟨Z1968,Z5730,Z1968,Z1968⟩,⟨(R u53 Z2735 53),Z6815,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z514,Z3718,Z514,Z514⟩,⟨Z1362,Z5085,Z1362,Z1362⟩,⟨(R u106 (R Z2184 u74 74) 106),Z6010,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u120 Z2904 120),(R Z7214 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨Z738,Z3877,Z738,Z738⟩,⟨Z1564,(R (R Z5278 u48 48) u112 112),Z1564,Z1564⟩,⟨Z2342,Z6338,Z2342,Z2342⟩,⟨(R u121 Z3027 121),Z7418,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z984 4),Z4266,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1813 u67 67),(R Z5455 u91 91),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2598,(R Z6537 u30 30),Z2598,Z2598⟩,⟨Z3243,Z7601,Z3243,Z3243⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3258,(R Z7617 u64 64),(R u1 Z8 1)⟩,⟨(R u68 Z999 68),(R (R Z4287 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R Z5473 u91 91),Z1818,Z1818⟩,⟨Z2605,(R Z6546 u30 30),Z2605,Z2605⟩⟩,⟨⟨(R Z250 u14 14),Z3530,(R (R Z7768 u30 30) u64 64),(R Z250 u14 14)⟩,⟨Z1160,(R (R Z4669 u48 48) u112 112),Z1160,Z1160⟩,⟨Z1975,(R (R Z5736 u48 48) u112 112),Z1975,Z1975⟩,⟨(R u117 Z2740 117),(R Z6829 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z523,Z3725,Z523,Z523⟩,⟨Z1367,(R Z5100 u91 91),Z1367,Z1367⟩,⟨Z2189,(R Z6102 u74 74),Z2189,Z2189⟩,⟨(R u120 Z2909 120),(R Z7228 u30 30),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u71 Z749 71),Z3882,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1569,(R (R Z5285 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2348,Z6350,Z2348,Z2348⟩,⟨(R Z3050 u91 91),(R Z7434 u30 30),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3335,(R Z7649 u30 30),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R Z4346 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),(R Z5496 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2658,(R Z6600 u64 64),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z327 71),Z3570,Z7825,(R u71 Z327 71)⟩,⟨(R u32 Z1193 32),Z4928,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u71 Z2016 71),Z5816,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u53 Z2761 53),(R (R Z7059 u74 74) u77 77),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3763,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5137,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2223,(R (R Z6166 u64 64) u74 74),Z2223,Z2223⟩,⟨(R u121 Z2932 121),(R Z7254 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4102,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1623 32),(R (R (R Z5320 u48 48) u91 91) u112 112),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2412,Z6406,Z2412,Z2412⟩,⟨Z3091,Z7486,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3415,(R Z7688 u30 30),(R u4 Z146 4)⟩,⟨Z1103,Z4414,Z1103,Z1103⟩,⟨(R u117 Z1913 117),(R (R Z5567 u48 48) u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2692 u56 56),Z6658,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z3615,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u57 Z1254 57),(R (R Z5005 u48 48) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2062 120),(R (R Z5844 u48 48) u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u53 Z2820 53),(R Z7138 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z622 u14 14),Z3799,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1495,(R (R Z5175 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2250,(R Z6234 u77 77),Z2250,Z2250⟩,⟨(R u57 Z2948 57),(R Z7295 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z903,Z4166,Z903,Z903⟩,⟨(R Z1734 u42 42),Z5372,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2441,(R Z6454 u30 30),Z2441,Z2441⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7522 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3469,(R Z7731 u64 64),(R u68 Z170 68)⟩,⟨Z1123,(R (R Z4595 u48 48) u112 112),Z1123,Z1123⟩,⟨Z1949,(R (R Z5692 u48 48) u112 112),Z1949,Z1949⟩,⟨(R u53 Z2721 53),(R Z6744 u74 74),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),Z3671,(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨Z1329,Z5059,Z1329,Z1329⟩,⟨(R u121 Z2125 121),Z5970,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2893 120),Z7190,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z711,Z3860,Z711,Z711⟩,⟨Z1553,(R (R (R Z5215 u48 48) u91 91) u112 112),Z1553,Z1553⟩,⟨Z2299,Z6294,Z2299,Z2299⟩,⟨(R u57 Z3000 57),(R (R (R Z7361 u30 30) u64 64) u77 77),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z964 u67 67) u91 91),Z4222,(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,⟨Z1788,Z5415,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6506,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3206,(R Z7578 u30 30),Z3206,Z3206⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3263,(R Z7631 u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),Z4302,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R Z5479 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2610,(R Z6558 u30 30),Z2610,Z2610⟩⟩,⟨⟨(R u78 Z263 78),Z3538,Z7788,(R u78 Z263 78)⟩,⟨Z1164,Z4682,Z1164,Z1164⟩,⟨(R Z1999 u7 7),(R (R Z5789 u48 48) u112 112),(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨(R u117 Z2744 117),(R Z6845 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z541 u67 67),Z3730,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1398,Z5107,Z1398,Z1398⟩,⟨Z2196,(R Z6118 u74 74),Z2196,Z2196⟩,⟨(R u57 Z2916 57),Z7234,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z758,Z3886,Z758,Z758⟩,⟨Z1593,(R (R Z5295 u48 48) u112 112),Z1593,Z1593⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z6362 u30 30),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨(R Z3073 u64 64),(R Z7443 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3351,Z7656,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R Z4362 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),(R Z5507 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2662,Z6618,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R Z332 u67 67) 71),Z3577,Z7843,(R u71 (R Z332 u67 67) 71)⟩,⟨(R u120 Z1215 120),Z4946,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u71 Z2023 71),(R (R Z5821 u48 48) u112 112),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7086 u74 74),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u68 Z580 68),Z3780,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5159,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2230,Z6182,Z2230,Z2230⟩,⟨(R u121 Z2936 121),Z7263,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z869,Z4126,Z869,Z869⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5326 u91 91),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2416,Z6416,Z2416,Z2416⟩,⟨Z3095,Z7498,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3422,(R Z7694 u30 30),(R u4 Z153 4)⟩,⟨Z1108,(R (R Z4485 u48 48) u112 112),Z1108,Z1108⟩,⟨Z1924,Z5572,Z1924,Z1924⟩,⟨(R u120 Z2697 120),(R Z6672 u64 64),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z377 68),Z3625,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),(R (R Z5022 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2078 u112 112),(R (R Z5851 u48 48) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7155 u74 74),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u78 Z693 78),Z3806,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R Z1499 u77 77),Z5181,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R Z2266 u42 42),(R Z6250 u77 77),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z2955 57),(R Z7304 u77 77),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z914,Z4182,Z914,Z914⟩,⟨(R u106 Z1743 106),Z5389,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2445,Z6466,Z2445,Z2445⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7536,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R Z174 u67 67) 68),Z3475,(R Z7739 u30 30),(R u68 (R Z174 u67 67) 68)⟩,⟨Z1127,Z4618,Z1127,Z1127⟩,⟨Z1954,Z5717,Z1954,Z1954⟩,⟨(R u53 Z2725 53),Z6755,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3684,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1338 u74 74),Z5070,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u106 Z2164 106),Z5986,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 Z2897 120),Z7197,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z718,Z3864,Z718,Z718⟩,⟨(R u32 Z1557 32),(R Z5221 u91 91),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2318,(R Z6309 u30 30),Z2318,Z2318⟩,⟨(R u57 Z3010 57),(R (R Z7369 u64 64) u77 77),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z4242,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1796,(R Z5429 u91 91),Z1796,Z1796⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6522,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3211,Z7586,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z3301 120),Z7641,(R u65 Z20 65)⟩,⟨(R u68 Z1015 68),Z4310,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),(R Z5485 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,(R (R Z6566 u30 30) u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u78 Z274 78),Z3546,Z7794,(R u78 Z274 78)⟩,⟨(R u71 Z1172 71),Z4691,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2005,(R (R Z5797 u48 48) u112 112),Z2005,Z2005⟩,⟨(R u117 Z2749 117),Z6854,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z546,Z3737,Z546,Z546⟩,⟨Z1404,Z5113,Z1404,Z1404⟩,⟨Z2212,(R (R Z6130 u30 30) u74 74),Z2212,Z2212⟩,⟨(R u57 Z2921 57),Z7239,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z785 78),Z3939,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1600 u91 91) u96 96),Z5301,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2382,Z6374,Z2382,Z2382⟩,⟨(R Z3078 u64 64),Z7458,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3357,(R Z7666 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,Z4379,Z1070,Z1070⟩,⟨(R u53 Z1879 53),Z5530,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2668,Z6630,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z346 4),Z3589,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1229 u96 96),(R Z4963 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2034,Z5831,Z2034,Z2034⟩,⟨(R u117 Z2785 117),(R (R Z7108 u30 30) u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3787,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1470 u30 30),Z5164,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2235,(R Z6194 u30 30),Z2235,Z2235⟩,⟨(R u121 Z2940 121),Z7275,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z887,Z4135,Z887,Z887⟩,⟨(R u65 Z1689 65),Z5355,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2420,Z6430,Z2420,Z2420⟩,⟨Z3099,Z7503,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3428,Z7713,(R u4 Z157 4)⟩,⟨Z1115,Z4491,Z1115,Z1115⟩,⟨Z1935,(R (R Z5656 u48 48) u112 112),Z1935,Z1935⟩,⟨Z2701,(R Z6700 u64 64),Z2701,Z2701⟩⟩,⟨⟨(R u1 Z389 1),Z3637,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,(R (R Z5029 u48 48) u112 112),Z1302,Z1302⟩,⟨(R u57 Z2100 57),Z5861,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 Z2844 117),(R Z7176 u77 77),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 (R (R Z700 u74 74) u77 77) 78),Z3833,(R u78 (R (R Z700 u74 74) u77 77) 78),(R u78 (R (R Z700 u74 74) u77 77) 78)⟩,⟨(R u78 Z1534 78),Z5190,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u106 Z2271 106),(R Z6262 u77 77),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z2976 121),(R (R Z7333 u30 30) u77 77),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z928,Z4191,Z928,Z928⟩,⟨(R u106 Z1752 106),Z5395,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2449 u112 112),Z6486,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨(R Z3179 u64 64),(R Z7563 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z202 65) 71),Z3495,(R Z7751 u30 30),(R u71 (R u65 Z202 65) 71)⟩,⟨Z1134,Z4646,Z1134,Z1134⟩,⟨Z1963,Z5724,Z1963,Z1963⟩,⟨(R u53 Z2729 53),(R Z6776 u77 77),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z503,Z3692,Z503,Z503⟩,⟨Z1347,Z5080,Z1347,Z1347⟩,⟨(R u106 Z2176 106),Z5998,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u120 Z2901 120),Z7204,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R Z731 u7 7),Z3874,(R Z731 u7 7),(R Z731 u7 7)⟩,⟨(R u32 Z1561 32),(R (R Z5251 u48 48) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2322,Z6322,Z2322,Z2322⟩,⟨(R u57 Z3014 57),(R (R Z7396 u64 64) u77 77),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z978 4),(R Z4254 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1803,(R Z5449 u91 91),Z1803,Z1803⟩,⟨Z2581,(R Z6532 u64 64),Z2581,Z2581⟩,⟨(R Z3235 u64 64),(R Z7595 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3323,(R Z7645 u30 30),(R u65 Z28 65)⟩,⟨(R u53 Z1027 53),(R Z4322 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R (R (R Z5491 u48 48) u91 91) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2646,Z6588,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z317 71),Z3563,Z7812,(R u71 Z317 71)⟩,⟨Z1182,Z4722,Z1182,Z1182⟩,⟨(R u71 Z2010 71),Z5804,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2753,(R Z6882 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z555 4),Z3745,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1413 32),Z5132,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2217,(R Z6146 u74 74),Z2217,Z2217⟩,⟨(R u57 Z2928 57),(R Z7247 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4062 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5315 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z6394,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3086,Z7469,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3376,(R Z7681 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1095,(R (R Z4395 u48 48) u112 112),Z1095,Z1095⟩,⟨(R u117 Z1905 117),Z5557,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2681,Z6646,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z353 4),Z3595,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1245 57),(R (R Z4995 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z5838 u48 48) u112 112),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u117 Z2789 117),(R Z7119 u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z618,Z3793,Z618,Z618⟩,⟨Z1474,Z5170,Z1474,Z1474⟩,⟨Z2239,Z6214,Z2239,Z2239⟩,⟨(R u121 Z2944 121),Z7284,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z895,Z4154,Z895,Z895⟩,⟨(R u65 Z1703 65),Z5365,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2426 u48 48),(R Z6446 u64 64),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3103,Z7513,Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3445,Z7724,(R u68 Z166 68)⟩,⟨Z1119,Z4530,Z1119,Z1119⟩,⟨Z1945,(R (R Z5687 u48 48) u112 112),Z1945,Z1945⟩,⟨Z2706,(R Z6710 u64 64),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z402 1),Z3645,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1314 u30 30),(R (R Z5039 u48 48) u112 112),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5914 u30 30),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 Z2848 117),(R Z7182 u77 77),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z705,Z3841,Z705,Z705⟩,⟨Z1544,(R (R Z5201 u48 48) u112 112),Z1544,Z1544⟩,⟨(R u106 Z2282 106),(R Z6282 u77 77),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7344 u77 77),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z941,Z4199,Z941,Z941⟩,⟨Z1770,(R (R Z5401 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2453,(R Z6494 u30 30),Z2453,Z2453⟩,⟨(R Z3183 u30 30),Z7569,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z214 65) 71),Z3505,(R Z7760 u30 30),(R u71 (R u65 Z214 65) 71)⟩,⟨(R Z1155 u7 7),(R (R Z4662 u48 48) u112 112),(R Z1155 u7 7),(R Z1155 u7 7)⟩,⟨Z1971,Z5731,Z1971,Z1971⟩,⟨(R u53 Z2736 53),Z6818,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z515,Z3719,Z515,Z515⟩,⟨Z1363,Z5086,Z1363,Z1363⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6018,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u120 Z2905 120),(R Z7217 u30 30),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u71 Z739 71),Z3878,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1565,Z5279,Z1565,Z1565⟩,⟨(R Z2344 u77 77),Z6340,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u121 Z3028 121),Z7420,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z986 4),Z4270,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1814 u67 67),(R Z5456 u91 91),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2599,(R Z6538 u30 30),Z2599,Z2599⟩,⟨Z3244,Z7602,Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3259,Z7620,(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),Z4290,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,(R Z6549 u30 30),Z2607,Z2607⟩⟩,⟨⟨Z251,Z3531,(R Z7775 u64 64),Z251⟩,⟨(R u71 Z1161 71),(R (R Z4670 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1976,(R (R Z5737 u48 48) u112 112),Z1976,Z1976⟩,⟨(R u117 Z2741 117),Z6830,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z526,Z3726,Z526,Z526⟩,⟨Z1394,Z5103,Z1394,Z1394⟩,⟨Z2190,(R (R Z6106 u74 74) u77 77),Z2190,Z2190⟩,⟨(R u120 Z2910 120),Z7229,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z750,Z3883,Z750,Z750⟩,⟨Z1570,Z5291,Z1570,Z1570⟩,⟨Z2356,Z6354,Z2356,Z2356⟩,⟨Z3052,Z7435,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3337,(R Z7650 u30 30),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R Z4350 u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),(R Z5498 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2659,Z6602,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R Z328 u67 67) 71),Z3572,Z7827,(R u71 (R Z328 u67 67) 71)⟩,⟨(R u32 Z1196 32),(R (R Z4930 u48 48) u112 112),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u71 Z2018 71),(R (R Z5817 u48 48) u112 112),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u53 Z2762 53),(R (R Z7065 u74 74) u77 77),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3775,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5141 u48 48) u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2224,(R (R Z6168 u64 64) u74 74),Z2224,Z2224⟩,⟨(R u121 Z2933 121),(R (R Z7256 u30 30) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4110,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5322 u91 91),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2413,(R Z6409 u30 30),Z2413,Z2413⟩,⟨Z3092,(R Z7487 u64 64),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3417,(R Z7691 u30 30),(R u4 Z147 4)⟩,⟨Z1104,Z4418,Z1104,Z1104⟩,⟨(R u117 Z1914 117),(R (R Z5569 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2693 120),Z6662,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3616,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1268 121),Z5007,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2066 120),(R (R Z5845 u48 48) u112 112),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u53 Z2821 53),(R Z7142 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z623 u14 14),Z3801,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1496 u77 77),(R (R Z5176 u48 48) u112 112),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2252,(R Z6238 u77 77),Z2252,Z2252⟩,⟨(R u57 Z2950 57),(R Z7296 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z908,Z4167,Z908,Z908⟩,⟨(R Z1736 u42 42),(R (R Z5383 u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2442,(R Z6456 u30 30),Z2442,Z2442⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7528 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3470,(R Z7733 u30 30),(R u68 Z171 68)⟩,⟨Z1124,Z4602,Z1124,Z1124⟩,⟨Z1950,Z5693,Z1950,Z1950⟩,⟨(R u53 Z2722 53),(R Z6748 u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3674,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1335 u74 74),Z5061,(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u121 Z2126 121),Z5974,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2894 120),Z7191,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z712,Z3861,Z712,Z712⟩,⟨(R u32 Z1554 32),(R Z5217 u91 91),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2308,Z6298,Z2308,Z2308⟩,⟨(R u57 Z3001 57),(R Z7363 u77 77),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z966 u67 67),(R (R Z4226 u48 48) u112 112),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1789,Z5416,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6510,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3207,Z7579,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3291,(R Z7633 u30 30),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),Z4306,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),(R Z5480 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,(R Z6561 u30 30),Z2611,Z2611⟩⟩,⟨⟨Z264,Z3539,Z7791,Z264⟩,⟨(R u71 Z1165 71),Z4686,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2001 u7 7),Z5794,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u117 Z2745 117),(R (R Z6847 u30 30) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z543 u67 67) u91 91),Z3732,(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,⟨(R u32 Z1399 32),(R (R Z5108 u48 48) u112 112),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2198,(R Z6122 u74 74),Z2198,Z2198⟩,⟨(R u57 Z2917 57),Z7235,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u32 Z764 32),Z3903,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1594,(R (R Z5296 u48 48) u112 112),Z1594,Z1594⟩,⟨(R u106 Z2379 106),(R Z6364 u30 30),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3074 u64 64),(R Z7444 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3352,Z7657,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R Z4366 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,(R Z5508 u91 91),Z1871,Z1871⟩,⟨Z2663,Z6622,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3579,(R Z7847 u64 64),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u120 Z1218 120),Z4949,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2024,(R (R Z5822 u48 48) u112 112),Z2024,Z2024⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7091 u74 74),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3783,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1446 u96 96),Z5160,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2232,Z6186,Z2232,Z2232⟩,⟨(R u121 Z2937 121),(R Z7264 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z879,(R Z4130 u91 91),Z879,Z879⟩,⟨Z1659,(R (R Z5333 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2417,Z6418,Z2417,Z2417⟩,⟨Z3096,(R Z7500 u64 64),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3424,(R (R Z7696 u30 30) u64 64),(R u4 Z154 4)⟩,⟨Z1110,(R (R Z4486 u48 48) u112 112),Z1110,Z1110⟩,⟨Z1929,Z5576,Z1929,Z1929⟩,⟨(R u120 Z2698 120),Z6678,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3632,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),Z5026,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R (R Z5852 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7167 u74 74),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u78 Z694 78),Z3809,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1531,Z5182,Z1531,Z1531⟩,⟨(R Z2267 u48 48),(R (R Z6253 u30 30) u77 77),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 Z2973 121),(R Z7305 u77 77),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z915,Z4185,Z915,Z915⟩,⟨Z1744,(R (R Z5390 u48 48) u112 112),Z1744,Z1744⟩,⟨Z2446,Z6470,Z2446,Z2446⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7538 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨Z175,Z3488,(R (R Z7740 u30 30) u64 64),Z175⟩,⟨Z1128,(R (R Z4621 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1957,(R (R Z5718 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u53 Z2726 53),Z6761,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3686,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1339 u74 74),Z5071,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u106 Z2167 106),(R Z5989 u30 30),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u120 Z2898 120),Z7199,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z721,Z3866,Z721,Z721⟩,⟨(R u32 Z1558 32),(R (R Z5228 u48 48) u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2319,(R Z6310 u30 30),Z2319,Z2319⟩,⟨(R u57 Z3011 57),(R Z7380 u77 77),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z970,Z4246,Z970,Z970⟩,⟨Z1797,(R Z5443 u91 91),Z1797,Z1797⟩,⟨Z2560,Z6526,Z2560,Z2560⟩,⟨(R Z3232 u64 64),(R Z7587 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3313 u96 96) u112 112),(R Z7642 u64 64),(R u65 Z21 65)⟩,⟨(R u68 Z1016 68),Z4311,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),(R Z5487 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,(R (R Z6568 u30 30) u64 64),Z2635,Z2635⟩⟩,⟨⟨Z277,Z3547,(R Z7795 u64 64),Z277⟩,⟨(R u71 Z1174 71),Z4698,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),(R (R Z5799 u48 48) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2750 117),Z6860,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3738,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1406 32),Z5114,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2214,(R Z6134 u74 74),Z2214,Z2214⟩,⟨(R u57 Z2922 57),Z7241,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z3947 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5302,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u78 Z2383 78),Z6378,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3083,(R Z7460 u64 64),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3359,Z7670,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1076,Z4390,Z1076,Z1076⟩,⟨(R u53 Z1885 53),(R (R Z5535 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2674,Z6634,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z347 4),Z3591,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,Z4971,Z1235,Z1235⟩,⟨(R (R Z2051 u48 48) u56 56),Z5835,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u117 Z2786 117),(R Z7109 u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z595 u74 74),Z3789,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R Z1471 u30 30),(R (R Z5165 u48 48) u112 112),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2236,Z6202,Z2236,Z2236⟩,⟨(R u121 Z2941 121),(R Z7277 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z888,Z4142,Z888,Z888⟩,⟨(R u65 Z1692 65),(R (R Z5356 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2421,Z6438,Z2421,Z2421⟩,⟨Z3100,Z7510,Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3430,Z7715,(R u4 Z158 4)⟩,⟨Z1116,Z4493,Z1116,Z1116⟩,⟨Z1937,(R (R Z5673 u48 48) u112 112),Z1937,Z1937⟩,⟨(R u120 Z2703 120),Z6702,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u1 Z392 1),Z3641,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1310 u30 30),Z5035,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u57 Z2102 57),Z5862,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2845 117),(R Z7177 u77 77),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 (R (R Z701 u74 74) u77 77) 78),Z3835,(R u78 (R (R Z701 u74 74) u77 77) 78),(R u78 (R (R Z701 u74 74) u77 77) 78)⟩,⟨Z1535,Z5191,Z1535,Z1535⟩,⟨(R u106 Z2272 106),(R Z6266 u77 77),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z2977 121),(R Z7340 u77 77),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z935,(R Z4194 u91 91),Z935,Z935⟩,⟨(R u106 Z1755 106),(R (R Z5397 u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2450 u112 112),(R Z6490 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7565 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3498,(R (R Z7753 u30 30) u64 64),(R u65 Z207 65)⟩,⟨Z1136,(R (R Z4649 u48 48) u112 112),Z1136,Z1136⟩,⟨Z1965,(R (R Z5725 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u53 Z2731 53),Z6782,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z505,Z3696,Z505,Z505⟩,⟨Z1349,(R (R Z5081 u48 48) u112 112),Z1349,Z1349⟩,⟨(R u106 Z2179 106),Z6002,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u120 Z2902 120),Z7206,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u71 Z736 71),Z3875,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 Z1562 32),Z5259,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2323,Z6326,Z2323,Z2323⟩,⟨(R u57 Z3015 57),Z7400,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z980 4),Z4258,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1805,(R Z5451 u91 91),Z1805,Z1805⟩,⟨Z2582,(R Z6533 u30 30),Z2582,Z2582⟩,⟨Z3237,(R (R Z7596 u30 30) u64 64),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3325,(R Z7646 u30 30),(R u65 Z29 65)⟩,⟨(R u53 Z1032 53),(R Z4326 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2647,Z6590,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z321 71),Z3564,Z7818,(R u71 Z321 71)⟩,⟨(R u32 Z1184 32),Z4726,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u71 Z2012 71),Z5806,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u53 Z2758 53),(R Z7038 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3749,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1418,Z5133,Z1418,Z1418⟩,⟨Z2220,(R Z6150 u74 74),Z2220,Z2220⟩,⟨(R u57 Z2929 57),(R Z7248 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4066,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1611 32),(R Z5316 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6398 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3087,Z7471,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3380,(R Z7684 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1098 u30 30),Z4398,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1907 117),(R (R Z5559 u48 48) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2689 u56 56),(R Z6650 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z3596,(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u57 Z1248 57),Z5000,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z5840 u48 48) u112 112),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u53 Z2817 53),(R (R Z7127 u64 64) u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z619,Z3794,Z619,Z619⟩,⟨Z1475,Z5171,Z1475,Z1475⟩,⟨Z2240,Z6222,Z2240,Z2240⟩,⟨(R u121 Z2945 121),Z7287,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z897,(R (R Z4161 u48 48) u112 112),Z897,Z897⟩,⟨Z1706,(R (R Z5366 u48 48) u112 112),Z1706,Z1706⟩,⟨Z2438,(R Z6448 u64 64),Z2438,Z2438⟩,⟨Z3104,Z7515,Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3446,Z7727,(R u68 Z167 68)⟩,⟨Z1120,Z4534,Z1120,Z1120⟩,⟨Z1946,(R (R Z5688 u48 48) u112 112),Z1946,Z1946⟩,⟨(R u120 Z2709 120),(R Z6712 u64 64),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u1 Z405 1),Z3647,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1315,(R (R Z5040 u48 48) u112 112),Z1315,Z1315⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5958 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u120 Z2890 120),(R Z7185 u77 77),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z706,Z3854,Z706,Z706⟩,⟨(R u78 Z1545 78),Z5207,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u106 Z2284 106),(R Z6286 u77 77),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 Z2981 121),(R Z7350 u77 77),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z942,Z4206,Z942,Z942⟩,⟨Z1773,(R (R Z5402 u48 48) u112 112),Z1773,Z1773⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6497,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3196,Z7575,Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z228,Z3506,(R (R Z7762 u30 30) u64 64),Z228⟩,⟨Z1156,(R (R Z4665 u48 48) u112 112),Z1156,Z1156⟩,⟨Z1972,(R (R Z5732 u48 48) u112 112),Z1972,Z1972⟩,⟨(R u117 Z2737 117),(R Z6819 u30 30),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z517,Z3721,Z517,Z517⟩,⟨Z1364,Z5087,Z1364,Z1364⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6022,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u120 Z2906 120),Z7218,(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u71 Z740 71),Z3879,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1566,Z5282,Z1566,Z1566⟩,⟨(R Z2345 u77 77),Z6342,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u121 Z3036 121),(R Z7424 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z987 4),Z4278,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1815 u67 67),(R (R (R Z5457 u48 48) u91 91) u112 112),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2600,(R Z6541 u30 30),Z2600,Z2600⟩,⟨Z3247,(R Z7604 u64 64),Z3247,Z3247⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42610 ok42610)
