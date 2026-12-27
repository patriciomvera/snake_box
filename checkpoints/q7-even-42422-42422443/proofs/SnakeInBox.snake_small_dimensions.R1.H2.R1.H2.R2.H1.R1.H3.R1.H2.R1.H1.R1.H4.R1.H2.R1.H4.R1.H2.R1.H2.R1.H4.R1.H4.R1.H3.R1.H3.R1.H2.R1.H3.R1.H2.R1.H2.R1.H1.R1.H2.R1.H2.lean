import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s38452 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3408207) (lf 8117459183229922230286) (lf 90119)) (node (lf 8338730055520019054755) (lf 1080981565829988359) (lf 8560118009296671146032) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 1135002771931119662) (lf 5973286983) (lf 5973286983)) (node (lf 909355) (lf 1022418280012775438) (lf 909355) (lf 909355))) (node (node (lf 1646737) (lf 3416479) (lf 8191246162823429537812) (lf 1646737)) (node (lf 12550774955) (lf 783720903766032428) (lf 1153049061109858372) (lf 12550774955)) (node (lf 1728595) (lf 1144014369366769718) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837104) (lf 137999447212064) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 792721505079378060) (lf 1035922481355735084) (lf 8560027925209495666714) (lf 792721505079378060)) (node (lf 16174686381) (lf 1080981568917209174) (lf 16174686381) (lf 16174686381)) (node (lf 8120901719) (lf 8855401037858544992332) (lf 8120901719) (lf 8120901719)) (node (lf 2089211) (lf 108858295500860) (lf 2089211) (lf 2089211))) (node (node (lf 1270046982567772170) (lf 1035930175722176517) (lf 8117540257918819696672) (lf 1270046982567772170)) (node (lf 94905178124558541550665770) (lf 981879282807193644) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 761945) (lf 1080981566367072342) (lf 761945) (lf 761945)) (node (lf 3293461) (lf 7231844329804901122060) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597575) (lf 3490139) (lf 7969669061156398088212) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 119854821228551) (lf 101159230996536) (lf 88859811120685952419553286)) (node (lf 5302231115) (lf 1144009971320258606) (lf 5302231115) (lf 5302231115)) (node (lf 1663147) (lf 124804502355988) (lf 1663147) (lf 1663147))) (node (node (lf 10403045515) (lf 131950455947269) (lf 7305631311597431685142) (lf 10403045515)) (node (lf 90673421238057828838834188) (lf 95668115456046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564352149) (lf 8855355991966666555450) (lf 14564352149) (lf 14564352149)) (node (lf 2007267) (lf 1022408385884373028) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 837765197262700590) (lf 6789140497428692369440) (lf 14161240211)) (node (lf 4094058517) (lf 126454441377894) (lf 4094058517) (lf 4094058517)) (node (lf 104576584825607806998102042) (lf 1035940072535146572) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14093884496544902529118) (lf 138003205521470) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8043618172539877081226) (lf 963882479503720524) (lf 8191147092427720228900) (lf 8043618172539877081226)) (node (lf 69823216672815) (lf 981879284820557868) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892455) (lf 9372026973210245202010) (lf 1892455) (lf 1892455)) (node (lf 3457315) (lf 140746884104204) (lf 3457315) (lf 3457315)))) (node (node (node (lf 1613957) (lf 3539303) (lf 1153009475469443092) (lf 1613957)) (node (lf 2751782949) (lf 1080990363332509798) (lf 120952453578812) (lf 2751782949)) (node (lf 51132458688525) (lf 837769594302578742) (lf 51132458688525) (lf 51132458688525)) (node (lf 16980484301) (lf 1022424877619511318) (lf 16980484301) (lf 16980484301))) (node (node (lf 13758505101) (lf 117658348478550) (lf 8191147084731138834454) (lf 13758505101)) (node (lf 34637904994319) (lf 100066162311222) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098997070428668052) (lf 9298122885732774887482) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121131109) (lf 124805710315558) (lf 8121131109) (lf 8121131109))) (node (node (lf 118208171532435) (lf 95666438078510) (lf 7231916398394055458848) (lf 118208171532435)) (node (lf 31339772698647) (lf 8855220876281263800364) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853197) (lf 119853479051342) (lf 14832853197) (lf 14832853197)) (node (lf 17249050865) (lf 1044959921408114758) (lf 17249050865) (lf 17249050865))) (node (node (lf 120957017686156) (lf 1135019265209892940) (lf 999889283538468900) (lf 120957017686156)) (node (lf 5570650179) (lf 1144008871808794668) (lf 5570650179) (lf 5570650179)) (node (lf 66527500755045) (lf 9372026979807314968678) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260721) (lf 8191029986742780477454) (lf 3260721) (lf 3260721)))) (node (node (node (lf 335889) (lf 3359091) (lf 828743699457835028) (lf 335889)) (node (lf 15637749925) (lf 1135039055815114759) (lf 140753058463804) (lf 15637749925)) (node (lf 6375989319) (lf 1135007169977630774) (lf 6375989319) (lf 6375989319)) (node (lf 17114734831) (lf 1022438072027676698) (lf 17114734831) (lf 17114734831))) (node (node (lf 1140973581) (lf 139648581017726) (lf 8117450180428713984022) (lf 1140973581)) (node (lf 1071952929991475342) (lf 112160790052940) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881943) (lf 9371981919621785370682) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 1130525564072607792) (lf 7986667575) (lf 7986667575))) (node (node (lf 3825475609) (lf 100064484589622) (lf 999887084515196960) (lf 3825475609)) (node (lf 1107986675685179542) (lf 7896044227642150830124) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 69825364418639) (lf 1135039055815114830) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326217) (lf 5903597691702104670220) (lf 3326217) (lf 3326217))) (node (node (lf 999886538786652302) (lf 131950321729614) (lf 91263626346534) (lf 999886538786652302)) (node (lf 1630279) (lf 837765196256067630) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 1022413881831981068) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522875) (lf 1153012773601722382) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 1153040261392826382) (lf 286731)) (node (lf 6778363941) (lf 1135024762768031830) (lf 999895880608219184) (lf 6778363941)) (node (lf 7047028805) (lf 8855401021365870575662) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 1022424877082640398) (lf 1958125) (lf 1958125))) (node (node (lf 7379454317793767374980) (lf 3539325) (lf 8560280123490093989908) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 94568603828268) (lf 8560289158177139441734) (lf 11745452171)) (node (lf 6107586579) (lf 9371981917422762115126) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 1130512368859136032) (lf 958563) (lf 958563))) (node (node (lf 3422724115) (lf 94566926450732) (lf 1153022670011826202) (lf 3422724115)) (node (lf 1466419) (lf 119857371447386) (lf 1466419) (lf 1466419)) (node (lf 14564384969) (lf 981896875664425036) (lf 14564384969) (lf 14564384969)) (node (lf 68727329366109) (lf 120952923586620) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10671579283) (lf 1080966174210916410) (lf 8191345248612301635616) (lf 10671579283)) (node (lf 137451504287914) (lf 94566053691436) (lf 137451504287914) (lf 137451504287914)) (node (lf 1585318752055656480) (lf 1144031961552978006) (lf 1585318752055656480) (lf 1585318752055656480)) (node (lf 3227927) (lf 6789140486433576091660) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3408225) (lf 8559982885914686996500) (lf 1335443)) (node (lf 127005338443943) (lf 1144034161046044762) (lf 140749836877880) (lf 127005338443943)) (node (lf 6107521035) (lf 1080959576134516782) (lf 6107521035) (lf 6107521035)) (node (lf 8389533805) (lf 1022425976996937748) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624369291) (lf 95668115193863) (lf 8560009908611962896406) (lf 13624369291)) (node (lf 130304007577765) (lf 1035923582410866734) (lf 130304007577765) (lf 130304007577765)) (node (lf 16443482329) (lf 981886979388588090) (lf 16443482329) (lf 16443482329)) (node (lf 2023651) (lf 124805576097828) (lf 2023651) (lf 2023651))) (node (node (lf 10268876947) (lf 95666571952174) (lf 8117306070738196004896) (lf 10268876947)) (node (lf 3825508373) (lf 1135039058096914544) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956933029675162) (lf 9298239989218691383372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457101795695841518534718) (lf 17181925438) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10403094669) (lf 112156897542151) (lf 828752495550857252) (lf 10403094669)) (node (lf 17248493745) (lf 1080958476085919788) (lf 17248493745) (lf 17248493745)) (node (lf 108203214782563297027211302) (lf 1080990361923141732) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3211559) (lf 1153049057351761932) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3342697) (lf 8117306064141126238228) (lf 319495)) (node (lf 3288670245) (lf 126452897874022) (lf 990899676335603772) (lf 3288670245)) (node (lf 51132458639373) (lf 7896125297933001785398) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 1022439171270885398) (lf 1957999) (lf 1957999))) (node (node (lf 9961448974183116652550) (lf 10604306532) (lf 7969822184643240591382) (lf 9961448974183116652550)) (node (lf 91277957943849737030778894) (lf 102265185222714) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48934106587207) (lf 8855419042361449857082) (lf 48934106587207) (lf 48934106587207)) (node (lf 958565) (lf 1022435873809694758) (lf 958565) (lf 958565))) (node (node (lf 7895918115861830975622) (lf 1144009971790233646) (lf 8560081971703559094304) (lf 7895918115861830975622)) (node (lf 93696104703966975552176150) (lf 6863008545114027376684) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2072797) (lf 1135026961187029070) (lf 2072797) (lf 2072797)) (node (lf 3227907) (lf 1130525566756962392) (lf 3227907) (lf 3227907))) (node (node (lf 88521357582479) (lf 1144026463994478599) (lf 1153030367264423972) (lf 88521357582479)) (node (lf 14161600707) (lf 8043600166933097791534) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 1135039055815180400) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473717) (lf 6789122473134578204686) (lf 3473717) (lf 3473717)))) (node (node (node (lf 598057) (lf 3506547) (lf 1153022669609173012) (lf 598057)) (node (lf 8560118009301034123428) (lf 1144046255808168048) (lf 990910671452045374) (lf 8560118009301034123428)) (node (lf 100949364644899552838074382) (lf 8855401025763917086774) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718383) (lf 1130493677161185312) (lf 17114718383) (lf 17114718383))) (node (node (lf 2214731789) (lf 783720902222528556) (lf 1153030366324899862) (lf 2214731789)) (node (lf 62125695672337) (lf 1135019266887614540) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609976631447) (lf 1135009369001230394) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781975) (lf 101161714024504) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 1144014369836744758) (lf 891800691847708704) (lf 10805780631)) (node (lf 8120639543) (lf 8855274919476792344620) (lf 8120639543) (lf 8120639543)) (node (lf 140202699579551) (lf 1144052852273938510) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260685) (lf 6051198665889813790732) (lf 3260685) (lf 3260685))) (node (node (lf 10805829785) (lf 8053702663) (lf 1044926379994873894) (lf 10805829785)) (node (lf 98531217821732469624815622) (lf 7896125293534955274286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 1022424876948422668) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3350935) (lf 8560117990604973473806) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 8560289127390813863950) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 1144031962157006934) (lf 1044931877553029168) (lf 94569074278532)) (node (lf 13490512069) (lf 8855419035764380090414) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 1022401787740766228) (lf 1941675) (lf 1941675))) (node (node (lf 5033271307) (lf 3441023) (lf 8191048005539336503318) (lf 5033271307)) (node (lf 1417261) (lf 1035922482899238956) (lf 8560280160873489334360) (lf 1417261)) (node (lf 1728659) (lf 1135007169977974838) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 1022438072430329888) (lf 974931) (lf 974931))) (node (node (lf 5570224147) (lf 1135001673023848492) (lf 990876586591371290) (lf 5570224147)) (node (lf 3691405347) (lf 1135026963469008986) (lf 3691405347) (lf 3691405347)) (node (lf 52233044189211) (lf 9298140910026889052236) (lf 52233044189211) (lf 52233044189211)) (node (lf 14020088513050138345532) (lf 138003608223804) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12550627475) (lf 1135009369605242938) (lf 1153043561135718432) (lf 12550627475)) (node (lf 1126002723126591642) (lf 963864884968865836) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 811043) (lf 1135026961187111002) (lf 811043) (lf 811043)) (node (lf 3162395) (lf 1153011673955860492) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3391845) (lf 720657308266528788) (lf 1089541)) (node (lf 127005875298467) (lf 131950321729636) (lf 8117450199120411656248) (lf 127005875298467)) (node (lf 13758980235) (lf 1144009971320422446) (lf 13758980235) (lf 13758980235)) (node (lf 7315693645) (lf 1044959918052671508) (lf 7315693645) (lf 7315693645))) (node (node (lf 9887797105876965343236) (lf 102265185689658) (lf 8117306065240637866006) (lf 9887797105876965343236)) (node (lf 1062946280693907620) (lf 1144009973467955246) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16443449493) (lf 102262635085882) (lf 16443449493) (lf 16443449493)) (node (lf 2056403) (lf 1022435873675477028) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 981880385338818606) (lf 6789149504627947126816) (lf 1237015)) (node (lf 11363716797751540088852) (lf 1144052854421438588) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 1810525) (lf 9372081008709192351820) (lf 1810525) (lf 1810525)) (node (lf 9445881521099734106334) (lf 1022439174357893188) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14832378005) (lf 1080976069681348684) (lf 1153022670682914852) (lf 14832378005)) (node (lf 17181376688) (lf 8855473077860397006892) (lf 17181376688) (lf 17181376688)) (node (lf 135805189808295) (lf 131949449314404) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375405) (lf 8191020979543525720078) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3457387) (lf 6789149498030877360148) (lf 1368199)) (node (lf 7046832169) (lf 1144040757645852679) (lf 990910671452045372) (lf 7046832169)) (node (lf 1062970472097464516) (lf 918834387595395126) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584210991) (lf 1130491477735243802) (lf 7584210991) (lf 7584210991))) (node (node (lf 96217938927759) (lf 131951999451143) (lf 82467533324310) (lf 96217938927759)) (node (lf 131403519221903) (lf 1035930179480633402) (lf 131403519221903) (lf 131403519221903)) (node (lf 47834326425623) (lf 1035930175722520634) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147495) (lf 140752723427366) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 100060793061383) (lf 7969822190140798730272) (lf 1253401)) (node (lf 101717107859607) (lf 8043600165833586163756) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087631) (lf 8053882958) (lf 6376087631) (lf 6376087631)) (node (lf 3416479) (lf 1130525567025397852) (lf 3416479) (lf 3416479))) (node (node (lf 122606218076311) (lf 119852807864325) (lf 6789194543922755797030) (lf 122606218076311)) (node (lf 11953832472922519257092) (lf 9297978763947629002798) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500738633) (lf 124805308178464) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473719) (lf 8191075022739054264334) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384583) (lf 3424633) (lf 999880487445430292) (lf 1384583)) (node (lf 3959791659) (lf 138547525812344) (lf 140752253059134) (lf 3959791659)) (node (lf 7583948873) (lf 8855419040162426601526) (lf 7583948873) (lf 7583948873)) (node (lf 141303419363505) (lf 1130500274231050272) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 270353) (lf 918828887084204039) (lf 8560280124589605617686) (lf 270353)) (node (lf 11216124826914660876304) (lf 10604019790) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 9076798002144061571270) (lf 981896874993238092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543863466164312) (lf 1022438074040942648) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14563877013) (lf 918836583665713159) (lf 1044923081460006944) (lf 14563877013)) (node (lf 8120639513) (lf 918828887218683948) (lf 8120639513) (lf 8120639513)) (node (lf 139652943790238) (lf 9371927891819419615318) (lf 139652943790238) (lf 139652943790238)) (node (lf 3244303) (lf 8559955859918876213260) (lf 3244303) (lf 3244303))) (node (node (lf 2617548835) (lf 139646433083397) (lf 1044926379994890278) (lf 2617548835)) (node (lf 963880284776317062) (lf 918829989548884014) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909421) (lf 1022439170599796748) (lf 909421) (lf 909421)) (node (lf 3227973) (lf 999877188910546958) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 6124994653782087483412) (lf 1597573)) (node (lf 56628540203047) (lf 1080983766262743130) (lf 8117540266714912718896) (lf 56628540203047)) (node (lf 15638012101) (lf 1035923578652753966) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 1130493676355878932) (lf 1958059) (lf 1958059))) (node (node (lf 9597722763) (lf 95666437472263) (lf 6789122477532624715798) (lf 9597722763)) (node (lf 33538393350157) (lf 1144008873956327468) (lf 1153043565162250332) (lf 33538393350157)) (node (lf 14698569923) (lf 7896125300132025040954) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1044959918857977888) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 1144008872278605868) (lf 1153040262198132762) (lf 10403111059)) (node (lf 12550824099) (lf 10604183652) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 112158239916108) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606975708) (lf 17181728828) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698373275) (lf 1144016568994218042) (lf 1153012775078117412) (lf 14698373275)) (node (lf 8389107757) (lf 9298122878036193493036) (lf 8389107757) (lf 8389107757)) (node (lf 57731139018789) (lf 9298194960918998990938) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 7231952416195958210572) (lf 3178785) (lf 3178785)))) (node (node (node (lf 565253) (lf 3359079) (lf 7969714097152671875092) (lf 565253)) (node (lf 8486322021408760414342) (lf 138547391594596) (lf 8560280143281303289912) (lf 8486322021408760414342)) (node (lf 1679437) (lf 8043618185729653817398) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1022407285433204758) (lf 7315497005) (lf 7315497005))) (node (node (lf 9731940491) (lf 10603839493) (lf 8191102048734865047574) (lf 9731940491)) (node (lf 1062946280693858444) (lf 963870386419318838) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16443285653) (lf 963872581550260282) (lf 16443285653) (lf 16443285653)) (node (lf 1728691) (lf 140752723410980) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044238889312262) (lf 1035923580867362862) (lf 7969741125347505913888) (lf 10256777044238889312262)) (node (lf 31339772796951) (lf 7895990184446622285868) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369933) (lf 1080981565829988430) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443678942) (lf 1022435875957178438) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 990879889287708812) (lf 112159112495180) (lf 999889283538452516) (lf 990879889287708812)) (node (lf 140749837828256) (lf 1080958476622889004) (lf 140749837828256) (lf 140749837828256)) (node (lf 9076843046387410583718) (lf 139646433427556) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457327) (lf 6124994650483552600078) (lf 3457327) (lf 3457327)))) (node (node (node (lf 335879) (lf 3408241) (lf 6789194534027151147028) (lf 335879)) (node (lf 12416524455) (lf 131949449314311) (lf 1044956066809086012) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 100062269653046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 137999044542490) (lf 8523735119) (lf 8523735119))) (node (node (lf 783705509597364358) (lf 138549069316101) (lf 140747555176470) (lf 783705509597364358)) (node (lf 1071953480082866342) (lf 1144016570537721914) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122610110882003) (lf 1144016568390025274) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 124806381420592) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972893719) (lf 1035927978913873974) (lf 87965091463200) (lf 5972893719)) (node (lf 828762948696850582) (lf 9297978762848117375020) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 8523604047) (lf 126451891093582) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 1130531064717836382) (lf 3211529) (lf 3211529))) (node (node (lf 8191075032088930599054) (lf 9060515918) (lf 828753594928267302) (lf 8191075032088930599054)) (node (lf 13490495683) (lf 7896044228741662457902) (lf 13490495683) (lf 13490495683)) (node (lf 108807456308923179341512744) (lf 1022401787203895308) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359035) (lf 747675607495917582) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384581) (lf 3187075) (lf 1044916484390240276) (lf 1384581)) (node (lf 3959775267) (lf 1144052852273938437) (lf 8191246189211708604484) (lf 3959775267)) (node (lf 630801) (lf 1035927976699265078) (lf 630801) (lf 630801)) (node (lf 141303419314353) (lf 87967574491168) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11879456911) (lf 94566926286892) (lf 1153049058022850582) (lf 11879456911)) (node (lf 11879702673) (lf 138549069316174) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061472918) (lf 112158239735884) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 6644285500) (lf 1040507) (lf 1040507))) (node (node (lf 7969822190145161576596) (lf 963872583899070522) (lf 8191237162221244547104) (lf 7969822190145161576596)) (node (lf 101717040758936) (lf 8855355984270085161004) (lf 101717040758936) (lf 101717040758936)) (node (lf 6376103969) (lf 1144031961552814166) (lf 6376103969) (lf 6376103969)) (node (lf 3178773) (lf 8191048000041778364428) (lf 3178773) (lf 3178773))) (node (node (lf 12013838499) (lf 981902375437156438) (lf 1153043561538371622) (lf 12013838499)) (node (lf 1035945575395639430) (lf 95664223141934) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 892971) (lf 1022398488803180558) (lf 892971) (lf 892971)) (node (lf 3211591) (lf 140747018321934) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155655) (lf 3440975) (lf 8560181040999756775438) (lf 155655)) (node (lf 1351717) (lf 1080981567373705302) (lf 1153022671488221232) (lf 1351717)) (node (lf 7047028807) (lf 1144009971320078382) (lf 7047028807) (lf 7047028807)) (node (lf 811083) (lf 78071969841166) (lf 811083) (lf 811083))) (node (node (lf 1384601) (lf 3441021) (lf 8560181044298291658772) (lf 1384601)) (node (lf 11611234443) (lf 819749700785061932) (lf 8191327255104513048646) (lf 11611234443)) (node (lf 6107619411) (lf 8855473083357955145782) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011731804336) (lf 1022424878290599968) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1204243) (lf 1080958477495304236) (lf 747682204565684250) (lf 1204243)) (node (lf 16174686377) (lf 117658348355670) (lf 16174686377) (lf 16174686377)) (node (lf 5973401625) (lf 963882478497087564) (lf 5973401625) (lf 5973401625)) (node (lf 2056411) (lf 124807857881148) (lf 2056411) (lf 2056411))) (node (node (lf 1270064574753816586) (lf 1035930175722176519) (lf 8191327234213792120864) (lf 1270064574753816586)) (node (lf 94905178115550791936065562) (lf 94564711514156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241853473) (lf 9298239994716249522262) (lf 6241853473) (lf 6241853473)) (node (lf 3326229) (lf 8191075021639542636556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3539291) (lf 8117243013746342936596) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 119855828107354) (lf 990893079265771576) (lf 88859811120685952352403462)) (node (lf 6107537483) (lf 8855473078959908634670) (lf 6107537483) (lf 6107537483)) (node (lf 9224444023323630321834) (lf 137998641889300) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476787339) (lf 131950321729543) (lf 7969714098252183502870) (lf 11476787339)) (node (lf 97318390292621) (lf 963865988372807726) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832787605) (lf 918836586618650682) (lf 14832787605) (lf 14832787605)) (node (lf 2007251) (lf 1022413883442593828) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 918829990421299246) (lf 738678303845810208) (lf 7748434236364146507923)) (node (lf 3422855189) (lf 1135033560538775654) (lf 3422855189) (lf 3422855189)) (node (lf 122610379350171) (lf 9298194953222417596492) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884496544902529086) (lf 138003608223806) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805797013) (lf 981896877879017548) (lf 8560081973902582349860) (lf 10805797013)) (node (lf 1432213954964701230) (lf 9298140892434703007788) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 57731273252903) (lf 1135026961187274842) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522851) (lf 8191237151226128269324) (lf 3522851) (lf 3522851)))) (node (node (node (lf 1105927) (lf 3178857) (lf 6789140490831622602772) (lf 1105927)) (node (lf 3288670247) (lf 1080990361923141639) (lf 122052099424316) (lf 3288670247)) (node (lf 6241755205) (lf 9297996782744185028662) (lf 6241755205) (lf 6241755205)) (node (lf 16980484269) (lf 1022425977131155478) (lf 16980484269) (lf 16980484269))) (node (node (lf 13758734477) (lf 119857371365383) (lf 1153018271696814102) (lf 13758734477)) (node (lf 61027123601455) (lf 1135007172259708982) (lf 61027123601455) (lf 61027123601455)) (node (lf 1098999269451923604) (lf 9371909862027747311674) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 991349) (lf 124805710331942) (lf 991349) (lf 991349))) (node (node (lf 118209782145171) (lf 95665565057031) (lf 7969786161343779700768) (lf 118209782145171)) (node (lf 34638307581975) (lf 783720901215895596) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353243) (lf 1035947767908483150) (lf 16980353243) (lf 16980353243)) (node (lf 141304291885296) (lf 140752723689542) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 88521357615255) (lf 1135019264605519879) (lf 1044925280483262500) (lf 88521357615255)) (node (lf 13356277955) (lf 9372080991117006307372) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 1135033558257041510) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309873) (lf 1153003977508569102) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598033) (lf 3391859) (lf 7969822183543728963604) (lf 598033)) (node (lf 12416589993) (lf 1135039056553410672) (lf 999906875724562494) (lf 12416589993)) (node (lf 5302181903) (lf 1144014369366589494) (lf 5302181903) (lf 5302181903)) (node (lf 16175194287) (lf 1130525562596212762) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214731791) (lf 139648580960263) (lf 8191237156723686408214) (lf 2214731791)) (node (lf 1450033) (lf 1035940075085283404) (lf 1450033) (lf 1450033)) (node (lf 135804250415303) (lf 1080966173204283450) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783975) (lf 1044959919931719728) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972959257) (lf 100063611633671) (lf 1044923081459990560) (lf 5972959257)) (node (lf 1107986125593821334) (lf 8043618180232095678508) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140202699612375) (lf 1144046255204073550) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178765) (lf 1152999579327774732) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 131948912164871) (lf 972868784883204134) (lf 1318945)) (node (lf 56630687948871) (lf 9297996778346138517550) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404841) (lf 1022418279878557708) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162431) (lf 8117360104038119899150) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 8191345238716696985614) (lf 548875)) (node (lf 88255274378863047984037892) (lf 1135024762902249558) (lf 1044931877553012784) (lf 88255274378863047984037892)) (node (lf 729161) (lf 963865985822670894) (lf 729161) (lf 729161)) (node (lf 1941731) (lf 1022438071222370318) (lf 1941731) (lf 1941731))) (node (node (lf 1138699) (lf 3359103) (lf 1153042460818767892) (lf 1138699)) (node (lf 12550758563) (lf 963864888861179948) (lf 1153043563685855302) (lf 12550758563)) (node (lf 1761491) (lf 1080963974181027894) (lf 1761491) (lf 1761491)) (node (lf 958547) (lf 972865487086747680) (lf 958547) (lf 958547))) (node (node (lf 5570207763) (lf 94566053412871) (lf 990876586591354906) (lf 5570207763)) (node (lf 450611) (lf 1035947771666677850) (lf 450611) (lf 450611)) (node (lf 14564384921) (lf 8486484170782192386124) (lf 14564384921) (lf 14564384921)) (node (lf 14020088513050675347548) (lf 124809334456380) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579275) (lf 102263507845178) (lf 8560280130087163756576) (lf 10671579275)) (node (lf 137451504287898) (lf 1135001672419491884) (lf 137451504287898) (lf 137451504287898)) (node (lf 827491) (lf 9372081014206750490710) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 738667308729532428) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3490145) (lf 6051252713483388846100) (lf 1597587)) (node (lf 127005875314855) (lf 1144034160575987719) (lf 990893079265787960) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 9298239972726016966702) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194637) (lf 1022435872601735188) (lf 7584194637) (lf 7584194637))) (node (node (lf 7453250302387237781643) (lf 95668115922990) (lf 1153009475603660822) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 1080959578684653614) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832836757) (lf 102261292908602) (lf 14832836757) (lf 14832836757)) (node (lf 2023635) (lf 124805576114212) (lf 2023635) (lf 2023635))) (node (node (lf 10268876947) (lf 963865983540641799) (lf 8191093047033168429088) (lf 10268876947)) (node (lf 4093943829) (lf 1144046257351671920) (lf 4093943829) (lf 4093943829)) (node (lf 9224371956933029609626) (lf 9372026965513663807564) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304358953199) (lf 1022425980218163268) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14832328853) (lf 112159246549068) (lf 7231952429390097743908) (lf 14832328853)) (node (lf 17248493729) (lf 94566053871660) (lf 17248493729) (lf 17248493729)) (node (lf 131407277777095) (lf 126451891093604) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227943) (lf 5903624714399380570126) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3359083) (lf 8191093040436098662420) (lf 581639)) (node (lf 3825541157) (lf 1135033558861054054) (lf 140750642249788) (lf 3825541157)) (node (lf 112713566560397) (lf 8043699250522946633782) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 1130525562327777302) (lf 7584211047) (lf 7584211047))) (node (node (lf 9961593089371192508422) (lf 126454441500774) (lf 8117396137233185439766) (lf 9961593089371192508422)) (node (lf 97318524510375) (lf 963872585442574394) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232775721031) (lf 981886981401952314) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072821) (lf 1022438072832983078) (lf 2072821) (lf 2072821))) (node (node (lf 7896026202252887867526) (lf 1144009971924451374) (lf 1153018272367902752) (lf 7896026202252887867526)) (node (lf 93696104730988573316399126) (lf 7527091331768779194412) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353229) (lf 1144034160575987790) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 1044959922616074328) (lf 3260675) (lf 3260675))) (node (node (lf 122606352326807) (lf 1144026464598868044) (lf 8560280132286187012132) (lf 122606352326807)) (node (lf 8338874188302428700867) (lf 8486322024702932336686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 1144046255204139120) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359031) (lf 720654009731645454) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869320014184452) (lf 3252619) (lf 81368021696532) (lf 79791760605869320014184452)) (node (lf 1400875) (lf 138546787581957) (lf 999917870841004094) (lf 1400875)) (node (lf 647245) (lf 963870383869182006) (lf 647245) (lf 647245)) (node (lf 1974385) (lf 1022408385615937568) (lf 1974385) (lf 1974385))) (node (node (lf 3288473613) (lf 819749699107340332) (lf 8191327228716233981974) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 1144026466142371916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804653068487) (lf 1144016568390189114) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 124806918275128) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393367) (lf 1144014369970962486) (lf 972865486348337184) (lf 12416393367)) (node (lf 66524279136297) (lf 837764096744439852) (lf 66524279136297) (lf 66524279136297)) (node (lf 139652943790294) (lf 8855419057754612645974) (lf 139652943790294) (lf 139652943790294)) (node (lf 3326221) (lf 6789068428839538032652) (lf 3326221) (lf 3326221))) (node (node (lf 10805829777) (lf 9060679758) (lf 140748628918310) (lf 10805829777)) (node (lf 118210990497987) (lf 8043699246124900122670) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108541313192) (lf 1022425976460066828) (lf 128108541313192) (lf 128108541313192)) (node (lf 3547567) (lf 1153022669206519822) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1153043559927758862) (lf 1138821)) (node (lf 94569275629700) (lf 119855693725786) (lf 140749300023344) (lf 94569275629700)) (node (lf 14564270279) (lf 981880384332185646) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 1022405086275698708) (lf 1958115) (lf 1958115))) (node (node (lf 1812062219) (lf 3473791) (lf 6051252714582900473878) (lf 1812062219)) (node (lf 33538124898341) (lf 1080958479173025836) (lf 1153042465382170712) (lf 33538124898341)) (node (lf 14698602707) (lf 1144014369366933558) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 1130524463487221792) (lf 974899) (lf 974899))) (node (node (lf 5570256915) (lf 1135001672419213319) (lf 999883785980330010) (lf 5570256915)) (node (lf 12550856883) (lf 1144034162723766362) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278171) (lf 9371927886321861476428) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852565098911132447113276) (lf 127550328954940) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111123) (lf 1135009369000722439) (lf 1153049058693939232) (lf 14698111123)) (node (lf 4094124077) (lf 8486466138791496826924) (lf 4094124077) (lf 4094124077)) (node (lf 1892579) (lf 1144034160576069722) (lf 1892579) (lf 1892579)) (node (lf 3195163) (lf 6789194529629104635916) (lf 3195163) (lf 3195163)))) (node (node (node (lf 106501) (lf 3424613) (lf 720657308400746516) (lf 106501)) (node (lf 127005875364007) (lf 131948912345095) (lf 8560181064089500958776) (lf 127005875364007)) (node (lf 14698504387) (lf 9372080992216517935150) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 140752723279892) (lf 7315693613) (lf 7315693613))) (node (node (lf 81000834017446539126980612) (lf 112160790323276) (lf 8191093041535610290198) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 837769596852715574) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16443482309) (lf 1135009369000886330) (lf 16443482309) (lf 16443482309)) (node (lf 2056371) (lf 1022438072698765348) (lf 2056371) (lf 2056371))) (node (node (lf 10256632912558071889926) (lf 95666437914670) (lf 747685503100567584) (lf 10256632912558071889926)) (node (lf 11363716799950563344404) (lf 6715398563727063498796) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 6241869901) (lf 981902372551442510) (lf 6241869901) (lf 6241869901)) (node (lf 1153061709118619886) (lf 1130525565414785092) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14832377997) (lf 1080976068271767559) (lf 90164114718756) (lf 14832377997)) (node (lf 17181376672) (lf 1035922480349102124) (lf 17181376672) (lf 17181376672)) (node (lf 9076870068535266394310) (lf 1135039055815114852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440941) (lf 8559955861018387841038) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1630343) (lf 3539307) (lf 747678906165018644) (lf 1630343)) (node (lf 7046897705) (lf 1144040758250029158) (lf 999917870841004092) (lf 7046897705)) (node (lf 990904631520952460) (lf 9298077847537477845046) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523735143) (lf 1022407285701640218) (lf 8523735143) (lf 8523735143))) (node (node (lf 96217938911371) (lf 131951999639664) (lf 990874387568099350) (lf 96217938911371)) (node (lf 96218744414351) (lf 1080966175754420282) (lf 96218744414351) (lf 96218744414351)) (node (lf 52232641372183) (lf 1080966172667314234) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 1022418282294476848) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 100064618463286) (lf 8117396142730743578656) (lf 1677910037)) (node (lf 135802102669463) (lf 819749696892747820) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523604059) (lf 138546787418190) (lf 8523604059) (lf 8523604059)) (node (lf 3514795) (lf 1044959922884509788) (lf 3514795) (lf 3514795))) (node (node (lf 122606218076303) (lf 119855693643854) (lf 8117360117232259432486) (lf 122606218076303)) (node (lf 11953940559313576148996) (lf 9371765740242601426990) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738601) (lf 16845135932) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522871) (lf 8560009904213916385294) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646727) (lf 3449251) (lf 1044916484390223892) (lf 1646727)) (node (lf 3020251147) (lf 139646903238776) (lf 1044957166320730174) (lf 3020251147)) (node (lf 925775) (lf 981884782378696758) (lf 925775) (lf 925775)) (node (lf 141303419347177) (lf 828750299010629664) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 401425) (lf 94566926106668) (lf 1153042460952985622) (lf 401425)) (node (lf 11879702701) (lf 126454441230414) (lf 11879702701) (lf 11879702701)) (node (lf 8191327264458147414166) (lf 112156897558604) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496543863466164280) (lf 1130524465097834552) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12416458905) (lf 918836587625283642) (lf 140748226281504) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 7896125292435443646508) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139652943757470) (lf 1080981565830103126) (lf 139652943757470) (lf 139652943757470)) (node (lf 3260687) (lf 5903633720499123699724) (lf 3260687) (lf 3260687))) (node (node (lf 87650737709102135901454371) (lf 139646903238734) (lf 140748628934694) (lf 87650737709102135901454371)) (node (lf 1035937878814244998) (lf 9298077843139431333934) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 893027) (lf 1130525561656688652) (lf 893027) (lf 893027)) (node (lf 3293509) (lf 1044913185855340558) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 6789077440436839301140) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1080983764853276679) (lf 1153040263674527792) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 1080959575597547566) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 1022413882368851988) (lf 1859787) (lf 1859787))) (node (node (lf 10403029131) (lf 100064618266629) (lf 720658407778156566) (lf 10403029131)) (node (lf 33538124849165) (lf 819750800296689710) (lf 1153049062720471132) (lf 33538124849165)) (node (lf 14698569875) (lf 8043699252721969889338) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 1130531060557086752) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 1144008871808172039) (lf 1153049058291286042) (lf 12013723795)) (node (lf 12550824083) (lf 138549069316196) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961290) (lf 1135019264605716556) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153060609606910172) (lf 17181925436) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 102815008776339) (lf 112159112151116) (lf 6789194542823244169252) (lf 102815008776339)) (node (lf 34638576148527) (lf 9371909854331165917228) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280644) (lf 9371981937213971415130) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 999876089398919180) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1155205) (lf 3408231) (lf 8117288049742616723476) (lf 1155205)) (node (lf 8486322024707362447494) (lf 138547525812324) (lf 1153042463234687032) (lf 8486322024707362447494)) (node (lf 5167996941) (lf 837769592960401462) (lf 5167996941) (lf 5167996941)) (node (lf 16980517101) (lf 1022418280549646358) (lf 16980517101) (lf 16980517101))) (node (node (lf 11610988683) (lf 10604290126) (lf 8560036930209727168534) (lf 11610988683)) (node (lf 1433647) (lf 981884784928833590) (lf 1433647) (lf 1433647)) (node (lf 1098999269854691524) (lf 8486466146488078221370) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9224480056518695862450) (lf 1022413883576811558) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10256777044238822162438) (lf 1080959577006932014) (lf 8560036935707285307424) (lf 10256777044238822162438)) (node (lf 34638441930791) (lf 8043564137036567134252) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832853197) (lf 117655797940302) (lf 14832853197) (lf 14832853197)) (node (lf 141304359002353) (lf 1022438074980466758) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 120957017735316) (lf 112158239719431) (lf 1044925280483246116) (lf 120957017735316)) (node (lf 4765294659) (lf 9298239971626505338924) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1144052852273938532) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178801) (lf 6789077437138304417806) (lf 3178801) (lf 3178801)))) (node (node (node (lf 598023) (lf 3441009) (lf 8117360107336654782484) (lf 598023)) (node (lf 15637749927) (lf 131950456012912) (lf 140752253059132) (lf 15637749927)) (node (lf 1062970472097415308) (lf 1035927976699084854) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523735087) (lf 1022424877887946778) (lf 8523735087) (lf 8523735087))) (node (node (lf 783713206245908614) (lf 138549069389948) (lf 990874387568115734) (lf 783713206245908614)) (node (lf 8781442908838841073806) (lf 112160789872716) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 119311441748167) (lf 8855473085556978401338) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 1022424879364341808) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214797333) (lf 1080963975053443126) (lf 891800691847692320) (lf 2214797333)) (node (lf 1107986675685277862) (lf 9371765739143089799212) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 52232909938767) (lf 1135033558256894030) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 140752723886174) (lf 3227913) (lf 3227913))) (node (node (lf 999887088878043286) (lf 126452763508814) (lf 8117396146029278461990) (lf 999887088878043286)) (node (lf 13758931139) (lf 8043618181331607306286) (lf 13758931139) (lf 13758931139)) (node (lf 108807751456828358694338600) (lf 1022405085738827788) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391803) (lf 747675607630135310) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646725) (lf 3219847) (lf 140747420975124) (lf 1646725)) (node (lf 3959775243) (lf 1144052852743716988) (lf 8560181070686570725444) (lf 3959775243)) (node (lf 925769) (lf 1080963973644058678) (lf 925769) (lf 925769)) (node (lf 1153054011731837160) (lf 124805307662368) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10805715085) (lf 94564711235591) (lf 8191075029336124031002) (lf 10805715085)) (node (lf 16174686383) (lf 139648580960334) (lf 16174686383) (lf 16174686383)) (node (lf 9076798001593970114710) (lf 1135019264605536332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 15234220092) (lf 1007707) (lf 1007707))) (node (node (lf 1269787) (lf 981886982408585274) (lf 8560172043696106668064) (lf 1269787)) (node (lf 1531963) (lf 918828890037256236) (lf 1531963) (lf 1531963)) (node (lf 778329) (lf 8855473100950141190230) (lf 778329) (lf 778329)) (node (lf 3195157) (lf 8559982881516640485388) (lf 3195157) (lf 3195157))) (node (node (lf 11476983971) (lf 117656670470230) (lf 1153049059096592422) (lf 11476983971)) (node (lf 1646665) (lf 1035923578652573742) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 1022405085873045518) (lf 909411) (lf 909411)) (node (lf 3293511) (lf 7305793436785970806798) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548871) (lf 3457359) (lf 1153030365788028942) (lf 548871)) (node (lf 6778298403) (lf 117656670634070) (lf 96761184485424) (lf 6778298403)) (node (lf 598085) (lf 8043744282121173909550) (lf 598085) (lf 598085)) (node (lf 614443) (lf 124804099702798) (lf 614443) (lf 614443))) (node (node (lf 1646745) (lf 3473789) (lf 8191327227616722354196) (lf 1646745)) (node (lf 11745452195) (lf 837764099294576684) (lf 8560262136579375169606) (lf 11745452195)) (node (lf 5839151123) (lf 1035927977907241014) (lf 5839151123) (lf 5839151123)) (node (lf 1153054011597586608) (lf 1130511269347491872) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1543675923) (lf 1080958476085460999) (lf 1153018271965249562) (lf 1543675923)) (node (lf 16174686353) (lf 1135024764445753430) (lf 16174686353) (lf 16174686353)) (node (lf 8120901705) (lf 9298122895628379537484) (lf 8120901705) (lf 8120901705)) (node (lf 2056379) (lf 118753900298300) (lf 2056379) (lf 2056379))) (node (node (lf 1270064576834265106) (lf 1080966174076698682) (lf 8560262115688654241824) (lf 1270064576834265106)) (node (lf 94905178124557991190806554) (lf 1035922479140945964) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 761889) (lf 9372026971011221946454) (lf 761889) (lf 761889)) (node (lf 3162391) (lf 8560009903114404757516) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3318163) (lf 8191029990041315360788) (lf 1335435)) (node (lf 100616656707747) (lf 1135026961791287386) (lf 999900278654730296) (lf 100616656707747)) (node (lf 6107553867) (lf 9298194936729743179822) (lf 6107553867) (lf 6107553867)) (node (lf 1941613) (lf 124804502372372) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 94568604278828) (lf 8117288050842128351254) (lf 13624270987)) (node (lf 95119232770189) (lf 981880386882322478) (lf 95119232770189) (lf 95119232770189)) (node (lf 14161584277) (lf 9298077849736501100602) (lf 14161584277) (lf 14161584277)) (node (lf 2007219) (lf 1022418281489170468) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 95666437734446) (lf 738678303980027936) (lf 1220629)) (node (lf 4094107685) (lf 1144040759793533030) (lf 4094107685) (lf 4094107685)) (node (lf 122610245001371) (lf 9371981929517390020684) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902398014) (lf 127558583386174) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805797005) (lf 981896878013235276) (lf 1153018272636338212) (lf 10805797005)) (node (lf 1432213954964668462) (lf 9371927868729675431980) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 108203214782563847118798918) (lf 1144034160576233562) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309861) (lf 8191345237617185357836) (lf 3309861) (lf 3309861)))) (node (node (node (lf 122887) (lf 3228009) (lf 738671706910261268) (lf 122887)) (node (lf 3825541159) (lf 1080990363466727526) (lf 127550328651836) (lf 3825541159)) (node (lf 5167947789) (lf 9371783759039157452854) (lf 5167947789) (lf 5167947789)) (node (lf 15906480301) (lf 1022435872735952918) (lf 15906480301) (lf 15906480301))) (node (node (lf 7527046280383705464964) (lf 119857371734106) (lf 828744798835245078) (lf 7527046280383705464964)) (node (lf 34637770711055) (lf 1144014371514466358) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098999269854576788) (lf 981886980059775034) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8389566565) (lf 1022424878693253158) (lf 8389566565) (lf 8389566565))) (node (node (lf 118209782210711) (lf 1135002772535476270) (lf 8117360113933724549152) (lf 118209782210711)) (node (lf 93696104730989123407855654) (lf 9297942734051098345516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353229) (lf 1080983764853276750) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 1022438076188426328) (lf 3162371) (lf 3162371))) (node (node (lf 88521357615247) (lf 1135019265344110668) (lf 140748494716964) (lf 88521357615247)) (node (lf 13624713411) (lf 819750794927980590) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1144040757646000230) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 1153006176531857422) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335897) (lf 3424627) (lf 8117396136133673811988) (lf 335897)) (node (lf 15637815465) (lf 1144046255673950320) (lf 140750642249790) (lf 15637815465)) (node (lf 6375989263) (lf 8043744286519220420662) (lf 6375989263) (lf 6375989263)) (node (lf 17114718439) (lf 1044959918455324698) (lf 17114718439) (lf 17114718439))) (node (node (lf 3288473615) (lf 139648581034110) (lf 8117459187627968741398) (lf 3288473615)) (node (lf 62125695688749) (lf 1080976071359070284) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441649815) (lf 9298239979323086733370) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783959) (lf 140752723509296) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 1135007170581987382) (lf 140748226265120) (lf 5973155865)) (node (lf 1515577) (lf 837764095402262572) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 138546787582030) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195149) (lf 5534689831825006821388) (lf 3195149) (lf 3195149))) (node (node (lf 158331889188880) (lf 131950455947342) (lf 990883183661121574) (lf 158331889188880)) (node (lf 98530627489893313900199942) (lf 9371783754641110941742) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033582792) (lf 76972458213388) (lf 131957033582792) (lf 131957033582792)) (node (lf 3211583) (lf 8560081961807954444302) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 8560280120191559106574) (lf 548883)) (node (lf 774711505958748292) (lf 1144031962022789206) (lf 140749300006960) (lf 774711505958748292)) (node (lf 860233) (lf 9298122879135705120814) (lf 860233) (lf 860233)) (node (lf 2056429) (lf 1044959917650018318) (lf 2056429) (lf 2056429))) (node (node (lf 1006739467) (lf 3383707) (lf 1153043560330412052) (lf 1006739467)) (node (lf 12550758539) (lf 981879287370694700) (lf 1153049061244076102) (lf 12550758539)) (node (lf 1794259) (lf 9298239977124063477814) (lf 1794259) (lf 1794259)) (node (lf 958515) (lf 1022435873407041568) (lf 958515) (lf 958515))) (node (node (lf 1812127763) (lf 94567060668460) (lf 999883785980313626) (lf 1812127763)) (node (lf 483379) (lf 1080983767940464730) (lf 483379) (lf 483379)) (node (lf 119311374549144) (lf 8855419052257054507084) (lf 119311374549144) (lf 119311374549144)) (node (lf 14020088513050675347516) (lf 138003473989692) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12550660251) (lf 102263642062906) (lf 1153042461624074272) (lf 12550660251)) (node (lf 137451504222362) (lf 1144008871808450604) (lf 137451504222362) (lf 137451504222362)) (node (lf 843875) (lf 1080983764853358682) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 7231862344203410636812) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3514795) (lf 6493974571253223391252) (lf 1597603)) (node (lf 100617059360931) (lf 1144034161180262490) (lf 1044936275599540280) (lf 100617059360931)) (node (lf 13758980291) (lf 9372026949020989390894) (lf 13758980291) (lf 13758980291)) (node (lf 7584194605) (lf 1022438071625023508) (lf 7584194605) (lf 7584194605))) (node (node (lf 1155085) (lf 100066161770503) (lf 6789140491931134230550) (lf 1155085)) (node (lf 130303739076749) (lf 95668115800110) (lf 130303739076749) (lf 130303739076749)) (node (lf 16443449541) (lf 1035930175722340410) (lf 16443449541) (lf 16443449541)) (node (lf 2023603) (lf 1022424878559035428) (lf 2023603) (lf 2023603))) (node (node (lf 1220755) (lf 963865986829303854) (lf 8560027928508030550048) (lf 1220755)) (node (lf 11363716799950966112292) (lf 138549069316216) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 9224362949183415074970) (lf 1135019264605880396) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304358953183) (lf 1022435875822960708) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14832328845) (lf 1035940073407561804) (lf 8117396144929766834212) (lf 14832328845)) (node (lf 17248428193) (lf 1135001672419672108) (lf 17248428193) (lf 17248428193)) (node (lf 128108608413863) (lf 1135033558256894052) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309863) (lf 666610814337318926) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3391851) (lf 8560027921910960783380) (lf 1171591)) (node (lf 7046766629) (lf 1135033558995271782) (lf 999907975236206652) (lf 7046766629)) (node (lf 121509793800333) (lf 918834386253217846) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523751535) (lf 1044959918186889238) (lf 8523751535) (lf 8523751535))) (node (node (lf 9961593105863934074886) (lf 131951999451141) (lf 8191183113528157863958) (lf 9961593105863934074886)) (node (lf 97318524510351) (lf 981886983952089146) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775720983) (lf 9298140900131284402234) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 1130525563401519142) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 918834388467810358) (lf 828750296393383968) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 819749695416352812) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 126450683117646) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 140752723837016) (lf 3293443) (lf 3293443))) (node (node (lf 122606352326799) (lf 117656670355534) (lf 1153043561404153892) (lf 122606352326799)) (node (lf 1613893) (lf 8855256906177794457646) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 9372081028500401651824) (lf 62129454227529) (lf 62129454227529)) (node (lf 3408183) (lf 7305631307199385174030) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187975) (lf 3375481) (lf 972858889278554132) (lf 1187975)) (node (lf 3154485291) (lf 138547391594616) (lf 140751984590910) (lf 3154485291)) (node (lf 7583948877) (lf 9371909859828724056118) (lf 7583948877) (lf 7583948877)) (node (lf 7584161841) (lf 1130494776672829472) (lf 7584161841) (lf 7584161841))) (node (node (lf 139277) (lf 837764097616855084) (lf 1153040261929697302) (lf 139277)) (node (lf 91882494582086001678942224) (lf 117658348077134) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976533143) (lf 9372080998813587701818) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 1022424879901212728) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563877015) (lf 918836583665713157) (lf 990879885126254624) (lf 14563877015)) (node (lf 66524279136281) (lf 9297996777246626889772) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610177982622) (lf 981902374564741206) (lf 122610177982622) (lf 122610177982622)) (node (lf 3162383) (lf 666609714691473420) (lf 3162383) (lf 3162383))) (node (node (lf 1319065) (lf 138547391594574) (lf 891803990382592038) (lf 1319065)) (node (lf 127008023060679) (lf 918829988206706734) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110232232) (lf 1022435872064864268) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3178821) (lf 78069486813198) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 1153049057485979662) (lf 1204357)) (node (lf 1368103) (lf 119855827943514) (lf 1153029268558086192) (lf 1368103)) (node (lf 15638012103) (lf 9298140893534214635566) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 1130491477332590612) (lf 2056431) (lf 2056431))) (node (node (lf 2885902347) (lf 3506559) (lf 6125039690877872898070) (lf 2885902347)) (node (lf 33538393350181) (lf 94568604172332) (lf 1153043564893814872) (lf 33538393350181)) (node (lf 14430134467) (lf 9372080996614564446262) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 1022439171941974048) (lf 811091) (lf 811091))) (node (node (lf 10134659219) (lf 1135001673158066220) (lf 8560172040397571784730) (lf 10134659219)) (node (lf 12282388643) (lf 126454441230436) (lf 12282388643) (lf 12282388643)) (node (lf 51133398212635) (lf 1035940071327170636) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345131228) (lf 127558583386172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550627467) (lf 1135009369739460666) (lf 747687702123823140) (lf 12550627467)) (node (lf 8389107771) (lf 8855401020266358947884) (lf 8389107771) (lf 8389107771)) (node (lf 1859779) (lf 8855473103149164445786) (lf 1859779) (lf 1859779)) (node (lf 3244315) (lf 8191147079233580695564) (lf 3244315) (lf 3244315)))) (node (node (node (lf 172037) (lf 3457381) (lf 7231844334202947633172) (lf 172037)) (node (lf 6715398561535624495238) (lf 131950455947364) (lf 8191327247407931654200) (lf 6715398561535624495238)) (node (lf 14698504331) (lf 7527109351664846848054) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 1022405086409916438) (lf 8389501005) (lf 8389501005))) (node (node (lf 9887797121270128132100) (lf 112160789856263) (lf 8560027923010472411158) (lf 9887797121270128132100)) (node (lf 1062946280693907596) (lf 918834390145531958) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832672917) (lf 1144016568389845050) (lf 14832672917) (lf 14832672917)) (node (lf 1859795) (lf 1130525563267301412) (lf 1859795) (lf 1859795))) (node (node (lf 10256777027746147745798) (lf 95666572132398) (lf 747685503234785312) (lf 10256777027746147745798)) (node (lf 1499191) (lf 6862972516317008347180) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 117654455763022) (lf 8389369947) (lf 8389369947)) (node (lf 1153061709118619870) (lf 1044959921273897028) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14832279693) (lf 1080976069815566412) (lf 882795691481989156) (lf 14832279693)) (node (lf 17181311136) (lf 9298194935630231552044) (lf 17181311136) (lf 17181311136)) (node (lf 9076870068535266394278) (lf 1144046255204073572) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457325) (lf 1153002877996924942) (lf 3457325) (lf 3457325)))) (node (node (node (lf 139271) (lf 3285391) (lf 8560036929110215540756) (lf 139271)) (node (lf 11342766245) (lf 131949449314309) (lf 140751984590908) (lf 11342766245)) (node (lf 1062962225558880396) (lf 9371864823832450269238) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927759) (lf 84669039607834) (lf 7449927759) (lf 7449927759))) (node (node (lf 6420178585566483398790) (lf 10604290168) (lf 999881586957058070) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 102265185566778) (lf 131403384938639) (lf 131403384938639)) (node (lf 103367511432038939215151174) (lf 102262635266106) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 96763667513392) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214797335) (lf 981884783385329718) (lf 8191183119025716002848) (lf 2214797335)) (node (lf 100617327796375) (lf 8855256905078282829868) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376054863) (lf 139646433263694) (lf 6376054863) (lf 6376054863)) (node (lf 3383707) (lf 140752723869788) (lf 3383707) (lf 3383707))) (node (node (lf 122606218043535) (lf 119855827861582) (lf 8560081975002093977638) (lf 122606218043535)) (node (lf 11953940561512599404548) (lf 7527109347266800336942) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642313) (lf 1022398488668962828) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277113) (lf 1153009475066789902) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1187973) (lf 3473785) (lf 140747420958740) (lf 1187973)) (node (lf 3154468899) (lf 139646433427463) (lf 140752387293246) (lf 3154468899)) (node (lf 647185) (lf 9298140897932261146678) (lf 647185) (lf 647185)) (node (lf 132507057856689) (lf 1022418281220735008) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731956877) (lf 94567060324396) (lf 8560289131788860375062) (lf 9731956877)) (node (lf 132503030849709) (lf 131951999451214) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798002144061571222) (lf 1035940071326990412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13872496543863466033208) (lf 1130525564609478712) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14563942553) (lf 102263507501114) (lf 7305793446681575456800) (lf 14563942553)) (node (lf 12416639145) (lf 8043699245025388494892) (lf 12416639145) (lf 12416639145)) (node (lf 6376104025) (lf 117655798054998) (lf 6376104025) (lf 6376104025)) (node (lf 3293455) (lf 6789077436038792790028) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 139646433083399) (lf 1153030367398641702) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 9371864819434403758126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007725) (lf 1044959917515800588) (lf 1007725) (lf 1007725)) (node (lf 3342661) (lf 140747018305550) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 675621312126959636) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 1080983766396960858) (lf 1153042462697816112) (lf 88859811084653856798556166)) (node (lf 1044953874296258756) (lf 95665565499438) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1859755) (lf 1022418280415428628) (lf 1859755) (lf 1859755))) (node (node (lf 11476770955) (lf 9060335621) (lf 720658407912374294) (lf 11476770955)) (node (lf 90673421238059478307651620) (lf 837765198806204462) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832836819) (lf 918836585276473402) (lf 14832836819) (lf 14832836819)) (node (lf 2023669) (lf 140752723378208) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 819750798753185838) (lf 6125057710773940551712) (lf 14161207443)) (node (lf 837769598262853778) (lf 139648580960356) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357961242) (lf 1144026463994675276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703836) (lf 124807723647038) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 102815008776331) (lf 112159246368844) (lf 792723698397610020) (lf 102815008776331)) (node (lf 69823216705591) (lf 981879283478380588) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076773038304280612) (lf 1080983765390327898) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 140746884087820) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1220741) (lf 3424615) (lf 8191075026037589147668) (lf 1220741)) (node (lf 8486322024707295297670) (lf 139646903238756) (lf 1153043562746331192) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 8486340043499488362550) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177933) (lf 82470016352278) (lf 16175177933) (lf 16175177933))) (node (node (lf 13758472331) (lf 10603839495) (lf 1153012774138593302) (lf 13758472331)) (node (lf 34637904994343) (lf 100066162147382) (lf 34637904994343) (lf 34637904994343)) (node (lf 990910679371776148) (lf 8855401027962940342330) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 2007157) (lf 1022418281623388198) (lf 2007157) (lf 2007157))) (node (node (lf 100615985504407) (lf 1080959575597105159) (lf 6789194540624220913696) (lf 100615985504407)) (node (lf 34638441930775) (lf 783720899873718316) (lf 34638441930775) (lf 34638441930775)) (node (lf 16980353243) (lf 1135024762163740750) (lf 16980353243) (lf 16980353243)) (node (lf 17249067261) (lf 1022439174492110918) (lf 17249067261) (lf 17249067261))) (node (node (lf 120957017735308) (lf 112159246712908) (lf 140748494700580) (lf 120957017735308)) (node (lf 5570601027) (lf 9372026947921477763116) (lf 5570601027) (lf 5570601027)) (node (lf 1908841) (lf 1080990362460094566) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 675618013457858574) (lf 3211569) (lf 3211569)))) (node (node (node (lf 204805) (lf 3457393) (lf 8560081965106489327636) (lf 204805)) (node (lf 11879653541) (lf 1135039055815114757) (lf 1044957166320730172) (lf 11879653541)) (node (lf 6375989323) (lf 1080963973643878454) (lf 6375989323) (lf 6375989323)) (node (lf 7449731119) (lf 1022425977399590938) (lf 7449731119) (lf 7449731119))) (node (node (lf 783713206178758790) (lf 138549069316103) (lf 999881586957074454) (lf 783713206178758790)) (node (lf 1071953480082866318) (lf 963882481047224396) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 119311441748119) (lf 1035930176930496570) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 1022435874480783408) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825410069) (lf 1080963973643681799) (lf 972865486348320800) (lf 3825410069)) (node (lf 1107986675685277846) (lf 7527109346167288709164) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 69825364451415) (lf 1144040757645852750) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 140754334498910) (lf 3260681) (lf 3260681))) (node (node (lf 999887088878043278) (lf 126450682937351) (lf 8560118003799113007142) (lf 999887088878043278)) (node (lf 13758963909) (lf 837765194913890350) (lf 13758963909) (lf 13758963909)) (node (lf 108807751488355205487591464) (lf 1130491476795719692) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3440955) (lf 7305658328797149446158) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253521) (lf 3375485) (lf 7305793440084505690132) (lf 1253521)) (node (lf 11745468587) (lf 1144052852273938439) (lf 8191345268403510935620) (lf 11745468587)) (node (lf 925713) (lf 100063612010550) (lf 925713) (lf 925713)) (node (lf 9445818464107210014896) (lf 137999447195680) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11879456909) (lf 94567060504620) (lf 8560009910810986151962) (lf 11879456909)) (node (lf 11879686313) (lf 981902377114878038) (lf 11879686313) (lf 11879686313)) (node (lf 1777753) (lf 8043744298613848326220) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 107758783856700) (lf 1007675) (lf 1007675))) (node (node (lf 50031738707987) (lf 102263507681338) (lf 8560181050895361425440) (lf 50031738707987)) (node (lf 34638710399003) (lf 9298077842039919706156) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376071201) (lf 1035945570093285462) (lf 6376071201) (lf 6376071201)) (node (lf 3227925) (lf 6493974566855176880140) (lf 3227925) (lf 3227925))) (node (node (lf 12013854883) (lf 1035945571099918422) (lf 828759092486406192) (lf 12013854883)) (node (lf 4899528773) (lf 1080959575597367342) (lf 4899528773) (lf 4899528773)) (node (lf 1007727) (lf 1130491476929937422) (lf 1007727) (lf 1007727)) (node (lf 3342663) (lf 8191237152325639897102) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155659) (lf 3539279) (lf 8191327224318187470862) (lf 155659)) (node (lf 3020234789) (lf 117656804851798) (lf 990888681219260464) (lf 3020234789)) (node (lf 5973286981) (lf 963865984480493614) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 124804099719182) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1646761) (lf 3506557) (lf 1153040261795479572) (lf 1646761)) (node (lf 12550791339) (lf 918828892587393068) (lf 8191345269503022563398) (lf 12550791339)) (node (lf 6107586627) (lf 9298194941127789690934) (lf 6107586627) (lf 6107586627)) (node (lf 974965) (lf 1022425977802244128) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 1080958477629521964) (lf 8560117997202043240474) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 1144031963700510806) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120901657) (lf 9371909871923351961676) (lf 8120901657) (lf 8120901657)) (node (lf 2072701) (lf 124809065988156) (lf 2072701) (lf 2072701))) (node (node (lf 1270064576834265098) (lf 1080966172666970119) (lf 1153040262600785952) (lf 1270064576834265098)) (node (lf 102816351084699) (lf 1080958476085739564) (lf 102816351084699) (lf 102816351084699)) (node (lf 729121) (lf 1135024762164019286) (lf 729121) (lf 729121)) (node (lf 3211543) (lf 1153009474932572172) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3375457) (lf 8559964871516177481748) (lf 1597579)) (node (lf 100617059377319) (lf 1135026961925505114) (lf 1044936275599523896) (lf 100617059377319)) (node (lf 6107521091) (lf 9371981913024715604014) (lf 6107521091) (lf 6107521091)) (node (lf 7584194661) (lf 1022424877485293588) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476885643) (lf 94568604295212) (lf 8191075027137100775446) (lf 11476885643)) (node (lf 97318390243469) (lf 95668115636270) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832836805) (lf 9371864826031473524794) (lf 14832836805) (lf 14832836805)) (node (lf 2056439) (lf 90166597746724) (lf 2056439) (lf 2056439))) (node (node (lf 1243006692703223812) (lf 95662746484743) (lf 7231862355198526914592) (lf 1243006692703223812)) (node (lf 4094107669) (lf 131951999516784) (lf 4094107669) (lf 4094107669)) (node (lf 9224371956933029675210) (lf 1080976068808933452) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544365527102) (lf 17181728830) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14832378011) (lf 112159112331340) (lf 828752495416639524) (lf 14832378011)) (node (lf 12416589985) (lf 1035922479141126188) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798886) (lf 9372081016405773746266) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162407) (lf 1153042460281896972) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3309929) (lf 7231862348601457147924) (lf 188423)) (node (lf 7046766631) (lf 126451891093511) (lf 17180377148) (lf 7046766631)) (node (lf 6241755149) (lf 918834384776822838) (lf 6241755149) (lf 6241755149)) (node (lf 1135039063399170220) (lf 1022438071759241238) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1171471) (lf 10604290148) (lf 7305739397988488773654) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 918836589168787514) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1761367) (lf 8486484160886587736122) (lf 1761367) (lf 1761367)) (node (lf 1024117) (lf 1022425978204897318) (lf 1024117) (lf 1024117))) (node (node (lf 6715326495144419672198) (lf 1135002772669693998) (lf 8191147090228696973344) (lf 6715326495144419672198)) (node (lf 93696104730989123407855638) (lf 9371729710346070769708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810637) (lf 119854821228622) (lf 1810637) (lf 1810637)) (node (lf 3195139) (lf 1022439175700070488) (lf 3195139) (lf 3195139))) (node (node (lf 122606352326811) (lf 1144026464464650316) (lf 8117450188125295378468) (lf 122606352326811)) (node (lf 13624729795) (lf 7896026214343152943150) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 9372081023002843512934) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424565) (lf 6493974567954688507918) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598041) (lf 3473779) (lf 8560117993903508357140) (lf 598041)) (node (lf 15637881001) (lf 1144046255204073479) (lf 140750776483902) (lf 15637881001)) (node (lf 52232104501263) (lf 963870382527004726) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 1022407286104293408) (lf 16040911023) (lf 16040911023))) (node (node (lf 139279) (lf 783720902088310828) (lf 8191246163922941165590) (lf 139279)) (node (lf 62125695672361) (lf 112160790216780) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 9372026955618059157562) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783927) (lf 140754334122032) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893333) (lf 1135007170716205110) (lf 882793492458749984) (lf 10268893333)) (node (lf 3825655833) (lf 8486340038001930223660) (lf 3825655833) (lf 3825655833)) (node (lf 140202699612319) (lf 139646433427534) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244301) (lf 5903624713299868942348) (lf 3244301) (lf 3244301))) (node (node (lf 1319071) (lf 8926462030) (lf 999890383050080294) (lf 1319071)) (node (lf 98531217785703672605851654) (lf 918829986730311726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957033582760) (lf 124803965485068) (lf 131957033582760) (lf 131957033582760)) (node (lf 3244351) (lf 1153018271159943182) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3359063) (lf 1153042460416114702) (lf 548899)) (node (lf 92370051022980) (lf 1144031961552699399) (lf 990888681219276848) (lf 92370051022980)) (node (lf 7047159881) (lf 9371909855430677545006) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 140752723230734) (lf 1941707) (lf 1941707))) (node (node (lf 1812045835) (lf 3408255) (lf 1153049057888632852) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 94568604008492) (lf 8191345279398627213400) (lf 6862972516324592599178)) (node (lf 1728707) (lf 9372026953419035902006) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 1130522264463933472) (lf 974947) (lf 974947))) (node (node (lf 3422740499) (lf 1135001672419213317) (lf 140747823611930) (lf 3422740499)) (node (lf 3959873587) (lf 119857371611226) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 981896877006602316) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675216444) (lf 122052435230780) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14698143899) (lf 1135009369000722437) (lf 8560289137286418513952) (lf 14698143899)) (node (lf 1126002723126591642) (lf 8043744281021662281772) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 811075) (lf 119854821310554) (lf 811075) (lf 811075)) (node (lf 3326231) (lf 8191093036038052151308) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3375461) (lf 6789122476433113088020) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 126452897726564) (lf 140749836894264) (lf 127005338427555)) (node (lf 14698520779) (lf 1135002771931463726) (lf 14698520779) (lf 14698520779)) (node (lf 8389501029) (lf 1130525562193559572) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887652990688889487364) (lf 100066162434102) (lf 738672806287671318) (lf 9887652990688889487364)) (node (lf 792728653582860428) (lf 1135002774213197870) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564237461) (lf 1080966172667134010) (lf 14564237461) (lf 14564237461)) (node (lf 2056419) (lf 1022425978070679588) (lf 2056419) (lf 2056419))) (node (node (lf 1253525) (lf 981880385204600878) (lf 6494001599448057430048) (lf 1253525)) (node (lf 11363716799950966112276) (lf 139648580960376) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9224371956382669815962) (lf 1144026463994839116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358887647) (lf 1022438074846249028) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805747853) (lf 1035940073541779532) (lf 8560118002699601379364) (lf 10805747853)) (node (lf 12349472928) (lf 1144008871808630828) (lf 12349472928) (lf 12349472928)) (node (lf 131407143297191) (lf 1144040757645852772) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326247) (lf 7231790287708884205582) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3441003) (lf 1153011674492731412) (lf 1237127)) (node (lf 3825606697) (lf 1144040758115811430) (lf 140750776483900) (lf 3825606697)) (node (lf 130305886822541) (lf 8855355989767643299894) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211023) (lf 1022405086678351898) (lf 7584211023) (lf 7584211023))) (node (node (lf 87420906365067) (lf 131951999623280) (lf 1153022669743390742) (lf 87420906365067)) (node (lf 97318524477583) (lf 102265185402938) (lf 97318524477583) (lf 97318524477583)) (node (lf 48934106488855) (lf 9371927876426256826426) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 1044959919260631078) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026205551422750854) (lf 100064484245558) (lf 828750296527601696) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 7896026213243641315372) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376087639) (lf 131948912345166) (lf 6376087639) (lf 6376087639)) (node (lf 3326211) (lf 1022439175968505948) (lf 3326211) (lf 3326211))) (node (node (lf 87421577519247) (lf 117656804573262) (lf 1153049058962374692) (lf 87421577519247)) (node (lf 55530505183301) (lf 819750797746552878) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227497) (lf 1144052852273938552) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424567) (lf 7969714093854136991758) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253511) (lf 3408249) (lf 990873288056471572) (lf 1253511)) (node (lf 3020251171) (lf 138546787581959) (lf 999920069864292414) (lf 3020251171)) (node (lf 647241) (lf 981884781036519478) (lf 647241) (lf 647241)) (node (lf 13577312605488510992432) (lf 1022413883174158368) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3288604689) (lf 918828890909671468) (lf 8191345243114743496726) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 119857371365454) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804653068439) (lf 963882476215320652) (lf 135804653068439) (lf 135804653068439)) (node (lf 66527500640313) (lf 1022435875017654328) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12416393365) (lf 918836587491065914) (lf 999887084515213344) (lf 12416393365)) (node (lf 8120639529) (lf 9371783753541599313964) (lf 8120639529) (lf 8120639529)) (node (lf 1144036915530088606) (lf 9298140915524447191126) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3211535) (lf 7231790286609372577804) (lf 3211535) (lf 3211535))) (node (node (lf 1319057) (lf 138547525812302) (lf 990883183661137958) (lf 1319057)) (node (lf 127008023044291) (lf 8855355985369596788782) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957033337000) (lf 1022438071088152588) (lf 131957033337000) (lf 131957033337000)) (node (lf 3195205) (lf 990869989521588238) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 5903633724897170210836) (lf 1335429)) (node (lf 30239724199971) (lf 1035947770123173978) (lf 1153030368069730352) (lf 30239724199971)) (node (lf 14564270277) (lf 9371927869829187059758) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 1022407285298987028) (lf 1958091) (lf 1958091))) (node (node (lf 5033385995) (lf 3539327) (lf 6493974572352735019030) (lf 5033385995)) (node (lf 26941055082509) (lf 1135001674701570092) (lf 8560289170271767347292) (lf 26941055082509)) (node (lf 14430134419) (lf 918836583800078394) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 1130525562998865952) (lf 811059) (lf 811059))) (node (node (lf 10403094675) (lf 1144008871808172037) (lf 8191327230915257237530) (lf 10403094675)) (node (lf 12282388627) (lf 131951999451236) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 1080976068271964236) (lf 52232909905947) (lf 52232909905947)) (node (lf 1153060609606975724) (lf 17180680252) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 1144016568860000314) (lf 8560036937906308562980) (lf 14698111115)) (node (lf 68723570860077) (lf 963864886311043116) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859747) (lf 1035947769116541018) (lf 1859747) (lf 1859747)) (node (lf 3277083) (lf 1153018271025725452) (lf 3277083) (lf 3277083)))) (node (node (node (lf 303109) (lf 3539301) (lf 7305631310497920057364) (lf 303109)) (node (lf 8486285992611741450374) (lf 8926462052) (lf 8191345261806441168952) (lf 8486285992611741450374)) (node (lf 981896882577490058) (lf 837769591484006454) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8389500973) (lf 1130491477466808342) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887797121270329483268) (lf 112160790339660) (lf 8117315072439892623382) (lf 9887797121270329483268)) (node (lf 1062944631225090188) (lf 100066161967158) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16443482261) (lf 8043744288718243676218) (lf 16443482261) (lf 16443482261)) (node (lf 1859763) (lf 1044959919126413348) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 1035923578652311559) (lf 7305658338692754096160) (lf 84023517546404981246148614)) (node (lf 31339772796967) (lf 783720898397323308) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 1035945568885194830) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153061709118554334) (lf 140752723673156) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 87971266199692) (lf 112158239719429) (lf 990882084149493796) (lf 87971266199692)) (node (lf 140749837828256) (lf 9371981911925203976236) (lf 140749837828256) (lf 140749837828256)) (node (lf 8781695141208057757862) (lf 138546787582052) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522861) (lf 5903633721598635327502) (lf 3522861) (lf 3522861)))) (node (node (node (lf 204807) (lf 3375473) (lf 1153012774004375572) (lf 204807)) (node (lf 11879653543) (lf 131950321795184) (lf 999920069864292412) (lf 11879653543)) (node (lf 1062970472097464460) (lf 981884780365332534) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927727) (lf 124804905009178) (lf 7449927727) (lf 7449927727))) (node (node (lf 711647915559436422) (lf 10604306552) (lf 1044917583901851670) (lf 711647915559436422)) (node (lf 792729753094504590) (lf 1135009371282964538) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 103367511432038939215151126) (lf 1135009369001066554) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 124806381404208) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825410071) (lf 100064484425782) (lf 8560118000500578123808) (lf 3825410071)) (node (lf 135801968320663) (lf 819749698234925100) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 1080990361923141710) (lf 8523604055) (lf 8523604055)) (node (lf 3178761) (lf 140754334482524) (lf 3178761) (lf 3178761))) (node (node (lf 720663361889681550) (lf 8926298190) (lf 1153018272770555942) (lf 720663361889681550)) (node (lf 11953940561512800755716) (lf 837765193437495342) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642281) (lf 1022399588180606988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309881) (lf 1153011674090078222) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1253509) (lf 3506553) (lf 891794094777942036) (lf 1253509)) (node (lf 3959808043) (lf 139647037456504) (lf 140753058463806) (lf 3959808043)) (node (lf 925773) (lf 9371927874227233570870) (lf 925773) (lf 925773)) (node (lf 141303419347121) (lf 1130504672277626912) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805715087) (lf 981879285692973100) (lf 1153043560464629782) (lf 10805715087)) (node (lf 11879702697) (lf 10604183630) (lf 11879702697) (lf 11879702697)) (node (lf 9076770979996205891734) (lf 1080976068271784012) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 1044959920468590648) (lf 1024123) (lf 1024123))) (node (node (lf 14564139161) (lf 102263641718842) (lf 8117450185926272122912) (lf 14564139161)) (node (lf 12416639129) (lf 918828888695078956) (lf 12416639129) (lf 12416639129)) (node (lf 778333) (lf 1135024762163855446) (lf 778333) (lf 778333)) (node (lf 3326223) (lf 8191029985643268849676) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 139647037456462) (lf 1153040263003439142) (lf 11476967587)) (node (lf 1035945575462789254) (lf 981880382318821422) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 893003) (lf 140752723214348) (lf 893003) (lf 893003)) (node (lf 3162439) (lf 990869989521604622) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 7305586274501646270484) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 119855693889626) (lf 1153043562209460272) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 1135002771931299886) (lf 1663051) (lf 1663051)) (node (lf 2056363) (lf 81370504724500) (lf 2056363) (lf 2056363))) (node (node (lf 13624254603) (lf 126452897726469) (lf 7231844335302459260950) (lf 13624254603)) (node (lf 90673421238059478307651596) (lf 918829992099020846) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564352197) (lf 8486421110491804434490) (lf 14564352197) (lf 14564352197)) (node (lf 2056437) (lf 140754333990944) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 837765197128482862) (lf 6493992592248802672672) (lf 12013756563)) (node (lf 4094058533) (lf 1080990365010231398) (lf 4094058533) (lf 4094058533)) (node (lf 104576584825608357357895706) (lf 8855473095452583051340) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2089087) (lf 124809065988158) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 963882479369502796) (lf 8117360116132747804708) (lf 120409073901723)) (node (lf 69823216705583) (lf 8855419034664868462636) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 9298239996915272777818) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 999876089398935564) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1351813) (lf 3457383) (lf 8560009907512451268628) (lf 1351813)) (node (lf 1384489) (lf 139647037456484) (lf 1153049060304551992) (lf 1384489)) (node (lf 42336231399437) (lf 8855274924974350483510) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 137998776107030) (lf 16175177901) (lf 16175177901))) (node (node (lf 11611021453) (lf 10604306510) (lf 792716001816215574) (lf 11611021453)) (node (lf 26941189316623) (lf 1080963976731164726) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854691476) (lf 963872582892437562) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389599349) (lf 91266109374502) (lf 8389599349) (lf 8389599349))) (node (node (lf 118208171548823) (lf 1080959577141149742) (lf 792721499374354464) (lf 118208171548823)) (node (lf 65425170178103) (lf 8486285994806401679404) (lf 65425170178103) (lf 65425170178103)) (node (lf 1810651) (lf 1144031961552699470) (lf 1810651) (lf 1810651)) (node (lf 17249067249) (lf 1130525565549002822) (lf 17249067249) (lf 17249067249))) (node (node (lf 120956615032972) (lf 1135019264605519877) (lf 990882084149510180) (lf 120956615032972)) (node (lf 5033746499) (lf 1135001672419835948) (lf 5033746499) (lf 5033746499)) (node (lf 62129454243941) (lf 9298240003512342544486) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244337) (lf 7305586271203111387150) (lf 3244337) (lf 3244337)))) (node (node (node (lf 204817) (lf 3482023) (lf 1153018271562596372) (lf 204817)) (node (lf 12416524453) (lf 1135039056419192944) (lf 140752387293244) (lf 12416524453)) (node (lf 5302214671) (lf 100063611830326) (lf 5302214671) (lf 5302214671)) (node (lf 16175194343) (lf 1022435873004388378) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 138549069406332) (lf 140747555192854) (lf 1187857)) (node (lf 1071953480082833550) (lf 981896879556739148) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122610110881991) (lf 9298194943326812946490) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 1022438073504071728) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972893717) (lf 1080963975187660854) (lf 990879885126238240) (lf 5972893717)) (node (lf 9076626847213796245654) (lf 837764093925867564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 131949449314382) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293449) (lf 140753059471464) (lf 3293449) (lf 3293449))) (node (node (lf 999887088878010510) (lf 126452897726542) (lf 1153022670817132582) (lf 999887088878010510)) (node (lf 918844288368394372) (lf 8855274920576303972398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751488355205353373736) (lf 1022407284762116108) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 8117315068041846112270) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384593) (lf 3391869) (lf 8560172037099036901396) (lf 1384593)) (node (lf 11611234467) (lf 1144052852877934716) (lf 8560289157077627813956) (lf 11611234467)) (node (lf 12396716463577138528272) (lf 1135007169977810998) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 1085498367919587504) (lf 124805307678752) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879587985) (lf 1035922479140667399) (lf 1153009475872096282) (lf 11879587985)) (node (lf 11879686289) (lf 1035945572643422294) (lf 11879686289) (lf 11879686289)) (node (lf 5973401673) (lf 963882477154910284) (lf 5973401673) (lf 5973401673)) (node (lf 2072827) (lf 124807723647036) (lf 2072827) (lf 2072827))) (node (node (lf 50031738707979) (lf 102263641899066) (lf 1153030366995988512) (lf 50031738707979)) (node (lf 34638576050203) (lf 9371864818334892130348) (lf 34638576050203) (lf 34638576050203)) (node (lf 778273) (lf 9298194958719975735382) (lf 778273) (lf 778273)) (node (lf 3277077) (lf 6789122472035066576908) (lf 3277077) (lf 3277077))) (node (node (lf 12013887651) (lf 1080981567239487574) (lf 7231952435987167510576) (lf 12013887651)) (node (lf 598087) (lf 95665565319214) (lf 598087) (lf 598087)) (node (lf 909387) (lf 1022413881966198798) (lf 909387) (lf 909387)) (node (lf 3342667) (lf 1153029266276384782) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p38452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a96382862105160a34952539f84c217b23ebc8250fad4e7624184d6a73716b42f55399827a02229cbc63d0cf50e263568388a72b1934390485190a2181a9c9c6610e614d5633182d890ff1c1435c831906364d5429747518ea221fa99dc6fb084618d499d47558eaa21f438653918e0a0a1c1c6538f850e188a9c6c18d26ed4e2e35286b9097d4e2638282870cd20e243568738a70b19149c2538785024e1606182b49033223440c534d8df6147c28e85ff26991c9e37c8726a7071c149c0c6cb0a921c629bfc6590e4d35ee3828d7aa6fb198439b482b8db61c9240dc6f71116223c3aa875110fa206c9be47538ea620aa9bec51f0a3a17dc345870aa6f704640a753798c9a1b6c390533f8e0a4cfa9bbc70506260e2a9b6c63726da1c82247c48f092200ba9bac7050e710e463828390a6e71c140cf934889f31bb40a2836289e713e435584f2a6e3196c37c86db07421c8a9b7c6f90dae194c39145a98b1a16a29b6d3350e214dae2c98597046d4da6958872090971d544258606a6cf181c43e888d10954d9617d83b490431d4c41053638c6e4d8629a935ca6bf18d429b935d8abe1be49ad870b10fa1d5440c888b25a14d6e2af84250cb21be4343868b0e424adc28d53599102206a9abc43526ab10cc0175353886210b401752b7a56e206a9a8d32f11214d3e1898390a69b1a44390534b8b2a165c01753498926159429753478db21584390534591261c829a1c66f268321fc4408858a67f0c4c1c4533d84a609348d4533b911e1d4440d888b0eaa21f429b870b0d16146a99cc6f90e4507f60fe831304794cde376814506b94cd698c888aa6671ae427d533186264ca2997c873107921364268606a65b0f8c2d44815907e217c40a53178e524c5c163532b8c0e207c42f8850a653186430a8388a64f0c04158532581860ada991c30f07014c8613b830f07094c7e24986ed0aca051427d47218df21c8298ec1e703ad4c6e40c9319911a21f23dcc85f0f714c5e3dc885f11254c5611a866704711f561b9806b0faa4c4e42a875ca6230c5c35d811d06b94c3e1e183f2a61b010404f844b01894c2e01f825503ea083a984c77b260f21ec3cd4187892614a20c2c187000e0612982c0e903c94c0e0a386ed02914a8637592a0a6031ab435c84f0a27b4c0489e825322914c06127825122ad05be01e816f01114b9e2d6841525cd4bfe2c985af0c454be602992f8a5fb014413e827f046d4bee206840522f545d61ff840522e94be61e383f0a5ef1c141408622a5eb05dc20d92f0a23b447489d824122594476123824d22394bce121825122754b9e02892e6a23f0944126911ea5e3014412c8088a5df06a481852ed84fa1914975c42f0c454ba643d87bca5cf08e401683f4a5cb014c20a8088a5c719b48c952e1874e0eac90952dd80a24b7296fc25500a207d411c52dd8472005c04452db80a2095c11d47f790f21fda967c6690e654b362f985f90d360e0443288730fb94b2624987030a5e10cc1f952bf911a1f62112c31506ea08941ad52bd8df20c3c36d8385258a1c8a95bc751111d4a8e951852ea56b1c1495b52a98b161b2431992bc98472c7c6e092cd255236fc611887d0eaa206444592ce9847308c9548dbf1b821be458f86c725920e5466d92b38e0a063495b52a98d96308c3218c838dfe4afa611cbb1256636fc58f8c231b2a150c0c786ff1aae1234296842f08d6347a611cbb1256636fc2a48bb11906308c66d4d7b87160e3435286110e39308e58f818d256636fc37f8c230715320e6e08bb1256636fc95a92a9111e1d444318a4125b60e741c98d7b19060c546d48211041246da96dd2b5072649026bdc6ff0df20e7464183931e123c2c6de86cf061a1b0c34d8481090635ec36592d98dda1aea954c55325514ad69598dbf163e4b646ca8533256a347a96cc5310dfe063c96c848d0a594b6629892d78dfe183c95552d38e0610bc29652b39b821be4959875510fa4b2a959cdc11032222c95992cd1b822c7c6df92cfa59e1be46ab86590e421a4436c86db25a635ec64192d5828a079c0ed52d382f6063c6ca85350a394b3e2a692cf1b2a14d46ab92d18df2196421287210d22146a967c54d0df215946bd8d570db24b3a966c5591aad4ace6e085490dfe222c4258b1f256636540c792cd0e3a1a8c954854d0a514b369668d1f0c721bfc37c860f0c224a9c6d48cdb0b16355c13886590842181a954c6f91b7a1b3c95452cf8cb21c82966c6ff0c8210bc38e86a30a594ace37f8dc1259a4acc68f52cd8aa6222c40c86f90a66108c28d869125514b2e363863707321c32964c70d0c5e36a2963c6f90e4a1c9c34385f10e194b1644787db91021f6a961c30d07014b062a48714a57f152438e52bd8412167a95dc70507114ae637c881910361d543a8887d111e1c2c2f88720a56f0a041c652b58a6214d46df86ff25671b2c320871c98471c143528c231a3e19042a2871ca563181c447884d91022132957c6bf0c6a1c32956c88d11154aae365871c98471bfc6e08553084614cc37d92ab111e1d4440d884d0a3e146c0bd8695071a09ac143828118462ec432d86390c0d4aae1898c830db64aa639086591aad4a9e29686b9071d4a9629692a38932126c01752a18b26199c11985baa53f0f1c1fc529d8dce1ce22f3c53d0a4d17962f280870bcd) (ReplayFast.packedGroup 6 0x1eaa3c4c86b0f111df6435877c8ebf1fac3af47d38fd61f4a3dbc7eb0f6d205e41688169093217c42841f390be07ca423c85f10b920ce43988708f8f21cc3e347e990e620ca215c7e908551fd63f487f4904b1fa442447fd8fd21ff23ffc825108d1f0e41287c28f5b20943d647a5904a1e923a3c87b0e8d1fbe43d87ee8f2721ec3c9474590f21d123f1c8790fc51e9e43c87a68d3721a434d47a390ce1a6a3d0c8610d35181e42986068ec3213c303442b8ffe10aa0f9c7a103e51d7e3d181f280d71d8403547598ebe01aa3abc75900d51d3e3ab806a80231d3c008474b8e9600423a6c74d00211d263a480108e8f1d1c008545d8406167a3f0c7e10fd6225c394537f8df24dfa1c0c6fd07010e1637e838487071bf41c1470b8dee1c2a389c6f70e251c4637b8710a55f1bdc95747298df21ca228fc6fb0a3d148637d85208a371bec28d451d8df614722cec58b0b39167e2c5859ea89f014ca27544d809a51329f7c04f27dd20f6380883ca74b01349d254098b2650229c3c645270d0f2602983c8a79309f49e4537d8e024df29d1c6ff27454e4e3809392a607013c98141fd80a207f298ac05126294aae37f92aaa7031bfc9c0530f80a64c3a9bdc04f26f54d1e32c9346a6931c0c9a441878e06061a973c25b25cd4b3e38092ce846b014411a423780a208da11cc051047108f6028823c87eb014c1fa43f980a60fe21f9c05307e50fc602983f087ef014c1fb529f80a64a7a39ac7010e691cce38087328e6f1c0439b47318e021cc239cc7010e714a76380929c8477014411d452b8e0614aa294c7030a5114be381852e8a4f1c0c293452d8e0614b22f3c7030bcd1c6637f87188403165c10043cb8b2a0f2a06cc04d01b1037602680dc8b77164c2dd4149809e05220a5c04f0295053e027814e829b013c0a640db809a036a06ac04d01a9035e02680d6818b00ec0624147809e051a2dcc5930b7116de2c985b68b6b164c2da45b38b2616ca106c03f0419084e01f8212841f00fc1074211807e08421efc04107bd0e2e382838a871b1c141c652cb8dee4b2a38ec6ff0e391c6e37f871a8e2f1bfc38b47158dfe1c52a25c6f72895510e37b9442a54b1c0c9525081807e4202a0bc63f282d4ea638193a8a6d701449b54f9185320a547c8545b87c64a323a2c745002151660528622892f1aec0919454892b125424b802ea8af45942c39254a8ab187430d80ab2695514e0158023086d51460e081bb01360312a27c3c707e5513605280d685b7013402882daa8971bec37e8ccca8932be42b08b04a88f18cc104829ca88b154c58854438df61be46d3544180a613caa1fc58b0b1a36b2a1ec6d70db235faa1dc5590aae34f2a1cc65b0ca63092a1bc281034a0ad2a1ac48b098150ce2ac85531a9150c6a178029023208dc1b150379f56118c81b508180e2007c1074fad9f5a118c83b4fb19f62118c840542f809e01441b147558dee1d52a16d2ad105d50a62c686570dbe50a2a15c277284b0e7ca1254298432169aa13c3010571509632d888b8dee222aa11c15d0fa95086362862f0e1b1bdc386541f86020a041595195a34e42bc1a09194a6331f243dac85f0f691c3e37b870ea58709dc961488b8e1a4c64445480590be20123ecc55d0e411d563aa87d889b7136c35d541d863a1aeaa0dc6fd04ee0e6c1c0540b807600fca055419865a20d641a885f0f91505e01d803f05ea09f41595415906621cc3d954138f721f7a432c87309022192a08c2091d51503e1208ecea7f74fec035540d80d64fec05b540b85020adaa04c65f0b6920f63308732900720f44398802a80f0c4c1ad540590be20d23b6c04510f21db406554038ca616923adc86b0eb601aa406c80d00d55006419887311054ffe0b58088a7cb137c27281de8f0b21e43c253dd907e207a0b9c17327b9218e44088630d351d763ae806aa5d34f943c4477b90f61dea3b2c76525d20bc29fec39516dd4fee9f08758a7f3041409a53f79eba4fce38093f327eb153c2a885531a7d4fce381870127e34fc46b885551a954fc62ab85591a654fbe0b68146a60f07949838764a7db0e845f153d998864f6464a47cf90e61f3a9f5c6c927d321cc432c8650d354f9e43c876ca7cb21ac3ce53e38736325240ac6dd09aa20542d253e190f61d929efc17527bb03fc04453db873a4f661cf8bd0922b0e4c48a53d7817e0ad250aca15142602229eac7db0f991d763ae812710aa1dfa406c75b10d620329e9c04d05c14f4651e8a3f01114f3e0bb8088a79b0bec1db53cb860a0c0c04453c985ea4f1e33182dca78b1bfc2a492aa8793124c1e483f0898b0d8c1ad811902d6052225ec4bd0d4613129e1c3c9078612ea9e0c7010dc61994399482b8dfa0e7441552c18dfe1b2c960438987121cca409c8731025179e24685e6a77f1fac3f053bd85e60b629ddc2f305b94ee63e8883f90be20fa991c6fd073a4c8a445c88b0fb21c8e37c87230d260e029dbd2bf10f94ed633782e305b14ece306860925394ec6241854f0a354e0e39e9382a75f06649c853ad83324ad2996c58d26594eae36b86530e414ea630d86b50a594e9e1f185a4a69b206c9a653a581f2035a9d1c63b0e821c5a9a7c705269d4d5e20c8088a54b10bc246853b0a590e3e38292a5071e4a9c18c831b26ad1e4643c8790a7431e7c989d31300d5)) (q (ReplayFast.packedGroup 6 0x1fd43c155cb82ea14323b6c0930ed94d0e3149342ab93100c3ad53338dda051499984f8ab8f1bac33382330b695716307862105610d861258037008e055c989435986c21ab41ac55c384ce550aae0c49f095a1aeaac9c0f52b2556fe148820cab7b047c35d55bb820a049aadcc1f9041d56de27294b0ab6b0d4c1a786baab670d5435d55b1aab6049aad7c107024d56b63c3877b024d56ae08281270ef21e1442f55a3811a568aad4d3e10edd568e06595a30edd569e5508559156156960868183026a1e243ca55a3a7c202c2ad0c1832b3f1e443b1559d813203d406b4723a55a4afc391559ba67256669628380ab2f09741075343a6861c2aacac25f04194d5e02093569c3300d401b8e18ab270264062559190661bca43bc81710ed563e2ae94ceab1b154c602558b8da614042a784d4ab13494c2bf915cab0f1e8443655858d260e02ac1c10d0265560604980ca9f8f03c40738fc6aaff00d401c8037208d3b2679c8ec90b463d2a2efc7590ffe177a8a2d1450b0e4862abed4910e1d125624a84f4aaf71ab4abcc6b909e94af620892bcaaef20cc4485575854e0832ab9ce3106563adaab8c547097d55be020803b08a94b66382831325b155b61899558aad705a40a6556981ee036aab3c65b0e5155963e3832eaac711ac680556186260d72aafc6bf0e1d55761c5838d0d5a1864399555b8ed21dfaaacc2870721555e3678724aaab0c4ca3e555384660d8aaa8c1190291553e34885ff0a3555361858346aa97225444387270e4a17c4343870aaa9332bc2358ca0aa8f1b9c399554586261aea446c65b1119550e20d85eeaa830824364859caa7f0c2c9f4553d872a2182a9dc65b0e4d54e637392ceaa6f1b449f45535862a08daa99c27d056954c613e82dcaa5f082419655118c6a5442a96c62f0c6e2ea2a95c4250cba11a2a94d2b70a3d4ca639a87370d5a4ca2a93c6030a355496363951eaa47026401755218cd21ce2a8fc6370e15547636f86d51b79546e17983b4aa331b6c36a8dcaaa2f1b1ca8ad2b92699544e0b38146aa2318dc5bc550fa6a250a2a86c6e90b694ee69dc8344aa17163436f93e8a587197496154cba8f6532aa84c28d0719541e2de85b4aa0b1b1c387550390661bd2a80c0c30c8a09f417982b4a6f717cc385414f829e4dec08d838aa9ff1e8443e54fd81e24e869d081e4a9f70e340bd851ea9f31afca3054f78c420ad2a7ac16d029953ce12c823aa9e3147ca77c4251abd478610c91e0a9db17ec39054eb88220f7aa74c48b097d539e98d851ea1df43bc2679286a9cb0f6c25d5487a90e1ce2a71c169028d538621794c6a9bf09c41c98382a9bb0664a6954db84e20c341c154d98c861c72a6bc4c302ea105c28654d585024aeaa69c42f0a8214b2a68c40d04a62036406847ea99f1b3c35f94c4a99b18bc362870a8a97152c38e54cb871a028c06e54c985160a3424747318dc6199439854c78c8a030c22b54c5a572146c2fb85ff0e164cd439054c39052209c3a892ad29831c2ca5fc5f10e4152f6956851b0bfe1c82a5dc3e10b6552e624684baa96f4cd438654b583f20832a59c199071d52c61e183f0a95f162c42654ad902e1a6aa55c6650dc6104c20d85b2a953199437185bb0b66096c2f754a7891612ea8bfd17f08c63f52a52c25b0469528e08c9302a9434d6428d549f87a21fd4035549d90e61bc4a4dc82d10d952668c3917f099e42aaa4bc863111d5256410869aa927028406a54918ea221baa47c16b028d523636085c10de5522e13385eca913143c2b654878c320e32a42c5470379520e16e82df050a08e2a40c4d510262072a3fc7c30eb151f614392baa8f7028406e54798eb21f0c17754778a7e149aa3ac7470edd51ce3c2874ea8e302849d2546f8142035aa36c2f905ee0222a35c53308462142a34c53b28cf123429353f98a664fe2a32c6690e6d518e1868384a8c314e4a2fc6350e1550c637292cea84f1afca01c6350a6e500ca0fd31b0e15503626f850c8e2b19042a58714a807120c29b93f98846146a9d8c25d04254e9e212851aa6db0bfc17e8088a64b04640a342f18eb21f0c17853218c5e1c4a98bc5010de14bbe13b8384a5a309942f652cd90261352964c0f901b54b0e1368848a57b0f0c1fa52a78b821bc2951c0332819223637c931691031bdc9b6487b862e50c240ac58d10291316a1784c490f31c0c95145f58bea4b32439c6dd274d0e26380838890e3014c964486b8e0a4a9a434c55f25a1219e1ce92bc90c31bf4961485f808e4fe242ec58d2805215631f942690a718fca0f417384c605ca428c6fb2761213e3229324908b0e6c9904839834a4bba2cdc58b0b3516962c685a4841700dc10543d580720f521e8c03907a10f4e01c83d2816700cc05940b5806602d2057c033015d02c601980b0816f00cc05b4137808e04da09ac047026904ee023813a8273011c09c4133808e04ca064c0450191032e02280ca819b0114066421d8092087210fc049043d086e024821a8447012411143d780720f5a110c0490441049e01a812687cf012c1f343e980960fa21f2c04b07c91c9637c87248b4f16342d34831910220c23d0c88d0f4120b64468838901f223440747cb911a1f2a3a5c8550e951da642a87688f8321543e0477390aa1dca3a4c86b0e911fc643588448fd721ac3f847ab90d6) (q (ReplayFast.packedGroup 6 0x5d62bbec1f104355dee01c840526255de62098088aeef024cb8f5775888e568abb9c1c92b395dc60e6959caedf1ff40355205a40a0cf48fe42218b460882bb6c41302ea503215cc41b2ed50abe157861105715dae0ba9712ac3b00a411a8237062e5872bb4c17706f15d9e1f4970d07a54c5611c93150b655d9620a83f0abdb57b40f2576381ee035abb0c79103055d7ea9c866927825a2416c575d81da1114058575b811e02c2bacc3ff07c95d5e29f96e7891a14b2ad6c1532b5a5b9abaac0e1088a1194ad1575383865542ba8c08d01c2032aba7d60102915d36082974b824e5d263bd879b03c95d1e20983f0ae8b110c1e8574385024cfaba0c1cf2e2d5cfe13092e4ae7b1b9c39a573b891a14a2b9cc8e511c20222b9bd5b50295572602595c8ae6b005400e80888027004c00d8088ae4b0744b925733889202c2b98c04727415cbeb0097049077218c41d85a8ae5b012c1dd949eae57099c2f5572982b656bab93c09d013e188ab92c4e12e2d5c8e23280caae430b14064568784aa5a1ab8fc46301955c7604180870a191d7601a875cae3700d40af840b0eb902ce046844501655c663658718ae2f05b4aa85715891613eab89c03b01f60222b88d5a50306017c3cb876901615c3e1fe83bb07ca0f44b86c7ef0ff10b3616682d10c455c2e0e89550ae1316b42f65707882a16b4a27570582da13840a444e989d204740a4570382324fba1fcc3f707f2020401380d8ae03054cad556ff8c7a1162b7ec0a3059a0362a58c41129615bee1678237004a0362b7cc09301915bde2678e4c90631674418883aadeb161c6f656f381424d2ab78c5871cbd5bb630e96ecaddf013c08c934b0316051a70ed6d31d4a3bac1958e1caddb0adcb6a82b4add7057c7464c838c861a8464140b7888a03b405b56e982a65b9e08281329a4316fc69056cf881a101479a540fad9e503c75b56e58cf21792b71c16302b638aab70c35104715b7e3bf8126adbb03d404c80d4adb700fc01d82b6adb303a4b6bc08f015d5b562cb9596ada75b4c71083251c2d5b4e19383291d515b462c38f06ad9f09341238ea0ad9b00d401c8e26ad97161c7a556c98132036275dcebb1dc6090c7674ebb84a2091c75d56ad88265ab2b63cf471d1a15ec74a4f478b0e15fc7a356c58b0e38aab55d6ab0f355b0e42487df07055b060709312ad7f4f9c06455edabda1e62b5ec5972d3d5aee77886ef1e895ae695f87c4ad6f16647414e438096011c72156b58b0e16147a256b38b2e5ac6130820ead5f153c241851cad5b164c2ca84df07e95aae9f080aead533d342c38e9cad3300f4b4c56a780d61fd41eb47bd8e8e1ef2b52c23905b15a8ea3f82eaad434c2c16c42db85b64d2ab4fc25f041d5a76364859906595a6e73a8e670652384ab4cc11701364d2ab4bc197032600bab4ac64d0d9e4ce2b49c557196d4e6e20a939aad1f011cb478fc2ad23182430882dcad1f01247f095ef1fd64c2cb458fd6ad1b05b4272814aad170c947fa539b84b64e6ab44c259047156ce98195b3028d5a1e0fa820c8e2b1b2c38a558b8906562ab42c3130dd60d72b41c31905164aeaa52c5bb294a16cab40c47708e62f9ab3fc645056d58463609610acfb3e6c8dc829724110e3e0cc8541071d59ee07b9492acf3013c02681e0aceb067c43f9674acef1cfc9be5675833e59cc1c8487f8d7221fab39c62105160a3443c567189061482a81d503112159be180867cacdb1b6c99c5609ac1221b2b35c42f0a4d59a612f8212accf130422684beaccb1dcc3cb56638db2120c3425661a96e1c82b2ec4832cb91a1629a94c48d071a14304868290e71634439565f82d20522b2ec5352cb71c2c98d93a6acb31b4c29a85012caf1c2ca4886f0acab0c2c37087a0aca7169437883e109fa13c2b28c5630e715276327858d0b8a5272b27c82d10f9593603e814690ff14bc21a887e8fb31b643ec5373a6e6067c3108390ac97172c37856498a8a4aaab23c53d255555163829544ac8b4ab49d55643a77e225c99c563f846e0d6a176c0af2c7e0bb2b20c0eb05d602bcb1fd3e10f7958f6b0786f0ac771bc4a4d85a4ac734ce43008380ac6f1bcc419885aac6b1ba42d9563384121e8ca02859cac6321243d1562f84c2084ab16c30b0f4158ae20c83deac5304c41a356278a6a4e9c41088870e2158961f18814ac4709c41c056218b7a587e171866eac3b1bac35d561b83ea08d2b0cc3db0795582eb058892ac2f564444856158b961674b0786f2ac27122c28656118b96166ab07c83110dd58360f381bcac17211c3375609a55a1c82b03c6c7072a1c32a2ec3cd28b958160cc92a4908350a410c88410fa60d2ab01c14b2c03047408d86baabff0f943bbc7fd0eed57f6142822f2bf7199c16c55f9abda1d3aafbc16d09ca052222dc6090c2e1152229c45b0c1e114aafac31905160e42ae6c3fd0776049cae683d0abe7168c10e55f1805a0f7aaf7c16b04b20d441bc55ed8f0a04caaf5c03301da1d3aaf4c0e90066011c082875cabcf18443108456abcb106c2f5478f8ffa1e3aaf1c04b008e439aaf0c6650e714a562c39294abbf0f443fa876aabbb17b4041850cabb72a842aa8aa2abb301f428655d7ab9a049aaeac48d0a7e063c29454e18a825382ae9c41507ed51a62179468aba31a7435584beab9f182430b8456ab9b) (ReplayFast.packedGroup 6 0x62ce32d933889334ea424c852cb1631baca0452ed8e06198c97658af882e13c2c56c6332c6162ae0ef81db3153028406c57e5afca2182c53c42525855ff633197fcb14b030c0de58a38b1a1094c32538f8e0219a49c758a1885e1504bce589f8dca158c39a57918dce5e42c4ec5690e6960f62b3819f30794dd6372856926e961c62b3818f2fc5126e217854129a64ea424cc499093661c4311589b8ad24a72a39d47302696266c1994a497632ea42e08bb0ac5b1b54b1658978cca16cac35d86b0269625637286690ad21ce2c49c6e509e162460a2856903bd623e13e9531274a5674c474d25a91a3492c47c1f5056562362c68655084a2122c45d593036d622610a9408aa6f1634a9b58878c361aeac09c315302608b40fb861727495886117962090171fbc4055885881a1d6ac41c4211091620632e8848b0ff014402985bab0fb021c11b587b8f260602c3cc1f5046d61de32585c50da2169ac3ac5c50da21bcac2fc58d30bd1d363d6874cb0e70c54c09541d805600b4a0e587185120a14017413d827a05e2c37c83f10e504060688100b0db030caf39384b0d71d2c3c5539983ba076c0689398b0d3163432a8848b0cf124c35d58658caa212ac31c317005d16e637585b8b03b571cc0e92a0b0c3021404185ee8d2718b410485cb2c2a16743499418b0bf1b749f455078f72211c163866f042a541ac2ec5c51b591d863f48760b0b7199437185b4b0b3183c31082b6b0af00fc01d82aeb0ab57842f258538cd24a72c28c2150b69613e31586271a35613609081a0a5d718f4975553f8daa54fac25c6e92811612607e80c4b08f18e44244437878a10dac22c2192935610e6e498419b6617046df583f8b96370ac1ec3910c32188439c86ab0a5d60ee225844f0c4558563139614b073182430b8450b06f19443375835838203f4a28583380a60fbc017583184b208dac17c6170a5d20b64168856b05b08ccafd55538dd6554ac15c5c51b5d60a6027804d03bd4e9616c93a505c1609e98093ef09f560960c6838cb04706341c55821a67e186494e549b8da2192c2e285a729361bcac0fc45308ae01049a95673ace621fc1c854a18fb2120c2ae94a1111d607613384150bdd606e180863f0d0160660b58148b02f08cc37595c706b616f41b286f2ac43199c16c96210b69605608a8148b0270a1411682008793571c950841507924be429658118c5e1b142ce452bb0165a5c294852b0936603e21a802eb01b08c4100580b893210cc2935809885e030c3228458a9cf108c29b94e72999601e2e59805ac2e5a52b61c6fd2d85582e32686272d2a172cb05580384da511ac00d3312a8d4ee610c93b90b8250a29dac6672b8e08cc2de93b4afff198c13e82f50c7e0b6498582b0affb09f431f8622aff74a84bb295c6aff31b242e597ecab2f1914b3f959705691c6638d87190c121a743995637ac6e19babfbc6330d92172cbf6960f2a815fc62e597f69063189c2df88312fe15fde1d097ed2aee5a52bfac39904da0b94965944711131edc44454b7a96e4ce2bf9d607276e54f2bf8c5bf2851588e18683932c455fbe1b283b0afdb0da436a86f29077163441d54eb891653aab96c3fd2e59589e2a89626a93b1b74a4e56438db6590abdec0e12f7908861238220ac3b4dacb0e57958d9e5e52bbac0e72ee95a4e2a99692abd30554af457eb84ce5792aeec41b2bb9210636f8840acdb1934b3657c982d65f221f2c40107c95dde0739776ae3f039cb8f572381ce5c8a059c0e701655bee07c96faafd3056c09355a381c2568aaf9c2472be55236368948c83e716440f9475f8b221d7abebc6e32fad5f360b697ccafcf099cbb456118c4e5842b76c60b2dd921ce32a8872aaeb0974aba4fc781e63f1aa88c6292a2154b6314952c90bf054c42f485d8dae2172422c6fd10895afe07282ef2d7e1eeab0dc2552c355bf607c96fcad1f0114b4756c981ea5b22af0c6e32bc159263209648a61f10449875643873a590c991553385ea54cabf2d3bf11121c3abf1c42f0a8214aabf0c55f0a3d0e261408388afbf147c95b8728afbb17c42fc959aafb706349c857d98dd616eabebc5692bc15f566468ce5073630aa9e7c263279d5f4e1ef802701895f4612e820caf9f09942f757cd89ce052abe5c4190bd55f261a98378894b129425c86ba87cb132c23083e4a8b303e406c96fd28b15f1e14482d528b15f160e9946eaf87041c0af8126af8318fc33f400580721fac3ad800507a15efe07c9492af7b1124ad157bb8a6206f2bdcd4a90bc95ede304861905611f063e0879e815302a40538622af6b07dc10757b387860f7aa75d5d1097a53ac27b53d5861e0d2c9ea8380af631b9441e57af832a06449a557ad960e2bec2ad8b12abb3001c09942df8102576216bc2df0c320b5abd5c58d0c96212abd4c27d05e65a4415a57a7912e1c9abd2c52b0a5a124c2b957a38cd20a1c16e83ad07115e8644294050b3d5e7e07b946eaf3b124c2b18526af371a941ae5799875a19fabcbc6292c0d5e5635f9660a50709dc4335007a00e118c94157938cbe16cabc8c5670e695e3e3c88778ab5b0414ad655bb82a656eabc6d30309d21aeabc5c4ed02915e2639f883caf0f4f84bad55bd85220842090c1212b795e162239783811a5e0a110c2c504415e0e07080b0af030eecbac577f88c2)))) (q (q (ReplayFast.packedGroup 6 0x145629886d506da659ca8094af111e1f6c44880c3073a0c3c37e85150bf217cc1c293e902f6144c0de81e71621145629886d506da659ca8094af11265014447864501860e7428a8d91182a162ccce99891b3e107ca2e54af905664c42a98c148a2b14c4061950132ce0db437e998f06024e14cab826b10ce1454a57960cb31f14c4cb3836d073a1b54b06858b333a663c615560d983e2c6cb06928286d71b54378836b0de92dd629a853916e90dae377858901e210341b547c18f820792cd0c55919e1652e18082f532960ebaccfc53f2e75659e1ca9966b33b5a5444888330b02592a1a5c049008e0d2accdc8332ff22eb2cc7c30f0dfa64c49418893331e2242cccc1e7031e06eaccbc1f52d61620e31a9882b32b162c3189988b327151c0dd5991873a655c99c598fa7d21464cc4598d82f64a92432c8651091662e20f991690cb14649f4436d873a1b5418786fd06da5a544498891280a59243658549278a190c432992f330311dc5bb4865906621921b6c39d270259249e287410c860db468b998316f10db61b685531056223c3ed9359112220cc3e78893278a190c31293810e820e74187842327f21a54cc496233301662637e865b04ee2122cc1c6c1061e0da41049623072663eeca187dc86db660c1ce86d5061e1bf41b6969511262244a0288330d9615249e2864331f621962c586c110ca65fac7dd92f17390db6cc1839d0daa4e049e287410c862e7cc7d836cb2c31b0cbf6586b8daa0d141a386f5042e0564c35436d873a65821b5c36d06d64e82cc3c6950a32661637e82710c5a2122c03c39d2d2a224ca0288910daa0c3c37e858b0d82582cc03961127d203cc1b6836b08f60ef4a4f5983b256150c36a86cb278a123430786430bce14b4c8b854d031e09c44158893112250143e78833330665fc54759838daa1234c8b827104ee0e74187998196822ea436086d506d25fb437a83450b7a2ec4280821532d22e52cbfd6112c960f3427e84baac971b04b254cf388e611dc679597d8ab24dfacbdc41709855f7e1c286010c0a5f7acbcd623171521161878385108a09c45a259778ba20f42cbac6c10c621672cb9d3590a3d65c636593a2b2df09f4158420b83e2082aa1dd43b15f265b629f98c685eb09f433182f505b165ae2ff8520b2cf1b5435f99548f4b154c9fc420b8f5a1e9410e948d0415590e1389642b2af196ccb35955861e0e74bee870d32aa655ab21c64d2c8565a637486670b6901f603f807d06f1659e32c8c00b2cb197c2db59638bc21ba432f83ed0b65658699c86591a89652e1b2994aa507196c941595f8316034c0ee595d831205040ed43118b220c443d0595b817a062c0de4431817a10c422b592580fa6492cacc167029555361b4954cb2af5f74a5b595590fa180495f9322b2a709dcca756358cce58d2c28c6e930a15e9621785412f49651e31e8301328e19f2ca7d94f07016546c8c8892b29f4edc389594d84be5edaca5c2150689652633286e330a1651e18080c3270a2154ca2c27f2d61650e3e3832cb28318f4ab7593fb06616eac9ec54329654dd61c6861926e94eee33493bab27718a4385532b8b1a195c995593983a2053a2a5c6410a9564de03e8306b26b0c049c354ff8b1653fca665933809e01340eb5565aaca220ac44c6e9311164c61d098b2a3c30e848f0592fb1f65a52c8bc39d061e149c296854d02f6645c392592d8b8218ccc85592b8a866412c94c2712c85649e10c87dd0f9e0d12c92c13f03d262aac91c5c50daa4cbc419987706761bcaa93c88310fa4fa440c9526b243517c99a9346ac430a14b10591f873252dac8ed59d08ad58a61b29628b23720acc5a88910bf64fa2b1ec5cb2c7a5842c8cc6fd04e2611e2109846b22f4b141c25373843261da43fc19f0aca21fc9b959158ace59d2c89c5c50b49644632c8720b21f1b3c9ca58b58df61c8444898b5111d64362c985e51ebd5056a0a9446b2170824aa09909906a0ccab5cc30d04e208241c196b90665566e18686cf256f0e7c32d82772b35147695b851cac1b05ecb065907a7d2207428d56338d9e1be42c585cb2c65641631d87410e35640e1c19901a57e20bac7fd6510c2e5e72c7ec28905c163ee44787db2c45126e33187030c7a126ac40c425310163e6373856d0e6963de18083b4a5d30bec16b4139a5d204e2966d2cd112163d612993a0b1e71d2c3cf58f18c320ad2b35c5412cd563be32d9794b1db18fc15958eb8d72618c219852eb1d318dcbca580fad920772c05d80b301e149ac62c197086a14ba96ac18f25a94f26180863f279209f4c6258658b1a6192c73c5c12a8116a632985a8a84b0e5c13886372849517622c945d10a963961cf98b2b1c706649bb58e1861a09dc1c158df84fa19a417982dd05b25674113822d041e0abac04c54130115f961ca97e4b1bb0c34a7f9606b1b709f4179982cb1b3034416b58d78376070404d81a0adf7095cb7d58d5ab3a06dac69c0ff31a3095c183552daa5a1c2ac67c6e72f1163363768493028a159427a58cb8ac6614ac64c1f90d75618e18a9862b17b62f4b2858c7831e62fac5ec18f31796316ace82b4b187188421984352db600bac5ec6173179630637286bab17f15940c358bd8926158c29758bb8cd259463729650b02b059cc0a58b98cb652dac5bc2190b5162d69f493592a4d) (q (ReplayFast.packedGroup 6 0x1c9acced2cf185161bec37881eb337079c0db59918db66552cbcc66325d561de20a82610bdd602633182fb0cfd593e2398d4cac2f1b4431485c52cad552e31498772c9e1c2aa50c6590abe1c8261ec4251879507e3679617321d4e4e2e285bf1b6d338620983f499bf183c9e24cdd87b6602266dc3cd097533461809384998f51e412782510de532ee25d81b1098132b631a85330d221a1ca0f93f8993f14cc99d954b0e4a208434887a495a302a4c264807823202840d047d38fa6201a1b5c36b15a130f632c94a086d732b4235836a96cf155c36c939486d70dac64f8b6719c21cf438a4b67b336327c1b59393197621b438a873d0e8233746708cdb0d9e1404b258cd086d7337c1b585390a6a327c6638983831e4a921b5ccdf06d621f4cc8436b86d6666c670436b99be0dac314863719b62d9c4c0c6610e7e606a1b5ccdd0d7e4e4c65d999d0e160dac2aa8cac86d733749c98cbb0d7e14044418833110e1d4ccbc8c3d333a260c4c0836ab2f3633ccbc599d8a7214d464f9871198d666e956939319764d1c656598f8d9e1c82c5fc5bd2a814e4e9c98cdf195a11acb248c9ea72732b4cc78c9f27263384c5f999110fa20649568869198e65de24985652cd562fec5f853532ed6646a668cd0b31f663c67093938ad21b94cbc873f2725663e656935f32da331acc5c53529994b0631d92c0b31307fc18e5979995a11cc66d58bf8a6214d4c5f8cc6b2ef063c663596f84ae07ec1658234b2cf0234064594b882e010402680f9279d651e37d946b09065252ca1c74b0f2e0602c98d52507320824ca18882b24f120c2ad93a6b237622443e5917b0225004a6658e7879a049426158c7908e1f7ac51c1050eb962762118848b12f18ccc7358898df6628a975c70325d5598e2a99662aafb1cfcabe45a98dae16a2c27c629309d603618a980caa8318ccaa0548b8836522a4e1c1f92d3d21ae2a1819907221a944e1886aabf30124afc586b872650629b2c1e726c9611e179996eb00f079c1d754198c6655041049418afdb152432192aaac1f18cc2e095412c1e5232befc5c11b695836c5580f903bd561e18799270bcd55f62b3937ca95f1b8cc4b4bb586022ed2a2ec39b156150ee1c98bc2a8374d6442852d787362aaa5dad3850c32651a4e1c60f0e3926fe9db85e6921f625458648458e021b9435d84fb260205b4b0081468f1b1b94c4e45f3aafa1bd22f3c30f2835145609281ba870b162cac3964a86db09dc1c04347a5ae179a16dc543318d00461b6996705b60e141ce888f0fb6588c44888330f9e0044cb3836d073a0c3cccd8bad0f1a2eea16dd96706da1b5416d99910a2a0b6c36083468a2b0e7444787db06da659c008851505b666344224515b2ce0db41ce888f0fb6145400889bf06da659c00882db111e1f6c2f9827111261bf43028689068d17ce1ce99788a2b659c1b6801117590b6ecb3836d073a1b5416d933910561964a1d42db8dfa0c3c44889c30b161b5436093e909020e743e7834b11261c0c2f9866305f614542a0842f29a6645cca08197032609ac16d92ea8a2b224c18786d5073a22443e7834b13861bf42c586c127d217cc419801132ce0db428a82710f1b1b0436a83692fda0d1437a948d0b7a08542808bb530962e6228ac6fd061e22444e1858b0daa1b049f4888f0fb6224c3c686330a291e3637e830f0b161b5436093e90022659c1b68b7d0c621456008996706da0e7436a853f0a2a1964cbc45f389020044cb3836d0daa17cc21c8541085e645c138890f300e2eea2f9c01132ce0db437e85f3177609c43c649c38022659c1b6839d111e1f6cb118bac937f588c5be45158dfa120434a851510911e3634a8bbb1a523584302c659308d17cecb3836d08ee26fcc03420b88e634a2008c6c30022082c1a345158c0a662a1a3c36d32ce1b54cc8889110665fb42de87cf073a0c3c1b48345042a1bd4280834704ee224c29f848d322e107c217851532da35dccca8d048a2b224441986d506d21bd428089c2868f0da460f8c0d2ff252341a3420bb2ce0db41ce86d504165a5499c86592ffe3582105c89110660db41b4839d061e1b543e786f50a021c7ca2e89c280231b0c008851532ce0db436a820b1b2234442c586310f1a52bc60a88930be666223c6d96706da0e14cb3836d0022082c1ce871f061e22443e7945d1621082e148839d0daa0c3c37e85531056646c448888f090e122424187c70f9e20cc3ed97df02fe082a1a3cc2b30963092105c6d506960da4bf68347068a1bd40ac8135048e1e343c3877b024e0cc401b986b0415517617986d503ce652ca19c7430769270e44888330f9e659c1b6839d061e2c6c58286d506d25fe4bf6948d068a2ca42de988916450e16a19882a80230db428a99670daa00446c88d11070a52bc60a8893332a17ce2108d48870b659c1b686d5073a3644cce97ff1b3d00461b6851532ce0e7436a830f0dfa154c299882b1a36270c4df88931122223c2c5999d280a20cc3ed93e91a52144c2438489060218fc1c2826b0bf209ec13c82b10022080c3fa97ed32ee167a28ac5470a2a1b541b699672a0252bc44787db112220cc3e780c3073a1c7c2f98c15250605ec0de81e7288a15c493745f3861e1b541ce834b32ce0db437e85532fbe646c0bd817f02fa121c24181bd03ce2364557836930d5) (ReplayFast.packedGroup 6 0x8c6016823107e54a2ea929401312d07ae24586cb25b104060f58100a50f120cac7500ba016118c94350138d7e585a4bfd28b08c6404a4b9c97f132a59244b9497f92fe25ec39d946912e725cc2358976a9e31b942498d5e92ff25dc29a873b29de26649ae862f12fd53be03780730a1a51d6372848b1abd1cee39d8976a7bb4d643a893f90d16683a9a4d64506d537261ac831c8e7725fc2a6806f00e613f439d89950d8a26342868dc9110621f441992ad1b9626646de836b254f1b449534dcb8cb2663a6e4c97f299a14d44bd856511611cee6e489990e7636f403880730bd611cc4c4863b0cc219ea39dc73b08e626226e4c97f1b96372298dc06f00e614326e5c54d09fa2634b2587411311372638a846b12e536f633286e330fd36c613886373236547a6cec03f2e7d36062ab85531ad5357e027805309f5349e4f289e1005d338e2e0996099171ab4c134c29a8ea032a5dcc18f2691067e0cf983d0d5a1ae4c174b2782e2045427084a109625cda52dc341043d296608a951294af014cbbc482b8c421844ab7454b81ee14be03e83ae871f20ac693852f19c6152c6ce8a5b14ae0e3a52aca570a96367452d852f341920ae415852f19c6152c6ce8a5b14ae681452c8dca905720ac5dc852f19c6152c6ce8a5b14ae29542a6993d1b9214e41cc9a1f14b364545934a558a5e338c2a58d9d14b6295c0cc9672905714bc671854b275a3672297cb270a5e152ccb68d9c8a5f29546e4882b1126152c6ce852f1b961bf4b2496471a4e190c6d88bb90b1609c4a784a559056223c3a88395284236c2415c52f1b9636049a38d5e8a5f152c6ce9a011056357c2a58d9d08d6349c217854b1b3a1234297482b8a9636742b38b268f1f109442893dd33f9152e98d8549263636c42a597ed1771152e98d86cb263653bc6e585531852338c52a820907260a442a5871d1a4e1824299882b275646dc6458dbd0dd61e3a52acc2919c653bc6e58a5914aa4c8aa78c6051abd4c8e44787db11221f1c44987b5280a18cc138830d07261b24104954126460a7419699c70666167c2048251284530a6a778dcb263668146d8863329e230a432d826d0d964c6c6d8858b29de372c2a986fb0a96349c21192b1340553c61438db10522082498d94ef1b966814b4192bb04221a948df854b0a66349aa77d9ef26374c6c2a88d5ea637372429a94f117724c6c6e5874329de338c1ca9a1f164e0e7cd0d54ef8a6a6814d01888f0ea2667298dc53526360e546718281071a05eca77851f1042221c29a999da99a36c298dc535333a338c140838d02f653bc98d851eb33b2c9c36385352a0a21f440c9a1d24ae66746148277344218d42a38d26b33b5404c4a8d2728063602a78cdc90a6a18dccd285352a4a21f431b94f119c609c4d108b26a9e3689461486c70a6a5494441999d10fa20649c893890e5a53c2d12c5352a4a22141cc863704da357cd11c6fb2c4e1a54c405a2190326882ccec6fb18526674a9c86e50dc6322c6c08dbd0616120cc2f5a21b43a57846de98891abd687e6e59a03266a5412d0ec5691b02649c6af59a5b34a372ad0dcc293433079ca8d5a178a8e0702163c657058d68561cb8271073e1a3632d868ca6374c6ca825a1384c60c1ac8fc637323d6846131807d060d683e29b945eb41b52cc6715a0b89f24e92d04d70d07d1681e06a94932a116816d028c290742322c9c68b26b40b5f6c5935a03a6fe357ad00c18f164d53c60bd86690e7215340cc8d9d0a6a53c2cffc30d0d8e653acfec6dd2659621e38198870a5d67ee2109995112567e69d487030a5214b421984350ae6618c37386bab3ef08c4bec55878dbe561acfac73d0e2d67ce05e8458a6cf162c31793672841672e43e87108eab1d541c155998b2617aa445d9cb10f91a3644599f30d1a5662cf9d3390d0e222ab36c39d2cd967c69e08236b3df1cf49c059ed8c521c32b1cc6db2c715d963468382a82716ec2da83c72ec90b1e1cd85e70432504c16359eb8c525fcac7dc30d2a7a0e5436398faa77b09f49de59e984ce0de2cf3c26104193aae1048eaab2d74ab440c84830aba65ac3ec532d8caa4cb2cf2c54d2cc15316241855d0db25312bf0c4252fc14ef633493bcb0ef026c01758678e06619a3f0c6990d220e7c3f092ee900716a440184688f1f5a1c26ac5bb30ee16d219cc4d5273a0f9c19c878f0265678e332836ab3c3153c2aa8d48b3bf16f42e594af30814e5e3309396b05f60bc39c59dd8b824c5acedd3b72841676636983e30caa58ea98bc6d3262d529632f94a4b37b162ccde55338c7e54cab29c6d12ca559be31f966eb3af188422849dd838a5e7a4a8c9dd2b8e2542438d8cd263e104c438485d8b822172ceacad7073e2abace9cc57002232a2ce8cccd002231d2b1dc5c12c75673e9b88c36b39b154c65459cba55a4dc2ce4c39f2c15671e15080eb0539671635e86a5302d670e659801118c152f640c94bcb38332340088ce4911b0e7c44659bf8022316acdec633258566ee32c865b17ad66e62109994b36f107ccca488d84ee2232b25c6cf321e55dcb2559b58cb61c82cd9d3350e4d65561cb9954b3630e7c39351e5a40e3fbc15f91e4b35f2f3c1ce8be0ab0b1c9c39286012b0966b62b39520b35709dcc4059a9831e534acd3c5bf16414b4e0bd92d2b34b4d746af59a38c9a))) (q (ReplayFast.packedGroup 6 0x1a042c985970cfa08f47728bd28cfb1a04309861d0c160b6477d867d305d37163408dc51c0e3254793859319263c94b729a5bad6668ae3408c810c3a182cd154f258d02164c6e28c89190217047925a2b856268ac5ad5a598d023204641820916b560be340859319123204c178c92b49b164c2cb825704714f4ed2680510c2618749e99a4d8d6e6932d2bc03d0b2e16540508117005d694e138994eb487165c10859db984208245a34efb8b26165c12d82389b8b371477d582b81c65ebe9fe80c8ac2f5be49fed3e71d871e640f24dc59b8a1a0430e860b0b26381ca1d93fd05e60ac496f8ec2a7fb187435b8c33072a4ff45f2543b8c3a1adc768947d27fb5ebc1c84ed1a7fa50ec6764e078c16164c3508e070e2d3b0e309861d05b13aae1048ea49b8b164c2cb8681057608f47618dc50b260dac2c98daf0d6e165ca6a8bb704223aaa732c61d0d6e4aea703c7411b8217947924dc59b8a3b447038e649da3164c2cb8681057608f4761c2191d85399618785931b5e371c1ca99db06d9381e64185931b5e690c5db4dc58b26165c34082bb047a381c76885bd1c0e370430586130cfa0c04b0b82bb0d02164c10c8dc5330636ba703c5930b2e1a0415d823d1b821d047618593043236bc6e3862f2fe5336e3409a5134a6399466d839b1c0e3b0a66dccdb0c2660ac1d4861d0d02694416c8593184e308476cc5c11861399666d86b70c3a4aec2c98cd906d617046754e07b4a61adcc15861d2576184c1d4868134a20b642c98e652dde3bec66d8dc13056164c30983a90c3a1a04d2882d90d6e4aec7329a532dde3b6415f8e070432393430586a12746371c1cb8bb72d920ad2d29ccdb0d02164c6408c890b82324ab77c39b1c99399666d861330560ea430e868134a20b642c98c27184217046e24e4d86d608645f24cdb8d6e60ac30e92bb0c260ea43409a5105b2336c7678f151dc63c9415e8be517a625241be83431cca39340b596ee9dcb3b447728f26b057336cd29982a9b8b371464982191861694e66d860b0c2619eac15cdc11ebd5f7ed298e869b8360ac2c9838f2fbe3702d2ac40d08163d2ad29ce6b0b463a627a1cf431ebd5e8631786c52f425332d28c5930b2e5a22d27c29905363a8a7a1ced10b463d0ad26da492ab1294e4b58a530432252a79bcf5f1e6e166475c5a4bad6e3a62d24c19b033a4d2acc7d98f1b69689e30e86b7344d691e64a83951889216e313885b0cdd3b9615e8ee499b7164c34082670bd602141bc468199b61a0435093a2b48b1edc1505a43aa826404b115a298c164f12d0ec41b2d330994acc56178b2668a45d755738b2e5f42993c4471bd137d673782951cf51a06d0e8df504ce336c309861d0c16164c2f596bd08364c9c99f957327fa3c1cb0b8681074e161c73d561787565b42ab9da1d2d7a336c30e9327267e5a626fada1d2c2e37d4ab98f149beb6874b0b8cdb0c3a1adc78a96bd1d6e37d40d48391264e687c9fec39927f94c9e30e860b264d37d6b0b9a1d2d7a3adc78a861d0c1637d415b829b17864cfc9fe5573ad7a55cabe5c59304ce5f2ab33d66707bd69066f384451dfd5ebe4a4894b2f5d68fea0b8918b47b376c73782971ccd68ee12d8236b463106cacc5a2f810201fcacc5a1d99b668c4d179a1d0c3a182c99f82b12d335a646765a2fb45e68740f39a390c1618741588a98b47338741cc81af346f3aa476b82971bcd68d6309860b0d0168ce76f8eb3052e37bad17ccdb0d521adcd1783aeb443688477b5a25844e09a21fac5930b2a13941fa5a1b947a686ab0bd617344a336cd18c6a90d6e68be18182fb26d60d6ad16ca4f0b8229cad0ec6a90d6e6872d15c399282168a65e085c1176d585eb0b9a258b7a182c66d86130cfd585e1b29a2519b6164c17183a90602585cd148baf07323c62d14da2b0b820dacd148bb6b4572f046759a2987324c62d13d7af072168966dd85931b8e17046e756b7ad6e399ac13c1af03465152b68d6d11cf55de62998da699b75de4c158cdb304e3bdc35486b706b64c2cd10ceb7064a3c52b4cda1f17860e4c7544cdb8b261794bbc982b2d7a3adc66d861d0c161a8499f8f152ae65a64d0f87170e3a0ea40d58f251dc6399414a837d16dd687e6dd820917855a6678a861d0c16320c15b8a7f19da5a64792837d1cc96876985835ab43714c429a99a51b25683e29f857099b71c1cd078cda9a2714d429c8d12b3e7186c30599f29b3714d46cd5a0fb0565de2cd2c5970b2a6692d06c1d52e096436328864b184d336e3a1990c90b721643a8885b0fd21ad435086c5299a166c2988cdab40b0c341ca832cb407182c35081b30e39125e03d80730d521ad435b86af0d4206c40d38496b403082475b59fd9d723b9414b8df6b057164cc1559a5ad2e4ea2c15d82b0b9616fc6e2582b8b2660ac6dc599d9d3219b4737598f84122ef298cc30d0d9209c4104944726320cb2c8dceb30b323cbac8ac6b50d4261fe20b84beb07b001cbf4582f8b826432b79c1192de5609e2c985e4aef30e3c30e933f19ce36d42c98dc10b82179478a977919060e4c5de5779872a3732b9fce0d1e4a0b147675737864e0ca48db564586160d12b0bc61d267d56460ad81e4a69f0a340ce934eab1f564444153518c524d722d4d3ab26a216a2ab7c5592755544e8c6857f25314a4e8c685872525) (q (ReplayFast.packedGroup 6 0x38247628cdb1d0605540718de91e6a100c2d18247113e232c3a7891d0f0a396c08681349bd3229c6e2c07100e6566266dc8a700a23b1403880730e763cc42708e4119b63cbcb568f2b1d56389c30d86b50c16164c35081a30a5a1c7477685a32b323cd2453c73b1e6213847208cdb1e5e3aac713803d0c161a846e2812d269667cc4538e83035e37a4b768eff0e3a3b6c9938f1d96ea2df2453ceab1c4e00f4096934b01161cec79884e11c82371466d8f2f098e05544538e5b021a569409a878727c23c746f480e90a6602c278ec73b1e6213847208155098e336c6e28eab1c4e00f4096934b114e396c08681350f161dccb568f2b01325ddc70448a79e5e3aac713860b0d4206a40c58eff0e3a37a4b768edb152e14d4546473b9d56389c39d98151c82336c01e8f1d334a4ea40d48eff1bd25044b7688a69e3b3cc439d856c9ddb285c29a8a4c9d5b1ad435084ba99b73aac71381ab19b537167558e27007a165c2ca99a52d2e336e0d88e5b260e3a0a39dcf311d56389c01e861b0d6a18742c985970d421cec0278167022a5c2c0a581d52696396c9a78f1d015606d405d8eff06fa0dac25d82112d5a3ab47958cdb06a20c947764cdb8d521adc2c98ec506b6168c6e2473b9c82247439d8e5a923b3aac713803d0d521adc08b945d03164d2c7048f1d00a250bc9a08ec519b60d0c48e473b9e623aac713803d0d6a187435b86a102f65afc0d781cd1dfe0e4478e837d025a32ec39d9454aa470134a9155ed82aa0434af64ec38f0a3b0ab5fce83260e1614797530782aa3aac71381b51dfe37a40749411260e5b62b4cc2c12d7d57ce08a934aaae70454d06543b8d521ad42b8856b03aa13da798d43b0c161a8438e861b0c1650ecab984591bd23cc479795f31cb6144435a85270b2e5a641088ead1dfe0a6c5ba8ba2ad335bb4ab9cf3128763cbc7558e27035e55caaf9ceab1c4e50ec7978f31034655ce2bc8e82a8773aac71384ab1e623aac7138f2d0afa50eaa2ec04d34ad50ee0d88e82a8230a4476dc29b05323ab4ab98edaa7a7165c2ca803b30ed3aae7558eed064e3bfa996c257059e4daa792c2971dcb023c07580ae9db321bc3784ec18366130a755d6bd1dfe0cac7564ea1866a5ba2726c0f72f89003eaf985a3001e0fa271cc0e132cd381e0e794929b8b5fac79a4dc1839605326d8c3fb2d325b3a6cdc2650cf217a266dc5930b2e0aec162823d1d89216e36486c717591f063e082ea8fc700f4c1346818b2617941c78dc3177e4e4cd00467d8b8216fc1c743678b26165c3408dc50cfa3c9442d82111c9a0aec6cd83a30fc61e6466d8db11d8208e4d26807927a633645b78eab06ce08240f38ea31cce03bc0f24db19c9a0aec42d8dc12875336e6cd8e4d10b63c9433e8dc519b6184c30e86b7042a0d0c19d82e11d5638ec0e783909b37216c6e0867d1b8a336c1bd8ed11b360cec7754d9b9e4a370442d837b19b6371433e8ed10d023b04d2686131c9a187416e81e70b26165c11c80870b2a0fcc9a0807901a600bc11f82111b363a947038ea31d5e399c19e83670096100c0778e392742045401a8e169b37216c6e09a1f1c9a4d042ca85970b261a041bd8ed11d8208e403c8f250c261874d2682dd01a600bc33e86a90d6a1adc35081891d42048c0ea8141310e36c46cd86df343650841048885171a2e6c41f932c9b633c9472693410b2a165c2c9868110b637041bd8ed11d8208e403c86130c3a693416e80d3005e062435b86a10d521ad4d0f867d1d42048c0ea988702821b1c3878885107e36c41048bb7171a2e6c36f932c9b63216c2c98daf175e35546d88d929d4339349a085950b2e164c340823900f23c94309861d349a0b74069812d005d39362cb885b042219f46e286810b2608f476c8ea11c9a0e6cced4ed98b2e216c108867d1b8a336c19d8ea533b6164c3408a531e4a19f46e2861d0d6e5bbc10c8391149e6922726c5930b2e1a0411e885b1b8219f430e86b725763b447268ec090b719f466d86810d6e164c2cb94d5282208f442d8e4d1d7a0da4675485b9b8a19f435b94d5282251742c985970d0208f46e08cdb073630cc76c8ee5305e0b8c1808c2d25a2643420d885ab05f371433e94110d02336c1cd8ed90b26165c11e8ee52d66187430582b09db350442c98c271b8a19f435b94d51db2517666c839b1841504634094109e4b371433e8e65163a336c3408ad928ba3c94c178a9904123a941b48b2eb05f1a046e2867d1cca2b64a2e94119e4a187430582f305614d06309861d1e4f013402882e09e4b184c30e859325be5b5416c4efb8cde4d04cf64dc18d42182c6e087169d572dbc66c8cdb0b2e08447554ee59dee0cec7674e079d4a3adc19d8efb1d4137062cb8c830422336c2c987410bca3704d10467d8d0219f47728c8316b655cc7328e0707263112772c681192a19f47328c451dca323c1808b5b2ae60e5c7034ee58cfa3994340859319123b945e986571902325431782e30b7e19bc42c8751348e5082772c6810cfa0bcc5ad95731cca691c703c6812822320233ec6810b263224640867d192a324c2e08ee51c0e3b8c6e286810c26187416c8ecf057a2f4a772d2df345519f6703867d0d02184c30e859319061d045ad8c8f1b823b8c1728bd305b24b7cd2c8eb69c0f19f4340859334b632543a085e48cfb) (ReplayFast.packedGroup 6 0x42609583910e76129c2cb81b10212021c1d5820f1c39031e0958391018e10c439d47e3867a56b2218c7e31bf20eac70283271c010fd6095873b07ea1f8c39d80c707ea10c420c859507be1ad4350957088635f2c70084af1bf20c9c70243f587221cec20c8d9b0b2a0f7c09580410c26186c30e860b009a03dc1fa8431094e05d422b9357092e026412d82d901a910c639d843102550fd620c84af021104ae1c880c70e7637ec1fa97cb0255366e2c98d9a82571cec1c880c71bf604ac1fa84192b320984b4d412b8b2a0fd420c83df009a010430d860b0b2e12bc25a8e8d08ae102c07a8099005e040c08a812b1c6a4d5cb598159047e099c12d82651cce39d47358e6f006e0d0407995f887eb0fd42578e8d096a160474843f59d32103470983f51bb603b47078deb02ba057c73a994b1d1937ae6f58e67265a39ac0248e99049a00dc02087570ef63844ad78e4e9c234cb4735804d0b2e165405096f3005e38d408195f9068639fa707c3f51bb603b47098e99081a37ac733824d006e013402086130c3a182ccce867f347a0acc4828e0f2de6229c71a4e0f920a376c7098e4f2dae1d9c0dc875b094e5baa1face1307ea05440a9815f1c6a3a3420b84a71d2215dc28684e11d290fd66f583f501e639bc1d4969a87eb3a646f58e67049a10341fa804d0b2a165c0208099005e040c3ae8e129c131ad435084be87eb1ad42ca86a10096011c7438e3508220fd4b334deb9d32013402086130c36182c2c985970b2a1034b5e8e7504a638246f58e132daa3a0c0ae8e6f333a19fc22b80f3013200bc081875d148619f45194deb9c125af473a8e990b2e12bca2e8e8d0dde37acaba81bc9c133a64b5e8e75094e3a3437796d51bd7184c305999d0cfe0e3a1c8c0c707223a723b6c26702dd125e2cb8595009a026424b43918e760e4425384af1d06010430d860b0eda115a24bc497005d1db607d85970b2a383c0268099005e035c24bc6b50d6e07240e281228863106408443918e76383c1c88e088213186c35a860b0b2a1a8408483de8723073407b80db28de164c98786a907224b3ca1d4109aae2151c08443918a7e4ea2084c1af08ad031e39d810907221cec06387e30b264c3c2328e27018e1ad42ca86a1086212fc2a3853f03660f7c24b8087039615c43b686a90c260eb4399476d8b2e182c30e82b5041a164c98784630eda38a2218c593261e119471380410c36182c2ca8417094e0f7c22b81a5086134de2318f4088631ad435b861b0a5a34dc091860b0b2e1654218802f0b2e01c410781750d521adca1783791c3937560f385709a6f072c72d43918b264c3c2318e8682131cec2c9810907224c3c74343918e76164c987873b0722031c30d859508320f7c2cb8eab0fc6531c71499e70edb3abc1958f028723031c3f1861d0d6e164c7208f411a6e06cc7418439034a030cd018e5d1e060e446e8876d1ab60dac1cb8b849ba3354c5c1839719551db620680e70b7e1db423f4d37818e390471480e7008a01042ca8deb011a38441ef8e8300e6021c20b8f3902be125c0d394551cba689c08185492b5e37543bf82910ed202ba3f1c1af03621f8a453c15331451dd63d6877490130eb46fb45c386a26942084c3e1008a1cec35486b50b26039c1ff8809114e3a442538e8d1d563a6425a81091c2638d427b815f099e628c69a85c31a6d0426453873b10123a441f08eab1d32129c74685930b2e16542a383df010e04246a697df04720d4473a86ef1aa1042639d8809114e3a4425a8e130a92129c7558e991d1a374407380450b2604246ad85c11ac904260af803507fe1b14a6697a111060934b8d806b001a042c08487fd07ce617cbac4eab8b2a10642a383de914f2024453873a9ca73d142678e469c2f0e5c38948a78c36031c07380450082187435b85970b2a229c3f184a7034e06c405583911c220f7c2a48073010e106424b802f02065bb46eac5930b2e08346ea8e171d625c6c70e96e1281d385e1958f071e2a0934b8d4dd59baa388470b829b17160e545af4e11818e151c3f148a78c3606cc0d78f0b1c5a3a0ca63859704220cac75948098c360f84063873b0b2e14c440488a70fc606940d78e571c223a0ca6382110656394a741c6b50b2a1a84c3f83de8fc7186c305859508ae0f7c0399915025a1f8a453ce4f114e3a0a2f4c66b0bd13a0e298861b0c16165422b83df082e160474648a78a62010430586a10e3a229c4f793d303122be2453c5970b2a3a0cb4b8535114d3a0e2c9807300e201444ef85eb2fbd229e4ea93d303122bba404c5310c36010435a860b0b2e16540bd80930a5a202429c853519e22754218802f0206229cb8f48098a621ad430d817b0a5a182c35088090e3a3522404c5310c3605ec1ff80e70082182c2c985970b2a14cc404847f0cd63aac22b8431298e3ab46a98d5b13de2e2c2df802f025a3b1474182112da60c34364986a9d8b164c2f28e989d5b182c350871c9d5768a467d4e838c3a1adcd0183911965396e270856c901320249f397769c83164c987476d8eda2022713c4631e7938267ad857b1e9937a60b4975299b7013c08c93d2923b56a405748a7acca060a39dceab1c4e1cec79688a70362161c74148a78e763ab244fc6a90d6a013c02984f68e771cec2638f310b265ab42708f2b1c863904453804d00a2))))) (q (q (q (ReplayFast.packedGroup 6 0x154bd990e285a70ab47bb80a5009242e4af186450c7e016c87a82d300aa200c4d942d3814a1914af197b321c6578c02490b9014a18fc02d90f50c8a0ab47bb8803088a26ca156c003008a5b247e0405b84b61054b844055882211148714003809242e40228fc1059e430415d800100b2435402d80032c823dda001c055214e012485c80451f820b3c860805b014a000cac982ad035e42cc19590248007012485c80030466614c052804b0c8a246c2d488fe80ab012485c80451f820b3c860805500b7012485c8291052a5a1c8594055808a3f0402490b9059e430415d805500ae01643e04003808a3f0402490b921ba0b3c86082bb0006000402a805900b64b7c85982d30522435415782eb0f760cac3c89025035242441be818085a7012485c805b25be42cc0228fc1059e4304169829521a90b4e169805b009242e405286092bc623fc48282d512361ce4372890b25ce171487a42d58092012c2d442d3809242e402d92df216601147e082cf21820aec052860f0002015402c8e4b1c9219acbfe863d2b263ddc14b82ec80b7012485c80451f820b3c86080a50c1e578c7258e490b5a43d402d97fd0c7a5a1cac990b31eee0a5c47d85990463438c0fdc4112f65016eaf18049217216b487a80451f8257842d090dd059e430433682bb00aa016c02c804500860124025895d14ce228c1ce86db05de261c46887bf2cea1fc44f18a1b0bba1964185842506d211a43e98348814b01147e080492172578c7258e49078e03e405282d305aa0344311970721ea19fc40188d0814b01147e083c701ea3ddc07c90c100fe012485c95e3014a08d411d961b03f616bc2d690b3056643d433f80dd852e200c48240a58b6243740228fc1078e03e403f8081009242e4af18e4b046208dc2d785ad25fe578487a867f014a200c49e80dd14ce0e7c9c689868b6301147e083c701f2430486e80f51eee01fc02490b92bc6392430c862103f64a7411b85ad21ea19fc401893d14ce0e7c4c392f7120a5a1c14b90b2878f01147e080492172578c72583c70b61200e716866d218116c606c8027004a028c05292ff30fa0fca1e3c0451f82012485c95e31c96392416982cf05aa5f1c86090dd0c46035cb8390f50cda19fcaf183c7083e010c45189e30b62200c94f97fb045e57844ae802f14ce0e744c3819b06365562401c0450092012c1f698951486299c32a88028b63228c1e397070086513c1f885b1045208bcae395e101121254c19895d14ce05d41ce81db0336261a716c66b009242e40228fc1059e095c07c83071c5a43341d490f69c5b01147e080492172578c7258e491c5a0aa486a8325216538b616796fb0b5e5162715c033008a5b02714c2bf05d5389e073977a9c27095c1ac4e11894212c435d4dff862e048a6f8c32920e537b63b095409bb31194231927899b703cc0738dfe889b11340788cdb035e039c6fd812d092d336e22680c7079a1ad43508cdb035a130a66dc44d01e21ad435b8123092e336c0738dfa9baf031c1e686b50d42130a66dc6b5089a031c1e686a11d81202606383cd0d6a1a8426044978076165c2ca9522889b03b40798de101e220246ed439183e2018c03087ad0ffe087c1b485da818f125c063844d02b60e440f2473b84a2094c1268ded1da50e463cd873b07221134063877b2e52129c2578e8308723844add8dd71bb2336c2c28e469bb31cec1c884a7018e16147304dd78e760e4425380c71bde37646eb85792e4a37c2708d3e10ef660f40584e01aab65d6a2e1c3ff2625125e07880c6889b1cec1c884af094e031c2c28e2c8723125c39d8eab0722113470096bd0b85383e2cb8ebb2aea503a6f6d6bd1d45170e7a5824d1d611136700873b092e695406385931e8e11346f685c3257a13b425a8e452bd25b122e1c39106ca11342e18e011bda031c0789a5508ae3ce470784390e76125c06384b52dc65b143ab93e10162001c3ae4e0f818e1cec24b8f4701e216541ef84b5010a5b8cb62875700d657a470493e10ffa1d7472296f1000e0034b8580b1098e11acbac444d818e1cec24b80f1072269542ca84b5089a5b8cb6283df0822115c70481ad2de13816bc387569bd75b2417995929bc703e4be245c3806e00cc6f1445788ae170c7214391892e1cec25a8e051bd6031c1c89a551c1e161c7158ded01e206b43ae81071cbd383e39d85950d6a1a8424b84b52ae20f7c20880c70096161c79c4e09820e1d72702c597047e3814129824d041e3a92702c23f0b2e3bdc125820f1d6d37ae06383910e7669542c98f472d9637acb628e011dde094c7028f39257a13b4af48e449c0b094c06380e90066165c02595c90eae1d9c3bd97e90652001c75895bd015d38062c380c69bd71cec25a849684370944124824f1d6e5af477b40098012086a6f1cddf2d7a378a6cdc04f2be52956364990a8d03058c0aa8e44892f5ad406344578096012476344319ca63cea1fac597041d0e460b1812b82c23bba084cf4b2dee3d02063c73b0b260e4409583f5018e04241d5930f009a10c424b81af2dda182c350871d00826694309861b0b26165c10883ad3442115c33f874314aa1a04c2099df30b91a063408db694ab164cd1c8d9b14aa2ecc2df8baa9b372dd4b5d44979c1210c607b84af0862035c04c80a1037d10c602084af1d06186c305849708ad) (ReplayFast.packedGroup 6 0x261e01d803f30b265024bac5371362240c3228a310c5e25d4518862f0b16016c49d83a11426256a4bac05b12765fcca05898491ef4d8447b468d84ee1a3229bc97500b61b1c29b92cb06160da41cc888310fa1f1c956832d26e2082449945378a6e26e24bac6c7259621f49568975130e26e24bad2cb10fa4ab429b867500b62494a128a0912e9287e36c85570e41286e1cf953c9427016c49d865b0df200ec02097430c8a261413b839f2a7a0e54cff87df0a62212420f8458941b0c2c46049ffa72a27ee99a993a93f340f42c3908493b705141ac49d38f6a511a4d6c6db32a9268e4c8938d11b5229e02388a6933f1b14a30482b8076010421785412dfd0d9e01d803f008246ac7cc829723fd08c63a09364821f28e42e58a5e80b70d9c118807900f620ac02d85ef282e23bc2de89f9021e27fc4c3c6751335016e1b38231105627e4360810f0d9e01dc03a803d008201e403d898700b6571c4d685c127562244506883313821bc498b86cb09fa50d44cf498786ce08c44fc882b021e2534008896f11e227044c38535275e268a4c3c62f06160da436099310e1623bc441941710665fe44d8423191e208c22d4c36906160cb2118c82b13f208c42d4846b13d916a62e585c10b7a043ca7c8885110621f4a0287c7255a19d44fd89db07324aa4ae3894f0b520c2cb4e491d8cea4cd4a7c4231930e043c4fc86cf105608c4509867513a623cc48e89ed0a722862118c10f0e3e01e403d94170bde286c1188742943700ec0208fa9088a4a0250cc209322d284e50989ff11ed284e506891d13fe2442506c6c1007a0104448888f10661d4437894cd09fa14c425e4987930e11ac47889ec941322ec9c6894e93ff224ca02954093f72784a0b88f2930f20ac087855329ce05ec9ee886f13f21b3c99d93ab26be276c9c889750022253cae399c50b7a261a4fcc367137211ac4f349878d9e00f402086bf29f2220c43e883310321bc498b84fd09821204246848b0f4a27e24aec553321d20ae51b8367134e20ac51c88f18d96261a415d4f910fa4ab408789d70ceb15646e545458b7a19fa29dc5590cb2598229bc54514da28dc317803b0082279c9b08a1f0a76114a1b3c03b0082151c229410f807a00fc03c807b021e29cc1b38a65105614dc4e38a3d0bde1b0433a854514f61d0c84791cf06560ca4ac794208a8b01dc01e804100f61b2c2a289fe8ceb043c53986d10daa19d4527482b80ee01d403c807b0b964f4229bc10f06ce299423689f286cf043c33189fb0d9629ec4ae8367138e23c429b8a2886cf0d9c4158a058a6a28a24fdc10f13f6271c2a38077007a010403d89ff897a584c26149fb821e27ec53d898780ee00f4020807b13fe122c4c349ff807a01044d949fb821e23c4514853712bb043c5398a3d0d8268fca928885280a55042de9a2d2b8e25a41858369326120ae41592ea923b123401e80410d9627fa478c10f00ee01d401e804100f201ecb9c853f32da23c2460c58b27d5228e14c91a0867301dc01e804100f61a74451410f80ee00f4020807b1182257450483390916143425e8531021e28144f38a1f324e208444394cd146d043e460895d14120ce4245803d008201dc03d850d097a14c435f86ab021d174628086d30de90ce619c8077007a010403d84c109861434c4a88bb08d6151c4594339941223044ae8077007a010403d869d0d7a2834c4a95210a1a153425e8531021e28144f38a37143e18bcb2e410f941a54842a69895021e284c4eb89fb2cba11cc2d894171461043e37b858b299a220c43e8887102620cc40c8753123a27344e985010da6120c98b958b10a2135c2c486f527d217442e083bf02aa043c19c491d8c5e11ccbc4891d1431283645d84732f12233a504c03d0082282429f84bc941301dc03d98bb0a1927fe29e84c29367152426149878a1a152425e495d80ee00f4020807b11b627b453698950a1a282425e853108e6297c4ae8a25324e2074409958b07c6292c371978892bb00f4020848d335a1a74260491dacba27fa47dc4832c4d23c628684bc918301dc01e804100f61b2c39e92cf11471aac372850d0981200e890832b22991f4e35c84c28f831a7435584c28f7f1ae42604675ab8e25a22eec16120c516c6317863711f116be35f96588b53253c1b489e6878f25941b48a6c85db18dcd2942eb811a038448e996685ab1b04b1d42ad8b16212c3d8944680b7016c04482ed05d6016c0448019055a0f1c98f83f305aa2ee21e3c2ed00b602242ac855713990bb602d80890a9a614c4f982ed0aaa2832176c05b01121534c2989f3055a1544cb68a2885d7154c2ac89d285ab571c310982d05f617ba169d54107265052156c05b01121534c2997390ab222ea118c27d0c865b6a02dc54d30a6016c4fb80530a9a614c02d80512e724ccc2aa8a1081bb014402786b90d560d8a052c051009a188430b82e080b7153402d80a52cf215644e7855d031e2752052c8c10ac222fa02dc05300a2013c2a686ed09f61ae41b14055917e157c462400380920114af190b91f82029400182ad1eee0b4c02a863d2d0e016c85990f504620374860423181f2634202ad5e30462012485c82d3014a0154b4390b3055a3ddc22288f113520a5c2cc90c10cea43d202ac2d3055a3ddc02490b92bc65a1c02d90b321ea200c51989b30b32)) (q (ReplayFast.packedGroup 6 0x3f7c15e8ff68d1b0e4c138830d04121b243198885110621f4a0287b50f8e4afc954829d338e681419983830812093c0ae8e088c870c2c1b483c68c0f05540b08fba8a6f0e7c59243f183865e7a1e7c15902690ce614382d885870abcbda82b480f7005402793fe80f3039c23180cc80b700e42228405293d01063048619056d00f6231928c80773f9490882c523a900c680a9277058a47ea00cc6c7072a654a00ac01500b601e419c893b0cba0064518804100760b0c00a89b108a614c44788a5f0dee016c49d99170412240c29b8645130a11541ca8277083e4d9a00cc07b002a00c419c838f003216f4518803d295e0fc4beb88ce867311cc03cc01500620b0c478803b008227b44f0899b13ce1b1c314845308b614c43858883106601e498b9961139a253cc4d88ba85870054235847713c101e62e589d6806300540188a6508e627ca03bc6ad304501d61cd97f2807f1b9ca034017867a47c200ac03b007e2154478803100b601dc00a801700f201d4539890914da1cfcc678399046a0de44b08a37041246540a5878d028d01d603a83392f1101d601d803f10aa00c448c807505860c4c30342c3807600fc42a803112321b0c4cb830d0062016c4a4826d11e229ec1cc86370dee00ec01f8041147a08248da8f8b0c86271c1e784490e26653c44282c313a5190e478803114f600fc2a3882b140a46da303c0313046238203ac8f1006229ec1cc807700ea00fc03c807b12d20de41b491a704124f4221ed20d1f2e0a6c8d242c784ee0b1a1e3c6c92a5d0d9e3699946855b1a34913832b20cd043e6ec8ffd08c23fea01ec5cb0b822902018c0312fda00f448487d5055a043c01e82e5071d043e01e8909055a00f451b807500b601e4183803f041246741c9898b0c0e235201ec2ad0faa016c03b8075007600fc03c803d066a0de4087830706ce28c447c82e506d247f48cd829b1f250d9e15687d50d820d9cbf8807900ee0cd41bc803b007e240c1048369234e0a647c4436780ea0ab402d8079060e1f549b88891106601dc19a837907421b3cb05890306d20d9a087c03d00221f541d080310c86615cb6d82e305020f1cb05897c807b00c401e810f0c86502a087c10f007a01e4156807b0bde1b3c3ea865b00b601d4183843d113200fc36086270b96468cb1b8325241510f6156843c821f00f4156843d05c6615c01e87d505ca229201ec079055a01ec2f786cf0faa00f401f83c7021e0b8c172985711f223b436085cb073e214cc028325087f0c9c82643c78d9e00c415687d5130a214c1c997ed1205043e01897ed055a1f5402d807500f20c1c08788f9339223b2087c079055a01ec2f787d5021e25f41cf992e821f00fc2e58209234500c601882ad14be1f5402d807500f2043c171830714da28e436180312fe2582c4b2839f2e862642087c031055a297c3ea810f05ca0f1a087c031055a297c3ea8a6d021e215c95693712d2a25941cf89a2821f10fc01882ad14be1f5432d810f0cdd10fe01882ad14be18b41e3d85712210ab6156803111660f1c1048a38878f00c415687d5087e29b43678853134601dc01f807906f20f1c8d3443f855a22cc018843e855b0ab4459803b0e821ecc46382971f39231e45982ad0e821ecc01f91bc8f6700ec01f8f90855b65c401882ad116610fe1c989910c0e236a156c03132e228e401899710faa22cc136865b0df218cc1049447055a1ecc3f492a9083e00ec01f8041237a46747c58677087e11544e043678d8200fc1b3919b0b321bca459c03132e200ec01f88551221214e18692b68fab016c3ea893b006265c44a247d580b600c44a289330faa082442947d591de00c402d8945007a00ec01f80410faa592449188b31ed2111482348b380b624cc36483272c2a25023eac05b00621f544a24853afda239a3eac05b007600fc02096491f1646d449184490a9246da346c3251be1181e01e803b031a666a29bc03b007e0a04b3f4441873e1a32018c03100b614dc303887d255a11044919371129a26e4b4a839f11664e344b744418a8e1102303c4410a6200c4363993a8a6f11dc0184441806211dc220803108e6266a220c03b0082114a018c0310d8e016c49d853728c221f495692bf1436261402d893b26e210f64ad938d119d0f3e1cc86350b16082422092a9087a549444287b5079e212221ec43d089269143034441873218d441788370fd2212c3db888305421104a9240318d8e214c29b805b00621f54463892f26be2492463c03d007614fc0cc81be8fab214c36380310a6e1f5447c88c7111e1d444cf48c7a6e22296475938d11491f5642986c700621f54965887d255a4dc444cc957271a231a3eac39904da196c29b86f928424d9c44294050faa10fc95447d5a84222143da853704da18d410482a0806314dc31a8031113223b43ea897c91330e54a1547d58b16196c31a86f904da4b2c44294050f6a21241cc820925520f3e21f82a0806314dc31a805b006222644738933123e23bc1cc92cb041209c44d6830d110a220ca0287b50f8e20cc9549541053a671cd028333079e094c0ae8cc70fa923ce36786f491df016c367894090a700ec01f88548b631b642ab96608a6f016c01d803f0a6e25d42d8892311de23cc1cf885291e7269c317805b124600ec01f97f310a7214c4b745b1930e23cc41585b111ed) (q (ReplayFast.packedGroup 6 0x2ebc0088b650db623f443f8b911706140436183692a0619d238ac7150e7e40945d4503d8a6a14e45ce8b7713062a3a812c47317052e9e29a8533175a2056b248b768e2b20543728715259e2cf240acb91204a20545ce8567151d20565c18715167a2eac28092cf0dc62e9c24190250a9a195423583e316ee205423985bd272e2ea238ad03d16a6409454785690ace2e445ce8b830e2a4f045d3471584321e3c23585350e2940f65c198cf08e62ea2812d0252e7a2d4a812cbab26fa519459e8731174e2ea42e29373107e21d4cb050158ace575238ac71516ed3ff62418b910d32223c3a8889110661f3c36786bf0a6a154ca96951702f64ddc9c88b53167a0da4cb083a10b7a0d1410a821930962e9a7fdc6bb09760f340634ff7a71a2a3a38ac71517593f9630893c48b4b16fcaa044c98da64cbc41995370b4a1324378419b8636066c1c54fe38cae62da7efd071065246e27ddc3690daa1bd2320d7ed0a9219027d6c52f018919069c199050c822ef47d4c47317191906320964927063474c8284771b6919067d492ab270664141c7864108ee34ba7d4cfa9320a4e0c95586411a5611ac6b14fa99f524cfc30892aa9f53172caa0940510ea4e0cbfc847318c521aeb23861110d52d9e3338287046655b49d289fb81420b82191c40707a500661cd8018864327ec5b3431f86420c7c19190708643412c19091b89f330c344604f9382aa07927c5d97b097d3e2607495ec9e9b098c12f82ae9e9718ac21d88489e8f1b3c2a987208bf30e542fc492f81e21bd4378892f29a13d162ff85fb320d3cf6bae84452bbd3ce608681829c9f06647274affb0462bfa393c5530e361c9439388212a9d3cd62708f3183966052066c46501993cbe1cf9566819f033c0eb471b8aa62254aab99a30e360e3a796c4df0ad51c6e38d8553112a555c79687270cb23592796c553112a555c44385351e591c6e3a08f2f0c761c6a797c5490aa62254aab8531110e3cb69bf87250e4e1a1c2f8870b1ac93cae66a954116d53c0ec3d876e9dff0954c3c4eefae4e0312115c22b0bc662c2776c145254208cc333955307de391406998fc8e9b01243a689cc9dcb0b94c1b4edb8df66272769c0c330b2531a763c3412bd93b168e791c90b464662760c03924913ade07e83069d6764249544eab806e00e4364859e9d4b14fc7024e95821a06026cdc0eb04864fec7724015802a366a741c015344d39fe00a99a494af005452b4e5d802a67e272dc0153131394e00a993e9c9f0054b394e49802a64f2722c01530c5390e00a980a90ff005443f4e41802a63aa24cc0150931126e00a849a9c5b0054c194e29802a60d2713c015273114ae00a852a9c2f00549e74e05802a52ca6f8c0152d2d376600a94c8892b005424a4d97802a51b2663c01528a1327e00a936c991700549ef4173802a05ca5dcc015279529ee00a9352891f00542474a73802a4d2a43cc01510f129b600a92f094cf005497a4a65802a4b92017c015005d022600a808894bf3e7414b91bc94ab66bc1d0839f1881293e362932092df65844b7886c94971c04c604a43831a4dd2520c58b0d920c2c4314a3db36667b251cc6690cca08da51bd53933e128ce2a7965c8a9703e42a549c18c6627022e1c04b0b85248e31b892280330c3400c4a318dee4d9a514c6b91915289636099d89437154c64f4a138df666aa504c6c7326126c636289b0940b18cc52a49f3808a389a169c27105a527b61c9931893cf1b1cd0249e18c6e385a17cc6172825040617c81008fc3196c3f048718aca21c24ebc6bf2a95274e1cd9586930f0e4c4c349cd84825df2001c047000507160e2967a938f158ca7849c18d8658ca4dcc025311d26c637b94fe934f1b0cc9649a383a664724cfc6fb2a4d1a4e361869293371b7c9dc49978dee620a302c6f90c092646364941893171b04b1e49878d925ae24c2c6c72fc925f630798c292eb1becc40496f8d8658b24b4c6c32a7d2596360961492c31b0cbf8495b80725cb2342c5530d09255e13e93ba929f005420d826527bd016e22280050ece02c4000800b00b5253627495b292930d44a4745c381e2170a2fcc7510fb60c34b0385f90701222e445945e91cb0bccc0348c9b21e50b4b08405591ca22fc02a859b88d622da02ac8bf00aa11cc469442f8ae651a202ac8c92c92237c31786c500aa10bc45f855900a6014431e8451079a235c6e58893280a166c2de85c132ca232a4a2c10502a65732499c24328fe38a2497c16302c21bd202ac57100aa24ba492c46321cd01564998055117e24944a0c8c50a6a237a499c055126622fa49dc051009a013c1ac83a905ad24ce49288c50a66592445b492f8ae228b44fb8551124a14cc29a89cb2c9229fa492c053009a402a491c271072e5d94386491f82325934a49491989c253d2488cac70a722b5a484c16b09d256d40a3814d09de5802481c01530c613e247cc2991dc923de2ac8551162523c620b95b691df00cc70248ed87760ff41e948eb806603b43ac48e7880a00e407881610ead23860e5978c91b70eecba248d5b1f215ba467c6ed09e213dc0a28570918f0f8cac548bb86b254d41ae48b38d9e1b5c6cb48a5a0ee414c7d690790b462bca44cc405081a49ea42bc03500663d9a415c8330f9e1b541b49961068a16f4ca447d585820afc8f747b39fc6) (ReplayFast.packedGroup 6 0x1c044e8855313e138266ce8b8302e63a7c38086ff1d2e3cfc2c280f100960ffc7a88e0907523bd40b08e231eb2094c9d08035006638bc0da8df29c4719e43a14e099e7e0ffc02587010d621a9c30f86150c1a1bfc7708e231dea05dc3a184ab0a1a19fc7178d5f04ce056c0448e09048609247668eb527ae5a1a711cf3f07fe012c12781611c1303c425584a71c5e3ccc704805b1cc606b46f94d9d970618540b98e9f0e02183437f841b1c462e0c28481731d3e2e0c9f98e970b0a3d441d48ef5095639647884b8382e61ac435384f127e63a5c2c38f4882e705cc5c183ab1b3a3d2478885811ea206c47864173970605ccae587010c2a183437f841b2f321d0a6cec1730e061c040f38afc970705cc9fb435f88c25c3a0b9c1731e221c0c0f391dc82e71c0437f835f0e861acc71f835f0d621a9c6af933302e60eb46ce83ab0e02187c30a860d0e0a1bfc33f8b8301f65c4c85c826106b60ac476891cf1dea38bc1948eb4a39f1c0c3828f578aa615647944b838e061c0430f860d0e0a1bfc15a8ed11e1a2e0c2a98559028a3ca6ce98d469e1b3bd472cc3271c5d38fe1af8173075a4ccc6ce81e714b20eac35986a706b61c0430a860d0dfe388c0f790b89b3b1c0430a860d0dfe3674711c67f0e850d7e7ab81b11c464ccc35886a71abe38fc0f38f570366388c99986b10d4e357c38187010e0a1bfc1af80ff193e0224768825d1706473477a83291c5d38fe7ab81b30e02187c30a860d0e0a1bfc1d382b503de022453683751c7d388e35886a71c461044c574e238d3e473a6cec6b10d4e106c20a84f082e736747ab8e23036605cc1af4e3f85b23ca4768435f8c3e183415a87030e021c1437f8ed103ce2e0c7ae41739b3a3d5c0d98e230d4e1ac427d84f508264ccc6af87010d66187c30687050dfe05cc645825d04ae0adc1af8ed11b2e3ca26cec3ad1c7e388c0d986b10d4e13d427d93330e021acc37f81e70756367271fce3f0d621a9c27a84fb26661c0430a860d0d3e1bfc1d681ef14ae130c3a1930f0bc619fa71fce230d621a9c27a84fb26661c0435986ff035e079c1d583ad1b3b07bc1ae87430c3e183415a84130e061c0430a87050dfe19fc6ce90b905b23b445c18f2311462cca711ce231e2215dc7864e23898e06c40d38e231c7e39640a98105026a1e1c3bd95ae9eaf4cbc7ab4f299e524cb47ae53338d621a9c0b4817509e94cbe2bb8f5ca65b1c0c3828553179230e41d08bda97930e741cf8bc8a3bb1c0447bcb8311ee2bea74fce9f0afe3d7222ac60b0c361152747ce970af63a3a8eac4632eee1ddcbc051378096012489b51d1a3aa4744128824323b947468ea91d1048e48028eac24504a6093c8ea5327848e094c8985321a27609148ab51a9864e0cac8d4531f84a6621298cc1d109e14c1e12b8234a5ff542401752f7863628a2724ce491a1d4bd655a83a1153d4bc61c7847708e633e2972c6e909ed4a062a995291e8d2eb61b48219175925be2c685c512dd49ee0ae875c9f233f9c231921692ff25fc23284612009297e202805a887b10f47c88a5ea4f315a4b9e524987b600ba345c63704da1bdc212865d2492212440f8885274e1a2ca8f52498d2a1a24b2d5227827e07a2908c6552c4918162ac86590c6a0e5c13888810e221a3c3028884a417120ca409926a3ff03f4d0951fda57e4ab4187839d2c711a3644294050d1a55028fdc1952a1147e631b9a14a3e3543c9b851cf8916142426042a5854a07dc10651c982be058c0b2902e87cf118cbbb877707cd028605080a705b9003e3d387f7001d02ce1fe83bb08c602cc1f3876b8ffa1daa8dcc119303146d6b00965ea3671bdcc6e51ab957e0da41c750e3810664da5a9c02521c52cce5998b52a34343dc1a191f8a33b11ac5c34b8fa33a154c2ab8b8ea33b2e942a78b9aa33715ac0ed4bed873e2fb25a9cb5316dd466617282c683d307a40bc519581f202228b3c0f701f20eda873c04f00a20d62871c023063943064138588a173014412d8088a167051445d4f9583f208427c7c6510c9e192c5fd48a3acfa228c14a829b1f29228e4518f8e906b0f1c41a92a8a10b0a6c83bc5990c75418e0408087060d412eaa4904788ee40f62398c9695fb5eb42ab855315f93c9e30886091e4d2d4e59a83a116912cce5998b529f1b00e401b80331f1940961ce8ab09ffb0e7c1cd8ac49fef0a645424bafad0e084c17b82d8975b1b6c1a24bab8c2621125d4cba715f615545834ba78ab2155c5764b9da7ea4fc25c8d1710b32459a5c1c5590aa62bba5bbc30b18692d961858c4496a72d6c1cd8b4696670e7c1ce8b32967b108c299851e951f108ccca47098bee1a2c384851a8f4b1c6c41087a490b71b1c1ca99908e2b46cc910832920d51a16b6481d68c7718ec5d6903d0d0a2d9431d8715175e216c4478b830cea2eaa42dcbad0ea2216c1ca870e8d0b3fdc34248fd873e261240ac5f9111d18ee40a93c50c7611dc5d44685951e1a145d6874117525924cc046858e2a2ebc5a988fd0d0a2e7429f8e0516ca00445d546858d0a2eaa547cb530e2a2ebc5d5801116ca2a3c5ce8ba70aa61a145d686cb2c924e8c38b8b7717521844211990f071a223c0bd99728d0b2d4c38a8baf174e154c36d86bf0d0a4ae49a6817b0e2a2ebc0088b6527222cf47fe9370951f2eac5478b530e2a)))) (q (q (ReplayFast.packedGroup 6 0x2f438083cd018e12b424f902d0e5a1aec397983b03fe12bc2538387051e0f6c227844b0182105c00781ff094e12bc037802f1edf047c0dd4387870e06ea007c66b0a1a3dbc2b484df2b3a5ee40078fc70c2a3dca007c2bb1f5637241ac8103001e40cc80b400f8a1a131c90c8b83024e42a48509095001e1de281bcfc7206d40b624f84fb0172105c25384af0a1a05dc816511f86764252816c0c30106447a7b9cf732059447e10981bb1073200c41c50378c2a44ba05cc417093e02e428684fb078b15a481040b9895e105c05c866b017602fc1e2808302a205dc1d7923905e60a9caf881fb295208dc06c90371efe415281bd0552b761dec3cd80f103c913ee37295e109f53d260ad8f488273055409c81e489f74c3c27d40b9ab260f3406384ad093e129c2578701206e03f405c82df0dca06ec09098ff075e01f4aa29891034140de25384af198d0f161e282e30cd667bc88f9037017e0ebc0bb8267263d40de335911f33de0f3406384170e02191c89e8eef00fe17ba819d033206e40bc19e8ab6a27b19942f2511f878a0b8c20b911f04a20924979913d225a05dcb4380bf14d9447e1e284af03f603cc30ac66d0c290f1633583c5264d3dbe11f8e851edd0f1611f8417095e0f142f78061047e44bc89e911f00a205dc05f8088878b08fc1e680c7095a105c24f84a7095e1c0407e83a924723dbcaf881bb1c524774037809b05e60a8c1558a392c3a188c1e2802ea23f01848a4912f2d0e447a9a5d34b1efe405a9a5c8a710714c9e23e84af264e40b484b847b114d4c9e33584af247207ec6798614a473105cbe7512184a209241279121235d38fe71f95baa28300e43ad876708925ccc005949e9bbb40b48a090971bba4522857d121215d185630a83ff22f948c67ca8211224b165c35d5121a6164742857c24b04a6468a856ca730d75427e01c93a0a07f40b4336903ea0cf18543368f72a0b341643369066a04f00dc2cc84092d4d372638086bb271e188c0ff8dc89f7301240228fb89bfb37f4811cfc922ae09348904dfd88fa4bec30a9023243237f44539026a13716149185043a35a093491c503b82c253f2813c05b213d3f26125825322593efeb6a825d3192083a7dbc047264d2e465c891249f57014412b80889cb3101420683ff1cb13dfe84d90ad06564312401c803064e0ca48914f679ece419c12690429ecf092c129904c90af3dfc81d88571f56405c7b3902f1f7e40fa41cc839205e0c948154f7f81ce03c47d54d5f9ec2357cadd877f0ed23edc81391531efe5e147e44fb7a3163f4cbc28f849abf3d846af8fb6a1370c9c19490aea127424c84c832521353dbe11f8f6f23b94cce26394b0a65f11dc239899ca52b15fc94a5319a63213da996c66b209633cc88d927706fa4982993c0451f6d4156679968120f23ecc16290548bbb47242ee512fa05a44bc8a482471ee54c869de96c897572eac39c531f88363a143a14cf38cd633ca948c08d2e454a162028f3ca43305740ad8153213147769939320a39f10141e945d782ae016a2e4c5d70b9e17246d55195809a4652844c013018940d6122912e9edf01440444f6b82c2016a7b2cf491ed63dbc7b28f7104a600e42049730a0474bec81790171ece40fc81a81572045420e1a195aca0ef40945e9505b881a0ffc9465027881a094c453502384a6016a7bec0f101da3df27b0c0f11ec1408623b847315b53d8607680e71ec1003e201800e9ee7452484b840d114d357e02280351ee642a485290992f0a05746af4fbfaf0a1034023815704a64fea7c0c58521113d462c290229e9305840aa901a9e7f168c5fd40f5809a03d40444f0d8e0205340a486e726213beea9096c899e74bc42e58cf29deb416c2c2902c9d9b161c2c292189d3f106c2864e9b8c521afc77d4e9388ee11cc5b84e8f809a03440444e8988ee2df2711c15b1c453a162f68dbd011139de3238eee9ce30ffc9424e6d80a610440444e6986fa412a72cd083296241fa728c5850b0e4a4271fc15b2e9138de0779027209a41fc84181550492256a717c0451f7d0a5e14b90769c47057c0a990a281974ff40654e1582aa058c8104e09899a5c026fecf731f02377620488a69b3b04640a54615a07e229c854417382e615fc30a81731c5e161c2c28f4909563d426afd31f0ecd18560b986151abe15fc2c38f49082605dc4e88b831c95357e0b98d5f0afe3bd26afc1730afe0c9c78841738c2a05cc74f8e971d1e15dc7498d5f01da03cc6ee8e71036a0ea470a8e7d064e39da6afce971abe38dc27293f29abf357c6ce84051c7d367645384ab1c29357e20987010dfe12ac70a89d11c6e2e0c0bb8e77049e094c7388e231d352e0e28684c72e01274620984e50f8705b4286461582e6382430a857f0aee3a4a30acb830d4e1ac438187011c122e7427d816d1abe131c6ce81731d3e1c142bf8e8908c227447668e691cb2185473b815d1c2a06ac7408e7d1ca20df4ce68cb48c2b1c0430a860d0dfe0ea43a18e710cfe19ac25382671d023a1404497812e1e11143fd8ddd0f8603d417782c11bf939a60b687010dfe08fc04487431772129c7388e8504860924b8784451cda39a46ee80bf2d0d3966230857f1cb13b3606f80ed01e602246ee8e7104ba06d47348e15065639f272cc3ff00961d3c3fb97811c7f129c74249d18e06) (q (ReplayFast.packedGroup 6 0x1424a558335069a4bf4158860b11325b24c39848f07961aec25484b1037637c40e98f6f06c234d44f98f809a6b40fcad690a8913357143979531113206a467989f31f66417483c82c12d0127cead690d7065642d244cc1d72eae15b22e3c005075216ecae280bb000605dc396800f0b8e21ee1e2850c8b8f05dc039808708260de41b186b9079639122ddc66b000600140bb83a90e5e67bc38084fd0b8e09641bc83352b86191c43d808101be0b7c263965109be52a42dd8569035206b444c8f6f02720d842c290f0913340fcad689f290f7564c0628eef013a175616e936a8b8f0014001872d001e16ec0d481ad198e1e2c1b1807c8b77564c6e442f782ee522c74f84df0b750016001887b0a4a00120ffc3ff1131001617b850b02a2020c04280030e5a003c43d81a9035a1e2c1ae83af1bae1cbc380866b000a0a9c15182ab05e6188c97c81ff295208ea0ffc1a92afe19ac1c385bb25a207fc07881e508e21e6c3bd88a51cb107fe97d81fe8b8717342ea85c71b5500160d481ad0cd60ebc07e83071c5210e405c82e12d0e55fc2f785c301e207943cd877b114a3d9c002840d080a41fa62dd0430496094c8e5400583ca1e749d08005008a3eba2e1d68710710bde001887b05ee14960e9959c88e33d2462d42f78cd6000c43d83af01fa1cb400781a9035a1e2c1ae8dd70e5e67bc38082f708e20a9c15182ab05fa5354abf862314ae4c7c29294af25b60e1c2e183fb03fe3d240788c5ba74207947b390730f3507fe7e4847d03fd170e28697350ad2635a238c66b01fa0b8c0d481ad0f1638a483183071f7202e47d5823f04ba15a495d83872afe20e47a480f105a611c49d042f78cd6000c43d83af01fa1cb400781a9035a1e2c1ae872f33de0bcc17b8e2914ae4c7c21c80b9295e2ebc170957f25ba0fec41c8f4901e207943cd879d0f3e1dec4528f67000a170c83e496f88f611cc45c93a090f70ebc00199ef001e21ec09281b5096212840b8812d1bd65b24380872d092e1aec184804d01fa13f433582f327220bdc1678d972b264c7ca5a985b0a124a94a25896f06b211cc23e8d351d8e2d3462d8c6118be0e644d34ec79d8e161480190a49d8f3edc8494d3597221614763496f86b239942398d351a8235446a6848312dd39966378c7f18f2399463e50a5a1c243c42cc90b0a0070cf41a191da9d8f48ac88891ef1d8e436a7dbc33d068644c27b7cb1b16322c2458a8e658a6a404a6f5c87b036a0b8c00781d71b92030c05c838d08e60b4e57b8ac915e22a242e582d29b93075c810487b8376151c6f581d710f536c607e87011cca4ad473b487b83761f4e2a3902086c3172ccd34003801e000c0d481ad01361f04a90878b0fa605dc1d495e10e72182430c86172d924aec22881df06c2149c0d08db106ea21ea6d8c07d06f2653466347d3801e000c0d481ad0f8254841d7873901fa182430b98ab08a240823c5c6a50fa50f5e01481a086c3124424698d68007003c00183610a8e4292005c49d0952002a1b0c1bb214a02e41c682a530724a72152c4a10962002eaf081770e020de4043850d0dca002a087c2d704b23dca001c003075d003629985391621000e7b78171094212c40da800f03b6429406180bd2b3a10e40ed95e101fa19ac152800d01720e34001815502c243342bb90ca80075784380866b0006418c2868fab0dca0d64005d715212a0fca001c66b0bca0aecc2982f714ae36c400585c90afe000c087400b81e207943cd87ef06c20f4400583bb2f5e400a1b0c57f24fd043e07881e50f3e4e84bbd810f117102e630899d6801b02e47db800d1b910a9607e825d2d0e0a941838669274900362028039087219ac2f2847d1f9244540ab83610eae527c3c587ef001a04cc1eb833d172144568aa857722a53f2633585e51f9217248ab50a583b64082850c6e7117536c61fd8db1108a143284bc09301953dbe7b783aea0e71dec452502d824629ca7b7d5e11ede06ec15392b50a8e40b47a480f103ca1e6c3bd88a5205319ac2f28cf3208e41cc814837d20f13dbe0dd866b33de151c7b750958b2a5072816c1bb0a8e67bc81695e1256a40ce33585e519e6411c8b190fd06fa45c2816c66b1edf0ebcc2495e1004e3dbc28486e507e65c527b7c0fd0c8e3dbc7dcd06321c614327b7c7010cd254843548eee9ea31b9c77d4839835220e26e4d0a50aee429a4f9d0970cda42a21b0c1572ef60d8489349a393e63eca452d5bb1efd0e1e0238fb8851f19b488a41ff83524d2a05cd1790aee45da007c701079a12bc253849f082e12b406380b90186030405e844b089e003c396872f0d7660ec0ff8387051e22940bb8a6d07520b5c4d181ba914b02e406180bd079a031c380800f0e5e60ec256849f0e5a1aec0ff84af094e0e1c147844f08960ebc38086bb05963dbc6e4400f882e127c007817709f61432007c4af001e02e4227844b079a031c20b849f094e1c0433584fb0a1a020c2f788a50182030c1d782cd060d2296af092bd1e9251a4227844b0182030c1e680c70e0219ac0ef83af060e19a4c29938f3076635ccb7810301e207943cc879b0f0a1dec0938f51114a04cc19e834320a13dceaf0866930a6520a007c0b9017a0f3406384ad082e127c25384af0e0240b4396872f0d7660ec1c3800f02ee14340dd98ff0ad26132007c0b90186) (ReplayFast.packedGroup 6 0xd7e001805b051e139c284848b02da013c38084ad0f3e48c2147c16d0a1a021c985820f005207e40a586e706b5016e33595e10bca170c001816d00b612ac4e8828f09ce1ce4304861705a604b4303814706be06a477d81dc86bf33cc263861522f63e148c7918b22fa11241af4607828a4082147c00313a2016c09684ab094212c42e1816d009e1c040a4814b0dce4a7430b861307961aec722818b03ba3d440de41ff900640ac81783252061016e303866b0a92000c4e884a90a8e14fc2e195e102da1c0402d86a90e561b9437397cd0a1a0b7c7868d9d0052008c0819453010e077411c80d9277a191c77782cd1a6a299c0ff8cf313860a3c41c8ad120fe41647b58f70907340fc89b927b22ad0a3e87e828f1ef63dac883405b8c0e12a438080030e72184cb00849d0d76170c4e88617079618642a495210a8e57840b6804f107214243cf805b071a26cc67985c695a35644984972880b7613c0bd83af05c633cc02d818d25b24bda41cc04f1e1a052c722818b03ba02640db46078b86181a3cfcc9f075d181e3e087390c2e182422881c10376185441c45c3b3de19acaf085e50b86129c2578607031a06ea303c5c3000657842568417093e129c25787010c0e139c0a28739212a18641ef884f0f3e26ce21f85bb134711cc43dc39507322d7a3cfc1bb038220e43cec57f0b0a495a303c0030bab105c3e1443f855a10fc8d745c7855a46ea2e1c003079a031c256849f094e12bc0b687011e1a139427398ff108a580496c98d68b774e4cc1f8dac85a7151c22840598d8e67b2005c04b009201147ee40038016000c0bb825f06f21b9c169400380161c0402c872d000612c425085ba80071c0400580590e5a000c254849d0b773efc1d74003800607021ebc02507ad01661d785bb0956128425880590016000c380825d1f7e084c37282df05e6114cc5590208b77002c00185bb075e0974107821303820094014968305e614fcb0681a0878b106c9cf434d841e56e489240698d9626ca02cc0031abd002e02c81770752002c3a6872f0e5a000c380866b00d2152429f8547095612a4ae182af036e52bc323834d03a65f14a3d807d066a5554568836113e638c21a6c069001601640bb872d0e5e000c25581b7093a12a42a3854907520d3443d4069800601641d4800b0e5e1cb40348453038206f4cf783c5094212c40bb82df0a1a5f141a6c177010e0de438085c3069a1aec30e85d48b8705dc0438379055e05ec1b182d706260a96c278cf32d02016c1728e9280d312bc0e040598016000c02c84af095605c40de8ddd00d20ebc3a6866b0a4a07fc6f18f8d054a161462d42a5854a05540b086072136432c8638f7508c65ef2152d7311b924e82034c0030016016425784ab02e21d34229866b22ea1494a578fc90549016e82385c707260e5474440598016000c3358525036e07042a384a71bba37ac2a4896f00d2137c16f97c500b23d242388f6503ca268c3cf840d00b638ac7d74471ae922292034c3af0e0219aca57806903a603e4bdf944d05e6191c70e82cc80d325bc2e1805980b201a423845c39e9225bc0f289a30f361e743bd95c90b862294023901e9bd719ac2928dfc9bbb037cbe28f609b93012c71745d7a432405c0ab902e8b8f411cb40830d0ca209dc33798c70705149620d85ef2f72020c3a642a588fa33cc8bd8f852152175c8ab400b8006171c6af83a9054a151c25581b700160634810400b893a12a4255866b2bc2522c380800b0dce4a7430986bb069a149415784730afe11dc4518b708a4b44746e442a58cd65784a4581c1037a0a940c69389304253cc22985251bb90a9625084b10cd65784a458701054a1b9cc29929d0c12185c30984590d760d346f0c6151bbb33ccb40917122920af489d4dc994ce4bec833903e9abf12bc25381c09a6b19ac2f28d3490af357c42b4d35a24217249009121215d2c5633585930bca6672533c0f31ef9170e2e485c30eb5171e001866b2bc217942e385470956129c6fe8f4919e603c40f2879b0ef622947b3907f14be3dc24d1cf491ec207943cd879f0ef622947b389a320fd270e90091a3065241724b7c035006e00cc7b4489988a640822e3c66b2bc2179400181c1095e114c2e3861599e6003a2dfc5bf0b9632122e3c66b2bc217946799163225a0c948ab45bb800616ec25581b68b77000c0de45258cd617941c3c361001f15fc2c29296800b031c1578de11dae3b8c8428ea28007000c396800502ee003c12f837905a7270c9858362801f000c00281770e9a19ac1d4872d001e1c042dd84390a8e02f4ae182d300a209641bc834d070e12c4250812d21590e1e19a83871a6a27cc71b905c870f06ec29294af0b920e1c3368585240e3bd4195919e870f3f1c30a8ddc86c30d8458c85c516290b4e33580050b76570c00181770e9a52bc00785470172030c1d4872f0e5a67bc27e82d92d920e1c0d481d7254a3dbc2e382d28e9b104ca0642d381720e3416c874d08e616141698aa10faa40323a6d0fd22763f4c5c8912d215245ec8be810d01260b140f88343006e0eec3a64387870e19acae1985b02ee13f43c5836306f2021c11f850d2ca215a426f90371f8e171c7c0815b12dd171e1b08f6e8b77000c002817707521cb4cf7800f0e0213f42dd80bf017657142e3805104b2299c536837914ae))) (q (ReplayFast.packedGroup 6 0x404c67d46078c16186c22845d78c16186c22c42a5854a458a2eaca7b24920a3a2e3d68303364bfa273c2c523a5126635b86b5205910fe08a995887ef05b46ce43f383ea28e218ec26523290b763ea87b28557182c30e82b685470a8c1558622855b4a740a542a58cda44fa134c60f29ed095630498f084731b0c4318ed88403172c2e28d1483fb3d242eb412188260fda087d5c108a502ce1b0918b0aee463a051c0c72fbe37ec74380b31bb500ee13896c28027162c2c68dae801f07dc108400380060eac08787d30006003c0d784af1071003e335800f0a4a6152007c03b0006043c05180130242003c7ca838a801f000c007810f014614241d6803b00265a1ccf78121037e567416b82030e5e63fc27e82110baa00b41f9860706b207f436a836909ce3fa4919896508c637420fec72b08e639945e297f516990486372848b0e0206948108453095a48c2009c0a3000605d4007810f0a121cbc01d98ff03de67bc1d6848b09fa004c090838b26ee4e443c581fd079a13ec13485d50a9a022424c86d5131618ec50a893513b228ec0fcc5350d15048608780a3000605d4007850909fa00ec397801333de0eb40df98ff0dca408405e812100a20a941ae8e4507b61e2a090c3590549004e0f799ef075a1b940d2946f00265584b4197a3047a09a40448499265e114c2ea8607079a1b542e3898b0c760e6451d4013b1fe004cc7f8121344a0a92090c5d50c0e26cc2e34013ae6a004c0d0403b8006028c007810f075a00ec0df80c3204100ee0f78dd70dca0694a3782af2f520484a1b974329aa4e1c0ca81910632182472d92df2d0233cc30a905500760c9c7f982c12489048644c86e50e0212b4ae0812103f21cbc12a831c8147000c087800f05be572c039808729560eb41008239036212c425081a3055a0b7433480d7004a028cb5242dd821e0b7c06d8200855b1b9c72e90a10ada548211cc2010006043c16f83ad2b9652ac0438238854b0a9416e82ad216a46bc19e91c285bb16ec336866f072a0e6416e8b6a854b39942df82ad087e46ea11cc0db13ba035cace8669037e0094051853f05b215b4c2982388403000c0ba810f075a572c20b88031d3e003c10081b1035e2262100d5cb29560fec04382010a7e151c2b68f73214208ec8e882a48403572ca55841708260fec04380730f161f041ae82010cd2520a100c2130f821e2c1ae823b23a20a9405c84530402069405e848f024629ec14742a588fa084c67982a49073043c44c48039006151c08790209007000c08783ad30da4082397d4af09be5782395c47318c119be90290be89cf4314910834323b11266239895284ab42841ac825704aa0aba152c2ad209a229c85a400f800605d400784e11d3e043cb82811b0e025db4a57872d12320d6c01180290e5e0b7cae58087075a08dc06b82a485bb16ec2e282d3872a0daa152c4e12e4a013c16e96910c3a1884b9784a9093215b2007c10f009e000c38081ef13a20a9424584e72a421ce406d86190c2e184c16984a9034e003c42242d38006043c15281ef2bc2013c0ba8509011219ac1d685e5054a139c39c86170c1205d433784ad05a64082337c7390c26185c24587012c02292cad982691f2a531c81043c5950a0e5454b42f7977e0e545b542a5ab9655acb2f80870dce4a74014811b14720d6a087c1e70005016e1cd8840801f127425381b30d760f2c0558e44800719ac001805b075257bc00797250e5a1cbc27082f7078a05b4270850d010e0de41a7841707f65c944e895ef0e02075416b800b021e12ac593860b0c361144679973f2d01043e16b81bb0a8e12a424e86bb2d7a5b3458a940f19b64e840ad9054801f016c001866b021e003caf0948a821f27440b6810f14b20534b8181bb0916139c2548baa821f1c041a786e7253a186430b86131c22043c0dd84a9093a56d2087c34f023246e42458a4b09525e7499f98d6801f016c001816d07521c04007810f03ba0a9403e8379010e1434273989514861ce477d80d90c2606dc5a98e10854b1c041a786e7253a3d443098e11036d043ecf795ef02da06340e7818b021e0a9412f8379041e4ecc0fb8213270a0ad40d68de0854b043c08c817b2bde274433797cd0e72182430b97b705a60a92337c04f069e4a7430c861704020a3a007c05b000657bcc2d816d07521c041e684af094e127c20b84ad018e1434ada84e7312a0de439c99ef04be5edc0074647806a0d7e0ad93a0801f1754303800f207e44b41959162851f00bc24783ca80b7000c02d84e1051e0d7c1d7461599e65a04916920105823fa2303c5cb0b8a593a2eac4731aca2e245ff97f51aa10d7e001805b09c25c941af83c5b02a15b429f81ba86bf000c0b6805b09c23a7c286874d295e67bcb92872d0e5e1754380866b03aa159c1af84ab025a06f4cac938d078a030c05c995b20c6005417083551c210f1627082df078a0d547088cf334410f16a2582e30cd60d6c35b8e7705e60a8c1558623083e0f122e1c5350a72343a1e2cf8f309e19ac679904b2d0219bc13b8859109a1d44bcb943e86bf016c001816d09c23a7c3a694af33de5c94397866b037606dc2a38db108fa33cc8149033055a2b44880405b86be000c02d828f09ce5484284848b02da013c380866b2bc21e7c39c83c52d0e182430b82d32462084c254825d1bc1) (q (ReplayFast.packedGroup 6 0x6664b73812d0c2e10cc4be95c5040607d4bff8f7129721a7417c882f1ed63da66e78d8b1b76371c6b48501144920be34e82f91ede14e47868f73302220bc9568f689ee70e541b585c119453dc6b15867e9edf107c34e86bd05f23dc4a1e99570e42224c44888331edd3dc66a9846b1a353dbe7b78cc106d667746744f6f9ede341469699dd1a453dbea028631332a167461785c118493dae29c8395194d3da69d582d29e1b0e5464e4ee39dc63c327b3c1d103793d9637e8f989e93063c2964f419db23d0276bced71e913ce679c92929e9349448af857d24ad3d06928858722bd3c36786857f1e813c368c0857b23113b8e2bb8f0c9daf3b8c76b4ed98b0a3b627a1c27f005d3d062c3928e9e7316142c091869e1b16142c091829deb038c84b4ee5a6b6598a771c5750af2457276cc58122b93b5e8b0858324a53b1e5698011157d3abe2bf858524dd3a8e56b80111585256e063902712b63aba749cc3327c633b2625cc9b0022312a744c6e929493a1e22180c69cef031c1e680c30bad399644887c7112650141048e5ba552639c1994e59ac464b14aab4e53993614e466649b393662fac29a8bf29c6f18dc71b4e41883619fa71bc2710ea938c66d199d11b4d38be063840907fa3d02113c145044e0d62715d3bf2f4d38561b6838104e22a02709cad3073e2aaa6fecb0d0aa22bd2388ccc91822179c63847098e221c243874df18a6a378a6f5d5cf0cfd293e527862f142622126f1d35b0e1e21f440c92ad10d137869628f2e9bbb18bc31d4dc98aa62c326d8cae508d62bd26d6cce5073e30aa6afcf43145d0b4616892c89a6b11942308fcc8e6b1b9439a4bab97560e8454e43e787fe0f9a690ce2d2e2934561dd83fd07d1342e3fb83e899e763147204ce1956e15645624cdb8d7e4d0a52fc0ed14bd28f63268a3c85ab1b4416a45dd82b61772649c6fb31192d961868b6497570e6c81240cd81ce03325b5c62d1dc9236e1fe88da96bf0dd47094807839e201a56fc6e72ac129ee0ad8e14923f073c48f419f8ace067a533c6512a0d24ce0248932870b1b041c248ef81d223ba52ac6e91cb528ee3748e528a6f14dc1b54a398dda5c52513c04b008a400241cd6c914291f56a8987d50af220e2337c04b0cdd28560eb84e103b91f4e84687d3247927ce35f99ec93bb1e64ac849c581263ce242bc33d067642da41cc57723211f562c291908fa70ca48e647c181da38023c5c40d0bb51cde029802f091e0f0c26147318b923e94222927c840329541008ceb0736324a100ca55186106e610081b88c2b004463745c9888e110c7d142d98c12184416c45c381e203cc8a34525a41219b492e444f82c2055486543f387320e4c6524387a0de4194192904886c300d4a1141c78c4e18b431d41b99a423462059c66b000602cc22781b907e6030c1b083b2816706e40e380b30956170a0dcc44f035e02ce22780b3000606e4292973d28ca53d41fb980e8167172405941e188364b42059c1e10a4a19ac00181b90e6217941c380b28b9307843e945c38cd6000c0dc87310bca0e1c41c4525889e06e400187350d3a1aac0d994d683c3113c00181b903c25194b6481de83c307840d2844e89cf039c0798fe683c3000c0dc844f03c25194b64444f87e6151c00183f30372573c39b43f3a042071e00181b92e7a51940f381c707ee62ac0ef807f0c29071e00181b92e7a51940ed81dd02da052c01182df01b106e60dc81c703520fcc0dc81c70356113a1f9c1b9038e06a42e141c7838e19ac29241c7837217240d681c686c3098cbb4953923fd071e1f98003038e4f0427384172b960d8494d858523250fce81081c78372000c0e383f309ce105c286817707650fce00181b92e3a071c2e497250faa1f043c5873307665da419a836307e633cc4f9908e8fab4c6c20b87d48b9306e42e481d305be51ba2e4c66b0a4a170c2a385c308a6105c286817707b6000c0dc88572e4a4f0467085c890af572c0d387e3882e114a2e4c7e30b9227142c288568fc749dc87c908f0fc648fa30ad76922cd170e81099ef0cd6000c0dc81c72e3a0b7c38085c3093a12a41d983b52ed254e4aa386e7060e3efc02045c38ace06e40e3866b00064f04aee85c3000613f49e086148b8746348c985c31f0e111c8c649c59f4e4634879908b20b657a24e1c0e301d23d8a4d9c5390a6630523d9d2132186475c841905e83731ecc95281b90ad9113e2578452859b0e5429a8b6283731ecc2a3971d000606e4257983908a6551c0d79769076506e62a387011bae139c20b95cb0a1a06e40b681770896113c0eb96c9059a0eda273d83909cd262e32282b492cb0d0c1a0922e926b437c85e833b219d226612291e890b30e5c1b547b380061ecc25584a9093a14fcb8e856d0e02079c0db83b302ee0de4a9c95472d92184cada81d68fab0ed41d980fd1c2d1ece810971d0faa06ec0b881bd00061c041d983792a72551cb6486130f651f5600181751d3e557499645c38b76170c29a87d4909b27142998a26908b14cc5d146158b0a1852420d53921411ece59381d689cf1f04399400d801a2ba429a8ade85bb0b743d984e7241d20e6971914a821f043c254849d094e115435d410f9bae043a04dc09b0189200e30381b508a91f562e28d0a8e5f5804aa2814a8cdf011c87246158cd64bc423b847319ea) (ReplayFast.packedGroup 6 0x123c25f512581fe0c1a890cac10a022ae288fcbcf0a022f1a88ed11d0daa1b6c597511d95821b3c5625055a0aa0d7288ac3592d0a08da888c68304ce633c9e08ecd1f1d442e885914ea04b409488c510b868244d24b2d1f312ca437a7f4d25b0b024952766c085010e0de216ececd05b928de1ba86e7146d3e3e2f586829f1b3fa49364435886a34c2738c40d081639c20bcc50b02f13dd67c78f8d1eea4542883c477037144062b697b10ae143feb8e9768946f28dc1b149d395562c7c4e98ad2a1fb2a1454c8a8300222a5287cc2af328a0ad2879c149029a00a408d963ea1e311dcb8750e595d62b9c5638011156943861b4960e833b171c0ce802ea1973284695839f17dd322636a8c88a0ef0d0c8ef50618ab2154c6a35051978a2f5a44ccda50aa2359a27bc253113112ee27b81fb09750936129824d234d400e01c8037238d112e2d69a3a886f112c21b4857a006215c86541e98a1607a281ccc3320ee2f8a271c6cf0db6138a80dd01b20a20d0c830502b891613da80bc0350eb532263688c889c471bb445d469f9012130434f97268bef56242bd85f694f729ec711449589e6014c24a44e38dae321226dc4e309b5400623084652001388e711902b02b2405a2eec5dd239240e27c7c1631f1d34863748d20a1af1bb486b5039a2a205740b090389f7b011c0228fbca1af0514abc93369fb301240228fd8a133447c84c50cd87562852822d1a9208a0c948304fcb8b8a172c60c4f4d9f96456416291329267039449946459e9a0b0e32282c29b5334342358d44972345c45c89169226a168c6d442a1841218cc150472b8e563232819c56b20654306a5e90c0a193432467784771a7143262399562a18f09c437e98649f7714047dd4e658d9239922fbc58722c116be98b85af10de17dca0d50c58b7a0f84a57836aa12f10949404e2b86d6425ccdd436d873e38ac1b6420b88d6082a85fcce9177e0e3c6178c912332370a85ec4830a9e267a85bc6c31f7542d637c865b04da4da2497c92f0b1120361ff880c925f20cc49750b186160d9a264c5c5099142be2c686571db541fe36c907ea15b1b8450650a98d7e64ea852c637258541fe36d907ea1471afc3638dcea13710942118c96853f18b4172826d053d425eae38c368b7716ecc215095a7b63a4a6cec1df1b3a0772849c6bf0de1420e0b59602a0bb0e7c82e507f8d9e31aa83ec6cf0db232fa30ac6151b1d41e6162952aa0ef2f440088c2ea0e7670c6b2506f9b964cd4aaf50678d9e62ca5e2cc0317fe00445e24239861a08e2832d9bf1ab141761ce8bcc949f340c0088c488f47284c3d1482d8b16293a415c30b105513269b9882d16d50cdec3a83370991416e0e8836294cf1f7c3328a66a0b30e2c35293a2a0ab60c41b1504d8b965502266d25521b2133492f4ffb8d523fea824c65f0bc25f02823d4210e1a18dc31d4e9b8b8a3a6a6f0c6c72365114681784508e9b05c43a64861873e37844305043845257ea81fcf2f206f4b147be4fdf9fbe4892819cb9d24bd40be30786170cf50d1e29e834699bf14f466f502d8dce0ec41ad8257146d40ae53d8e23207140a658883951599115606383cd08a93db601a80331ed93fee35086b70d6a3fea813c8bb047540368108db09f933f2480650258b0e43fa80fc27d2d413f2694a8fc8a01b4a548c34ff381d6093c3b248f9811e024c7b1476585321d9447c4fefabea0e3414685d49bd718f46f54fe98b0249c27eec41921713f4e9048ff1057e479a15ec2bd04865a8a7e7c2fb2f7d3f3612a97c09f9315ec8c84fc7938a5994ac042a381fa0a8c77743c5878a0e4c1cc8ad69f7f15ac0ee4fb9891e53940174fb38d82172c326990f283e224c1b288472c3e0eba7d7c82f075d3e9e87183ae9f4b0ebc33b83b29f471b1c1868754810302047714f99854e4ec27c7c15902ca42627c6c16102aa43227c2c0f12bd93c3635386b306b93b3676685850b023f3c15f913896eb2dd44224e53ad5607925bacf0d0726394c2998ca4908b2dd44228f1c810302042b54f818d5612ea7bec39f25dd09a63228269270a1164141827f24913dbe180863f10aa0ad47a6827f041d3b3676691450b02450a040cf6f0102337e66f96e681033ce404087429d8f3b1c5954f7187322da2709ce1316553da67b885811ed13946728918b0b024612763cec7071d032e07180ca9ef741dc54e4f7582ae428a7b9c1a90979020670280809bbb18dc6ee4f719ed216148b54bfb8e424eac32c865b17f520be1bb8375011110d66528d2d0022314a040c081085f260c2174081810220bc1828f6f2dce06f421a80c4810320bc7b796e7037606f43078617086a10cc09680c50cfe00bc04092f9075e020403e99f72e553dbe0c785731dc53daecea839507322a127b4d2690b0e45b2786c539072a0e645ae4ed98d9e58243794ea38d821bca4becea3165920be1808ee31e1a20bc2b9818f33325b9c0de812d086a25f4ae280bf03ea5ffc06c8ed9240e457c928910b23ca3fbc0b180ef2c2d3c364c18572905f0c04771854d0c7e64144178573031e6664b7381bd025a185c21a843312fa571405f820303ea5ffc7b880d929721a7417c8f0d1ed23dac1ca8cd89e1b1a7417c86bd0c2e3dbc7b58f0d28c221f495682dd08d64eac5fd4f6b8a8a645a417c54d060218fcc828573031e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cec07587648177001406383cd0b26165c05d807100a2014c6e2810f1d225f7c74c8a2f2d6e08346418a4d0a7239dc4d7410f8176013c2268dc500a60144021804d00e2001406383cd0b2e043c1248583025610e42eb8e771c1e08346af82972636375cb24895b035238ec9d490cd12810a5e6e2805300a2031c2c98eb11d921664517412b849202ec0878e870255092605d8249052e131c98d410f81763714002810f1ea50a5e6e280531c5e013c22680510086001406380391c8e3b2c79d8f5302aa091c1dd85a31a161d3a05dc005018e0f3405d99f314e604b4126c0051bad02ee12682970b7a184c30580bb1d0e042433f96d50b0a44ea05dc5970b2a00141268dd7025a00bc73f80c70c161a8405d871d1d0621142c28e7b08860fca14bc0a3000a375c0b8824d018e187430585930b2e16542c28e99343a68bc20d9a31217210142218e8d2e5608fc1308e6b1cea399c0248e7f025a00bc14b8ddb347a0acc8a0837116f50a5e002860b0d4202ec38e8df51e39093606380050146375c0b8824d1ea610241e6860b0b2e1654350812d005e022c7a796ad1e760eec79e8def092e02ec38e8f0b1d06382c108846332363742126c0051d2203c406380390b2668742f29a2f083668c476f866b2e5642e411f82611de23b2c0b08049227a0bc4a3c9a3305765b2415f4249913e37140298051009e00142c98f531d963cec21889fc8257164c4de89af0b8226aa087c04d00a6001406383cd0c0e371470684431a6e2672084c5930372345c33e8d1e816f202c1e840a38d5e00147fd40159eaa00160028015036201c430e860b0b2e02dc0d983ad07560ad41068e1c802b15243058613000a371400a85470956028c084867f07520922084c7430006279405ec46b136902de00280a380a2371403883f500a6357a00ac0051b8a01c406383cd0c26182c2cb96a9002a19fc40481b50356200c18083a9041a04aa00ac0052d5237140298e2f00da0144021804d009e01c400a9341016e0ea418388ef04920a440da80a2816f013c3408dc500a638bc22680510086031c01c8ebb27422c5200ac89f1b8a014c0278593140628d4522867d0211001600281b1002a001425596c6800b001405b810f049a0eb405e424d800a02dc06383cd0d6a1a84d0e8cba800b152405b861d0c16043c15a824d348600141558296849b1874305810f056a02dc2cb99e7049a0eac6fb82ab9d063882126c593346a1792087c1b3016f043c124810f049a0ea405b80bc849b043c2cb95751c3a165caba83a91c65043e12686130c1619fc08780150d52184c39c85490e8509361d785932fd62022087c0151eb615fc74e40bdadaa0aaa00ac015017a06c41d38248817b0054b6a80c7079a00540878249100606ac0da80bd095604ae89d812b1e2a093424c412b8256394c7834249adaa387210dc0233091043e00a80bd021e06d44d4410f87525b5471940bd8b266874b7296a8816f687440440158a9202f40d880bd095614c405e81b51d0606ac00a80c7079a200c1d7860b0c2619fc30e82b52d7a043c00284550436377c12480b702c6397c7348f1e8493164c0248905122623fc4eb890a802b0ebc2c9860b0c3a06d415a859733ce06ac30d972b082a115c12480b70d0238d400a80ab03aa0f12124c59733ce0d7c73782491ccd0d7e89f82490b0e3b7205bd13d2272031c01c875727c25b447839a4f016d043e30e860b0562031c1e69142817b152440486130c3a182c2c98597017a06cc15a810f042219fcbf58e1c821f187430581b3056a164c2f29a43226e0eac70e40bd817a182c3098de70cfd02f61d796bd10120ed46f3861d0c160ac405e81b7000a11546ef863b0a4605ec3a1854d0d521adc357810f00062eec5bc94e7173d02f630e860b05622024b5683b5075e115c3a18de71c5e031c01c83cd0b263a3405e84e12bde151c00182df1d76564c062808b1bf20d7c7378dfb172137e670d8e252d3237e205ec1ad017a564c0eb900c9bcf20242c9841b2b325cac1308e1c93535af41d482aa893344ec06383cd348238d46f389a90931115622a80c7079a164cd208de71e2a06e468b484d909a14d429c89a485db0e5c1764e2183ce0f126fbce211d520ca47754b8f971e0e4cb4942bf9dbe3b2c15f8e0a8147427c0514de7818e3aa42cc8f1491df23bc12982471d7923be77b82451d9d12660638f151bce395c20488ee817b02f40d684989abf031c1e685931e6e357a155c2ab018e3c647af8df7210a3ae2719cf191c660cac75c4ddf852a0a646ef509f81e238ec84f51378c3a182c15980c7079a44da84fd09f018d394e07896f1227e023c14d8e52a287399cd258df50c7544ee155913b018d44fe2c38eb0852f031c6f38ea9052e3c5289cc0f11cde03ac6ed414d89da053205bc0b7018d3c1eb7a8dda9d1b03c40798e6e9c6b39ec0b18f068d031a0471a412ba27204ac746513d880a031a7a7cf4f0afe3a4289dce671cf6376c8428e98a12b4f6484a93eca27305940b18e749c6b3a340ac8e34a06b093c81a513195ee44c455b49fd8b4627f27e7c1d31f9d44de79b99fd0c7538ee71d8e7502ae38d271dc15502c238ea6fdd6991bf52036231880ca26b161c9364935926a0cf483b51319592004457d512f84a609141259196a25b0e3c2808b00a24f2afc96b8ad2891f) (ReplayFast.packedGroup 6 0x5d8c7f340d799de417c1f89105241a041c909837d01ae07240e58fe709ce487c04984651e06560206bc0d7076248340b48147005233bc82f969f0656469206bc3f1220a4834909837d076233bc82f937706a2079c0f7832b234a035c8eb92131fce0b5c1628a9c81af5a7c01280d687e30fc4bf7920287e30fc47f38169038606947cb81a7243a5e143b193e7011a03b4992835125c25c848eb42af855e095480f4cef876204540b481e71dce068c8828cef243606c490e8a59069e15d490f978b242e06bc7cb808f2606129490a83bb2509341e1a783530d0134160f183b49a07068c82f4d01ab625e1267fc4472b4202c267ece09218533be52c981506a60d3c25884dd0b4533761338a6491b7403c46d8ffe924b24947e04cbb8d9e5452140d683050132662c390869913161c91a4c8387ba114a140c2810186565a624c547193e09a2004d3e70f4e00240644bed86fa3a525f4c10d068604ca5d7c2c1305502a605481a0975b1aec0de4b91825e05e25bdcfe106823f0a5b9c501071d0be617c9756964f2c9c1cc839516c52c9e666839317452b7637b90a491130e641e3429d8c6e26bc444829c93c3013ca2045f58dba17d2289c6550b1a109437e863704e200ec863963110fa144c4f04a4fb2a2372a4ddd4d90c7526863258e9a91ff07e411888ff0e3e155c4d086cb2fda15249e293a316f218243088d1704124cfc6508e5907262b9486581e7136f003c8db85852245268647f85010aae1b649ca88911066592cbf693c50c761844361933f0de232742de81b91cb2571c5f648ff8db226ec4db86cb2fda152438e93a316f618441c78d190aae4cfc9ca9323194508c60fc86d90df208c447f89bb136e26f436597ed27462dec68c8557071e4e544489323215a328c2418e4891ff23fccb8801119424f14308982515c923fe28086d90aae4e544488833216d08c662886cb274631342ab85012c96313a0fcc1f933de2b7468381f91a0608c46248a4f19320634959905916e63404bfb8cfe8463341c0fc938d193233bc47f839f17d208c44d048ff9a0e33bc2ac81f911fe26862398d0091ff1d04c95856b24e907e60fc8d0108e633ba0fccadd03f2326447f8d07149e34141ca830d03ce1b1c4d08d030d9e4adc5f4866305f62c9c44787512c0e4b2c387862516e614c447295332a6202041ba83771c8203d2593c67519dd23fe6828add03ce2e440fc8c992c0e220c41988ff319e432247fcc49164e2fa468188ff1a025fe467f48ff8e7e23fa5c8c6290c6e34045b9873f31ed2c9e03a839b130a18a429a8d012afa33f20fccadd1a0a1b1c0c69823271a4acc1c693910d5a31245b9861917d218dc1cc8b151a0e067c39c8cfd19de15340fc4b1587421b6cc5c4aa98aa6430241dd7dd23fa672a400c48b0b4517d61f1858d0dfa120c2128863107658c440090790be929ce4108753102e5abc2c48f852739292e6d48a2f88ee11cc67849fd8d8e4b2c1cc9564935f18dc38649ab8db21f642ae8483259926a6965940120990a0e952819319ba0a0c7a1499d82b256aa4adc6bf2cad2536ba3924e9283008c06b49139f36443486a8f8922c1242e7bd8ffd15b1242631a862f1a2d2416352835a91ff4f3417d911091df18d43178d0891c30e7c5fb489f8daa5532315c62b0c722ef243cc6310c7218ea420cc5f1ab208645ff480b8916624a30ac6151989136e2af8af8800b001426d4809800a420a151c0050545200e00299788ecb0014ba7474f800a580a397c0050e5d1cee00291b48d77001477746b7800a253235ac00512111abe00295b48d53001452546a1800a2382340c0051c2119f60028b2683d700140f5467b800a619a311c00525d902a600280a88c3b00149c7461b800a4baa252c0050949184e00294588c170014b974607800a56ca302c0052a8917f600293108baf001431145a3800a1aea2ccc6370c6a2dfa24ac27728c5050e0a184948b2f59b462f459587760fa22c9c64d0ca636fa29bc6110c3219ea219c027005a10cc43c4499b0de649a24bc27704da2a1222cc6530b82594a0ced6830339115e582855d1621115655d83a115491136627843780223282218cda118e20044664440599ce4d7465743378d7e64ec44188330dee192c2e2833713ad0fce36883f287eb2aa41cf836a87e7192cc89436dab8e0daa1afc537184d0bc637496211c5a58d215fcb2f06d22b12159cad5073a2b02155c6cf0de50a5e367958e83d304fc0f4424d872a3e8a124c65b06d9084629a8ee482130c2c084412b8d9e322204fc09f086d043e0198d9a818f031cc5a410987422eb2007c00f175d031e2fe8f4481774f0442040a38ab6482a00ac5390c090016350860b0c36031c1e680050176028c6eb8015034606bc38e93a908b22132051c109014602ec309860b2f3219ea084c0051d5a001473f80a3002a02ec06383cd0b2e181c6eb81af2dda3a0c7438f1d04220fcc22a40a3802a3a1c00280c7079a186c30580a30176375c0d784591d061a8438e96ed1cfe68c41309a1d002a3c741f99a36802b02ec00280a302563d4c084866b002a09340d181af021e3982084c00502563d4c05d80c7079a186c305824d035e11646f78445021104ae05d80050b261794d0e841b0cd63b7cb958dd71de2068c0d78f0b1cc23fcc6f7410f875a00146f78f0b1dbe)) (q (ReplayFast.packedGroup 6 0x1cfc0dc45c9918a11aca3488b68ab715440dc8053009a156ca7790068ab703140dc855b009a014c02784fd09e6282c29a8cfd0a8e11ac0fc455b80a601342ad94ef0b02401a2adc053009a33f4029804d29de401c280854705b711ac4de41b9818a013402782db037210942e4889d0ab624949a38c3d111e14c49ac80552ce205ec0f381d8924b01340298924913b03140dc85c905b6014c026889d124b14d467e846b0a8e272a44ec0c50372172416d889d26be014c02681f90a6a151c67e489d8372031416d889d13c20134029804f0abe2494037807309562e0c7d8489d809a014c06282db0372172429a8cfc8b93014c02782db14fe172450597150d5a1bb4538896700222654c1188de8b9329fc2af8425268e30f4241888f0a624d6402a852102f659e20dcc0c50b920b6c029804f2e2a06e435686ed144628b44aa801108d625ec4d298230a8e01522e4c0c505b6014c02685c919fa0b6c0dc8b9d0b020134029806f00e6143480345c98372151c23589a48977150402a42db80a622744f789f70086007400d801f009e1d0c33581b913aa14d416d8553139e34844f0971513d6277c27e86cd0d7e4eaca618891267624ba16dc535250e27aa0dcc53f2e76063c02a40c58e821cf406289f70372014c4f589e5009e01c403989d90bde172c87a964b11924a2426790f08373154c2ab89d5139e0b6c45f40c5942201b4029805100360084026807100e615642a496492fda4f1425d8cfd018a17bc30485c91bb616dc0dc89b4942301c40398a7714d228442f78a3f0b96376e029804d2512118c8084a1180de01b403880730aaa15445088a2d05b65ce24e3ca03138e28726ebc6271f65374632c90969b8b014c0288da98cbe5f626cdd8cf0cc236f4026807105f6520a00bc5c500a2013c10c9845002e42ea48ac3951229357e2a893a69a0b1b7c7f14cfda002402a5f4cb0d161e172c5844b7b9a5a361ca358da294db48942bf914c938751ac37d842304da4caa4dfc18d1af5256e5398886928b26fc38748f98dc2236e29a90bc916318bc2e0895a913733941c98bba90d3581ca4890b68f67198430d446f8a6a10944288819104e207441988130ab6120c35f86d30a024c5c26b85890dea03c4237815531e917d613b85f48a5b0c3c36d903e89cf030ca4244d981d2038c7cd96dd1fe112eeb2483de896f1524a534447a26a45ca21bccdf33de15c21f8d22d23860c9492243b9886e34aa153c48b09750a6e40f889310d10a662a38fb883e30464a7141378d3a3e02087cff505363f5408781af0771043e14d8fd500a640140288fe1009e3f0c00f80712d1e3d8c01983b9034606c47e2900f11f204340878fff07fa0eec22483d10fda1fac3a2876703e202d4adf8fd6821f013c7e1829b1faa0ee40d18fc51ec604dc7f58053200a01447f0968f054e12bc8048159074e035c14c810e87733ed419583f085370fc414d8fff06563ed425a84af201e160c804429b80a23f841208037009e3f0c0aa8053200a5a3c1fe83b91ec6270c14d92a30eae0cac22493e11f6a403cb6c81ab1f890ee61958fb5035201bc036807100e60ee484481e31f8a3fe4c9992b506fa22c21dcc04f1f8a014c80283bb07fa3f0c0aa80511fc210e41e887ed0f0a2fa47fc42a787fa10047ff84af201104de1b2801f00e25a2c7eb820d026e0a9c7fa83271f6a06bc1dc4137826e3ed41938ff4826f111c028804f16f63f0c0ab84b71faa068c7fa8fc511f2043409b87870f262fb47fc44b7888e01440278b7b1f86270c09c4447888e12dc3bf804f1f861364add8fb489b3013c7e18053200a133c80480511fc209140ab968f095e12ac7ff88db0fde297c4738f63035e3f5225bc053200a0ffc028804f16f6226c7e18fe1048a055cb47931308ea254a223c04f00a20d941ac43f1a1023f5a0f7c40b02ca1d620c2c1bd096e06da06bcd052296035c8618185243605641f8844720be136490f852d243a07bc88281a51c9a3e5c6808fe683df34148a580d72186061490d815907e2111c82f81270ef21e4427384c709b2487c681856d0a1e060c4e2808b03dd14b6682914b03663e5c0d39105011e035c86181852436139c26384d9243e111c82f83f102b2340c2b6850f03065e3c09344e7888e417c682914b030a486c06b899d21851366223905f030a486c682914b01ae33f2223cd05229606c490e81850b02486a0c2c185243a34148a581b120be483422383272405111e0c2921d1a0a452c06b90c3034e06cc882920d1f2e023c253921525c25d74acf8bec830b48342738d05229605d406b90c307e2111c7cb80fb034a06bc882905f25c20df40a981270f661de45368791082e104c0c29215242e14cc4a244478aee487c2238d5f09be13647f38f912b4513662bb921f09b214c4682914b1a0603dca26956928de50c429685709abf111c682914b0aee487c2738d031abe55a4bb1857305120094baf4d5f9a063f9cad18f910ae604869e0812089cf480c90684e71a0a452c1f8920301ae430c0ab8d03035e068c7cb9105011e357c2888533243e522426381350f0e4f8407680b09abf34148a581af1f2e068c882808f07e2060c3cb84af0ed25d7490a4d37a1ce22ba685d5ff2b0116ae2d595d29a07079c1da4cef82aa560a273c32720bd0fc606b90c3021a0414681910483df) (q (ReplayFast.packedGroup 6 0x64cc0bd805512a6439c1b289eb0d86507c2de85c50b72277a02ac39d10ce437c8b9827b02aa032a01ec053009a25fc45f81e7305100c6021801700a236f4018803d00aa5194b9e89df1252254c10c91f280ab279401880550166014c02788bf139e079c89a949880ab15a445f403d802e010c0188053009a0b6c0874031806200f40dc88d2807b00f40188dbd00a2013403880730bda06e446580bd11ad00f601880a3014a3c9c30e40319b7a014c026807100e602dc02a85ed006224fc49c85c5021e4a342318928806301c46de807300aa17b401e86bf009a0314018810f058a0372062cdbd003e013c52289890cae0e6c4af88d321ce5e4451b973d24f22874184854d140627941ca85f480ab235c01e8dbd0f1a29244f58055140d00f601e99ef13dd00c66de80310b8a277a018c051009a00c205ec5c5006100f601e99ef14e100f605e803d2fda298a01ecdbd018a01c403985ed00790316bf68a4c817b01c46de80730bda02dc0368307017a00f449c890105ca035a05ecd0311a500f6029804d0b8a00f408740b79b7a014c03880731e4e4b3c34e86e50bda67d405b8a63149a27bc50580c514e102de0388dbd00e64b3c2f680a50cd21c0479385d704fa1b94029804d00a20b5c17180b7017a26241b5898d12f203162e2945a817b013402882d7014a19a43808f270bae09f496786e50d9a0b8ca9c8dbd017a292450388d700ab209c02a8a22817b03141ca8655017903164ac80dd06860b7205ec6bf1d36257c483830f11a6144c4138a1c816f27944ef89eb12ee23d432583971d35010e00b80c5008602dc41e86e7017a366c4a98929073625da05bc9f7016e22dc49440b7873e22fc0dc89768087005c062866b00a6499c1ff804d021e039c02891f3009e437c021802100e642048e28037048202dc93283df08722034453815920f612bc93640b780a247cc120805324ce0ffc026810f01ce013c86f83bb041a41ec0da80b708fd06d6221844524e206d47d0420d87fe039c45340c5802e0374026810f00a60b6c162820d116e03144a342dd809a043c029804f05b9083600b820c85bb118c874420d81ba0134087805305b60b144bf854d041a22dc49688ab104e079c0dc893131ee64cc4908425090623a40bd8521104620849df888712450836bd880dd009a043c02982db058a22dc106882703ce06e4c7b873d12964d8c47442db88c6499a106d7b100a601344bf91010976166a06ec04d021e014c028846323e9031600b92c0814706e4455405587c61b7402185350f1e649c051881f1042140c27f883f110e21cca66847308ea091c45085de802f156c062801700aa0e3c06e820d144627ac31486c71466281c2b488d6841b159c46b40dd8ab601543838742817b06e445f4055802e156c39f8a7713d602f451182db0a82209c02a40bd8a6a4d849af8de30c6e26f44869935072a263200bc55b0e0e0314037806d0086007400d801f004201c403980dd0e8636f474280170ace15a40f380bd1142349c50e846f140502f603780730a1a02f429885351ca2171450b40bd817a11cc4e740bd8a0211cc80989de802f007400d801f0042005c10680bd1a4d083699780178a8e08342b684c70e0e1d0c6de801709fa000c52289c70da214d44588a34802f01bc036807100e61c1c3a18e8511a636f416e8473002d0b7672885c51195083603780730e0e1d0c2b1850d29c21504b02806d00e23a146de8051009a083416b83ad1ca23d0416e85c511a50b7642c8900841b01bc03987070e86158c28694e10a82581403680711d0a36f400f8307041a13e416e83ab002e11cc5228a35224e17041f844f980e201b4183806f00e61d0c7428dbd009e42841d582dd80a2013416e8e511f9624fa06ec55b018a1cfc38e80dd0b92015206ec71d116e1cfc35f87070a9a014c028804d009e079c0eb817b031e06342b5852d21ce037427c88cf07520c244b9854730da24546ee87550c0209dcbca894a8a5b1afc029801f1d1204ac426852d0a6a1d02426c05300a201344cc894b12d6294c4fb839b1fb6118c8f6474192f6255494189308a5b4ae4a8a874112f614b44aa471d916e1cfc026804f0e3a079c0eb818d109922de028804d25d1213635f87070a9a013402781e703ae05ec0c7884d118a22dc4cc8cbb12f5231635f89cb1976269245bc707009e01340f381d7031e21340bd86bf0a9a18d4a2f887d10321d0444ec27704991d064a5934d12611c7639f9a0f00a917262a085708ab703142ad871d0b921d0446f81b983ce06e22e4c5c914c51d064ca873f0a9a29fc00889671b8a24ec52689472756223c3ed8740904f079c0c799328e8309dc1cf946302f6227446f471d8e821c7239eca2d12f60e7c498471dac920314997873d0a9a59244da854914d2007400d801f0042015451a858b0d96536438e89070c22609469389890cb2293a2adc55b071e11cc4f545c988e627ba2adc74114e112ee2b284ba83730634c9940c58ab6031445f40179b7a277c037806d00a20134038807307560eb439f90e705ae27ac74289e512a624a435f8016818b156c06289ef037251d44e785c9104e40544ea482780a6013c29a889d02f65abc40c88273052078c0d390ef0b112276026804f26391726026804f0a9e27540c7931c8ab706e42ad85c9113a11cc80a8a1c913b) (ReplayFast.packedGroup 6 0x68c1a7835106a6395475f821f0f524f846e981b1035e3c246f2808f2e66129477e405d82a238f40a98e1f00be017402b85910b1e06c40d181af1e1239546f2810d011e1d143b19733095e3bf2214c08f084f06bc6f24361834639520a8c33500be01942c8858d02a2070c0e48e551df2380c04983611d7e087c3ba972086c3374c1a8835506ae109a0a8c33500ba015c03285910b1e16341b08e0302a2040c08c81151caa387c049815d0e8e3ba43d48351043e3afa0a8c33500ce01940a88dd30b22163c2c6965f2bee4c0c2638f0107d21fec3d6821f08510d86033806502a2374c2c7858d01ee2504b2f95f72606131c78083e90ff61eb41b084299d7e0d441aa84279dd21a040ae8e1e86c316442c6821d043e0aec19a80d500464fba19fc4f90fc21472176c08f01da33fa0cec19b03390a9e1048a98828f189c38988830f8e22143da9405061a08241388a1914120bb482699c7066617342e781468527109c214874483d71d2cb6f4147867e0d82050c141057101a603493c50a92184499f874080d365c405085e52c921b2c320938303d6122c27180692fda08d41538a4b0aa60a4c4ae964b1192224c27e83cd107e211ca1a847708e633d40a3873d17cd0a4e3608c230ca617049d58ed91126224441f883310ba169c37883e109fa12dc149947d27221ab498c4293a80a162c5f78bcd168218c4cba833b1db60a4c92244b78b1647c45aa8c4f0c66108c85a42a7846a5fb40f580a132e218ec1538d8d08e63502153d64932e2190437c93830aa60a9c6118d170b1a194c9d584230a6618e44498849250209ac18cc17b071908d6cb8964925e101b62398d4680d35924cb892f10c8207ac03680a100d208d4153c64109c61934390889110665924153847732c23132153d649220d08d62a98b0880d34e0c47b81eb00da190403486cb11920f3425b4147a722068c6eb406d81421904cb8806d1b924e0c611838f0d82170432991ab1db101b6cb88b1680d301a43568fe5257501a60f586ff0d96122c9c185a3063601a42b88a2880d359240fd86ff0d96122c2d183190a1614240f580a1028e4e4403680690956068c95583af2d120b620a3c48b0d961bfcbf6923109be59240fd85a306360c640f59971014217943209383028e23dc11a84ab1af606a439892f5248647049319273210a3e7a11ac0270d96152439b41478dfe1b2c24585a306320c6c8fd802e81431db405086ff0d96122c37485a306360c64302964927025fb49e28549075a183c3088e291af6609452c8195054e00bc71684af0795028637f86cb0eda122c37485a306360c64302964932e24f142a486090c22609411a80a1010a14240a382a6846b4f14304876d0dd21b2c24586ff0a92168c18d83190c0a08d452a81951af508d6143904281431ba42f7950d0b6608d471680a127211db636586050a921d066bd9383137e2bf436594d90c8265c40bd801b20fe1d0455e8abf15824484b2547418eda4e543a0888f084614cccb9476d871e2c5c5808b0d0b161b048584741961e2a34bfb8b088c0b4cfc37580710c091cf62e2937316d62d2a38ec5c10b8a334a2f6c46b1961177e38e8bdb0bda177c5f2471d8bda2f942fa8bd917c2140436999ef17c62f7429a854f0906662c4d88887061629ca2f6cbe10d8617d45ec85010aae17b45ed966317c665c438e8bde8bdb1cf42f68bde8e7b17d45ec855717c2140438ed64b17b917b6c9585ed17c51c2629a87088beb17d45f185490bea2f8cc82871c8beb17d438ecbdf08e62f5a2fac5f517ca187637297888beb2f742f68bdb0c5e4d845eb45ed8bea223c3a88be129f22f5496585ed166917d65f0867517ad17b61418cd08bbf405454e45d5a06e13e22e4c69d2f35146e348851a8b8f3abc8b742b7a5fa3bfc15b403d807a45442bd915484eb025413b8275328516e66c08da10a9e36122d7c53100e5166e0c788708ab71cfcb37452d872e09c414e452b8aae4c5cabb93aa8a43567415742298cbe178c114950c89ff1b0c367991e89f3196ccd844bb872621821c0c30f0701126e29a86bf0b5d005e00b8ea48533005c14c448f802e3bb223fc01718910a0e00b828288eb005c6794433802e10ca0cec017033911be00b848e8887005c7f743f1802e3ee2040c01701010f8e00b882e860f005c7d74269802e09a216ec017303d0b6e00b85c6851f005c14742b9802e175213dc0170f3d090600b8e4e841b005c48141b9802e5daa0dac017129d05be00b876c821f005c72e40dd802e3912065c0171c85031600b887e817b005c24d40b7802e389a052c0170a55028e00b8e168113005c15c4073802e3812038c0171bb101be00b935680db005c6cb4055802e327a029c0171915014600b8bb8809f005c0b7402f802e00ba026c0170111010e0218fb72215010e84c909c807b15fc64440318afe161c93540219d5e45b200fd0ed0b0e42aa00ed6af0a3e108c0fc401bac9223fa00bc043002e007400d801f0042234c0288d26802f013c00b8031007a1534026810f00de01b4029807100e6037416e80512e720b6c1628343115622bc69b92a111ae0d9446586c30b8a507a028c01705ba0374026810f00a6079c8bf80f102aa07943cc93e70f0a0b6c1a195d92e41013e00b8031007a1534026810f00a6014402789f7117e19340dc81e712ee)))) (q (q (ReplayFast.packedGroup 6 0x538c029806f1e25014e000805f2ad6131c0b48a591c3e00d40298ed501e6163c2c6858b04a2103433680630bb23c14421857b0fee3c3c1f4814d1e0101be0148e1f33d23ba419496b11d4d00060008f0500de3c3c0e5821e80df00042bd8f04800301e472a800100dd01e60298ed500be163cb92811907ee073c787968d1df2131c7018f0105825dfc3bb8078800300d40668e79082e05b40298ed501e6017407c80010126023c7018de501ea08fc9d083ff11e23c0207cc0cd1cf203e470181d50afe3c3a07cc0531daa01745d78ef8819b014c76a805f0b22163c2c680650396072472a8ef91e1e380c1f382c1008a024c78080cd2d1a1dbc08181150e8e00d470f40b5894e3c22037c4af1c3d014e0298e7900de161c7824099a9623c02037c0531cf207c4774805f00ba16442c7816d082e02647898265063a01bc70180fd008a3794019808d016a052c21f810303d6387a05ac58f098e13842728f0f1e024a443bb977e813305b4078805f00ba16442c78253081a0264753825d009a465407e8e031bca011401995eb011a018c3a2810302950266129805f006e018c07c405383e23ba402f80991e0a105c0da805303863c4c27b825d1d7e3a9c05a80f9887e0ca470f40b5806e16342c581f700c60e443fd409981fe05a40f88ee900ba16442c6840b016a3eac0268ebf047e099412e80491e263a9c25b8037108620943ff806b0f4e23ac073821d1bca380c15d80990392035205ac40b02d2017c2c7858d083210447898f01096e210c3fb83e907ca131c6e08f0e80bf017c782825b1d7e02d40b580f91dfa07bc11f824704863c4c76a806f01fe087e2c38e7883df07bc70f803504b63afc024805f1e0a0cd402e85910b1a087c3d387ad081657ac3ac8de501e2039c73c97731c0507be07c8efd016a0d4c1a78dd3094903e605a8ef902d6096c75f805f1e0a0cd42c8858f0b1a162c20380f91c3e04541aa824704863c4c76a83d30fe61fb43d687f704460b14701831d082a3c041f484cb098e3c3c0ea814881f3017c78284071df2096c75f833500ba16442c6849f0fe61fd43d68783043e088c12182bb058a3b5470180f91c0e0f5205ac25b1d7e017c78283350b2216347748245043e1ea43f780b506463bf205acee904b63afc12283350b22163410f87a903de387c1948ea700be3c143d78825096e3c4c3bd93e100ba58bcb588291005a58ac21c80c3024e379400380b483df017c7828ee9066a16442c6825b1d7e091410f87af104a12dc78987a927c2059c1aa8efd083212d478485831cf2068c0d78e551bca00cc0f7826504c23b547928ea683df0cd42c8858d04b63afc122821f0f5a012402f8f05009a037c0f7435784ca01ba1aac3350b22163412d8ebf043e1ea43f7805f1e0a0c8e2c7858b0645096e985805f1e0a0d44774858b0b1e0d541ab8dd3095a129477e840707a61fcc3ff84b71e261fbc3cd816700ba3a9c12584dd1cf2096c06f81e484b7096c5328f010096239a26ec05d035e297c6f244ad86a212b225bc58d0b161bbc129840f0bb512b670f84f91dd1127e2c7858b07a5070e12b805280c71394780804b00ba07dc201976e80bf017c70f83351ba616442c681c31cf2018c25684a7093e1abc7848ee90b460ca475384b7043e147475f99971e2512de3d4877b2e523954b9285791e1d018e0e18e7900be387c19a85910b1a162c77e84dd06a2018c75f84b7043e1ea43bd87ef2fd223b408195f71e01137602f8e1f1dd2137434e86a506b613e698583291d4d137677e84dd0b460cd46e985910b1a13e40b6858f0b161ea43f788ed07a63c0420484e51d3e3c4a2d1c24504963afc9858ea689bb070c73c849d0b0a3c22031c1c31cf2017c70f83350b22163c2c6858b06a23be475f84b7043e1ea43d5877b0fde1dc4b9497e907a639540038063039e5c8470144b784863b540f8c3a91e2d070e02f8e1f1ba612dc78981c30fea056477e84ad093e07c20e1c4b71e26017c70f8dd30f06168c72a8de909ba070c77e84ad03e307c43578ea706523ba20e1c119038657dc7808de9098e163c2c6815907fa682225bc4b700be387c28e8efd02b21fb43fa87830b461fdc72a81f71bd1168e02e95ae8a3b0cd46e985910b1a12b424f86af1dd2094c27cc21f1d7e0d541ab85a2896f017c70f805d1ba61ea43d7877b0fde1ff40ac8efd095a127c3578ee906523a9c0f88f1303ee37a41ead5af1ca907de2c7858d098e1394780840307d107c620b81b52d6258bc130802d03ee06e44c5962a82b3163c2c583d311da0fec78084e52b95017e19a8dd30b22163c2c6858b00be056473c81b11e12019c0d784af1d7e379477e821f08921ea43f783d480bf017c7748dd3048a019c75f4159866a01746e985910b1e16342c584af1dfa019c75f821f0f521e9c3f7879907a6018c0f2406786aa0d5c340405f9ba6341a02ecdd300ba39e40ad816302c2055470f8f051dd238f4683805d1cf2055471e815b1c3e04540b18f0500ce163c2c6858b087e5a3426384af1e025d9c77e405d80ba017c0328e3d02a6068c70f4065838607c202fc05d00be019c2c78e5500ca3ba40b2815d02ae3c1470f8e3d1e6a296421f8f0f0392131c2728e031e0205462338d0a80cb0eac78b405d80be01942c8858d066a0174782815f02b2059470f8e3d1dd2) (q (ReplayFast.packedGroup 6 0x5c42044c4af00c501e60d1805c80df068c887406380f2017202fc1af00bb0174255945680bb45942c2925a805703c48b2400980564594004857f24bd00ae004925f005615ec92a4033835e3e72015c03300ca443c01584e5249e131c004925f00ba07247fa91d5249615dc02f405d801200ac272803300ca4fbc08d925f249e118492387350716338457d839d159100ce015800924be051401981a52e7a06cc0c388f6806701748878f9d011e00ac272924f098e002492f84610066492cbc0876b2eb900ce019805f894e496a02ec0330093069c92d4033801215dc92f402b82d2002492f8de9005605240a581c91fea00cc83a84af24960124baa8f9c809300ac0048de902d205240a581c9006606bc83a40339fea443c08380332e7a443c81984332e8e493c049925f00ba1e5c3b997768067443c0838ff501265cf492f8f9d27ea40cc0c184330f2e5d1c3b9897f2ea100ae6f4910f0012497c011811520ea00cc0f397631f3a00ac7fa80492ea2119c4a640499f3a3fd407080290ee21dbc02493e124525b5c1d382912b2a10f2019c11d0012497c0f3803280bb060c28881b324b501263be810302ba049a019cde929ea5cf40d9852915f9002603181cb001200cc2709705123200a408d902d0ae500ce0198049009703b47ce404980c606cc7f44033a4aa018c0198f9d035e01248879075020e0024914816500ba493c02584010eba093c125920d1f3246f202ec049221e041c03180fb001248a40b281692ee2102cb47875d047e094c532926080670024914925502ca0124887806302d2072c019924f09da102cbc58f31020641d402284452496017402f875c80670024914925502ca1004019804b00de4c4c3bf8049221e018cad7907500f306c47f4406f8012017a024c0632e4a069c7f4400980c605a40e58f1b009247ac004924680931ad434e835104b225240a699e900524c52004c06f1fea0124887809300c6072c046968f02d20b1404c80c90ee2002419a891914b267a492a907524c2057c2079016801301bc7fa8049221e024c1628063011a03243b887ab01325a3c03c8f9d035e41d4083808924c200243bc97c3044249544e8924e811b03940464089a0ea099c044925501ce5c6a04cc063048602361d3920c80f30b141758e3905221dc43d589cd2cd246f2024c06f1fea018c6f480652e4a068c0d284ed06a2495483a924f23d6057c2008f9d01c23db41d383750092035c4998291042501be03181cb00de597c011976280df018c27084ed24aa493c1d3840100f206c40d990751eda057c037407989c23fa2037c0d71f3a03ac03180f70396036cbb182af004a008caca8949009247aa031d4572e4a018cab981d531a9018eb92910f22ca3fd44e8924f00de41d40ad806280df5c948878f1b2ae63fd433e916524520584031c4631de9017e914824b00be46f201cc7670fd600e202fd229048a094c8f5999724c1017602594b1249d014e15499e6809301241d380d7087a0af492340458f8256ba01cc3bb07fa0f42000c0011cf2161401c8efd00a602d4782400180723bf40298f05082e000471e804700ba16442c7817500be3954086806f1bca00cc04787450ef2018c70180f7009a0114ad78e1e80c7000471e810d00c501162c78591000238f402f8e55021a01bc6f28033008e023c3a387a901da00e477e80531e0a105c02e807f047e1d5c022840d1e2501be03781af1c3d01be0298f0500de131c01c8efd082e5c740dc406f80025c0471e405f80be014c78280391dfa129c78480011c7a068c70f810502ea105c023805d0b2216340768d01024e380c3bc80f7038a1e9c02682bb047e08743ae8ebf081a3f74789405f834a3792029c5871cf2014c70f80011c7a017c086836080bf161c73c80531c3e017c03781a308523952037c0011c7a011c2c8858f079e1e1c3a38033084d018e07380391dfa000471e804700ba16442c7874700de1e1c231813526663c02029c0391dfa000471e805300c501be2c8858f1851018e2bd8f0f000238f40828035008e16442c7885f0f0e1d1c2c08f0903663794046808f1c06393472a405f80723bf40008e3d00a7131c2678098807300e42c7858b239d01160008e3d0b2216340b8816f21723ba452d8ebe807300e473c80f1007239e43f7879b00023e4c71e40398fea1e0c0008e3d007256ec70f40398fda00e40008e3d008e16442c781af0346379472a808f021a1d12000c05f00a6018c78780451c3e04540008f012d1a3c142ba81b11e110006029805f008a387c52c81c91c0610fc26380631e1e019472a80011dfa163c1fe815101c2109a022c05f00a6019472a80011dfa00e42c8858f020e01e40e48e03008a024c3a287ed00dd01e602f805300ca395408380011dfa01742c6956b098e01e43fc8d151e02139478295d7064501e602980011dfa1fbc037c32302b23c12031c05302d2000477e805f0b1a072c0a6956b12323c042638f0508021654b86849e80a7000477e80390b22163c73c805300c6387c0378f0f03aa07447018e55008a038c04981070e8a2772037c57f1cf1018e0008efd00be163c2c6858b087e131c0318f0f09c213b47828f01080e5d9a031ce790afa15e478284ab1e11014e73c805f00c5000602f800100a639e4031c5870afe3c1448c8f0e80a7017c0008a5902d2) (ReplayFast.packedGroup 6 0x1864c008009011206bc0d881a30156529c06e83d900aa0f12044c1e7074e019438080530dce03e42fe81ed075a5cf405d978b0c1613a435b86a1319e551c2a682d10c2e1864c0093c1001203fc04481a7036602ac06e83cb06ae151c1ec80552762023407992f08177014c03283a7075a2d7c05d408981f20eb403280532e7a1b9c0f381ed0e0203fc1d38089097e3e2c3058b5f009903e61d683a700a60194a9c98cf2a8e182402e86190dce079c0f693c10012172403182571dfe634c15b90f3109e06bc0d9989f01f10176bf6805d0e2d03f61cc8395169103de1cc8b5081c32d641c98c4280cb0e9c03280530b922d7c0f380ff03da013404480e10346069c7c540e1874e079c0298089075a4e040328b5f01fe07b402680b506b2172400480e126160f1407b8e2325fa213c07e853f021d03f646a8afd001a1f4c0d8929881ef1bac066835d0ae611d457e923d064a4732070c3ad27020e9c032805316be02d40f380e1001101a6435806880a70eb49c081e7075a002402983a701ee2b0c1cc8a83256a4eb414081a3034e03e600680f881f7242c559839f153503de0f383ad0012014c5618395156502d6b419555222901960f3806501ed023693a808d1e6a06c47c6408d81f648ba032c30105e601941d68009016a02341d380fd020a040ccea85390a6a0e5456392a52051040e298816900aa0eb400483a7245e0c9c83d98150a123e3207ec0fd1c26040c082cad9072a2cc2081c0fd33aa0e542398ac881fb48bc93881b101f70c9c83d406582d20eb404683a701ee0bcc17e830100aa05a403294a301f605a40d381a5294637a407e827f03ea0f5cb3f98590926149cb928f8d2042384a07ec0ff034e06940d1823707da142498584bd00820d5c2d940fb834e068c031835b0d723e2a07cd08b064e48ea07bc3ad001202d41e2808d82d203fc1d3968303ce02349bb95552e860c4c6f494a306b6095c7d598d332c608da079c0f320d20cac8d840f381e6446c377911881e70df41b5871d1d8a0ca484740cd891614241f692e480a703cc0298335074e0eb40f381a314b203dcb419391260e033207bc3ad27020eb40f3800901c20cd40f383ad00120e9c0298a59019a03e412b81af034606c406491252c3603dc93840f986020f12079c053075a4f040f381b103461c64aae80f281ef616476996e7001903ce19a805314b20e9c1d68009019a4b6c070c2f30789033649a896480a7079c029408d80ca023205ac3ad2701014e05a83a7075a014c91740b5866a03fc1d383ad00a602d4066802b01c20194a718023023603541c591df22123fac1be82c50bbd03861d683a700a602d406680e081c730cc1cc8b4681c341dc86740c9866a0322066c335260e4b6cb4193c101932eac48540b5875a00ac179805301920cd41d383ad065646c405a97d123be00a41a194e3219d014e064832700a5032606680c9074e0eb419d9068819b03341d69056819b0cd405a83ad00120e9c8348325209d03261d6907a816b586c17996868133406c04c90530682407204cc33d06764062019c8570065024e35287be811b0e2c18d94e281131a8c35886b90d56122c39d835c80df411438a40638d3a241202ec69d0d4a634c1ad4053875a00aa025c6510c963092024c0c308fd011ec04874280730b3c9644033a3de215c86d8341245500ae019802b001301240048039099a012c7fa81cd008d012e0738032808f56740258033801243640199075020a054c093804924aa002486c8039099e493c263840b006641d40a98035008e3c6c3bf931300ba48a41948245049e094c8de91eb241a49840fa85ad089616ac029929f0596175a02ec00921b2011c0199075006a054c024925508161dfc98987790f0a00e4267924f098e515c1d380d704a2090c93091eb1d424b9a024c00921b2012492f803320ea15fc8b281752e02131c269924f08261432024c00921b200cc83a810502a601bc031805d038a06947fa8f9d1a020122031c03320ea443c031916501e22b4203cd6dd036d018e03784fd221e002486c803320ea04140a981272b5a1de49f3879100c607347fa92470126017c1cd8e9480c7002486c803320ea04140a981270ef21e44b8084c7221e153403181bf2dba3fd4a4489c480df017415d800921b200cc83a810502a6049c3bc93e700de06947ce8e391c9a3fd2037c00921b200cc83a810502a6049c3bc93e700ba0aec2a684fd221e017c7fa80632ee206fa031c00921b200cc83a810502a6049c3bc87912e02078c29881b30b123e744148045011e4d6421d88510305017e07396f880bb002486c803320ea45940788e3e807300cc83a80092e024362019c05d036201bc7fa80e700f2443c00490d924b600cc92f851108ca3f1a019d25b00de3fd40738079221e024c031800921b212bc925803300be3e74b99959f138900ce02e806f1fea143c01c9775006500e6031806f1fea00e4231856b0242493a037c0630012436403c910f021a01740d8925b00de07340d784af1f3a492c229808f2eba1d8c3c881830a1e5c64006406fa4b6002486c8079221e043402e925f0a2206bc1768f9c8073018c044924b00ba12ac92d806f09be493c0d181af221e3e74047844901da00e4b99406f80ba01bc92f84ab24b6022492584c700ba002486c81af1f3a1124047810d0a22))) (q (ReplayFast.packedGroup 6 0x501441987db0d860c349f4848102e665fc4dd417384e2661c1c140adb2e207dc11a97ed02e659249e285490c1218940568cc908ee326a056c1b1015a11cc5c040ad8c9a1be405682710726342400082211a8106c63678b9f1b1a0e4c1048b0d10a6079c4db8c1082e75fb42a181b1038a07c49e281730c4a05ec10f8a92846316f4ae38bb0843f0c3411a86c304e20e4c58b8209130e049410f41f18362150cbf6830d046a07dc36786cb091a0d1c0b9854d02f64e544498891111e501441987db32fe537c31d41c583625fb456981c50a9a0d1a0e2c23503ee1b3c9ca8893280a0714b2484771939071611a904d08ee59245ae41af83e206c4b2480692fda08d40fb86cf0d964f142a49381274618243088625038a06bc118848b089a25744498891280a20cccbf8223193906be2a981e70d9e1c7c211853308ee08e411f8695048e00445b48cd3041242d41b485f52c1e003c61191ad075201f47669043035d091e61f80c516aa39641c9905d0412003c8db423f8aa61b3c37c93f9103a208444a94a10e4217ec4b48c5c84731b3c38f80812e3a13f487f82df2a86084c6638c5b087e04bc257804d14ae400c1fd866f0472120c554844f29f908e663480111979071638f843108ee07120f8c06903ee1c7c11a86cb03e20044bf690fd27462b3cbfb8ec683e322b40348ab3046a07dc365871f2fda43f49d180c5157e0e4c18686930b9607c44e0836f140a044c23e847b24f5088e00880c4844310849588674843b1a5434b80c6807709c4186858b0d861b3c37c803b2c62212428b934483ef07dc23b821c815b09c42e5830d072641340f88a05106e05ec09287b7037e02b4150421db2e267bc0fb8641046a339cbf693c50a921b0c1868bbd0c5636d4cc7860904e20e4c10e8da119be087c0bd8125130d08766da858b177a0e4ccc7830d0d8614cc1b391b71b0a2cac7ca9669043a4cdc647421f8d96123466f84c302f60f341c199010b3d08765de8393331e36d4cc183690736469c0078c2c83ef67bcb248d1d0c8207dccf79649194d07deb2499ef03ee65c469541f7b3de08d457581e70b965fb45bf8549061a07c41c9817b0a2a28120f8c30d209a09c41c9990283df0e3c0f6c47315ed078e64988932755073623b919c838b312c687414b871a066c30c828d14aa052a0dacc390aa6311207ed0611131031606281c518fd03160628abd01fa319c0da8c7b039715a4b3b40fd838a31fc07e80c5818a320207ec1c518fe06d463d873f18fa1b4c28081cb01fa16f4849886f0ea253e45da8c4c839706d463d873f039a072c2c693c118f107362418c6f0d3212040e28c7f1bba18ec63e86bf002e14fc62c8c3b08d60e5c1388c4d25a61d520e5cc7d0da6071463f81cb187637746f041cb836a31ec39f8661071218ec0e4c399005507160da997118f5070e29a895b0e1506d62398c588363063c66f40c5836230ec62c80c518de14d49af936126a231346ee993518f5031662c81b118761c7c0cc86c7018a31344c197a4818b14e4c908c67018a2af20d8c1b5036231320dac1b518b106e60de817b067d06d655e898318de06ce1ca8df0836311ac62c41af809e331a075c0eb05dd050e0a185572b19061e310828d05160a3a0c1cabf0b962af20bac48b0d5105ce29e84372e7505c64418891298105beb9b91ad0656488a08dc18d0379038663a83691b4502a663b83691b49019e3a180f280cb18f420b841b08a100862558021001202a439f816902364e34004830506020bec181817114ae01441fd84170836008405483a90ce21cfc33b816902364ec403280670fc602e430d81a91f7d019e0338703031e2eb2033d90502e603844d98b7500ce15ac3ce40679cfa019c7a640e1944e400c62d816f01c205d481d8325225105d677992370d763d9a0b9ced102d63b045138c5b02df488c81d915e80cb01940eb416b9a265de4698411b82e210fc6ce805d80ba075a054c17100a2106c8178021015212847a440a982d20024054856b0fa902a60b8811700a100860b8805102d200840548573022f633c76680f28153008425580090fa900861818171060a295c17d805102d21cfc33b85730ce20ea4c0a84a1096212acc82841709fa0c0400481730042045c57e80a9025a046cb419307006605ac0d484430d7505ae20b87e30e624bd462a40a9866a02d41ac961d01520f1488691611f0a435208bc0212e76519ca3481170136107c31080cb2d064ec408d980d02d62e9caed8ed106be195c5988b1d092e28c20b5c73103f22b9c5718adb144a2b82010c0210aee171a0b4c50b0a120142019c0430b0a00ca018c03122d615ec8b7416188ae2cc20a1cc170a9e303a011c02300521bb40a1415f8e8600aa0acc8831066221c2a786d30a0242dc53941538b7a1b0498b41518d7e3774519414d873a0c3c36d883a826b6054aa881b682430e54015411da67a44bc916411b81922ccc485810f153647e4559410fa12a3a4a055c65901550236061808c820f1b0c2d441038d824a9a07fc42d2c3103f6330855a81f318a448440f3876200241d940e18e3e2e3a05dc6fd047102ae3298e2a811b151c13440898e0a1cba032d60d00bb063c2b5405381fa0382004c3ad00ca014cb9e81e701f21c0437380bb0c1607b41d385fd0d421d94a9c98cf2a8e182402e82d10c2e) (q (ReplayFast.packedGroup 6 0x5334c9d8d728b470d5423583ac8b0f3a042c38f208b3f1c0c35a8565101108c633886770545006e00d82308307006c0c1416180360582070c01b01c1165600d944882bf006c0af40478036011a025c01b0095038e00d80e280a7006c029459380362dea2c8c01b1135160e00d8b268afb006c839457b8036428a2bcc01b0b2510d600d84348aeb006c718455f80366782105c01b0415156e00d90388a93006c3954543803616ea29ec01b217d14a600d9028821f006c087451d8036211228bc01b12f9144600d8f6a89f3006ca1944e5803636b20b5c01b02d50bde00d82f6878b006c1e2400d80360032270c01b1221137600d8ed089b7006ccab44d380365f52268c01b2889133e00d9438899b006ca2544cb8036510a261c01b11b912fe00d88d8896f006c53544ad803629ba253c01b0e85129600d8a7c893f006c52e4497803636ea23fc01b14f111ee00d8c8688eb006c6214467803631d2232c01b1829118600d8c2488af006c582445580363032229c01b1965114600d8d3c889f006c57c444d80362aba225c01b1585112600d8db6888b006c5df443d803634b221dc01b1ac910e600d8d86886f006c674443380363302218c01b132510b600d898e8857006c6d1442980362c42213c01b1999108600d8d6e8833006c6cc440f80362f42203c01b18c1100e00d8c948803006c56b43ff80362c8a1fec01b1b850fb600d8c9087d3006c61743e78036373a1f2c01b1ab50f6e00d8b2887ab006c60043d3803630ca1e8c01b1afd0f3e00d8d8a8783006c67643bf8036371a1ddc01b1b050ece00d8c8c8763006c6d943ad803635821d3c01b18550e4600d8d688713006c6984387803637321b7c01b17850db600d8ce486cf006c6a443618036369a1afc01b1b3d0d7600d8dbe86b3006c5304357803633ea1aac01b1a510d4e00d8bf28697006c5744347803634421a0c01b18a50cfe00d8ca4867b006c691433b80362df2195c01b16890ca600d8ba2864b006c5cc432380362e2a18ac01b152d0bc600d8b6c85db006c5dd42eb80363642174c01b16350b9e00d8c1e85a3006c6a942cf8036346a165c01b1aed0b2600d8cd6820b006c08242c7a062161c83642c180360f142fb423f9e82148c2fb41e1830a08fc09a41cb83c2522c1d7416f82de0e1a0a8c3991531025e04b82c102a2072c54142c195060b045a782c732da2d42163cb5b169a006c5ac82c59bba4d82160c01b16b62d6416282c115050b165a88211169905460a88097812e2d520a8c151058a2d420a8c01b169e2d645a6815116ad0b161628b4b08d62d32162c01b0f6609ac5ac8ddd00364a940bd8b592c0a09345a442c1969a260c2358b4a812f11cc5a6406b906620fc31b82710eaa1bdc32586d10b8a2684bd5953707e661d4378847705ce0ba41df8097330e10040b2842b00d5053600d8b1116262b340a68aba852b0a548df42bd80362cc2157c2af1a8e153c69d42b784121b2475942af8aaa15446b6424f84320daa0e6c1cd16e211cc5bc4157a4da49d42be9172822305b43a740e58cae09dc15d837b0dee2afc89388cd11a20c3c10c86df0d8e0e54a9e93d513a60b1c3ef87dd02ae093c3dc883f2a160b24a148d0502220394268840328e50aa613687b51e960a7a149c18f2ead085e32d826d041218cc2c586f906161b6c1d087291126224444b94051db621243e78a0d1d56550495483c10696122420483d10fda0a4c10b875e851f123c2b5427f8dae1694a16939484d3065c06e426189061b4c2c694ad118d09762de85c106d9096e37c92ad29da1e82123c2090fd21f1c72d423f8dda2002117d9692c6a08bc71641e38abe078a0c1cb1109b62cc2033c1ed0d7e18a40338b1303061c2c4418833158a0886bfc8b1c830714c40c180730441060e2988ac511c6060c0398ad901925e5ca8090fd046b1a3458e418383062ac42988ac503da01cca808ad921fa660c58e41838a622b14314807500e62b62033c23500ce07b455d8011159a1934383800d03060a0422a84ff1519060e0f686bf0cd6060ccf6888310662fa4cb041838732540454640678c9a07b435f87070cd616bc29c90e528d215340c18ed906ca019a0c1c66b0b96060c0088ace846b07b435f86290e1621f4956823522621564c87423590fa4ab4b4a990f0a9a220c4198885108e193435f86290482115455d9391324606540c88b0b32c216f41788afc823f08d459640cb8d720c5408f80ca837f030c0de81bf001208e6096808c846367046e64221a1ca11b4898421f8dda19ea0fbc30d0d864fa20f8c0c3342d07162fc87cd113d06c61ed8452835f583c58b4173835e170c7cc91910b860ea40b941af81da3e0a0b9d12b22aa0c948b040ad81e2039c7e8406982b63b0cb74401b80d2592400d99712095006ebf6997103ee02b42a982350d9659242a4801b072626ec0b981e71bae46745bc4173950e11dc549401b82e607dc05682350a925924bf69971035e1b3c361830d10a606c411a86c3278a18242a496490d965fb4cb880ad03ee06bc36786ff038a345c00d848b1cca19d467b41c58002154c2999947018e12040e28c0918361bb41049231236d071600791b7041211ac6a741b180022a4c5a08b79046214ccca39259172a123c2f241738002152436580ad046a07dc36786f90c9a25744498891111e) (ReplayFast.packedGroup 6 0x69c0eccb9725662c0a0d3c4390d8e18dc1cc8b1518165f6c581419580ee5e2207fc277073e196c39140e580e21cfc017c0710e0207bc07295e10a9a069c00b96830ada122c2d58195032200bc52a8a3b1c5a51f411780ff0d4a16f411b800303b261843034237957e0f6c5868ae532c24f7443741a783de069c55f83db15a608dcb28912d162e18bc43442579c6e2a4a11bcad3161a403457a83db0a6a234458b858b0c5e53344428a13155654043468a92834f07bc0d386bf0386220c4198473156e5fe457841c38c525184cf6993b0a6a0f1429494e12c0e40f20d7d7f905d1053e1a583150a8e06fa072c14f0dca594439c81af03de070c55f83db15ea2c3458f8ad32a3a0c2c35f80e5072a2aac2898a9312ae0bcc29041c38386171411b829904ae658214cc473156d095e437875108e65e5c56442378b8a192c2c684010896113c214842506d21b0ccb09845293621d42268215330a4ef418a41af8a9a07bc0d783db08960ffc1b486c3308a526c2268215050e4e441709471067106be0f781af201a0a040e18473156e2a248708af0838711cc57941af8dee07bc57a8b0d163e46ac29a8425035e2b94a7c8635110a21f4c34881904d653ea0d7c281035e2a4a0a7c14f00ee1ce400b856c834b06940e18ab715e62bbc29a83368387140431486bf146652745854071a7821ccc372807700e2053e0f7814f03630f6c0d3c473089d053e0a78b01034b11cc576414f8a02053c5648af5156e18a4434414f8a021afc0a78473163d053ea4e8a25162d01c639980770056606c1e2403faaaa0c4ca6a980130464ddc998929d2d06064403883a921c6418c56f803f2f16095ca54823680e34cfc146937703225a0c017862126624a74189982331c61c040a781a7075e0ddc03886b509d25e2c25983ca80e35a0c189807720aa18142548070829f4ddc0c8968326624a7499f83133046638c03b814f20aa40342b681a3851a38b415c414fa67e0a349bb81912d064cc494e83133046053c1bb978b057240320a7d377267e0a340c89683005e0c4cc1198e329aa00fc1d79687034a068c0d8800d02dd01c603b83132d064154146802f26624a7403881d90ad901de03b86e70992025c0a784930dc61b94356869d03861404642801728fa4aecb41838b18e6447c14681910a8a0a620e1c6e7012e1ab4c1184930dce1b34356838b0332112c5608abb0c6e1afc2a781c289931ab4a6a414f8dca1b9c0a790ff01e50d0e0ac92ca829f1b9405980770dce1ab439f9823157d01de37286ad00ee0e2c0cc856d0d5a0e2c34e86ab0dca1b9c249834329aa51f403b814f2d061b8c11e92bb051a59dc99484c90a6206640bd86c70a8e5444385887d10325abc52544c9899243fc1d58ee289935a0c01981a329ae11ba1a1c6ad3046132439684930dce1b8c37286ad2aba51f4c9c80f329e6047c28090ff24da43b41a191f6899359dc37186ad00ee5354a3e83db023e0ffc18a84c908990a6614c8c508a8b18e44e1449389261b9c37186e50d9a1ab4a6a85450b76025c5cb8b93172a1604a3e8b388b0317149b98219107e275c43a8581212516ee2a286ad0b760e3cc1181ec8b771b8c37286ad15fe124c35f85450dce1b9435685bb0b862f1c634865105ca17141c59343033214d463245c38a8a16ec37286ad30462c0437284c9154516ee356947c8a8b1ab4a6a86e50a8a608c54545458e7e0724249c6e50d5a608c22b422d8d8e1c32065c1970926029429380cb045a0a1430b9a0a867f2b1c2e1833f03f215942a2433f8b8e16ec653833f207a328465186cf0b921c844478751112220cc35f85c30e06140437a836501e6079c0c783af1f4a0c04182867116ba1aecbdd951e8baf19c430945c98b76329c2a6854503f2158464b45458a8a30d496a85c3993616ec653833f19461b3c2e185c90b8e1c842e7c88f0b9b4d643a887088b8f16ec2e38ca68b9316ec2a98ca68b8f196464b45c3993616ec65385c70aa6170a2e3cc9b0a6a0cfa2e1c33f0b76329c64d8ca30d9e1afca8a94cf0a32121c244821d07322d742dd8ca7067e40f465086f712da25c464e97ff0c5e53342ef887d0cb609d442545b78aa614d44ff4545993a15141b58c970b76329c2ac93ab112220cc6718ca28a8b325c2a2833f0d8e16ec65386db0a7618bc64e45458b8632842db86670b76329c64b8659067e1b1c1cc82fb16ba18fc65183690ab2151476c45c38b76329c64b86db067e1b1c2ac937913fe224429888330b7619ac65184a7216e13f456381e71e7116de65185b7194216ec65385df12c232722dbc5bb194e177c1d086db192e196499c8891106616dc27e90b7194516de2dd8ca70bbe0e8436d8c970cb24ce444888330b6e16f4cb08ca28b6f16ec65385df07421b6c64b8659067e4ce4447875111221f3c19a8c9d299a14c42db821516ee0d141b48ca28b6f197cc2594090b6e52c409b45bb958e16ec64d85672cee412a2ddc33f0b7607e42418c970a6a357c4108887299a327224dc5350906357c40e88130936562c46390c48b7715a4b3b903d194116becae995f045d16b61b083950732333c1408ba48b5757d49c8838d07161864146831b062629520c3c187071916a65cf853505d9106e2b9999e83b30fbc97241118e0a063408881d882ef106c0bb804c8b4f0db418783b28b4b))))) (q (q (q (ReplayFast.packedGroup 6 0x4f840998007015e078614883c480f351ec03c96dd036e059c0f0834f25920eba03cca59123e01e20e7c1cf28f50a8e1518fac85b706341c6828d0c420b6cc1186b90d5a1a940ca81e725665f6c2a581dd03ae1504276813f0796151c25a83d9036e5f4c028852e8a8315ac2cf843f0a820ebcc2481b68a97152c06c45979bba1c2a2b1c4ed0ad5151624b820906dd0f1e1e380c48a7b11cc228452d95b22a6436383808a57372c2128893337a0b22293cccb26c232c2290ca8515aa63a4200450385f6177c32d854d20fa1c84447875106021b1c82344b396de3364c0185de854f411c4428ddd096609dc153850315310a9e82388850a4209dc6ee852d0a060a9a290c2771bba2c74281c5650a06688c29044b3968e12cc6104521974a12cc6c945038a062e32289c6ed216514161c8846b0711140e2598d5489ff123c5fe44e988ee11cc1ab44b38d8a12ca264d421162d12ce104852c86872ae455d8a830a6a0d0a24cc6c304c1124e004960c88fb0c941ca8b6088c710cc1c98324848315341208afc889f0dac6578cc9093232f2220d08d234256b221ccfd31fe249342318bfc857b032c15e44098dd616ca1c0c3971c6d076624299c703b10cde1388314858711dc1a541b18b960ba2065c0cb0361090e29f98fe838700fc01741a581860b0a065c661319e0392052c47300d7113c05280cb00ce2bb40358afb037e15cc19094690a722b6a035caf700ce032c335806b089e00fc00b83370349019e065866b0486019c2b194692019019e22780cb0486143c0e18066848706fc06580a5089e2bbc29a993b110a20fc0e18ab706720cdc5508af326e62bda0e1c0cb00d60e0422741bf819602942278aef0a6a64ec43e92ad15f6257457b40cb889e032c577853515ee2bd4052806b032a2bec47b86cf2a2a05ec9c8937715422adc1d0865b111613fc56d99351511032e00b806a814b1b1c227406b959201ac550844f08720294c678af50c5222740bd847715b6151c0df8a892fea2bc2035c44f08720294c678af5159222f445c82bb15ee1afc0e18885110621f441980cb262e2bb4c658aef0a6a0c341ca849315e6404c4d089d700d61414283824308fa5a8a065c0a515ee10e4c678af50b7a171420440a58872113c57d86c708822a840658aed0ae6598c577848d0a7e631429398130149032e2208aa10196124c57944419592113c57d8395061a0924220854d11ee18d4a348ada892710e456488bd089e636c54492cb0d1a2bc2065cafb1592113c1ca86c708721b5c32988531542032c9d59661111e18a431b86350b9a2bd45448adb0c462bba065c54d11ee667c29f80ca88732b242278ab70872216c57d4439956e2b24227833915420e6cbf999eb0c6e18d457a8a8915b61cfc5da4409ab8e2bca1c0d74315ee2a244d48af0867319a40724317abfa605cc168233062e0a2451d43378cca0392189d95b07e10bde5a38b37065637c459d42e5803e0b948208f871faa56ec3bc877f27ce1da4ba8846b2f050b9600f8a7b1ec25d3464c42a989ba004402940b381660bda09ec12f02790a7e0ac955e853b1b042e0852a85331a249bd4237a842524408142078bf2223c1ca9585276e4b1a0ecc2090fd21f1caa092a9078e0ccc129840924f500de99f9377051a0a2c0c882b8802b005417283e9039200dc06bc66b094d005601b866b094e0a4400a81d90cd6684406b41d98cd600dc25380f281db0674013968303360634c11811b03760e343529849017212bc1f84091831a603c08d4015812200540f6826d0ca20b94316938d016603b4a238207086e076436385b1034d081e316844108910766316938d086e4b2c43e92ad01661be413681d906d64eacbd5845d196103b605987b10f6a03fc44292cb086d02ce1cc8393086d024600a803707ce5fd46dc401597fe19ac00a85df271a07ba00ac66b006e30c41f481ef0c5a4d8400a8c1313062fc201bc66b006e024401f85df061a08da048c091016311cc21d4091afea11cc6a84037853200dc05880b3012218b403a89630d8e67b43468c7c81670e4c01b40b1806e0e4c371803706f60a64148862d0cd614f403a86e5034e1aac62f866b11f611b46398c51335207ba048c03706f60a6413682e50c5a0a4433583ed0a7a0e6c5338380806f19ac2398091066e00da048c473196100deb4180b3034e0a64136865105ca18b421d86f725961b1c1cc97f5110a0a7400087b5108e00dc10382a910920a7c5b5809101da02c420687670fe21e2c2d0823d13d221043ad850323c50a6633582990bbe2ffc18981a7066f290c0f7431387d218b400b86c71466304a14ccbcf0cd60c3c11bc1ef17fe193c1f483970c5a1b1c80a89af1c6e304c44299872c4d076643e92ad2fae076411b84731ace03fc5ff4237a55a123c23985971acd07662398cb11ace06349c68c5f26e24e445ff41a78872076411b8d89034e32fc8fc8c0b0c6e0a646ba86c5284266444428c6b280a0b846be86d70a7634ea170d8bf2b8d02de0f380b683b32e5c11b82e1094e0762170c1a7197e08dc6c48439053235d431784412ffe302a14cc1a7197e0e5421c423783b21cfc1c784731a7507660d38cbf024210e20d3c1d90872069c6c480772f120e3c31486f707324b2c000888516065f6c0cf8d3b1816629c6b641a7834e4e3458141a798d6) (q (ReplayFast.packedGroup 6 0x3b340798fa50ce201a4382861280d30024003861d02d20c0417d815480170084003861d02d20c0417d830300120b8c0eb81dd027e0514276856500a23b341fd996301e64ec411d8679001610741ee83d9033a00cc29884b5036e177404f82311c32010c08e94fd1d01010e2a6810f1666080435f951f0256221443e87b5255a2fec26e82a7096500ce7a081491ed1008617d8305315200240038169004200cc1d48fc909da3ce40d581ad05c900ce003816906020024019996d03320f1411f403380120084003861d02d20c0417d8303060a01a427584ed0ae202640218f4100de04bc0289963204e22ec019406f897a05e4736404381e619e4004817b000e18740b4830105f60c0c18285310356151c0bc805107f6658c9d888bb008501a600480070c3a05a418082fb1dc600f40d58069031a435c0aa4069801217dc30e88f702dd0086003861d004101961e2802a80430024003816909160c0417d83030042019403483a90cf2026c09781ab00a23da47a09963083a137425c83d90a2201bc0e8823b006700cc029409b8042026600b818d0ae101be4678269043d01a60d58f3880cb0084003816909160c040048065263215c429193b11e720ea406f40658042001c0b480090dda1ba427795d10a4606b42b89a170a46063418281ad0a62002418182fb02f60c0417283a90cf2084c7388043813602cc2c182a9213605ca010c00702d2122c18082fb0606002498084f309e21a7437697c9004253a429f8155304623dc0df40218012001c0b481ab1dc5001e1808303060a002407d8117000e01a402189d10f86105c9d8805d00de063cba080210146331c03283a90131028eb928b9d0f86105c1fb817b0a62127425481ad02c61abc18f8fdf016613742c186c30d9e3744063951709061142037c0fb000e0c0c08b8301001201bc0dd853f00f23efa037c0fb05f6002425580a3004101760c6819b030d010e07d800706020c0c004804301d202d416d80ec808703ec0038303022e13f417d800900860cd4bb4805d0a6212acb06833505f60c049d8806f021e2ccc100830b06d237741cc88691412140c66c405d800e0bec004960d060603ec02183352ed203cc33880091f4a001c08b82fb0ad61c0cccc86130041010e07d82fb0012010c255802100ba3f3c051d6c90379017600482fb2c1a001a021c0fb000e0c0417d83050012017402183a901460194663807903160362021c04300ba0bec00480f31f4a3c342eb404380ba03ec0038303022e0c04004976900a6025c04c853f00f205ec0e993b1018a3f7c02189870369026618080092762037a034c303060a05dc33c80f280bb03ec1818117000e002402e81de808756b47bf4007860603ec08b830105f600240218335013202b400397bf004215cc1e28ba900d1001e004830101f602b40218099066a0c0c08b82fb08362bf42b7800700420f14034d16120e2435426c8068815b05b4b8b9815332604d204cc30301d202d4b8b937680870c0c07d811706020bec18280092ed253d406d9683002e0904d0397d1260e15bc01080ad03fa04cc0218471013104ce22583431581036e17d830501b60024181976929ea045c18082fb004207f41e280af1fda4344835915901ce5d3208bc73f319e5da407940fb86020c0c182800901f6151c099873f107a59dc08b80f30d3a1aac027807b09825f4c0db8fcf05c904ce07d853f001204cc028812f03c2055c09e82da82af2bf42b780092d06055c1d481be82af0bec0048303060a03cc0ab807b07c64c1c22090f683c303ec29f81e10ade002418082c083c304cc02880fb0a7e00240f0813d86ee04f20f0c56b06020bec00481558bee00c40a4c0b309ba0aa402983a10bbd04ce07d808502aa00241808547026604d41d4853f029215ac00481dd03562e740dfc5f7007a05be19389f88293052418282fb01b10526004830101f6151c0428133026a05543388677029219e49d8853f05f6062c0db84b50ad607745ce81630c25052629f8547060200240d695931f7d04d60a4821b026904ce0aa83a9060203ec29f854705f60024099816f15fa17dc018803d064e27e40d583c526ee0afc0df846b25e9026e7ba81ab0136074c4b782c71ec23ef4452877f0ef64c4c3cd9591204505ce05984dd0b064a0432982d3099d05be17d849282c73d647998eb51e2242146f9415580123f24099c0fb0a7e15aa07dc00901f604bc0288081022f1cfc08b40fbaba25e2404040e986060c141d4976902ee14dc99f40df83fe16140b740658a8e019206ac37b055103263358eb680f3151cc4540398cb61482003d6dd000e1c14306861f0e021c0c6f98f231d2e3c440578079100e398c1be80391dc20ad47fb40398d661a9c01c835b07523d7203cc7051e461c0478896dd1be603a4064861f0c1a392caf683c51cc65efc15a4007a996001c03c947b2dba035486e8f9f222645bc92180e9011e04347c987990f361e449f0818107265b6206ac0af2cee029489340af819203ea003c07928f60cd4b6e8913000e05cc8b78f8321f6429c047837d1d2a1e5c3b481e12dad001eb6e8335122606dc00390911eee03a40de80af0f3607940b184ab21d502be9f081e12db1001e19a96dd000e3de47cf8cef06fa04343c395ed0f26037c0c0808b01a9001e0aa833501d24c143cc879b0f0a) (ReplayFast.packedGroup 6 0xce2b4803280370f6c027838f00820db40288037070e006c25380f306ca566c36183a7091e15e42a18ed8809f01a41ed81e7008200dc2c8804f007b15a401e404f806e0f6c0f38041070e129c27c84e5009e111a034c3db03ce010401b9895094e546c2c8404187b60144020835f006e06349c683b327224acc1d38a4305da0e1c10b83b080a301041af8551075901061ed996d006f0eec03c83870db2014410a8069074e01041d98557006e0d7cc71836d111a0b8c1ed81e709f100de1dd8b730776120c03c838700d20e9c32d86d900820ecc1c78f471356224444783e126b251ac1aa803706da3d941d8407980820ecc01f836d00f20d7c1d683bb0df60e3c5b986e7061a1b0c130835d0cca01942c583b080cb1b0c24186fb0da6218c05d88110b7a52ecac5405180a20e1c1dd8b73071e01941af807987b601e41d640658d860eec02083b30dce1bec03d830900ca0eb203dc54f09061b4c1b1835b02620d9426b88770ba1019602083b307761b0c130835d0cca616c03297d880f361c410540518776014403483a700820ecc1dd83b100f20db49c683da80f31b64797830d1126224481f8f6502f6120c1af92a52eae66dc1aa406980d20f6a037c58b315901a61c786c300d20e1c1dd84a70aae03cc1b285d110da4ab46e583ac80d301041d9938d06da0c3437e83bb0dce66b41d6838f06be1b0c130835d2542571c032c3e10b7a562c43b931680830f6c02097db00ca0e1c02083db07760e9c0cf835f0df60eb421292b305da0e3c5b990b710ea66f41d8406580820f6cbed804107b60eec032835f0aba120c37c86e1074e196c1d087291122608c18488c10761019600b804180820cd400d838e80a315841d6404186da1bf419a85a707b60eec370849f06b20eb42aa80412bc2159c1c78b7306be120c21281e70d860da485b886f10da4d6440787a1062259c49ce858f00a205fc0be80f131e63e4a028ce8b21fe39ca020c3db202a0eec5b9835d075a15541af84830a864842019c03d0dca1ce433480332bc21c7c032804128f60af437b81ef0d7e11cc58f8aab152609b431b89af110a61a422e845f1fe1010639a86e50e7219a42fb8065006657840e5806f31224f9403483a925b629b47ec84f700a20102034c03300ca17dc0378069075d01be239838f09fa1b9439c8669039e3bec23584730dca1ce4af0848b09f6116c1058d1f046e345a034c06508e617dc37287390cd25784c4893e529e610e42bf8d3480cb019c2fb95e10e6a1b9439c8669039600cc03283a92c1a29b40e789d1028a4b6c7ec84f700d201463ce80f10afe06ac838805124b901a68b1915b22663d3479f40658bee57840e584fd00660ebc1b2806522c20a942bb838f1aae0eb436886bf0be501963ce80f10afe06ac292907124ba48244f1825100a3103432340419a6a458201ec6e50e72186430480332bc200f4020880b261e06b47b94041809e142c28483af0562097c05f804c807b1b9439c8255008200f401282fd041d00f6372873904aa0bf439a83a9008219a430b80332bc21c0401e8051091613d408c80652d06083a032d47703410146372873904aa013e285850900a900f612a804105fa649402a85130916142498c930f07d6116c0ce834d0d7a3b8c0c7817b0a62080c018803d009e0e3c26980f90e162214032805106d20312028d4050b1601442ce406598222ff45f78c1b0aa2539a027c203009e412c1cd9680809f03142df99170a9100ce019804f03ba62540ed814500865b240c2817516a6152a028c5c11b2a355c509836a809f00cc0ee804f036e5b240ed81b7037601e499095ef11c9013e01981dd03b610fc7a881bd095614c40c295e12cee614c1fc8167022a0ab432480430e0240542a384b509461abc2fb8031075e0b8c978804f00a216f420e805507320732028c04f19b60e54227404f8b4614f4280855f1cd2445a019d6770066029432486690e3e0af40218ad3155609dc1ca871f057a132438f82bd00d6578458f858d110a265c57297e31bfa2c3429a854724ad010e03b948680674a740724027884e11942c1885280434e3416d401f8d0a06f2005c6cf0db2069a003c2fb0606001c0b48021003e658c01380331c46002cabd838b00d1002e01980f30ce2001c0048fa50016008430e848b06020c142b8870329a614fc5d64033804e001c0b4801f0016008424583a91d9a1bb427a902b082a44048179756804f007c00580210602009c1d48ecd26ee0192013c0f30cf219c40048fa5003e002c01080070c3a05a41808305004e29649bb8033037a3b8c276841d261a5d5c2b840338a7e15c41604027891606dc0dd85470a7e612435d869f0d4e15c420884f0803f0084003816909160c0418183050012014400f807b02ce03cc7d28671036e06ec2a39849004e0f7c34f401f80a20c0c182801f0752013c0058021060200240db81bb0a8e612404e802b071a0f1200fc00700122e42005c021000e05a417d800b003e0144b648033025e489a019c303060a002402781b6803f008417d8007060a002c0b484c7001201bc06c808b00660ea47668335204a515c223801f17da04343ca8789027500ce010800b000e002403796fd071a0bec0ed830132c618740b4830305c603cc7d28e230ce2184c01985310086161a037c00b000e0bec004814503aa))) (q (ReplayFast.packedGroup 6 0x3fe17a801a81f764d400d40f9b19e006a05ec0bd003503de335981c81e3215400d40e98bc6006a072c5e10035037e339801a81b7198c00d40d98cc2006a063c65f003502ee31f801a817318f400d40b58e7e006a056c67f0035028e341801a8133065401f407d8a6a1c9a03dc209184101de3638ddd208e59844428659280a2cdcaa08bf880b3063402c870530464ad49bb81e7004257d435286ad063647ec1c681bb0236184430c862105460304189844301b220e43a6811080b34e34c118309002e06341c6826b256a00fc00d80590b5601dc1e980e3182e309c31486c733da22146498c0280ef06341c6826b0b56006c95a807706561194230862d03c60f5203bc6c7003618a403b818d256a16dc59d83990a762fda03bc6db0dae01da02cc4cb0286071c02c8c1708ca2cec602864d0d8e0e642d8405980b201ec207845505ce4de424190ad112101ee363853513fe0c8403d405987a62f4c0718c0f00b21b1c47c407b8db62f1a03bd38d031a16ac5e54069a5660634079937703ce01f4d0983b4807f01a4521803e80d3029400d40678d1e0872028c0f708cd011628b82bc80871b0422c40378d0e051a01ac03503d500ce0ad974a8037011403380510ad201a402181e7003600dc019406980ce014401e804480a3011400d838f094e014404c806900ee04846734077808a019c1c78051013201a400d84a7031a4ad40e48bbc80d3006c35f806900f614d42a9998b2abe1c2ca8a839500ee05ec95a8cd280f701a443e92ad2942006c35f80690a6a3d1c2f88c5d002201ea028c01b008a019c9c6805119ce0e540af4051803601a49c6855300a2223c3a885cd33160e54669405180d20e3c2a98f470cea4eac32d805081330e3c3679519191d01ee00d870b10fa20640348553269a05ec04c807a813f154ca8285cd10fa223c40c851b0e410266034801b0a6a154c385887d255a4eac2d58c2280f701a4202801a80cf01a42878dfd003601a404c804500f6019c5958df100d5019e00d80690a6a1c3c43e8819013e2b4c03384250a3e05ec95a8a930d162aacab68338813f006c03485350e1e019c04f8aab0cd2234400d802f31be2a4c3468b16813f01a400d882d162d026600d80690a6a011404f888510fa206404c8b2b00d2006c58b858b0c5e028c30c86691556019c2128a130a3e0c6456940a38036070c1ca8ad2813f01a400d998b162d026600d80690a6a2064956934d0e4e4eac0bd837d163e16ac5694045808a2c0404c8ad3003601a404d838e813301145808099003618d403b828115c9026600d80690a6a0e3c363808982b21c2a03bcddd0035011604c838f00ee022404f8d3908d6006c1ca80690a6a143c0fc8d73008a20b4a808c08813f006c034809b8a6a0e5414f408980d2006c65e849b195d01de04c803f80ee1c040f3803f031a4accbed9823071a1a9435c828d0a96075c04488091f4d0266034801b0a6a02646c28db5331605641c7409980d2006c29a807b298a02649af8d38813301a400d853500f653140f3850f0b7207e42d2887d10324d340bd88831ae6151c500801b010206ec0de84a1096212bc0618b950d1a0e6412380b9197a0c2495d407b8d8e006a034c07b01321234a6e8069013201ec4c18ad280d3006c03d8099254a05ec246838f0d7e01a418783813352538454940999b62026404d80a308d6027a051c38f077201a204fc38f00d2358c0088cae8137405403d4099802e01ee03d8d6b071e006c35f80690136026404ec88310663eea04dc01b00f635ac1c786bf00d2026c66483991f762e7c43782810ea253e4686409b872a006a03dc07b161a01ec04f8b9f013602746d08069066a006c1cc818d2fb65a0c2d58c11047a47846ca409fa566026a04eca43013701ec00d8cc9013602741cb8b9f161a00f60f3803c813b01ec04d8069066a026443e92bf121e1c4204dc07b199201ec6d0806910b6006a03dd96d002e01a412183351d8d01a6034809b32da01ea04dc06918e2026c04f809d1991027e6d0801b072a2c3404c887d255a03fc608848f1b2a55bc6a2409b80d231c400d803f19920e5458681e7006501a60348c71013602769c68b0c813735ac00d8cc9072a026443e92bf01363044c70817b161a079c6a2846b1a1a151cc5280448137006c363838f072a02644418833262e16f428095c71b2a08dc6c64099803650846c6406980d201ee03d8abe811711ac035407b80360e3c35f806b31c611ac5698ae5061a0e5495294e102f6095a03cc659110101a61c7801b202a01a46c289831a7224740fc406980361afc80a84a701e60d944c185d1003621bc3a8806928c234aa034c86d255a21bc3a8801b268e518467b4043831a010a02bc1710dee096c9f4887d0531014627f8c22809f05ec1c04045803637743638051008a013a028c70d0035013e442801b1bba0c34363805104e238dc02b8d8d1b6a2c5c6a788fb3446013c6b9405784e2220c3e388850f6a0c3436382090d1a0a8419999c700ae3804ad740518036377431d8b9f0b522ef45498b8711f620b45ca804fb12a013a022c01b1bba01440228b9f26c22e1a028c01b1b1a4d846a7404580361b1c1868e3704e2220c3e388850f6a082434682a10666015c022404f803624f45a0868d183501064419504806f0e547b8401b806e0f6c02781e70036) (q (ReplayFast.packedGroup 6 0x2cba02fc8830f8e00345628b2f0c862c7201cc045001a2c4c29a8ac5061600e459782bf00be2a645048b1c80bf00340458aeb0176001c58988f700be21bccb085bd163a17040cd8b2480bf003402285cd0502041201cc0d70071013e4718235008900e60068ac5008a2cbc0158151020a0a0457594f9110620cccb085bd0442001c051400d808a1c7c36380dd01ce013c00680390a522b340a6870f11fa2214552940531b6571c54685bd2a822c2201cc00d01ba011436380630e1e21f4956803900be23f455686cf0159017e02f8ad48073013c006806300720114363870f10fa4ab4442940500d6156432c906f0e4201a454a82e1163101a638f911c80730114006803911fa1b1c031870f10fa4ab402780dd00d61564837997d155a636c159403981ba00e2031c0dd008a0f141ca8039811601e2006c0dd008a003401c83c5072a018a01cc00d008a14e402780dd0072018c42d8069156a636c54f959b15cd01a600694e10071018ea7084e08073003402280dd00c62a1427092cb28d24a94442854d159e064c0cb94052a8216f403480390bbd01a6027871f045e15ca031c00d008a14e40278063116a2a1c965868d15c1018e186804510b61b1ca3492a50a9a411c6ee817b049222143aa8381108e09ac300809715024ed40aa400d808a039c06e871f0a522b34461830d11ee0924552800d151a4b2c3468b08809f039c06e80450d8e013c36b80fb078a01a40318a8c80d30114073804f0dae03ec06e83c500d214e408d8113061a194c36380a7017a05ec1c08a8728d22a542a68ddd2f2902f60228539017a2a1c031c63700c5044e18692b702262a94cc68a9e8237011403480dd01f60f1402786d70ca6039c3638a85159a138431b99e528d1044e02286c7061a4adc1c08a8081f7013c36b80e701ba0114363871f01f614a4566830d256e2a94006870f10fa4ab447b93aa801b540400640fb809e1b5c06e804500d214e403c8395061a4adc0538185153e0a0c08d40a7808a0e5436b86c7014d01e6a70833e80d3013c06e804503324eac44787512a0a53341ca8ace809f066406e836b061a039c58580450d8e081c034853915c6123407d94d3009e2a42034c0dd008a0dac10383f500f22a4417980a500d101e602280dd06d60e54089807900d5044e3678b2081cf0374073806a81f70fd4a808ae281cf01146f89361072a18bc56740dd808a1c7c00b80dd00d623dc1628659008a2a3431b83992f2a2c3a06ec0dd2e86005c55d806b008a14d4ba1935f26a203ec55a40dd802e0114363871f0db601ac47b86590e42223c3a8946105020034a668ae0815b1c7c03595a73221029e31480638a7601aa022c2bd023e011402fc67500d5011602f8401008a047c15e80a7062a223c9ac8893280a018cc719377267e064421484d102f60a2c59e834b03460ba4c4b83fe814f017c0cf840080bf017c1bd888f0fb60af41868f7d089a029c0038069062a09c40d5406984fa01a2053c88f0fb60af402f830d1efa11341bd80ad014e06aa056c271062a029ea8082c280d3036c0a480bb015a56744dc96b102e9017e08f805f03620af437c811f0d9e224405381f7112601a406e842901ce146431280bb066e212206ec06b02f60372073c11f00be16f406580c707fe170417440cb800e02b202fc05f014f162c174405f80be0ffc0bd806b01ba224c41f8063091622444198069008a1bb408f80cb0d8615c4b29405f80be0af40bd889300d6029c952834b33720ba2053c05f00d60af40bd88930df210a421282e9337a66e40a7405f808a113403592a107c205ec4488833057a047c36782e90d823a8c37880a700be0376952846b0695017e089869902ca01ac4498805112e01a406584c3097e10a40c1842502fe121c234840b00be039c3b887490eb609e412582450ebd029e08f8891057a1b3c37c81f680d301a415e4063857a018c034c65900d5018e15e845700d64d1c44888331026047c022850100c610a44d588c707c20ffc05286eb02d2054c174406380c605ec065841a80c7115c06580dd111e4d64031842902c201a2031c04508ae03740ce81a10dd6100444787db112220cc15e811f0d9e1b0c1868f7d089a571c11992a10cce16f429f82f90de61bc41b284fd00c64f0c05341a183420ffa0d5c30d078a0e0a0d0c11f057a0a74174419fae8601120cec2bd0b2a011406e888f26b2115cc71842900d301a4b3840dd857a115c9a3806a814f131406e80a713f506662ac806a80d310940354045808a112c045834b00d206644488833023e02e400399610b7a0ba42e083ff0337031c0564199857a1b6c9b8844d050e055403594a1085101a62258069057a13449bc8891106606bc08f4069811658141a5403f8cd601a201ec66b007d0086335803c8037008400d419585b6006a0c3c61d0035001e003801a805f19ac0174185a792006a0becda9003505e633584d482bf19ac0af41779302006a0bad8ed003505ce114801a82df4d5400d416d9f1e006a0b4d7930035059e824801a82c759dc00d415b9f9a006a0abcdeb00350556401801a82934f1c00d41479ede006a0a1c66b09f104fe7d2801a827b390400d41358cd6438a099c66b20c504ae115801a824362c400d411db2c6006a08dccd100350466bc4801a822f5ffc00d4115aafa006a088d84b0035) (ReplayFast.packedGroup 6 0xe54477853a81f7154ccd040ed81920cfc076800d00da05140f3839f01f615342a98041031e2faa07dc069067e03b41cf800d072a2fc403680fb111e19d45f340fb8b9a65b45f5406d80d207e419f86c701f60d940368891111e20cc3a885d1072a508468c40fb801a079c38f80f301ae03c600383ae80db07e42ab8069019203b419f86c72cc60e7c0368a1f275618042f8824d02f62f9c678853f079233d2076c069067e081c07681f9067e01a42ac800d01e233d440a936e81e3032419f8069091e33e45f3881520cd03b62ab8069040e0cfa064c33f00d2216c19f80690d8e0e5462380c90a76039e31780c481931b3c628406980d213a4003800d03ce032406ec365075d032607380c909d210f436180dd112220cc367800701b60c5c19e948d059d03a608e800703ce601c18380bf028d032606e888f0fb6016c19f8353073e12540bd80c909d210f436784bb0676039c44888330d86001c00681e7300e05141b281d705565b242de815a81cf0374448883309d210f436186cf000e07e428086f506ca601c1a540dd819210f46e5835681b365b400640c98ab20d5a034c34101921c7c21e843500960d4c274834126e2224441987cf0db61b0c03499611f760da406385bd03f26144b2240c980ba0e7419f402188a600841b340bda55a47f49b885de8163330c636839b181d01b6005991080bb00349c6800d01160174027c04f071a0a3431086190c220e2c18d86a5256a5a0c02580990e0a006c0de807305460c4c2218f2d0121017602792b500960264006805900ba01b404b83a106dd01b6058805d2d060264025804f256a0e2c006801700b20e3430c86ad00da4c1c2da80bd08060efc24b85450d9220c205ec3a108f6119c062855304fd02c604c804b0116013c95a800d02865a0c09a813304ca0c740eb814b0bd10176b4180990096022c02792b50716003400b8059071a186413586ad06121a94382806d260e04d409980b1017a0c7413280ed03ae0774064874f036e13b425a805c817b16d405e83a12fea031205ec6290ca25fd400984cb1b2603146d786c707324b2c10c86df2206221443288828163025c1d08fa880db0264045814280b74e34006404bafb60032022d4952ce100de12e9540804300dc010800d09161b942b497d7312a0f9402583d50b8a0114b8a84f507c213f416a82d0808b04c40a28407061e016a01bc021007a1334228850108a2120c22886d3061a0e141684021801a00560368037312a00542398021171100de01b80b10c5200f40d380bd034e120c3148d591962163436e8de0806f02c4beb8037008a069c15780d919f21b1ca0140d98c5202f63638a32808b00dc687846d1a8d00de02280b1007a00dc6658ba114420e5c36390470d1a363a01bd7d7055e01140d380b10c5200f424185350d8e02cc04e965b196227a45c4830d11b600dc6a840458cca1b8c02280af8a8e3b4a056c0e901ca0132053c115001902960a2801e813b1b1c385408b83ce003203cd5d1097a40ac1e194ea80e312446ff406bafb60162034c34102120cf2031c53100e605aa02fd2b30019013e0c6800c808b4c2c0bc404183b6003201cd0b901ca68ea017c01508890036022800d005e01045898535003223dc363806b084a00e440f88850a3e1c3c0bd9377020900e601780410ae201ac022800d162614d401c8b25003223dc02f8ad9020a541443e88191abe1a5402798db1562495c509854700c5013e006802f009e2a6202fc00d005e0104589842500722c9400c80452e862d9c54c81511562000456e4041805e003400c98e3020a010402f815f000d0106017800d0032638c56c830d008a05ec020852d29c2018e31a8aea80bf00bc006801931c6041456c8039164a01ac0229757083e1884c168ab10cba09dc5188b1c808300bc006830d06f600e45928019008a14b444e98db156100e60358655008200bc006805f020a01140319505110a2b64186858d00d22a64296991902f600e2034c02f001a53842358aea80c700bc006805f15b20c3402080450a722bac952817b29c214b202fc04131c60062020c02f001a00640228b130a6a2cbc020974315324a2c58e4041808a00340178b130a6a0414a82804109062c1c2408b2f0d8e2c742e088831066221441f80190dda00bc03585710caa594a020c00d005e2cbc3688045162614d42c686f700be2b6408281f70081017e017800d1626006402297431532054431b962700d500be035801908e603e200cc019005e07b405a80d900e100be022805f003202640178ab3115a025c965868d018900be00c805f008a02641e286d500f2018c2ef8069030e00bc2c099e280c7018c022839b11522a04965868d154d01e619c801880d3011435f806880c70ce40314069950a2b2c04e92ca80c70da418580450d7e018c70a85f9038a1f7443787c7216e3eec4ce832e80c70da418586d5013201142ef8a852596220c3e7882b049e0d1202fc019014a05da01cd2a515d500660068019153201140a8805f2595006601c93ad001a2b14031804515b20064575950101862ac405799eb01e10066022800d0c6a14e400c8ab1308e11dc05d406380d60034562803900c6080c0348039001a11acb028aea80d30034558804515b202bc15f98fa80c7080c00680450d8e4ebca80810515d6518444187c7020e)))) (q (q (ReplayFast.packedGroup 6 0x18cc3b09896826f195432e814f091e055208bc46b029903de2c581b080470534011808d88d60052017c029022d008e01480d9000e016c2a3802f039602340618023025a07fc0e0402f8052151c0a680d90286154424581cd000e03dc0a5800924ae02340fe8179031200ba07bc029036202e42a3805b02a20c340b080f7079a12f409289a7140a053c2de80c7019503de1868835056e0d94092938b266e0032079c68d01f5035e3468104819b04bc0f4407580ea05da05ac5390169021e4708ca880e314cc00a4063891e0f9201fc05d021d00be09680708053035c01f808700520034066843700c6151c4c1842b0aa604dc0178445016618b4b21827101e60fb421d81e301ee0ff209bc1e73432002406181b907d103b63448066819b035c00681e7019a03cc1da826305fe03b41f18477002a151c05780c307ba1f54adc930b037a1f8c09b905a81db00340f380d7076a03cc1319a19007e00a40879769088d0336031800d13061b0c0af80d7007e021c014858301e6154c1b2941f0b960b241c9863a810f00a4239814c80eb05ac03a817480d30e7cce7402da0ca0daa014c0290d7e035c01680f306ca0334479806909fa021a066c86f10da1d4495690a90aee643a043c029005a1b3c06b86bf001a079c040853113fe15347e44069801a079c06b80f302be00b401486bf0d9e16dc01f82ab11e661d427e806901da0dd41bb8145319a160c17f804d019a0b4a034c0290b9600b435f86cf0b6e035c01f800d00d21852016c0d7005a00fe006804b007d00b600681e7005a021c07640b580120052043c0b5032d00a60148473031d01265d0935f171100a6014802d872a057a014c029005a02cc0af402d801a012c06b803e8053003402f8629005200544c185268053017c2f6402584460b22004c5310012020c0438049018604b404581c0801300240148531041e3b4a004c281018614c40d28007001207040de94e1025e035c769804901e64c2c016820f0fc60de401283d7041a0202016c02d041d000e001842e8403000c28241ff80063752058c0030161057e001815e80f7000c03d40d78006035a0fec0030ac507e6001854483ef000c2d641f180060bda06ac00301a907be0018ba883db000c14740a9800602a207ec00301f9011e001804681c7000c07141eb800615ea0f2c0030ae90786001855a83bf000c82841dd80062f12087c003021d0206001808083b7000c10040138006004a0ecc003166507560018b6483a3000c8cd41cf80062e720e6c003119d072e00184dc8393000c26541c7800629420e2c00313e1070e00189f4837f000c53a41b7800628aa0dac003122d06ce00184a48363000c24b41af800611fa0d5c00317a5068e0018cc28343000c69f419f8006283a0cec00318c5066e0018d5c8333000c6014197800632d20c9c003186106460018db8831f000c6b34187800633aa0c2c0031b49060e001856a82f3000c2b841778006333a0bac003182d05b60018d7082d7000c63b41658006352a0b1c0030805058600183e682ab000c1e9415380060f3a0a8c0030781053e00183be829b000c1c8414b80060dba0a1c00306c104d60018bc08267000c5a3413180062e3208fc0031749046e0018b9a8233000c5db41158006246a089c00319b104260018d78820b000c6aa40fb8006364a07cc0031b5d03b600181428193012c965887d255a4eac1b58885280a032461b8dcb1881032614895c70b7a55047958675195502d62398006814f0054044c23903e101b610482710c660c3444288830f6a07647b24055800e14fc14999990c2e04bc09e850c804315cc001c00301f2029c0c38163004215b2015c12d024500860018007016a04640f386e3076e3b3400180b5000e01b2001c08b000600847a0854700c5000e001802b0043008400681e708ee00540619a17007a151c0978c8300a900f62a3986c8043022401e8063004262842c140218a1e032401e8020819300f44d14089807a02cc01e80a300c60034c388583011200862398020811318a435f85350111028e231839908f9027e04f83f080b301642ef409f825a11ba04cc17b29b501a60f385651f91018e23b8015802a01a41c48099067e1bf403180a7016a03e41a38341087a0c3c04f81f927820d5c24c833c813f01a400a838900c6061a032c30d00c9018e274801580c600340f380150232001c05a80f90dc60edc766806d82da099c0514015801a018c80a800d00c60054517806300da07e404c809b067d01b6031800d01320cfc2b498bd2fae1e340c38015072a000c4f9880b110a0f8441f83f308e633d2031c06d067e0e540af806280db018c006806900964acc02c8b7f2fea3472031c069001a01b419f805d2566018c5bf801b07324902036c06900da315404f8d1d0c5e01d408b8bf480db01a46978395000e00340f3806d16fe0ebc1b2800700d234740a39421017e220c1f1883302ce3492036c0690d8e0e544e4806d135d027e034859916fe0e544e4822d00db1a3468e4069801a01a40368705031a016c0f392b323f60e3430886190c42065415181bc80d3027c07d800d00d21b1c036805d256628f4cd1888f0ea2165c1cc851c813f005c036c0c9067e003403680ed091e166c07d8069020a14d40d98cf919ea1b3ca6783952a2e194c28c809e820b01a436388b319e2) (q (ReplayFast.packedGroup 6 0x16c00281e7000e05940bb81750cba09dc1ca830d004602d41d780012a0a0d944428883132e1f1c00a832d040602ba011c00500b6007e0bb81b7023e03cc96540058052079c00f8023000a005429c8635008601fc041809d10fa4ab401683350dda05141ba822702560894c5589db007215340248bfb26be22ca016c0290c6a14e402e804702e601f47ab802d0079011e31a8539013a21f4363805d03b6076402386cf123a154c2118067216a077a023cbc90b0602f461c402da6764d7c9d5802c808701a40028015008e11ac3768335000a005431a8539013a21f495688831066221441f8023003e01742458049091e01bc9d5854d0aa603f40218d4080df25446a68b85009b1a341b5404980ba18d403e8539013a1b1c0438553195a598432d80ab17f2249c34681f0808f00a400280150c6a14e4034809d10fa4ab440c801f00ba008c03e848b03ce001c7ab8049007a011c9d5891d31de2cf40ef817b01a601bc068802d023a1ba40b485af045e013427681fb09be04a4049812280df034ca4181d7028208ba024c05d00ee1b14037935f009101a6039806880ef03141ce8cd480e701cc2de8005002a008c00f81e7010a0514247807727360fbc106818b019d01de02e863500fa1b1c51c854d08d6021c65696610cb601da042c02903ce001c2974073805204742de8005002a18d429c8023003e017405680cd06ca0f8c363807d00e600f46f1804880d300a424581e7000e17acaf28085082a07341bc83ae808f00a406d864900ba3d5cbca81da800b00a40118ddd0a8e007c02e81e7000e0ebc00280c100d6011cbf3807d1e81011e01486c7017201747ab807d0e1a21f495680471e52372c0374047821a1b1c386887d255a017429a8de300d2011c0ef407d8b064d8443d406b8052151c05c81e7000e0c1c1bb850907ba0494c1c8cdd01950016014802303ce001c1d796690a8e02e4d0b8c83025a04bc002837902ae0b74af3980d2e550016014854703ce06f40bd9a17025a008c003801f075e59a4cad805d06ea099c12c8f57022201f416b816f03a6187c142998900d60ae4258800480fb138c02e8f571bba076c5fd8143111e160c3a8822c80d700a40de817b000e228c76b82cd0b0602cc6e8887a804700a40f38007075e008c00a80c30c89008e014801f03ce001c1d780bb00d600a4363946110fa4ab4235805d010e154c6568bfb0e42196c07481de803f00a4003801f300e008c05d806b81fe611c12c81f5041d008e00f804b0046160c29a807d111e1d44028c6c70b2d007e0f3806b111e1d4400f85530a6a286c40d801502f6151c0de809d0186377200fc02900d6223c3a888910f9e008c0f380070112016c00d98232566063402883af0612007c36d9628811300a400380e7002a02242c140e78a72023e31a809c80d701f40a440238046039c047814d10fa4ab405e937100d505363639505029702d4823408f8046039c36d814b00963d5c392888f0ea2508430a40238296016c363808f091e22cc01194b7267218d444780150ea25404823414b8aa6173c03e408f8d8e052444787512a0a26bc05a8b631676566c0474149b2fa351c8338bf681cf039c43e92ad00fa65f462b40e781ce08b2069c0290512034c0a44021804259aa0a1c6cf0d7e14d4a8a4137872a0e640c3805f02690436086800c824b1bb40a2902a822f016400184db022e0f541f4832b05ce109401dc6330075045e18682490005016600186f908a610dc02c852b05e1043601481e7000e0ed207bc4830bfe180ca4b87d881d7571c20c408f99962e848fc8c1280e71afc14b92ae80df332c5d089ad18e501260248cb1135a317a01ecf571e5241bc32c8ccb174264a463940238cb2194c6a14021b352008200bc0070079000e0148007000600f410040038046054c0018163061607e40d8814b0c66162c0b083690daa01bc0e5804b00ba05541368073042a0d143e8814d12ea005c0a140738052000c0b1816106d201bc0e5804b02aa0c2c02e899b029e031c36a814b2a1a16f4aa0940510ea3a8a037c0290006058c0b086d506d21b24185814b0c66162c0d981af0c8620d44c887c90f8a16f42e985c10f6a1f2c95f814f022208541a4834500ba00fc0a880f705761bf413889ed021a1e8415099c703e60bbc1de808f0f79008e0fc81b1004601bc014800302c6052c0b086430f8a4afc3e487b506160da44c885d302861b242c5807302a203dc37e82710bce27b4b2a82a101d6121404797610f7501ce0148073032a0032037c0230286005c0e540238006058c364814b0b161bec24196550f8a058401486c906160da4321833103960494006818d03ce006c0dd400382c2008c0a980030286016c0a8830d0dfa1b0c037814f04c20532037c0290d86008c0a986d30006050c241805b02a20c3437e806f02fa0f840d8858b0d36205cac5406f8046054c369805b02a21b0c0018143061a08cc0aa827709061bf40a684250cba06c4985806f022e052c0578014822f1bf42c586310f45000e0118003040103de0a8814b0396536a011c00d0052045c00a80230a12142c0f380f70186051c13d40f78052053409b8117002a65dc0a184250172016c0a886fd029603dc138815f018e06c406586330b7a37b20afc14d32ee050c212813700b605440a5827101ee058437e814f0362) (ReplayFast.packedGroup 6 0x4401187208023003c00486590875003e0148001034e00242ab800b000a016c00386c70026003c0599661045a180444280190036501409595c7046616f4072816f1e561884126800d02f60a4c0c180b6801f00a40078203002600243638001034e598c2ab800b000e007a007c029002600243638001034e598c2ab800b000e003c008801f817602d4c2395c5013a21f400692ad05261c8432d8c128023004400dc0090002069c2ab80050d8e004c005805b0166598432d822d1686177c4a1868d1839004600480050d8e00040d380130aae002c02d80b3003214ec19a8233002203245c44019801200040d38557000a1b1c009800b00b602ccb308653045a0dac5d98a470d1a36aa009c0090d8e00040d396630c6a18bc00a8ddd29c2363a007c029000a1b1c00081a70012155c005805b000e003c05a802f02e202743e3887d001a4ab4c03872106ca196c4f385de801f002400286c70002069c2ab800b00b602ccb4396610c92196c008800f0bbd00460148005045a220c3e38001034e00242ab86c7001659842fd8335000e0c346f089e7001a0ccc24281e702ba049c3c087d706e60184019903480130014001805b030e002409a81bf25961a340c840098052001400681e7000604dc02d818703d600040d38007016a00bc1d7870f03260d94441887d002e1f1c40c92bf002a279cc70946b040605ec0c295c52ead001608680090756000487f8081000a14fc0c140098052001cc038018800b00340148013001202ec00880050029004601480130012079c00383af000243fc0408365003614c429f801f005e00fc008808e803f000429f81ce802300fc36381db0002220c43e8833255a1744058800b336a004200dc029000e079c1d7800121fe00c2009c029009600340f3801b0121004600085df03c2081c42d86c71792598c5e340098052001c004808b075d002600090ff021a0eac00080810a6217dc00080b30146072c02986c31f761b4c2ab886d10664ab40b893470af9000606c8001001900160148007018643e40ad400183920004002801100be004c017810f03c2009400f800900e1007e00185532a76224c38d882100be079c076801f2fc215f200fc00302f6139c00a87a5090e000c3d28a8f091210c400f402580060094224401f8006196c3188a8f1db610b413a40138052001cc038017028e00a4017814503ce001c05f96c9060e075c28481ad035201e2008c0030aa6004402d801f0026005401381170052001cc03806b01820402013c0290a8e02e400f805b0006001c05998070d860d940358ed9018216f4ae780ca8027000c2a9853301da004a00fc0030cb2194c03184da802714cc013805b002621e476d801f04e20b22013c00311260a6c7a3843a803f016c00988790006154ca028edb04e210dc01b8058802711ac19140118006154c009857d0cb2109400f88931122223c3e38833004600441b4847500a6025c01d80c480231b0c00186cf11e6141c00882f1086211d4164830b1482162c31982090912121c424833104e609bc01a401180060c3400880d5078e025a011c003095a12dc2228449264610da00fc0030cb2372c39086db07d9004e01481e7009d0016000842b000a0ca400981e5031a03842d582eb2c1e1062009c001000a0ca4001842b0d9e016c0138367091e19d420c889305d65014c4b40058002000c215805f084e00bc1b38465002e19d400a99fb05d50006002801302ca004c0008005003e14d4011805f032e00bc4c281dc8047017c0ce8197005e0e6c0ee401f802600040028131005214d4003801f00ba006cc11920f24823e5414a401f8a6a014444187c703aa06740c7836911120412009c001000a004c00f80230a6a014444187c70d8e00ac0d5819301c604cc03d8106805714d42a8887d10324e9c34c86910d1606d408a8425110a21f44cf88190d2a1224243851f04ea37744ba40238052079c003846b014d007e0098001000a05d40c2816b0d7e007c08f805f016a05dc1ca8944803f00a4002800102d6079c31b80a900ea0c2c4fe801b031a1452009c005009600bc00f802f009600140e485350aa2109401687e50f2602340e580390d8e00aca828ddd00261954b2d888510fa122442488190a3e008c1bf8095030100e602581cb0a6a00aca8280f90232071c026402d800a00b4015c029000e57f40b9811d084a154429a80d30096079c0e5950510fa206428f817b08d60054015850b1d1e2852015c5470916027c35280391c5a0504015403989160284972402d800a023421285510a6a012c016851f1042221c0e59504805b14d402582bb0396541401183a306fe21f46ee98890232071c34680f88047151c9204001805200140f384c7000e0cd402d81450d8e000415d802f0396411c01c80230a6a11ac0168015074a151c86d920f22da03bc09c4023800200bc011402d8d8e00bc02d81cb208e00e4016808c8073070c02d819701ae04c2016c5350fce1e24363814500b60cd426395010a8e072c823887d007220642a893a7091204ec869400180b600140f380010a6a00b40e5950510fa206401e80150a8e00e42a884250a3e05ec052403d8a6a016c01681cb2a0a11ac01cc131032e070c06b402d802e005423580290d8e5184442863500b6065c0cc8277215e03a40cd40178052005a000c0290d8e))) (q (ReplayFast.packedGroup 5 0x47c965806d01f500360038003016a495a005c00700060024002805b0a6a026c0ac998b0225001e0068001000e15342ab85530ab257546994007800a079c000800b00b6003c0088013002e0064390888f0fb6007c003802f03a20c940518098800f00a400f801d10da005c0098011061a002400281e70002016c003801b08aa0f44acd85d50256028c0bd980702ce075c1bb80f5028d007e00780110026005c00e886d003e000400580190e42223c9ac830d00121b0c0f386f901ee59c40bd81d0803f00a400486c303ce0004003842101ba174200cc01d10da005c0098011061a003c00486c3000a079c000800b0df217fc2fd86490cb2196c329801903a205ec0119317003e16f407540238002114200fc4830089007600b8013001e00240f38001255a19d40e8817b08a265ac1b3401780220004005801710de21b43a892ad297e581a00bc029002200241ca959b061a003c36181e70002002c003801f016a00bc1d792b902e2015c1b287c70dea1744196832f002e141c602892b180e042c00e848702fe081401a401f802200241ca8013061a003c36181e70002002c6ee90472cc221f430092bf070605ec0c180408027004400486c30026223c3a8801f072a052caaf401f8052004c448883300121b0c0f3800700360ebc0148009000a00041b28351055617442de812107a1006e01480090d860004003980706ca1744a4682ca8027004400780090002002c33a93ab0e4263942fd8649002600641f28029000a016c003812b0466571c0f682d701ca201c05b401980120014000846108ca1154375850100c9004e002801306a200a40f380f080270044000800b0e4217c4b03888310661924c7293ab002600a400486c303ce001c00c85bd01ba0aaa00cc0290195004e0148005000e043405d80df05b2048459f89370d1a3062008c0110052043400980df0c120024361800503ce0004005805b000e13f416f813f060e0d9420986f508124d2443640138052003c00281e70002001c00882df002604f418340138052000427e80050016002402d8649018e1c841b588911066040c6558cc50592084465c40118052003c00486c3000a0004005805b000e601c008837727561c84009836b0cb604842ef98d90159004e000800b000a016c9d5872106d6196c11985de802300a4448883303ce0024002805b0002001cc03808106ca151c2e8801508664cec65b400f80520a4c307853f03ce000400940098052001402d8001034e00240058557001e10dc1868011017600bc1f48f2f0baa223c0bd9359001a079c27385930a7e004e02a80808023003c002805b0002069c00485570016) (q (ReplayFast.packedGroup 2 0x7141298371081a11e49d0400b800e0004002848d0042005423581a0800b0014003800300b600040e781830016067c0d181a102da0e5429a950508d600542a3800d02121a3408d400b8002060c0e7800700060024005801508d6509c0b2400b80121b4c0028007000607ac02d8547001607dc0db8177001a) (ReplayFast.packedGroup 1 0x20014001854d2baa07ba001c007000600240008005091a008400a94f9110e1d4c44188330a7207ac005850108d64c5c2e885890386)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38452 : (runProg 6 (evenMask 217) (s38452,get4 s38452 0) p38452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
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
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h26 h40 h48 h64 h78 h90 h94 h95 h96 h103 h106 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38452 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3682,Z7018,(R u1 Z8 1)⟩,⟨Z859,Z4607,Z7641,Z859⟩,⟨(R u4 Z1827 4),(R Z5266 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2729 53),Z6058,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3875,Z7155,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),(R Z4904 u15 15),(R Z7817 u64 64),(R u117 Z1058 117)⟩,⟨Z2083,(R Z5498 u114 114),Z2083,Z2083⟩,⟨(R Z2909 u104 104),(R Z6316 u95 95),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z384 u104 104),Z4172,Z7318,(R Z384 u104 104)⟩,⟨(R u96 Z1223 96),(R Z5025 u15 15),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u48 Z2248 48),Z5676,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6541 u94 94),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4401,Z7479,(R (R Z620 u14 14) u15 15)⟩,⟨Z1469,(R Z5140 u103 103),Z1469,Z1469⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z5811 u124 124),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨Z3418,Z6785,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z7048,(R u65 Z27 65)⟩,⟨Z942,(R Z4639 u124 124),(R (R Z7688 u94 94) u95 95),Z942⟩,⟨(R u53 Z1874 53),(R Z5302 u114 114),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2751 117),(R Z6130 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3958,Z7195,(R u65 Z212 65)⟩,⟨Z1101,(R (R Z4926 u15 15) u103 103),Z1101,Z1101⟩,⟨(R u106 Z2166 106),Z5528,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2932 121),Z6350,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4200,Z7400,(R u65 Z431 65)⟩,⟨(R u26 Z1294 26),(R (R Z5048 u15 15) u124 124),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2321,(R Z5699 u124 124),Z2321,Z2321⟩,⟨(R Z3232 u64 64),(R Z6584 u95 95),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z651,Z4480,Z7509,Z651⟩,⟨Z1571,(R Z5169 u124 124),Z1571,Z1571⟩,⟨Z2613,Z5834,Z2613,Z2613⟩,⟨Z3483,(R (R Z6855 u64 64) u95 95),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3792,(R Z7081 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),Z4694,(R (R Z7737 u94 94) u95 95),(R u4 Z973 4)⟩,⟨Z1933,(R Z5428 u124 124),Z1933,Z1933⟩,⟨(R u117 Z2787 117),Z6202,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4088 u15 15),Z7235,(R u78 Z269 78)⟩,⟨Z1137,(R (R Z4963 u15 15) u124 124),Z1137,Z1137⟩,⟨(R u106 Z2186 106),Z5557,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2948 57),(R Z6410 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z532,(R Z4242 u124 124),Z7426,Z532⟩,⟨Z1349,Z5069,Z1349,Z1349⟩,⟨(R u78 Z2383 78),(R (R Z5726 u103 103) u114 114),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u96 Z3305 96),Z6646,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4506,(R Z7536 u95 95),(R (R u78 Z704 78) u94 94)⟩,⟨(R u1 Z1677 1),(R Z5191 u124 124),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2668,Z5865,Z2668,Z2668⟩,⟨Z3548,Z6914,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3833,(R Z7119 u95 95),(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),Z4715,(R (R Z7768 u64 64) u94 94),(R u68 Z1012 68)⟩,⟨(R u40 Z1982 40),(R Z5462 u103 103),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u117 Z2834 117),Z6278,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4118 u15 15),Z7268,(R u4 Z335 4)⟩,⟨(R Z1181 u95 95),(R (R Z4996 u15 15) u114 114),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2222,Z5580,Z2222,Z2222⟩,⟨(R u57 Z3015 57),Z6484,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4358 u124 124),(R Z7450 u94 94),(R u4 Z563 4)⟩,⟨(R Z1392 u95 95),Z5106,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2418,(R Z5748 u103 103),Z2418,Z2418⟩,⟨Z3359,Z6716,Z3359,Z3359⟩⟩,⟨⟨(R Z757 u95 95),(R Z4538 u103 103),(R (R Z7588 u94 94) u95 95),(R Z757 u95 95)⟩,⟨Z1765,(R Z5232 u124 124),Z1765,Z1765⟩,⟨Z2698,Z5982,Z2698,Z2698⟩,⟨Z3596,(R Z6970 u64 64),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R Z7030 u64 64),(R u1 Z13 1)⟩,⟨(R u26 Z882 26),Z4614,(R Z7649 u94 94),(R u26 Z882 26)⟩,⟨(R u4 Z1834 4),Z5281,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),Z6070,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3879,Z7168,(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),(R (R Z4910 u15 15) u103 103),Z7830,(R u117 Z1065 117)⟩,⟨(R u57 Z2102 57),Z5502,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2916 57),Z6324,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4178 u124 124),(R Z7352 u64 64),(R u1 Z395 1)⟩,⟨Z1235,(R (R Z5030 u15 15) u114 114),Z1235,Z1235⟩,⟨(R u106 Z2270 106),(R Z5681 u114 114),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3175,(R Z6553 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u78 Z626 78),Z4408,Z7483,(R u78 Z626 78)⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5145 u103 103) u124 124),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z5815 u124 124),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,⟨Z3425,Z6795,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,Z7066,(R u65 Z31 65)⟩,⟨Z950,Z4646,(R (R Z7696 u64 64) u94 94),Z950⟩,⟨(R u53 Z1891 53),(R Z5307 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2755 53),Z6142,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4055 u15 15),Z7200,(R u65 Z219 65)⟩,⟨Z1115,(R Z4932 u15 15),Z1115,Z1115⟩,⟨(R u106 Z2174 106),(R Z5534 u103 103),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2936 121),(R Z6362 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4212 u103 103),Z7407,(R u78 Z467 78)⟩,⟨(R u26 Z1302 26),(R Z5052 u15 15),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2344,Z5703,Z2344,Z2344⟩,⟨Z3237,(R (R Z6600 u64 64) u95 95),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z683 78),(R Z4491 u114 114),(R Z7513 u95 95),(R u78 Z683 78)⟩,⟨(R u96 Z1650 96),(R Z5179 u114 114),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2639,(R Z5853 u114 114),Z2639,Z2639⟩,⟨Z3500,(R Z6883 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3800,Z7091,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),(R Z4700 u124 124),(R Z7744 u94 94),(R u4 Z982 4)⟩,⟨Z1942,Z5445,Z1942,Z1942⟩,⟨Z2806,Z6222,Z2806,Z2806⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4100 u15 15) u114 114),Z7243,(R Z302 u15 15)⟩,⟨Z1155,(R (R Z4968 u15 15) u103 103),Z1155,Z1155⟩,⟨Z2191,Z5562,Z2191,Z2191⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6430,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨Z541,Z4250,Z7432,Z541⟩,⟨Z1365,Z5088,Z1365,Z1365⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z5730 u103 103),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3321,Z6680,Z3321,Z3321⟩⟩,⟨⟨Z736,Z4511,(R Z7551 u64 64),Z736⟩,⟨(R u65 Z1700 65),Z5214,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,(R Z5869 u124 124),Z2673,Z2673⟩,⟨Z3568,Z6935,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3840,(R Z7127 u64 64),(R u4 Z157 4)⟩,⟨Z1018,Z4720,(R Z7787 u95 95),Z1018⟩,⟨Z2003,Z5477,Z2003,Z2003⟩,⟨(R u117 Z2847 117),Z6296,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4124,(R Z7277 u64 64),(R u4 Z345 4)⟩,⟨Z1198,(R Z5000 u15 15),Z1198,Z1198⟩,⟨Z2228,(R Z5584 u124 124),Z2228,Z2228⟩,⟨(R u121 Z3039 121),(R Z6493 u94 94),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4366,(R Z7454 u95 95),(R u68 Z577 68)⟩,⟨(R u26 Z1398 26),Z5111,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2446,(R Z5752 u103 103),Z2446,Z2446⟩,⟨Z3376,Z6734,Z3376,Z3376⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z4543 u103 103) u124 124),(R Z7595 u94 94),(R u96 Z790 96)⟩,⟨Z1789,Z5249,Z1789,Z1789⟩,⟨(R Z2715 u114 114),Z5998,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3613,Z6990,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,Z7034,(R u1 Z18 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z4620,(R Z7658 u95 95),(R (R Z915 u90 90) u114 114)⟩,⟨(R u68 Z1848 68),Z5288,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6106,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z182 1),Z3883,Z7185,(R u1 Z182 1)⟩,⟨Z1076,(R Z4916 u15 15),Z7844,Z1076⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5506 u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2921 57),Z6334,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4182,(R Z7366 u95 95),(R u1 Z402 1)⟩,⟨(R u57 Z1250 57),(R Z5034 u15 15),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2299,Z5685,Z2299,Z2299⟩,⟨(R Z3182 u64 64),(R Z6560 u94 94),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4414,(R Z7487 u64 64),(R u78 Z631 78)⟩,⟨(R Z1499 u95 95),(R Z5159 u114 114),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5826 u114 114),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3441,(R Z6805 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3776,(R Z7072 u94 94),Z35⟩,⟨Z958,(R Z4678 u114 114),Z7708,Z958⟩,⟨(R u117 Z1907 117),(R Z5311 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2759 53),Z6162,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4068 u15 15),Z7211,(R Z250 u14 14)⟩,⟨(R Z1124 u94 94),(R Z4936 u15 15),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u106 Z2178 106),(R (R Z5539 u103 103) u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2940 121),Z6382,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z493,Z4224,Z7412,Z493⟩,⟨(R u26 Z1312 26),(R Z5056 u15 15),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2348,Z5707,Z2348,Z2348⟩,⟨Z3258,Z6618,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z691 78),Z4498,(R Z7521 u64 64),(R u78 Z691 78)⟩,⟨(R u96 (R (R Z1654 u94 94) u95 95) 96),Z5183,(R u96 (R (R Z1654 u94 94) u95 95) 96),(R u96 (R (R Z1654 u94 94) u95 95) 96)⟩,⟨Z2659,(R (R Z5857 u114 114) u124 124),Z2659,Z2659⟩,⟨Z3527,Z6898,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3806,Z7096,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z989 4),Z4707,(R Z7759 u94 94),(R u4 Z989 4)⟩,⟨(R Z1971 u104 104),(R Z5451 u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2810 53),Z6236,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z315,(R Z4107 u15 15),(R (R Z7248 u94 94) u95 95),Z315⟩,⟨Z1165,(R Z4974 u15 15),Z1165,Z1165⟩,⟨Z2204,(R Z5572 u114 114),Z2204,Z2204⟩,⟨(R u57 Z3001 57),(R Z6446 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z546,(R Z4327 u103 103),Z7439,Z546⟩,⟨Z1375,Z5094,Z1375,Z1375⟩,⟨(R u48 Z2403 48),(R (R (R Z5740 u103 103) u114 114) u124 124),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3331,Z6692,Z3331,Z3331⟩⟩,⟨⟨Z744,(R Z4521 u103 103),Z7567,Z744⟩,⟨(R Z1734 u42 42),Z5220,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2680,Z5895,Z2680,Z2680⟩,⟨Z3577,Z6943,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3860,(R Z7134 u94 94),(R u68 Z162 68)⟩,⟨(R u53 Z1032 53),(R Z4724 u124 124),(R (R Z7793 u64 64) u95 95),(R u53 Z1032 53)⟩,⟨(R u40 Z2036 40),Z5484,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2894,Z6304,Z2894,Z2894⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z4143,Z7288,(R u40 (R u4 Z352 4) 40)⟩,⟨(R Z1208 u32 32),(R (R (R Z5006 u15 15) u103 103) u114 114),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2236,(R Z5655 u103 103),Z2236,Z2236⟩,⟨(R Z3073 u64 64),Z6518,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4375,(R Z7459 u95 95),(R u68 Z587 68)⟩,⟨(R u26 Z1410 26),(R Z5127 u103 103),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R (R Z2451 u103 103) u112 112),Z5795,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3385,Z6746,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z814 1),(R Z4549 u103 103),(R Z7603 u95 95),(R u1 Z814 1)⟩,⟨(R Z1813 u103 103),(R Z5255 u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2721 53),Z6018,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3635,(R Z6998 u94 94),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z7040,(R u65 Z23 65)⟩,⟨Z935,Z4634,Z7678,Z935⟩,⟨(R u68 Z1860 68),(R Z5298 u114 114),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z6116,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3907,Z7191,(R u65 Z202 65)⟩,⟨Z1090,(R Z4920 u15 15),(R Z7850 u64 64),Z1090⟩,⟨(R u121 Z2126 121),Z5523,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z6342,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4186,(R Z7391 u64 64),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5044 u15 15) u114 114) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,(R (R Z5695 u114 114) u124 124),Z2313,Z2313⟩,⟨(R Z3207 u94 94),(R (R Z6566 u64 64) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u78 Z635 78),Z4420,(R Z7500 u64 64),(R u78 Z635 78)⟩,⟨(R u26 Z1518 26),Z5163,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2576,Z5830,Z2576,Z2576⟩,⟨Z3469,Z6831,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3784,Z7077,(R u4 (R u1 Z39 1) 4)⟩,⟨Z967,(R Z4686 u114 114),Z7728,Z967⟩,⟨Z1924,Z5423,Z1924,Z1924⟩,⟨(R u53 Z2763 53),Z6178,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4077 u15 15) u103 103),Z7224,(R u78 Z256 78)⟩,⟨(R Z1128 u94 94),(R Z4957 u15 15),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2182 106),(R Z5553 u114 114),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2944 121),(R Z6398 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z518 u15 15),Z4236,Z7418,(R Z518 u15 15)⟩,⟨Z1344,Z5064,Z1344,Z1344⟩,⟨(R u48 Z2362 48),(R Z5721 u103 103),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R Z3263 u95 95),Z6634,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4502 u124 124),(R Z7528 u94 94),(R u78 Z700 78)⟩,⟨(R u96 (R Z1658 u94 94) 96),(R Z5187 u124 124),(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2663,(R (R Z5861 u114 114) u124 124),Z2663,Z2663⟩,⟨Z3540,Z6904,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3827,Z7107,(R u4 Z146 4)⟩,⟨(R u68 Z1004 68),(R Z4711 u124 124),(R Z7764 u94 94),(R u68 Z1004 68)⟩,⟨Z1975,(R (R Z5458 u103 103) u114 114),Z1975,Z1975⟩,⟨(R u53 Z2820 53),(R Z6256 u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z330 u103 103),(R Z4113 u15 15),(R (R Z7256 u64 64) u94 94),(R Z330 u103 103)⟩,⟨(R Z1177 u95 95),(R Z4978 u15 15),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2216,(R Z5576 u114 114),Z2216,Z2216⟩,⟨(R u57 Z3011 57),(R Z6458 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4352,(R (R Z7444 u94 94) u95 95),(R u4 Z555 4)⟩,⟨(R Z1388 u95 95),Z5100,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u48 Z2409 48),(R (R Z5744 u103 103) u124 124),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,Z6704,Z3352,Z3352⟩⟩,⟨⟨Z753,(R (R Z4532 u103 103) u114 114),(R Z7578 u94 94),Z753⟩,⟨(R u106 Z1740 106),Z5226,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2689,Z5966,Z2689,Z2689⟩,⟨Z3589,(R Z6961 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3866,(R Z7143 u95 95),(R u68 Z166 68)⟩,⟨(R u53 Z1041 53),Z4729,Z7800,(R u53 Z1041 53)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5494 u114 114),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2903,(R Z6309 u94 94),Z2903,Z2903⟩⟩,⟨⟨(R u68 Z366 68),(R Z4166 u114 114),(R Z7292 u64 64),(R u68 Z366 68)⟩,⟨(R u96 Z1216 96),(R (R Z5010 u15 15) u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2240,(R (R Z5660 u103 103) u124 124),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6533 u94 94) u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z595,Z4388,Z7465,Z595⟩,⟨(R (R Z1444 u90 90) u124 124),Z5134,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u48 Z2458 48),(R Z5806 u114 114),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3412,Z6776,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z845 65),Z4590,(R Z7631 u64 64),(R u65 Z845 65)⟩,⟨(R Z1817 u103 103),(R (R Z5262 u103 103) u114 114),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2725 53),Z6030,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3644,(R (R Z7008 u64 64) u95 95),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3683,Z7020,(R u1 Z9 1)⟩,⟨Z864,Z4608,(R Z7642 u64 64),Z864⟩,⟨(R u4 Z1828 4),(R Z5267 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2731 53),(R Z6061 u94 94),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3876,Z7156,(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R Z4906 u15 15),Z7824,(R u117 Z1059 117)⟩,⟨(R u57 Z2095 57),Z5499,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2910 u104 104),Z6318,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z387,Z4174,(R Z7322 u94 94),Z387⟩,⟨(R u96 Z1226 96),(R (R Z5026 u15 15) u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u48 Z2249 48),(R Z5677 u124 124),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z6542 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4403,Z7480,(R (R Z621 u14 14) u15 15)⟩,⟨Z1472,(R (R Z5142 u103 103) u114 114),Z1472,Z1472⟩,⟨(R u48 Z2467 48),Z5812,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3420,Z6790,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z7049,(R u65 Z28 65)⟩,⟨Z943,(R Z4640 u124 124),(R Z7693 u94 94),Z943⟩,⟨(R u53 Z1879 53),Z5303,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2752 117),(R Z6132 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3959,Z7197,(R u65 Z213 65)⟩,⟨Z1105,(R Z4928 u15 15),Z1105,Z1105⟩,⟨(R u106 Z2169 106),(R Z5529 u124 124),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2933 121),Z6354,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z436,Z4206,(R Z7401 u94 94),Z436⟩,⟨(R u26 Z1296 26),(R Z5049 u15 15),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2325,Z5700,Z2325,Z2325⟩,⟨(R Z3233 u64 64),(R Z6592 u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4482,Z7510,(R u78 Z679 78)⟩,⟨(R (R Z1577 u15 15) u32 32),Z5170,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨Z2623,(R Z5835 u124 124),Z2623,Z2623⟩,⟨Z3486,Z6860,Z3486,Z3486⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z7084,Z88⟩,⟨(R u4 Z976 4),Z4695,(R (R Z7738 u94 94) u95 95),(R u4 Z976 4)⟩,⟨(R u40 Z1935 40),Z5429,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u117 Z2788 117),Z6206,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4091 u15 15),(R Z7237 u64 64),(R u78 Z274 78)⟩,⟨Z1138,(R Z4964 u15 15),Z1138,Z1138⟩,⟨(R u106 Z2187 106),Z5558,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 (R u26 Z2950 26) 57),(R Z6414 u95 95),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨Z535,(R Z4243 u124 124),Z7429,Z535⟩,⟨Z1358,(R Z5070 u124 124),Z1358,Z1358⟩,⟨(R u78 Z2384 78),(R Z5727 u103 103),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z6650 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z732,Z4507,(R Z7537 u95 95),Z732⟩,⟨(R u65 Z1689 65),Z5192,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,(R Z5866 u124 124),Z2670,Z2670⟩,⟨Z3550,(R Z6916 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3835,Z7123,(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),Z4716,(R Z7773 u95 95),(R u68 Z1013 68)⟩,⟨(R u40 Z1984 40),(R Z5463 u103 103),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u117 Z2836 117),Z6284,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4119 u15 15),Z7269,(R u4 Z339 4)⟩,⟨Z1182,(R Z4997 u15 15),Z1182,Z1182⟩,⟨Z2223,(R Z5581 u124 124),Z2223,Z2223⟩,⟨(R u121 Z3036 121),Z6486,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4359 u124 124),(R Z7451 u94 94),(R u4 Z564 4)⟩,⟨(R Z1393 u95 95),Z5107,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2439,(R Z5749 u103 103),Z2439,Z2439⟩,⟨Z3372,(R Z6730 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z758,(R Z4539 u103 103),(R Z7592 u94 94),Z758⟩,⟨Z1782,Z5233,Z1782,Z1782⟩,⟨Z2699,Z5986,Z2699,Z2699⟩,⟨Z3606,Z6978,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,Z7031,(R u1 Z14 1)⟩,⟨Z887,Z4616,(R Z7650 u94 94),Z887⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5282 u124 124),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u117 Z2738 117),Z6086,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z175,Z3880,(R Z7169 u64 64),Z175⟩,⟨(R u117 Z1067 117),(R Z4912 u15 15),(R Z7831 u64 64),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5503 u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2917 57),Z6329,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4179 u124 124),(R Z7358 u94 94),(R u1 Z396 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5031 u15 15),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u106 Z2272 106),Z5682,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3179 u64 64),(R Z6554 u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4410 u124 124),Z7484,(R u78 Z627 78)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5146 u103 103),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5816,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,(R Z6796 u94 94),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,Z7068,(R u65 Z32 65)⟩,⟨Z952,Z4647,(R Z7701 u95 95),Z952⟩,⟨Z1893,Z5308,Z1893,Z1893⟩,⟨(R u53 Z2756 53),Z6150,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z225,(R Z4056 u15 15),(R Z7201 u64 64),Z225⟩,⟨Z1118,(R Z4933 u15 15),Z1118,Z1118⟩,⟨(R u106 Z2175 106),(R (R Z5536 u103 103) u114 114),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2937 121),(R Z6366 u95 95),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u106 Z470 106),Z4219,Z7408,(R u106 Z470 106)⟩,⟨(R u26 Z1305 26),(R Z5053 u15 15),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2345,Z5704,Z2345,Z2345⟩,⟨Z3242,Z6602,Z3242,Z3242⟩⟩,⟨⟨(R u78 Z685 78),(R Z4492 u114 114),Z7514,(R u78 Z685 78)⟩,⟨(R u96 Z1651 96),(R (R Z5180 u114 114) u124 124),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2645,(R (R Z5854 u114 114) u124 124),Z2645,Z2645⟩,⟨Z3501,Z6886,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3801,Z7092,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z4702,(R (R Z7747 u64 64) u94 94),(R u4 Z984 4)⟩,⟨Z1957,Z5446,Z1957,Z1957⟩,⟨(R u53 Z2807 53),Z6224,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4104 u15 15),Z7244,(R Z303 u15 15)⟩,⟨Z1156,(R Z4970 u15 15),Z1156,Z1156⟩,⟨Z2194,(R Z5563 u124 124),Z2194,Z2194⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6434,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z543,Z4252,(R Z7433 u64 64),Z543⟩,⟨Z1367,Z5090,Z1367,Z1367⟩,⟨(R u78 Z2394 78),(R Z5731 u103 103),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3323,Z6682,Z3323,Z3323⟩⟩,⟨⟨Z738,Z4512,Z7562,Z738⟩,⟨Z1706,Z5217,Z1706,Z1706⟩,⟨Z2677,(R Z5870 u124 124),Z2677,Z2677⟩,⟨Z3572,(R Z6936 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3854,(R (R Z7128 u94 94) u95 95),(R u4 Z158 4)⟩,⟨Z1023,(R Z4721 u124 124),(R Z7788 u95 95),Z1023⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5478 u124 124),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2859,Z6298,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z346 4),Z4130,Z7284,(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),(R Z5001 u15 15),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2232,(R Z5585 u124 124),Z2232,Z2232⟩,⟨(R u121 Z3040 121),(R Z6494 u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4368,(R Z7456 u95 95),(R u68 Z580 68)⟩,⟨Z1403,(R Z5112 u124 124),Z1403,Z1403⟩,⟨(R (R Z2448 u103 103) u112 112),Z5792,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3380,Z6737,Z3380,Z3380⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z4544 u103 103) u124 124),(R (R Z7596 u64 64) u94 94),(R u96 Z792 96)⟩,⟨Z1793,Z5250,Z1793,Z1793⟩,⟨(R (R Z2716 u114 114) u124 124),Z6002,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,⟨Z3620,(R Z6991 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R Z7035 u64 64),(R u65 Z20 65)⟩,⟨(R (R Z916 u90 90) u114 114),(R Z4626 u114 114),(R (R Z7659 u64 64) u95 95),(R (R Z916 u90 90) u114 114)⟩,⟨(R u68 Z1853 68),(R Z5289 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),Z6110,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3884,Z7188,(R u1 Z186 1)⟩,⟨Z1081,(R Z4917 u15 15),(R Z7845 u64 64),Z1081⟩,⟨(R u121 Z2121 121),(R Z5507 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z6336,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4183,(R Z7367 u95 95),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),(R Z5035 u15 15),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2302,Z5686,Z2302,Z2302⟩,⟨Z3183,(R Z6561 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u78 Z632 78),Z4415,(R Z7488 u64 64),(R u78 Z632 78)⟩,⟨(R u26 Z1505 26),Z5160,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5827 u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3443,Z6818,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R Z7073 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z961,(R Z4679 u114 114),Z7716,Z961⟩,⟨(R u117 Z1914 117),Z5312,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),(R Z6166 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z251,(R Z4074 u15 15),Z7212,Z251⟩,⟨Z1125,(R Z4952 u15 15),Z1125,Z1125⟩,⟨(R u106 Z2179 106),(R Z5540 u103 103),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 Z2941 121),Z6386,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4230 u114 114),(R Z7413 u94 94),(R Z514 u15 15)⟩,⟨(R u26 Z1313 26),Z5058,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u48 Z2350 48),(R Z5717 u103 103),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3259 u95 95),Z6620,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u78 Z693 78),Z4499,(R (R Z7522 u94 94) u95 95),(R u78 Z693 78)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R Z5184 u124 124),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2660,(R Z5858 u114 114),Z2660,Z2660⟩,⟨Z3530,Z6899,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3809,(R Z7098 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z990 4),Z4708,(R Z7760 u94 94),(R u4 Z990 4)⟩,⟨(R Z1972 u104 104),Z5452,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2817 53),Z6238,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z321,(R Z4108 u15 15),(R Z7253 u94 94),Z321⟩,⟨Z1167,(R Z4975 u15 15),Z1167,Z1167⟩,⟨Z2207,(R Z5573 u114 114),Z2207,Z2207⟩,⟨(R u57 Z3002 57),Z6450,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4328 u103 103),Z7440,(R u4 Z548 4)⟩,⟨Z1377,(R Z5096 u114 114),Z1377,Z1377⟩,⟨(R u48 Z2404 48),(R (R Z5741 u103 103) u114 114),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3337,Z6694,Z3337,Z3337⟩⟩,⟨⟨Z746,(R Z4522 u103 103),Z7574,Z746⟩,⟨(R Z1736 u42 42),Z5221,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2681,(R Z5914 u94 94),Z2681,Z2681⟩,⟨Z3579,Z6944,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3861,(R Z7135 u94 94),(R u68 Z163 68)⟩,⟨(R u53 Z1033 53),(R Z4726 u124 124),(R Z7794 u95 95),(R u53 Z1033 53)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5485 u124 124),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2896,Z6305,Z2896,Z2896⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),(R Z4146 u103 103),(R Z7289 u64 64),(R u40 (R u4 Z353 4) 40)⟩,⟨(R u96 Z1210 96),(R (R Z5007 u15 15) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2237,(R (R Z5657 u103 103) u114 114),Z2237,Z2237⟩,⟨(R Z3074 u64 64),Z6520,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4376,(R (R Z7460 u64 64) u95 95),(R u68 Z589 68)⟩,⟨(R Z1419 u32 32),Z5129,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2452 u103 103) u112 112),(R Z5803 u114 114),(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3386,Z6749,Z3386,Z3386⟩⟩,⟨⟨Z833,(R Z4550 u103 103),(R (R Z7604 u64 64) u95 95),Z833⟩,⟨(R Z1814 u103 103),Z5256,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2722 53),Z6020,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3639,(R Z6999 u94 94),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,Z7042,(R u65 Z24 65)⟩,⟨Z938,Z4635,(R Z7681 u64 64),Z938⟩,⟨(R u68 Z1864 68),(R Z5299 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),Z6122,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3914,(R Z7192 u94 94),(R u65 Z206 65)⟩,⟨Z1093,(R Z4922 u15 15),(R Z7851 u64 64),Z1093⟩,⟨(R u121 Z2128 121),Z5524,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z6344,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4187,(R Z7397 u64 64),(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),(R (R Z5045 u15 15) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2316,(R Z5696 u114 114),Z2316,Z2316⟩,⟨(R Z3208 u94 94),(R (R Z6568 u64 64) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z637,(R Z4470 u103 103),Z7501,Z637⟩,⟨Z1564,Z5164,Z1564,Z1564⟩,⟨Z2581,Z5831,Z2581,Z2581⟩,⟨Z3470,(R Z6845 u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3786,Z7078,(R u68 (R u65 Z62 65) 68)⟩,⟨Z968,(R Z4688 u114 114),(R Z7729 u64 64),Z968⟩,⟨(R u40 Z1928 40),(R Z5425 u114 114),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u117 Z2781 117),Z6190,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4078 u15 15) u103 103),Z7225,(R u78 Z262 78)⟩,⟨Z1129,(R Z4958 u15 15),Z1129,Z1129⟩,⟨(R u106 Z2183 106),Z5554,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 Z2945 121),Z6402,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z519 u15 15),Z4238,Z7421,(R Z519 u15 15)⟩,⟨Z1346,Z5065,Z1346,Z1346⟩,⟨(R u106 Z2379 106),(R (R Z5722 u103 103) u124 124),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3292,Z6638,Z3292,Z3292⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z4503 u124 124),(R Z7529 u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u1 Z1663 1),Z5188,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z5862 u114 114),Z2665,Z2665⟩,⟨Z3545,Z6906,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3828,Z7114,(R u4 Z147 4)⟩,⟨(R u68 Z1006 68),(R Z4712 u124 124),(R (R Z7765 u64 64) u94 94),(R u68 Z1006 68)⟩,⟨(R Z1976 u104 104),(R Z5459 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2821 53),Z6262,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z332 u103 103),(R Z4114 u15 15),(R Z7261 u95 95),(R Z332 u103 103)⟩,⟨Z1178,(R (R Z4991 u15 15) u103 103),Z1178,Z1178⟩,⟨Z2217,Z5577,Z2217,Z2217⟩,⟨(R u57 Z3012 57),Z6462,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4354,(R Z7446 u94 94),(R u4 Z557 4)⟩,⟨(R Z1389 u95 95),Z5101,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2412,(R Z5745 u103 103),Z2412,Z2412⟩,⟨Z3353,(R Z6706 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z754 u95 95),(R Z4534 u103 103),Z7584,(R Z754 u95 95)⟩,⟨(R u106 Z1743 106),Z5227,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2690,Z5970,Z2690,Z2690⟩,⟨Z3591,(R Z6962 u95 95),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3868,(R (R Z7144 u64 64) u95 95),(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),Z4730,Z7801,(R u53 Z1043 53)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5495 u114 114),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R Z2906 u104 104),(R Z6310 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4167 u114 114),Z7304,(R u68 Z371 68)⟩,⟨(R u96 Z1217 96),(R (R Z5011 u15 15) u103 103),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2241,(R Z5661 u103 103),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6534 u94 94) u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z599,Z4392,Z7466,Z599⟩,⟨Z1447,(R Z5135 u124 124),Z1447,Z1447⟩,⟨(R u48 (R u40 Z2459 40) 48),Z5807,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3413,Z6777,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z849 65),(R Z4598 u114 114),(R Z7632 u64 64),(R u65 Z849 65)⟩,⟨Z1818,(R Z5263 u103 103),Z1818,Z1818⟩,⟨(R u53 Z2726 53),Z6042,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3649,Z7009,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3684,(R Z7021 u64 64),(R u1 Z11 1)⟩,⟨(R u26 Z873 26),(R Z4610 u124 124),(R (R Z7643 u94 94) u95 95),(R u26 Z873 26)⟩,⟨(R u40 (R u4 Z1831 4) 40),Z5277,(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u53 Z2735 53),(R Z6062 u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3877,Z7164,(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),(R Z4907 u15 15),Z7825,(R u117 Z1062 117)⟩,⟨(R u57 Z2099 57),(R Z5500 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2911 u104 104),Z6320,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u1 Z389 1),Z4175,(R Z7342 u64 64),(R u1 Z389 1)⟩,⟨(R u96 Z1228 96),(R Z5027 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u48 Z2259 48),Z5678,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6549 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4406,Z7481,(R (R Z622 u14 14) u15 15)⟩,⟨Z1473,(R Z5143 u103 103),Z1473,Z1473⟩,⟨(R u48 (R u40 Z2469 40) 48),Z5813,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨Z3422,Z6791,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z7050,(R u65 Z29 65)⟩,⟨Z945,Z4642,(R Z7694 u94 94),Z945⟩,⟨(R u53 Z1885 53),Z5305,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2753,(R Z6134 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z214 65),(R Z4050 u15 15),Z7198,(R u65 Z214 65)⟩,⟨Z1108,(R Z4929 u15 15),Z1108,Z1108⟩,⟨(R u106 Z2171 106),Z5530,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2934 121),Z6358,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z440,(R Z4210 u103 103),(R Z7402 u95 95),Z440⟩,⟨(R u26 Z1299 26),(R Z5050 u15 15),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2336,Z5701,Z2336,Z2336⟩,⟨(R Z3234 u64 64),(R Z6594 u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4484,(R Z7511 u64 64),(R u78 Z680 78)⟩,⟨(R (R Z1578 u15 15) u32 32),Z5171,(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2634,(R Z5836 u124 124),Z2634,Z2634⟩,⟨Z3495,Z6878,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3795,(R Z7086 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z4696,(R (R Z7739 u94 94) u95 95),(R u4 Z978 4)⟩,⟨(R u40 Z1937 40),Z5430,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u117 Z2789 117),Z6214,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z277,(R Z4092 u15 15),(R Z7238 u94 94),Z277⟩,⟨Z1146,(R Z4965 u15 15),Z1146,Z1146⟩,⟨(R u106 Z2188 106),(R Z5560 u114 114),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z2951 57),Z6418,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z538,Z4246,Z7430,Z538⟩,⟨Z1363,Z5071,Z1363,Z1363⟩,⟨(R u106 Z2391 106),(R Z5728 u103 103),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3317,Z6674,Z3317,Z3317⟩⟩,⟨⟨Z733,Z4508,(R (R Z7538 u64 64) u95 95),Z733⟩,⟨(R u65 Z1692 65),(R Z5211 u103 103),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,(R Z5867 u124 124),Z2671,Z2671⟩,⟨Z3563,(R Z6931 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3837,Z7124,(R u4 Z155 4)⟩,⟨(R u68 Z1015 68),Z4718,(R (R Z7775 u64 64) u95 95),(R u68 Z1015 68)⟩,⟨(R u40 Z1986 40),Z5473,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u117 Z2843 117),Z6286,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4120 u15 15),Z7274,(R u4 Z340 4)⟩,⟨Z1186,(R Z4998 u15 15),Z1186,Z1186⟩,⟨Z2224,Z5582,Z2224,Z2224⟩,⟨(R u121 Z3037 121),(R Z6490 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4362,(R (R Z7452 u64 64) u94 94),(R u4 Z566 4)⟩,⟨Z1394,(R Z5109 u114 114),Z1394,Z1394⟩,⟨Z2440,(R (R Z5750 u103 103) u124 124),Z2440,Z2440⟩,⟨Z3373,Z6731,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4540 u103 103),(R Z7593 u94 94),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1787,Z5234,Z1787,Z1787⟩,⟨(R (R Z2713 u114 114) u124 124),(R Z5989 u94 94),(R (R Z2713 u114 114) u124 124),(R (R Z2713 u114 114) u124 124)⟩,⟨Z3608,Z6980,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,Z7032,(R u1 Z16 1)⟩,⟨(R Z911 u90 90),Z4618,(R (R Z7651 u64 64) u94 94),(R Z911 u90 90)⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5283,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u117 Z2739 117),Z6094,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3881,(R Z7171 u64 64),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R Z4913 u15 15),(R Z7832 u64 64),(R u117 Z1069 117)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5504,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2918 57),Z6330,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4180 u124 124),(R Z7359 u94 94),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5032 u15 15),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2293 u112 112) u124 124),Z5683,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3180 u64 64),(R Z6556 u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4412 u124 124),(R Z7485 u64 64),(R u78 Z628 78)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5147 u103 103),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5824 u114 114),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,Z6798,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,Z7070,(R u65 Z33 65)⟩,⟨Z954,Z4648,(R Z7703 u95 95),Z954⟩,⟨(R u117 Z1903 117),Z5309,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2757 53),Z6154,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z228,(R Z4063 u15 15),Z7204,Z228⟩,⟨Z1121,(R (R Z4934 u15 15) u124 124),Z1121,Z1121⟩,⟨(R u106 Z2176 106),(R Z5537 u103 103),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2938 121),Z6370,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4220,Z7409,(R u106 (R u78 Z473 78) 106)⟩,⟨(R u26 Z1310 26),(R (R Z5054 u15 15) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2346,(R Z5705 u124 124),Z2346,Z2346⟩,⟨Z3243,Z6610,Z3243,Z3243⟩⟩,⟨⟨(R u78 Z687 78),Z4494,Z7518,(R u78 Z687 78)⟩,⟨(R u96 Z1652 96),(R Z5181 u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2649,(R Z5855 u114 114),Z2649,Z2649⟩,⟨Z3505,(R Z6892 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3803,Z7093,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),Z4704,(R Z7751 u94 94),(R u4 Z986 4)⟩,⟨Z1968,(R Z5448 u114 114),Z1968,Z1968⟩,⟨(R u53 Z2808 53),Z6226,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4105 u15 15),Z7245,(R Z306 u15 15)⟩,⟨Z1158,(R Z4971 u15 15),Z1158,Z1158⟩,⟨Z2196,Z5564,Z2196,Z2196⟩,⟨Z2999,Z6440,Z2999,Z2999⟩⟩,⟨⟨Z544,Z4322,(R Z7434 u94 94),Z544⟩,⟨Z1369,(R Z5091 u103 103),Z1369,Z1369⟩,⟨Z2401,(R (R Z5738 u103 103) u114 114),Z2401,Z2401⟩,⟨Z3325,(R Z6686 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z740,(R Z4518 u103 103),(R Z7565 u64 64),Z740⟩,⟨Z1712,Z5218,Z1712,Z1712⟩,⟨Z2678,Z5871,Z2678,Z2678⟩,⟨Z3574,Z6939,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3858,(R Z7132 u94 94),(R u68 Z160 68)⟩,⟨(R u53 Z1027 53),(R Z4722 u124 124),(R (R Z7790 u64 64) u95 95),(R u53 Z1027 53)⟩,⟨(R u40 Z2033 40),Z5480,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u40 Z2878 40),Z6300,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z4134,(R Z7286 u64 64),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1205,(R (R Z5003 u15 15) u103 103),Z1205,Z1205⟩,⟨Z2233,Z5586,Z2233,Z2233⟩,⟨(R u121 Z3041 121),Z6502,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4373,(R Z7457 u95 95),(R u68 Z581 68)⟩,⟨Z1404,Z5113,Z1404,Z1404⟩,⟨(R (R Z2449 u103 103) u112 112),(R Z5793 u124 124),(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3382,(R Z6738 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4546 u103 103),(R Z7598 u95 95),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1799,(R Z5252 u114 114),Z1799,Z1799⟩,⟨(R Z2717 u124 124),Z6010,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3632,(R (R Z6992 u94 94) u95 95),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R Z7036 u64 64),(R u65 Z21 65)⟩,⟨Z917,(R Z4628 u114 114),(R Z7666 u64 64),Z917⟩,⟨(R u68 Z1854 68),Z5290,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),Z6112,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z192 1),Z3885,Z7189,(R u1 Z192 1)⟩,⟨Z1087,(R (R Z4918 u15 15) u124 124),(R Z7847 u64 64),Z1087⟩,⟨(R u121 Z2123 121),Z5508,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z6338,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4184,Z7375,(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R Z5042 u15 15) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2304,(R Z5693 u114 114),Z2304,Z2304⟩,⟨Z3205,(R Z6562 u94 94),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z633 78),Z4416,(R Z7491 u94 94),(R u78 Z633 78)⟩,⟨(R u26 Z1507 26),Z5161,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5828,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3445,Z6826,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,Z7074,(R u4 (R u1 Z37 1) 4)⟩,⟨Z964,(R Z4680 u114 114),Z7724,Z964⟩,⟨(R u117 Z1917 117),Z5419,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6174,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4075 u15 15),Z7213,(R Z253 u14 14)⟩,⟨(R Z1126 u94 94),(R Z4954 u15 15),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2180 106),(R Z5541 u103 103),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2942 121),Z6392,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4232 u114 114),(R Z7414 u95 95),(R Z515 u15 15)⟩,⟨Z1341,Z5059,Z1341,Z1341⟩,⟨(R u48 Z2351 48),(R (R Z5719 u103 103) u114 114),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3260 u95 95),Z6622,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u78 Z696 78),Z4500,(R Z7523 u94 94),(R u78 Z696 78)⟩,⟨(R u96 (R (R Z1656 u94 94) u95 95) 96),Z5185,(R u96 (R (R Z1656 u94 94) u95 95) 96),(R u96 (R (R Z1656 u94 94) u95 95) 96)⟩,⟨Z2661,(R Z5859 u114 114),Z2661,Z2661⟩,⟨Z3531,(R Z6900 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3823,Z7105,(R u4 Z144 4)⟩,⟨(R u68 Z999 68),(R Z4709 u124 124),(R (R Z7762 u64 64) u94 94),(R u68 Z999 68)⟩,⟨(R Z1973 u104 104),Z5453,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2818 53),(R Z6253 u94 94),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z328,(R (R Z4110 u15 15) u124 124),(R Z7254 u94 94),Z328⟩,⟨Z1174,(R (R Z4976 u15 15) u124 124),Z1174,Z1174⟩,⟨Z2210,(R (R Z5574 u114 114) u124 124),Z2210,Z2210⟩,⟨(R u57 Z3003 57),(R Z6453 u94 94),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4340,Z7441,(R u4 Z551 4)⟩,⟨Z1381,Z5098,Z1381,Z1381⟩,⟨(R u48 Z2406 48),(R (R Z5742 u103 103) u114 114),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3341,(R Z6698 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z749,(R Z4524 u103 103),Z7576,Z749⟩,⟨(R Z1737 u42 42),Z5223,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2683,Z5958,Z2683,Z2683⟩,⟨Z3585,(R Z6945 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3862,(R (R Z7136 u64 64) u94 94),(R u68 Z164 68)⟩,⟨(R u53 Z1036 53),(R Z4727 u124 124),(R (R Z7795 u64 64) u95 95),(R u53 Z1036 53)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5486,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2898,Z6306,Z2898,Z2898⟩⟩,⟨⟨(R u68 Z361 68),(R Z4148 u103 103),Z7290,(R u68 Z361 68)⟩,⟨Z1212,(R (R Z5008 u15 15) u103 103),Z1212,Z1212⟩,⟨Z2238,(R Z5658 u103 103),Z2238,Z2238⟩,⟨(R Z3075 u64 64),Z6524,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4378 u103 103),Z7461,(R u68 Z590 68)⟩,⟨(R u96 Z1425 96),Z5130,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u48 Z2455 48),(R (R Z5804 u114 114) u124 124),(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3388,Z6753,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),(R Z4551 u103 103),(R Z7617 u64 64),(R u65 Z840 65)⟩,⟨Z1815,Z5257,Z1815,Z1815⟩,⟨(R u53 Z2723 53),Z6022,(R u53 Z2723 53),(R u53 Z2723 53)⟩,⟨Z3641,(R (R Z7000 u64 64) u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R Z7044 u95 95),(R u65 Z25 65)⟩,⟨Z940,Z4636,(R Z7684 u64 64),Z940⟩,⟨(R Z1865 u104 104),(R (R Z5300 u114 114) u124 124),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2748 117),Z6126,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z3930 u103 103),(R Z7193 u95 95),(R u65 Z207 65)⟩,⟨Z1098,(R Z4923 u15 15),Z1098,Z1098⟩,⟨(R u106 Z2163 106),(R Z5526 u114 114),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2930 121),(R Z6346 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4196,Z7398,(R u65 Z428 65)⟩,⟨(R Z1282 u90 90),(R (R Z5046 u15 15) u114 114),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2318,(R Z5697 u114 114),Z2318,Z2318⟩,⟨(R Z3209 u94 94),(R Z6570 u95 95),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z639,(R Z4472 u103 103),(R Z7502 u94 94),Z639⟩,⟨Z1566,(R Z5166 u114 114),Z1566,Z1566⟩,⟨Z2582,(R Z5832 u124 124),Z2582,Z2582⟩,⟨Z3471,(R (R Z6847 u64 64) u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3787,Z7079,(R u68 (R u65 Z63 65) 68)⟩,⟨Z969,(R Z4690 u114 114),(R Z7731 u64 64),Z969⟩,⟨Z1929,Z5426,Z1929,Z1929⟩,⟨(R u117 Z2782 117),(R Z6193 u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4079 u15 15) u103 103),(R Z7226 u64 64),(R u78 Z263 78)⟩,⟨Z1134,(R (R Z4960 u15 15) u114 114),Z1134,Z1134⟩,⟨(R u106 Z2184 106),Z5555,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2946,Z6406,Z2946,Z2946⟩⟩,⟨⟨Z525,Z4239,Z7423,Z525⟩,⟨Z1347,(R Z5067 u114 114),Z1347,Z1347⟩,⟨(R u106 Z2380 106),(R Z5723 u103 103),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u96 Z3294 96),Z6642,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z4504 u124 124),(R (R Z7530 u64 64) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u1 Z1668 1),Z5189,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2666,(R Z5863 u124 124),Z2666,Z2666⟩,⟨Z3546,(R Z6907 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3829,Z7116,(R u4 Z149 4)⟩,⟨(R u68 Z1008 68),Z4713,(R Z7766 u94 94),(R u68 Z1008 68)⟩,⟨(R u40 Z1979 40),(R Z5460 u103 103),(R u40 Z1979 40),(R u40 Z1979 40)⟩,⟨(R u53 Z2822 53),Z6266,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z333 u103 103),(R Z4115 u15 15),(R Z7262 u95 95),(R Z333 u103 103)⟩,⟨(R Z1179 u95 95),(R Z4993 u15 15),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2219,(R Z5578 u124 124),Z2219,Z2219⟩,⟨(R u57 Z3013 57),Z6474,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4355,(R Z7448 u94 94),(R u4 Z560 4)⟩,⟨(R Z1390 u95 95),Z5103,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2413,(R Z5746 u103 103),Z2413,Z2413⟩,⟨Z3355,(R Z6708 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R Z755 u95 95),(R Z4535 u103 103),Z7586,(R Z755 u95 95)⟩,⟨(R u106 Z1749 106),(R Z5229 u114 114),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2691,Z5972,Z2691,Z2691⟩,⟨Z3593,Z6964,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3873,Z7145,(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),Z4731,Z7812,(R u117 Z1053 117)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5496 u114 114) u124 124),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2907,(R Z6312 u94 94),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z372 68),(R Z4168 u114 114),Z7305,(R u68 Z372 68)⟩,⟨(R u96 Z1219 96),(R Z5021 u15 15),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2242,Z5672,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6537 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z618,(R Z4398 u114 114),Z7472,Z618⟩,⟨Z1450,Z5136,Z1450,Z1450⟩,⟨(R u48 Z2461 48),(R Z5808 u124 124),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3415,Z6781,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z851 65),Z4604,(R Z7633 u94 94),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),(R Z5264 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2727 53),Z6044,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3651,Z7013,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3688,Z7028,(R u1 Z12 1)⟩,⟨(R u26 Z875 26),(R Z4612 u124 124),(R Z7648 u94 94),(R u26 Z875 26)⟩,⟨(R u4 Z1833 4),(R Z5279 u114 114),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R Z6066 u95 95),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3878,(R Z7166 u64 64),(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),(R Z4909 u15 15),Z7827,(R u117 Z1064 117)⟩,⟨(R u57 Z2100 57),Z5501,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2914 57),Z6322,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4176,Z7351,(R u1 Z392 1)⟩,⟨Z1231,(R Z5028 u15 15),Z1231,Z1231⟩,⟨(R u48 Z2261 48),Z5679,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3158,(R Z6550 u94 94),Z3158,Z3158⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4407,(R Z7482 u64 64),(R (R Z623 u14 14) u15 15)⟩,⟨Z1490,(R Z5144 u103 103),Z1490,Z1490⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z5814 u124 124),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨Z3424,(R Z6792 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,Z7051,(R u65 Z30 65)⟩,⟨Z948,Z4644,(R Z7695 u94 94),Z948⟩,⟨(R u53 Z1888 53),Z5306,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2754 53),Z6138,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4052 u15 15),Z7199,(R u65 Z218 65)⟩,⟨Z1114,(R (R Z4931 u15 15) u114 114),Z1114,Z1114⟩,⟨(R u106 Z2173 106),Z5531,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2935 121),(R Z6361 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4211 u103 103),Z7403,(R (R Z462 u14 14) u42 42)⟩,⟨(R u26 Z1300 26),(R (R Z5051 u15 15) u124 124),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2342,(R Z5702 u124 124),Z2342,Z2342⟩,⟨(R Z3235 u64 64),(R (R Z6598 u64 64) u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4490 u114 114),(R Z7512 u94 94),(R u78 Z682 78)⟩,⟨(R u96 Z1649 96),(R Z5178 u114 114),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2635,Z5837,Z2635,Z2635⟩,⟨Z3498,(R Z6880 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3799,Z7087,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),(R Z4699 u124 124),(R (R (R Z7740 u64 64) u94 94) u95 95),(R u4 Z980 4)⟩,⟨(R u40 Z1939 40),(R Z5443 u103 103),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R Z2805 u114 114),Z6218,(R Z2805 u114 114),(R Z2805 u114 114)⟩⟩,⟨⟨Z281,(R (R Z4098 u15 15) u114 114),Z7241,Z281⟩,⟨Z1151,(R Z4967 u15 15),Z1151,Z1151⟩,⟨Z2189,Z5561,Z2189,Z2189⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6422,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨Z540,Z4248,Z7431,Z540⟩,⟨Z1364,Z5072,Z1364,Z1364⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z5729 u103 103) u124 124),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3319,Z6678,Z3319,Z3319⟩⟩,⟨⟨Z735,Z4510,Z7542,Z735⟩,⟨(R u65 Z1698 65),Z5213,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,Z5868,Z2672,Z2672⟩,⟨Z3566,Z6934,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3839,Z7126,(R u4 Z156 4)⟩,⟨(R u68 Z1016 68),Z4719,(R (R Z7781 u64 64) u95 95),(R u68 Z1016 68)⟩,⟨Z1995,(R Z5475 u114 114),Z1995,Z1995⟩,⟨(R u117 Z2845 117),Z6294,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z4122,Z7275,(R u40 (R u4 Z341 4) 40)⟩,⟨Z1195,(R (R Z4999 u15 15) u124 124),Z1195,Z1195⟩,⟨Z2225,Z5583,Z2225,Z2225⟩,⟨(R u121 Z3038 121),(R Z6492 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4364,(R Z7453 u95 95),(R u68 Z574 68)⟩,⟨(R u26 Z1397 26),Z5110,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2443,(R (R Z5751 u103 103) u124 124),Z2443,Z2443⟩,⟨Z3375,Z6733,Z3375,Z3375⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R (R Z4542 u103 103) u124 124),(R Z7594 u94 94),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1788,(R Z5247 u103 103),Z1788,Z1788⟩,⟨(R (R Z2714 u114 114) u124 124),(R Z5990 u94 94),(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,⟨Z3609,(R Z6981 u64 64),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3716,(R Z7033 u64 64),(R u1 Z17 1)⟩,⟨(R (R Z914 u90 90) u114 114),Z4619,(R Z7656 u95 95),(R (R Z914 u90 90) u114 114)⟩,⟨(R u4 Z1838 4),Z5284,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),(R Z6098 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3882,(R Z7172 u64 64),(R u1 Z180 1)⟩,⟨Z1070,(R (R Z4915 u15 15) u114 114),Z7843,Z1070⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5505,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2920 57),Z6332,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z401 1),Z4181,(R (R Z7361 u64 64) u94 94),(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),(R (R Z5033 u15 15) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z5684 u124 124),Z2295,Z2295⟩,⟨(R Z3181 u64 64),(R Z6557 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4413,Z7486,(R u78 Z629 78)⟩,⟨(R Z1498 u94 94),Z5157,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z5825 u114 114) u124 124),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3430,Z6803,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3775,Z7071,(R u65 Z34 65)⟩,⟨Z956,(R Z4676 u114 114),(R (R Z7704 u64 64) u95 95),Z956⟩,⟨(R u117 Z1905 117),(R Z5310 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2758 53),Z6160,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4064 u15 15),(R Z7205 u94 94),(R Z249 u14 14)⟩,⟨(R Z1123 u94 94),(R Z4935 u15 15),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u106 Z2177 106),(R Z5538 u103 103),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2939 121),Z6374,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4222,Z7411,(R u106 (R u78 Z479 78) 106)⟩,⟨(R u26 Z1311 26),(R (R Z5055 u15 15) u124 124),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2347,(R Z5706 u124 124),Z2347,Z2347⟩,⟨Z3245,Z6614,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z689 78),Z4496,Z7520,(R u78 Z689 78)⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),(R Z5182 u114 114),(R u96 (R (R Z1653 u94 94) u95 95) 96),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨Z2658,(R Z5856 u114 114),Z2658,Z2658⟩,⟨Z3506,Z6893,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3805,(R Z7094 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),Z4706,(R (R Z7753 u64 64) u94 94),(R u4 Z987 4)⟩,⟨Z1969,Z5450,Z1969,Z1969⟩,⟨(R u53 Z2809 53),Z6234,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z309,(R Z4106 u15 15),(R Z7247 u64 64),Z309⟩,⟨Z1161,(R (R Z4973 u15 15) u114 114),Z1161,Z1161⟩,⟨Z2198,Z5565,Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z6442,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z545,(R Z4326 u103 103),(R Z7435 u95 95),Z545⟩,⟨Z1370,Z5093,Z1370,Z1370⟩,⟨(R u48 Z2402 48),(R (R Z5739 u103 103) u114 114),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3327,Z6690,Z3327,Z3327⟩⟩,⟨⟨Z742,(R Z4520 u103 103),(R Z7566 u64 64),Z742⟩,⟨Z1724,(R Z5219 u124 124),Z1724,Z1724⟩,⟨Z2679,(R Z5872 u124 124),Z2679,Z2679⟩,⟨Z3575,Z6941,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3859,(R Z7133 u94 94),(R u68 Z161 68)⟩,⟨(R u53 Z1030 53),(R Z4723 u124 124),(R Z7791 u95 95),(R u53 Z1030 53)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5482 u114 114),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R Z2881 u64 64),Z6302,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z351 4),Z4142,Z7287,(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),(R (R Z5004 u15 15) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2234,(R Z5654 u103 103),Z2234,Z2234⟩,⟨Z3072,Z6514,Z3072,Z3072⟩⟩,⟨⟨(R u68 Z586 68),Z4374,(R Z7458 u95 95),(R u68 Z586 68)⟩,⟨(R u26 Z1409 26),Z5114,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2450 u112 112),Z5794,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3384,Z6740,Z3384,Z3384⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4548 u103 103),(R Z7601 u95 95),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1805,Z5254,Z1805,Z1805⟩,⟨(R (R Z2718 u114 114) u124 124),Z6014,(R (R Z2718 u114 114) u124 124),(R (R Z2718 u114 114) u124 124)⟩,⟨Z3633,(R Z6997 u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,Z7038,(R u65 Z22 65)⟩,⟨Z928,Z4632,(R Z7672 u64 64),Z928⟩,⟨(R u68 Z1859 68),Z5291,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z6114,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z193 1),Z3886,Z7190,(R u1 Z193 1)⟩,⟨Z1088,(R Z4919 u15 15),Z7849,Z1088⟩,⟨(R u121 Z2125 121),(R Z5521 u103 103),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z6340,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4185,Z7389,(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5043 u15 15) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,(R Z5694 u114 114),Z2308,Z2308⟩,⟨(R Z3206 u94 94),(R (R Z6565 u64 64) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u78 Z634 78),Z4418,Z7499,(R u78 Z634 78)⟩,⟨Z1509,(R Z5162 u124 124),Z1509,Z1509⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5829 u124 124),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3446,(R Z6828 u64 64),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3783,Z7075,(R u4 (R u1 Z38 1) 4)⟩,⟨Z966,(R (R Z4682 u114 114) u124 124),Z7727,Z966⟩,⟨(R Z1919 u103 103),(R Z5420 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2762 53),Z6176,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4076 u15 15),Z7223,(R Z254 u14 14)⟩,⟨(R Z1127 u94 94),(R (R Z4955 u15 15) u103 103),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2181 106),Z5551,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 Z2943 121),Z6394,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,Z4235,Z7416,Z517⟩,⟨Z1343,(R Z5062 u103 103),Z1343,Z1343⟩,⟨Z2356,(R Z5720 u103 103),Z2356,Z2356⟩,⟨(R Z3261 u95 95),(R Z6626 u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z4501 u124 124),(R Z7527 u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 (R Z1657 u95 95) 96),Z5186,(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2662,(R (R Z5860 u114 114) u124 124),Z2662,Z2662⟩,⟨Z3534,Z6902,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3826,(R Z7106 u64 64),(R u4 Z145 4)⟩,⟨(R u68 Z1002 68),(R Z4710 u124 124),(R Z7763 u94 94),(R u68 Z1002 68)⟩,⟨(R Z1974 u104 104),(R Z5456 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2819 53),(R Z6254 u94 94),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z329 u103 103),(R (R Z4112 u15 15) u124 124),(R Z7255 u94 94),(R Z329 u103 103)⟩,⟨(R Z1176 u95 95),(R Z4977 u15 15),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2212,(R Z5575 u114 114),Z2212,Z2212⟩,⟨(R u57 Z3010 57),(R Z6454 u94 94),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4346 u114 114),Z7442,(R u4 Z554 4)⟩,⟨Z1387,(R Z5099 u124 124),Z1387,Z1387⟩,⟨(R u48 Z2407 48),(R Z5743 u103 103),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3351,(R Z6700 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4530 u103 103) u114 114),(R Z7577 u64 64),(R Z752 u95 95)⟩,⟨(R Z1738 u42 42),(R Z5224 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2684,Z5962,Z2684,Z2684⟩,⟨Z3586,(R Z6958 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3863,(R Z7138 u95 95),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R Z4728 u124 124),(R (R Z7796 u64 64) u95 95),(R u53 Z1038 53)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5487,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2900,Z6308,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z365 68),Z4158,(R Z7291 u64 64),(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),(R (R (R Z5009 u15 15) u103 103) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2239,(R Z5659 u103 103),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6526,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4380 u103 103),Z7464,(R u68 Z592 68)⟩,⟨(R u96 Z1426 96),(R Z5132 u114 114),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u48 (R u40 Z2456 40) 48),(R Z5805 u114 114),(R u48 (R u40 Z2456 40) 48),(R u48 (R u40 Z2456 40) 48)⟩,⟨Z3390,Z6761,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),(R Z4552 u103 103),(R Z7626 u64 64),(R u65 Z843 65)⟩,⟨(R Z1816 u103 103),(R Z5260 u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2724 53),(R Z6026 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3642,(R Z7005 u95 95),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,Z7046,(R u65 Z26 65)⟩,⟨Z941,(R Z4638 u124 124),(R Z7686 u64 64),Z941⟩,⟨Z1871,(R Z5301 u114 114),Z1871,Z1871⟩,⟨(R u117 Z2750 117),(R Z6129 u94 94),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3954,Z7194,(R u65 Z208 65)⟩,⟨Z1100,(R Z4925 u15 15),Z1100,Z1100⟩,⟨(R u106 Z2164 106),Z5527,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2931 121),(R Z6348 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4198,Z7399,(R u65 Z430 65)⟩,⟨(R u26 Z1293 26),(R Z5047 u15 15),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2319,Z5698,Z2319,Z2319⟩,⟨Z3211,(R Z6582 u95 95),Z3211,Z3211⟩⟩,⟨⟨Z641,Z4478,Z7508,Z641⟩,⟨Z1568,Z5168,Z1568,Z1568⟩,⟨Z2585,Z5833,Z2585,Z2585⟩,⟨Z3472,(R Z6853 u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3789,Z7080,(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,(R Z4692 u114 114),(R Z7732 u64 64),Z970⟩,⟨Z1931,Z5427,Z1931,Z1931⟩,⟨(R u117 Z2783 117),(R Z6196 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4080 u15 15) u103 103),(R Z7228 u94 94),(R u78 Z268 78)⟩,⟨Z1135,(R Z4962 u15 15),Z1135,Z1135⟩,⟨(R u106 Z2185 106),(R Z5556 u124 124),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2947 57),(R Z6409 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z526,Z4240,(R Z7424 u94 94),Z526⟩,⟨Z1348,Z5068,Z1348,Z1348⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z5724 u103 103),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨(R u96 Z3299 96),Z6644,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4505,(R Z7535 u95 95),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5190 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2667,Z5864,Z2667,Z2667⟩,⟨Z3547,Z6910,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3830,(R Z7117 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),Z4714,(R (R Z7767 u64 64) u94 94),(R u68 Z1010 68)⟩,⟨(R u40 Z1981 40),(R (R Z5461 u103 103) u124 124),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u117 Z2833 117),Z6274,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z334,(R Z4116 u15 15),(R (R Z7264 u64 64) u95 95),Z334⟩,⟨(R Z1180 u95 95),(R Z4994 u15 15),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2220,Z5579,Z2220,Z2220⟩,⟨(R u57 Z3014 57),Z6478,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4356,(R Z7449 u94 94),(R u4 Z561 4)⟩,⟨Z1391,(R Z5104 u103 103),Z1391,Z1391⟩,⟨Z2415,(R (R Z5747 u103 103) u124 124),Z2415,Z2415⟩,⟨Z3357,(R Z6710 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z756 u95 95),(R Z4536 u103 103),(R Z7587 u64 64),(R Z756 u95 95)⟩,⟨(R Z1761 u114 114),Z5231,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2692,Z5974,Z2692,Z2692⟩,⟨Z3594,Z6967,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3874,Z7150,(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),Z4732,Z7815,(R u117 Z1056 117)⟩,⟨(R u40 Z2053 40),(R Z5497 u114 114),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R Z2908 u104 104),(R Z6314 u95 95),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u68 Z377 68),Z4171,(R Z7306 u64 64),(R u68 Z377 68)⟩,⟨(R u96 Z1222 96),(R Z5024 u15 15),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 Z2247 48),(R Z5674 u114 114),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6538 u94 94),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z619,(R Z4400 u114 114),(R Z7473 u64 64),Z619⟩,⟨Z1461,Z5137,Z1461,Z1461⟩,⟨(R u48 (R u40 Z2463 40) 48),Z5809,(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3417,Z6782,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z854 65),Z4606,Z7635,(R u65 Z854 65)⟩,⟨(R u40 (R u4 Z1825 4) 40),(R (R Z5265 u103 103) u124 124),(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u53 Z2728 53),Z6054,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3670,(R Z7015 u64 64),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38452 ok38452)
