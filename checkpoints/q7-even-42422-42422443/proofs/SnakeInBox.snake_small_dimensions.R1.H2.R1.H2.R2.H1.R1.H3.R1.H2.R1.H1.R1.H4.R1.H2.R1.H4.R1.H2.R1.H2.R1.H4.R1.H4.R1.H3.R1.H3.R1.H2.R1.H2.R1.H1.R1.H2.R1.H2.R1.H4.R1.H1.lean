import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s36157 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408183) (lf 7010555472807673069606) (lf 90117)) (node (lf 1026919682161262724) (lf 1135020364721520718) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270279) (lf 9298140897932261146678) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 1022431476971077688) (lf 909411) (lf 909411))) (node (node (lf 1646737) (lf 3178857) (lf 7674737348549831868472) (lf 1646737)) (node (lf 16107577488) (lf 1144052852877934716) (lf 16107577488) (lf 16107577488)) (node (lf 62127843434569) (lf 981902372551442516) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856721) (lf 7231916387398939181068) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161240211) (lf 15033491552) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 15435874388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287332425) (lf 1022420478901846028) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249001705) (lf 6936714443421567451156) (lf 17249001705) (lf 17249001705))) (node (node (lf 12684894363) (lf 837769595309211702) (lf 12684894363) (lf 12684894363)) (node (lf 4228358201) (lf 139646433132590) (lf 4228358201) (lf 4228358201)) (node (lf 827491) (lf 1022424877887946778) (lf 827491) (lf 827491)) (node (lf 3260675) (lf 7010609509406131847194) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335431) (lf 3375425) (lf 1153025969352065062) (lf 1335431)) (node (lf 1035927981128999046) (lf 138547525812308) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13758980235) (lf 8855364999165921312826) (lf 13758980235) (lf 13758980235)) (node (lf 1859755) (lf 1044959920737026108) (lf 1859755) (lf 1859755))) (node (node (lf 1206973497100812292) (lf 3391859) (lf 1153049060572987452) (lf 1206973497100812292)) (node (lf 6863008549520194945170) (lf 117659824472116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579145) (lf 1144046255204073556) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 1153002877996924942) (lf 974899) (lf 974899))) (node (node (lf 10256777044238822162438) (lf 98964972404782) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12416622761) (lf 126458870415456) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 846754801915494414) (lf 14698569883) (lf 14698569883)) (node (lf 1153056760913527000) (lf 7010609506107596963860) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12819112091) (lf 1144014369836744758) (lf 12819112091) (lf 12819112091)) (node (lf 13624713411) (lf 6863008549512073887796) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644005) (lf 140752723378208) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293453) (lf 7305703374689027883040) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1613957) (lf 3408207) (lf 7231979457584931782704) (lf 1613957)) (node (lf 15637749927) (lf 1080983766396960858) (lf 15637749927) (lf 15637749927)) (node (lf 130306155323533) (lf 1026932871938080844) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484301) (lf 140754334285892) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731791) (lf 3383707) (lf 7969930297422576746566) (lf 2214731791)) (node (lf 103916265447573) (lf 113262180548666) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698602707) (lf 9371972930014716657754) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 7674593210272011567118) (lf 1859795) (lf 1859795))) (node (node (lf 3825475609) (lf 123154362794030) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029098) (lf 981883680853491758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 17114603739) (lf 1022418280415428628) (lf 17114603739) (lf 17114603739)) (node (lf 8389566525) (lf 6493974572352735019030) (lf 8389566525) (lf 8389566525))) (node (node (lf 1564823) (lf 1144016568860000314) (lf 1564823) (lf 1564823)) (node (lf 918844288368394372) (lf 9298086853637220974644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805189808295) (lf 1022418281623388198) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277079) (lf 1153024869437767712) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598033) (lf 3293529) (lf 1153035865627951152) (lf 598033)) (node (lf 34637904994343) (lf 1035953267547095140) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300615) (lf 8486529206778466173004) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718439) (lf 6493893502061884063756) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 12483338298) (lf 11879587985) (lf 11879587985)) (node (lf 30239992635415) (lf 126457528238156) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384979) (lf 9372026978707803340900) (lf 14564384979) (lf 14564384979)) (node (lf 16443547829) (lf 7305793436785970806798) (lf 16443547829) (lf 16443547829))) (node (node (lf 1270064576834265106) (lf 98961684070407) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1564735) (lf 927853678659469358) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 1022418280549646358) (lf 1843297) (lf 1843297)) (node (lf 17249067255) (lf 7969822184643240591382) (lf 17249067255) (lf 17249067255))) (node (node (lf 11476967587) (lf 1080976069681348684) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 9298194940028278063156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145191) (lf 855780692867924016) (lf 16175145191) (lf 16175145191)) (node (lf 3260709) (lf 6936768495413189017636) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155659) (lf 3178809) (lf 6936804525309719674918) (lf 155659)) (node (lf 56628003282983) (lf 117656804573268) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012101) (lf 9371972910223507357750) (lf 15638012101) (lf 15638012101)) (node (lf 614443) (lf 140754334187576) (lf 614443) (lf 614443))) (node (node (lf 7379454317793767374980) (lf 3309929) (lf 7674701321951836094524) (lf 7379454317793767374980)) (node (lf 3691421747) (lf 13825065006) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 1026940568519524436) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419314353) (lf 7231952416195958210572) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10182836929063844724740) (lf 15436128358) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 119861129461846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12691792317210304249880) (lf 1022431474018287628) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 16577798329) (lf 6789149498030877360148) (lf 16577798329) (lf 16577798329))) (node (node (lf 10805747853) (lf 100064484294710) (lf 10805747853) (lf 10805747853)) (node (lf 4228325409) (lf 1008926169741606958) (lf 4228325409) (lf 4228325409)) (node (lf 1876195) (lf 1022407286104293408) (lf 1876195) (lf 1876195)) (node (lf 3547567) (lf 1153035864151556122) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3178821) (lf 1153035864956862502) (lf 1597579)) (node (lf 3288670247) (lf 1008923973335646294) (lf 3288670247) (lf 3288670247)) (node (lf 8043708269824413548682) (lf 8855419042361449857082) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 140754334220348) (lf 1941613) (lf 1941613))) (node (node (lf 9731940491) (lf 3252619) (lf 1153035866567475262) (lf 9731940491)) (node (lf 31339638464533) (lf 126455917625396) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353737) (lf 8486511197877514797142) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023669) (lf 1153003977508569102) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 102263507337262) (lf 14429642899) (lf 14429642899)) (node (lf 34638710399003) (lf 126459138850916) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510305357) (lf 936826794463068174) (lf 6510305357) (lf 6510305357)) (node (lf 1153056760108089528) (lf 8560136008302017871892) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1319063) (lf 927843786880041018) (lf 1319063) (lf 1319063)) (node (lf 14161633475) (lf 8412535051706494795828) (lf 14161633475) (lf 14161633475)) (node (lf 8707908163813707907236) (lf 1022418281489170468) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244303) (lf 1153018272367902752) (lf 3244303) (lf 3244303)))) (node (node (node (lf 319495) (lf 3178833) (lf 8560145030894435418160) (lf 319495)) (node (lf 12416589993) (lf 1026943869269082208) (lf 12416589993) (lf 12416589993)) (node (lf 8707800064226900869260) (lf 8486466156383682871372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 140752723689542) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473613) (lf 3506559) (lf 1153040265150922822) (lf 3288473613)) (node (lf 103915996881045) (lf 123157785346106) (lf 103915996881045) (lf 103915996881045)) (node (lf 14698569875) (lf 9372081016405773746266) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 7010555459613533536270) (lf 2007157) (lf 2007157))) (node (node (lf 10805780631) (lf 126452897726510) (lf 10805780631) (lf 10805780631)) (node (lf 9224227823600260169882) (lf 837769590141796398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843415) (lf 1022424877485293588) (lf 1843415) (lf 1843415)) (node (lf 141304224653501) (lf 7969714098252183502870) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6509830169) (lf 112159112200268) (lf 6509830169) (lf 6509830169)) (node (lf 1026932878649892996) (lf 1026919677798547508) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076843046387410583718) (lf 1130507971215212582) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3195163) (lf 7674728328156437577760) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760605869320014184452) (lf 3342685) (lf 7010609525898806263864) (lf 79791760605869320014184452)) (node (lf 34637770711055) (lf 1135032459483644004) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 9372081008709192351820) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 6051198665889813790732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 13691314252) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 13825114190) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384919) (lf 9372081028500401651824) (lf 14564384919) (lf 14564384919)) (node (lf 7986798679) (lf 1153035863346249742) (lf 7986798679) (lf 7986798679))) (node (node (lf 1532059) (lf 1008905281637974068) (lf 1532059) (lf 1532059)) (node (lf 4228309039) (lf 1135019264605519918) (lf 4228309039) (lf 4228309039)) (node (lf 53332287299617) (lf 1022425977131155478) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445881521099734106302) (lf 7969840199041750106134) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12013887651) (lf 1144026464598868044) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 8264979114614571089974) (lf 4899528773) (lf 4899528773)) (node (lf 16175145189) (lf 1022431476434206768) (lf 16175145189) (lf 16175145189)) (node (lf 3227943) (lf 1153018272636338212) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 8560118003799113007142) (lf 548883)) (node (lf 88859811084653856798556166) (lf 125353251864660) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8560262142083443769540) (lf 8043699252721969889338) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2056429) (lf 1022424880169648188) (lf 2056429) (lf 2056429))) (node (node (lf 2885804043) (lf 3457387) (lf 7969876248729490063420) (lf 2885804043)) (node (lf 12550840499) (lf 15033172014) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298454544) (lf 1035951066443415636) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9445818464107210014896) (lf 7674701295563557027852) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12147925139) (lf 16107233392) (lf 12147925139) (lf 12147925139)) (node (lf 3825655849) (lf 139652339056726) (lf 3825655849) (lf 3825655849)) (node (lf 15101272265) (lf 140754333827084) (lf 15101272265) (lf 15101272265)) (node (lf 17248985273) (lf 7674638249566820237332) (lf 17248985273) (lf 17248985273))) (node (node (lf 846764701211852940) (lf 981884783385329718) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094042145) (lf 1035951066443415598) (lf 4094042145) (lf 4094042145)) (node (lf 1876069) (lf 846764697520144416) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 8560027928508030550048) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7674674293757002055728) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1135024762902249558) (lf 3825541157) (lf 3825541157)) (node (lf 59928820162629) (lf 9298194943326812946490) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501029) (lf 1022435875420307518) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171471) (lf 3375485) (lf 7674737355146901635140) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 112162400469046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8855378520966094717072) (lf 9298194958719975735382) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007219) (lf 6789122473134578204686) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 113258757996590) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 131956831289446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389353549) (lf 140752723230734) (lf 8389353549) (lf 8389353549)) (node (lf 1040507) (lf 1153025968144105492) (lf 1040507) (lf 1040507))) (node (node (lf 10403111055) (lf 981886982408585274) (lf 10403111055) (lf 10403111055)) (node (lf 97926090784102505085681668) (lf 8264979113515059462196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 1022425978070679588) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195157) (lf 7674674284960909033504) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 3342673) (lf 8560172052492199690288) (lf 1368199)) (node (lf 1400875) (lf 1035951066443415559) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8855419052257054507084) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 140752723771472) (lf 7449927759) (lf 7449927759))) (node (node (lf 5436219409) (lf 126452897726469) (lf 1153049061915164752) (lf 5436219409)) (node (lf 9002839869819446395028) (lf 138550948364346) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385237) (lf 9371972933313251541088) (lf 5973385237) (lf 5973385237)) (node (lf 7852564565) (lf 7674674275065304383502) (lf 7852564565) (lf 7852564565))) (node (node (lf 12416393365) (lf 819754097153851444) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860085) (lf 1035927976698888238) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698602703) (lf 1022435872601735188) (lf 14698602703) (lf 14698602703)) (node (lf 1153060609606910140) (lf 7674593214670058078230) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1319057) (lf 963882479503720524) (lf 1319057) (lf 1319057)) (node (lf 56630687948871) (lf 9298122882434240004148) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 1022431475763118118) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211553) (lf 8560226086891635212320) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384583) (lf 3514795) (lf 8560136028093227171896) (lf 1384583)) (node (lf 3288719401) (lf 1135033558995271782) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 9298140911126400680014) (lf 16040714439) (lf 16040714439)) (node (lf 13577312604388730732592) (lf 6789122472035066576908) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10134659219) (lf 1089620) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 126457662455886) (lf 135802505339063) (lf 135802505339063)) (node (lf 118211661586583) (lf 1022399588180606988) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 6789077440436839301140) (lf 2023655) (lf 2023655))) (node (node (lf 14698373275) (lf 1035926879268028468) (lf 14698373275) (lf 14698373275)) (node (lf 69823216705591) (lf 1026933971449659438) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272225) (lf 140754333909014) (lf 15101272225) (lf 15101272225)) (node (lf 17249067233) (lf 1153030366324899862) (lf 17249067233) (lf 17249067233))) (node (node (lf 88255274414891845003001860) (lf 981897977390645326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 9298077847537477845046) (lf 5436416069) (lf 5436416069)) (node (lf 15638241449) (lf 140752723509296) (lf 15638241449) (lf 15638241449)) (node (lf 3359023) (lf 7674692301558441803812) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 7969840207837843128358) (lf 1335429)) (node (lf 127005875298467) (lf 126452897726548) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107553867) (lf 9298077849736501100602) (lf 6107553867) (lf 6107553867)) (node (lf 2056431) (lf 1022431477239513148) (lf 2056431) (lf 2056431))) (node (node (lf 13624254603) (lf 3457393) (lf 7969930291925018607676) (lf 13624254603)) (node (lf 12282388643) (lf 102266661453876) (lf 12282388643) (lf 12282388643)) (node (lf 132505178595529) (lf 1144039658134208596) (lf 132505178595529) (lf 132505178595529)) (node (lf 9445818463007429755056) (lf 1153029266142167052) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10256632912558071889926) (lf 16912539772) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107974297) (lf 131956025983066) (lf 101717107974297) (lf 101717107974297)) (node (lf 6107586587) (lf 1022407284896333838) (lf 6107586587) (lf 6107586587)) (node (lf 17248887001) (lf 7231952420594004721684) (lf 17248887001) (lf 17248887001))) (node (node (lf 103364428988556) (lf 1035927978779656246) (lf 103364428988556) (lf 103364428988556)) (node (lf 1441185969645944864) (lf 1144039658134208558) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 107598678076773038304280612) (lf 1022425977802244128) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178765) (lf 6789194540624220913696) (lf 3178765) (lf 3178765)))) (node (node (node (lf 565253) (lf 3227975) (lf 7231970450385677025328) (lf 565253)) (node (lf 7046897705) (lf 1026940570868416602) (lf 7046897705) (lf 7046897705)) (node (lf 114912724082829) (lf 9371873843126332932172) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517101) (lf 1022431477776384068) (lf 16980517101) (lf 16980517101))) (node (node (lf 9961593105863866925062) (lf 3473789) (lf 8560226106682844512324) (lf 9961593105863866925062)) (node (lf 103915996995749) (lf 125356540198966) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 8486511200076538052698) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 7674584203072756809742) (lf 2023603) (lf 2023603))) (node (node (lf 5972893719) (lf 117656804573230) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559979) (lf 139654083887216) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389304397) (lf 1022405086275698708) (lf 8389304397) (lf 8389304397)) (node (lf 2089211) (lf 1153035863748902932) (lf 2089211) (lf 2089211))) (node (node (lf 1269903) (lf 1035930177802911802) (lf 1269903) (lf 1269903)) (node (lf 112713432342723) (lf 8043699249423435006004) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777095) (lf 1044959919126413348) (lf 131407277777095) (lf 131407277777095)) (node (lf 3326229) (lf 7010609512704666730528) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204805) (lf 3178841) (lf 8560181059691454447664) (lf 204805)) (node (lf 12550758539) (lf 1135030260460388448) (lf 12550758539) (lf 12550758539)) (node (lf 12322920481182758551622) (lf 8486511192379956658252) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449731119) (lf 140754334449752) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940559) (lf 12080685108) (lf 14026940559) (lf 14026940559)) (node (lf 31339772796951) (lf 117661435084876) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 9372026976508780085344) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007269) (lf 7969840194643703595022) (lf 2007269) (lf 2007269))) (node (node (lf 14564139161) (lf 918833288956182580) (lf 14564139161) (lf 14564139161)) (node (lf 139100906021045) (lf 1008908577555300398) (lf 139100906021045) (lf 139100906021045)) (node (lf 1761487) (lf 1022405086409916438) (lf 1761487) (lf 1761487)) (node (lf 14093884496544902529086) (lf 7674638250666331865110) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15100813457) (lf 1008918475777507404) (lf 15100813457) (lf 15100813457)) (node (lf 127008023044291) (lf 9371954894725486215220) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282160193960348811304) (lf 140754334040102) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3326241) (lf 6789149506826970382372) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384581) (lf 3408231) (lf 8560145035292481929272) (lf 1384581)) (node (lf 11216124826914795094032) (lf 1135039056419192944) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535523156041) (lf 8855464089352839921742) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419363537) (lf 7674584201973245181964) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10403111059) (lf 14630469637) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 14362001492) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 1022408384273760268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783927) (lf 6789122476433113088020) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111115) (lf 1135006071204577332) (lf 14698111115) (lf 14698111115)) (node (lf 140200551866551) (lf 119852807913518) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345441489) (lf 1022418280818081818) (lf 141302345441489) (lf 141302345441489)) (node (lf 1157564759124345056) (lf 6936768489915630878746) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 125906229469349) (lf 1026933973798649934) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047094345) (lf 1144014369366638646) (lf 7047094345) (lf 7047094345)) (node (lf 909421) (lf 1022420481854636088) (lf 909421) (lf 909421)) (node (lf 3309873) (lf 1153025969217847332) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 7674638259462424887334) (lf 155653)) (node (lf 1026919682362613892) (lf 1135020364855738446) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15638012103) (lf 9371927874227233570870) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 1022435875017654328) (lf 909387) (lf 909387))) (node (node (lf 1384601) (lf 3211625) (lf 8560226100085774745656) (lf 1384601)) (node (lf 131953274978448) (lf 12080021550) (lf 131953274978448) (lf 131953274978448)) (node (lf 62128917192783) (lf 1026938369496236116) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856689) (lf 7674638245168773726220) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7748434236364146507923) (lf 15301640197) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 16107044948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103971162662587912732344344) (lf 1022421578413490188) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249001689) (lf 7231862348601457147924) (lf 17249001689) (lf 17249001689))) (node (node (lf 10403094669) (lf 918834388467810358) (lf 10403094669) (lf 10403094669)) (node (lf 4228358193) (lf 1080981565829988398) (lf 4228358193) (lf 4228358193)) (node (lf 843875) (lf 1022425977399590938) (lf 843875) (lf 843875)) (node (lf 3293443) (lf 1153024869035114522) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597575) (lf 3408193) (lf 1153029267886997542) (lf 1597575)) (node (lf 1035927981061849222) (lf 139646903238740) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14698537163) (lf 1080966172667183162) (lf 14698537163) (lf 14698537163)) (node (lf 2056395) (lf 140750105632828) (lf 2056395) (lf 2056395))) (node (node (lf 9887797105876965343236) (lf 3424627) (lf 7969876249829001691198) (lf 9887797105876965343236)) (node (lf 1482805) (lf 119858847760436) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 1144052852273938516) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 6124994650483552600078) (lf 811059) (lf 811059))) (node (node (lf 12282175639) (lf 98965106622510) (lf 12282175639) (lf 12282175639)) (node (lf 12416622745) (lf 131956428636256) (lf 12416622745) (lf 12416622745)) (node (lf 120410684874907) (lf 1022420479036063758) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153056760913526968) (lf 7231970434992514236436) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1319067) (lf 1144014369970962486) (lf 1319067) (lf 1319067)) (node (lf 14161584323) (lf 819754093865517108) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 140754333990944) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326221) (lf 7674638256163890004000) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3440975) (lf 7305766433879904206896) (lf 1105927)) (node (lf 11879653541) (lf 1135026961791287386) (lf 11879653541) (lf 11879653541)) (node (lf 130305886822541) (lf 1080976068271833164) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399366860) (lf 1022431477910601798) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 3288473615) (lf 3408255) (lf 8560226107782356140102) (lf 3288473615)) (node (lf 101716973625493) (lf 12482936890) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134467) (lf 9298194960918998990938) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 1153012773601722382) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 125353251864622) (lf 5972959257) (lf 5972959257)) (node (lf 9224227824150620029082) (lf 1035926877187244078) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843419) (lf 846758100450377748) (lf 1843419) (lf 1843419)) (node (lf 8389500989) (lf 6789122477532624715798) (lf 8389500989) (lf 8389500989))) (node (node (lf 1564815) (lf 1144016568994218042) (lf 1564815) (lf 1564815)) (node (lf 8412634141899923931268) (lf 963869282075836468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 846767996055027750) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293463) (lf 7674701306558673305632) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335897) (lf 3342681) (lf 8560262124484747264048) (lf 335897)) (node (lf 26941189316623) (lf 1035953267681312868) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448523) (lf 9371972922318135263308) (lf 14027448523) (lf 14027448523)) (node (lf 16040911055) (lf 7674485122781442850828) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 12483354682) (lf 14027071633) (lf 14027071633)) (node (lf 34638307581975) (lf 131955086458956) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 9372081021903331885156) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 1153029266276384782) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270064576834265098) (lf 98965106884660) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4228341815) (lf 112155823800366) (lf 4228341815) (lf 4228341815)) (node (lf 6510288977) (lf 846759199962005526) (lf 6510288977) (lf 6510288977)) (node (lf 17249067247) (lf 8560117995003019984918) (lf 17249067247) (lf 17249067247))) (node (node (lf 12013838499) (lf 1080976069815566412) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 9372026952319524274228) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404841) (lf 1022421580829409328) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309861) (lf 7010555471708161441828) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286731) (lf 3211577) (lf 7010591501604692099110) (lf 286731)) (node (lf 30239724199971) (lf 119855693643860) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564335817) (lf 9371981917422762115126) (lf 14564335817) (lf 14564335817)) (node (lf 109412288176133264657432618) (lf 855787289937690684) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1006739467) (lf 3342697) (lf 7969849227131725791292) (lf 1006739467)) (node (lf 3959857203) (lf 688174) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192721) (lf 1035947767908483156) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789224625) (lf 7674674273965792755724) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981044251920580612) (lf 15436144742) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 1022435872064864268) (lf 15101272279) (lf 15101272279)) (node (lf 16577667257) (lf 6789194534027151147028) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684894357) (lf 100064618512438) (lf 12684894357) (lf 12684894357)) (node (lf 4228259873) (lf 1080983764853276718) (lf 4228259873) (lf 4228259873)) (node (lf 1892579) (lf 1022408385615937568) (lf 1892579) (lf 1892579)) (node (lf 3383707) (lf 1153049058291286042) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 3195205) (lf 6936804530807277813808) (lf 1335443)) (node (lf 3825541159) (lf 1026938371845161046) (lf 3825541159) (lf 3825541159)) (node (lf 1679437) (lf 8855446063959214129210) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 1022424880303865918) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758472331) (lf 3449251) (lf 8560262132181328658494) (lf 13758472331)) (node (lf 33538661720085) (lf 131953475846196) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353681) (lf 9371954913417183887446) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056437) (lf 6493947546356924235790) (lf 2056437) (lf 2056437))) (node (node (lf 118209782145171) (lf 102263641554990) (lf 118209782145171) (lf 118209782145171)) (node (lf 33539064487963) (lf 131956697071716) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389402715) (lf 1022431474152505358) (lf 8389402715) (lf 8389402715)) (node (lf 1153055660596461752) (lf 1153024868632461332) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 12819112079) (lf 102263507550266) (lf 12819112079) (lf 12819112079)) (node (lf 8338874188302428700867) (lf 8486322028001467220020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 846766896543399972) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260687) (lf 6936804522011184791584) (lf 3260687) (lf 3260687)))) (node (node (node (lf 581639) (lf 3211601) (lf 1153025970023153712) (lf 581639)) (node (lf 15637815465) (lf 1026943867054456839) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027697804) (lf 8265123241897275113548) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7584211023) (lf 140754334302278) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957261) (lf 3539327) (lf 1153049061244076102) (lf 5435957261)) (node (lf 6936804533563976614036) (lf 125356808634426) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 981902380672499858) (lf 8486529217773582450784) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566565) (lf 7674638246268285353998) (lf 8389566565) (lf 8389566565))) (node (node (lf 12416393367) (lf 138547525812270) (lf 12416393367) (lf 12416393367)) (node (lf 1548349) (lf 918834384642424878) (lf 1548349) (lf 1548349)) (node (lf 17114603727) (lf 1022425976996937748) (lf 17114603727) (lf 17114603727)) (node (lf 1153060609606975724) (lf 8560009908611962896406) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6509830161) (lf 112155823800327) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 1035926877187506228) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 1022424878693253158) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244315) (lf 8560172043696106668064) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1106053) (lf 3318163) (lf 7305757431078695960632) (lf 1106053)) (node (lf 91277957943850287122169894) (lf 1144039658604183652) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730831) (lf 981897974504915022) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488510992432) (lf 7231790286609372577804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1543675923) (lf 13825515598) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 119860592590926) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 138001326563388) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 1153040261392826382) (lf 7986798647) (lf 7986798647))) (node (node (lf 1794203) (lf 1026919680013271092) (lf 1794203) (lf 1794203)) (node (lf 8523341879) (lf 1144026463994478638) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401054597152) (lf 1022431474689376278) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17249067261) (lf 1153024868766679062) (lf 17249067261) (lf 17249067261))) (node (node (lf 1351717) (lf 113258623828046) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 9297996782744185028662) (lf 5436416071) (lf 5436416071)) (node (lf 132506789388489) (lf 1022435874480783408) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260711) (lf 7674674287159932289060) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 1153022670817132582) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 125351037140999) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8265060181606887161914) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 891816086956720188) (lf 1941707) (lf 1941707))) (node (node (lf 9597722763) (lf 3285391) (lf 1153029269363392572) (lf 9597722763)) (node (lf 12148170915) (lf 15301640238) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461164236816) (lf 1080987063388209236) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8892402629997261095088) (lf 1153025967607234572) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12147957909) (lf 16912449541) (lf 12147957909) (lf 12147957909)) (node (lf 3825639465) (lf 123159932829786) (lf 3825639465) (lf 3825639465)) (node (lf 15101272217) (lf 1022398488803180558) (lf 15101272217) (lf 15101272217)) (node (lf 16443580633) (lf 1153018271562596372) (lf 16443580633) (lf 16443580633))) (node (node (lf 87971266199692) (lf 1008906381015384118) (lf 87971266199692) (lf 87971266199692)) (node (lf 3825606689) (lf 1080987063388209198) (lf 3825606689) (lf 3825606689)) (node (lf 57731139018789) (lf 1022420480244023328) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260681) (lf 7674593220167616217120) (lf 3260681) (lf 3260681)))) (node (node (node (lf 106501) (lf 3342661) (lf 8560118009296671146032) (lf 106501)) (node (lf 7046766629) (lf 1144031962157006934) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 9372026955618059157562) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 140752723623998) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448974183116652550) (lf 3391869) (lf 8560181070686570725444) (lf 9961448974183116652550)) (node (lf 103916265447603) (lf 12214501430) (lf 103916265447603) (lf 103916265447603)) (node (lf 8855446076609906966672) (lf 9371981935014948159574) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056439) (lf 7674566188674247294990) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 8926167086) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550600218) (lf 138553901154406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510256205) (lf 140754333843470) (lf 6510256205) (lf 6510256205)) (node (lf 1007707) (lf 7674728321559367811092) (lf 1007707) (lf 1007707))) (node (node (lf 12819062935) (lf 1008908577555300357) (lf 12819062935) (lf 12819062935)) (node (lf 97926681079912863791333380) (lf 8412553066105004310580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 936838889090973732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227925) (lf 7969822190140798730272) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1630343) (lf 3408215) (lf 1153029268558086192) (lf 1630343)) (node (lf 3959808043) (lf 1035951068658057312) (lf 3959808043) (lf 3959808043)) (node (lf 44535523139599) (lf 9298140910026889052236) (lf 44535523139599) (lf 44535523139599)) (node (lf 7449927727) (lf 140754334384208) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956877) (lf 139647037456389) (lf 9731956877) (lf 9731956877)) (node (lf 9002857884217955877012) (lf 139650460008506) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 9298194964217533874272) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 1153022669206519822) (lf 7852564533) (lf 7852564533))) (node (node (lf 14563877013) (lf 819754097288069172) (lf 14563877013) (lf 14563877013)) (node (lf 8389107765) (lf 1135007169977434158) (lf 8389107765) (lf 8389107765)) (node (lf 1794263) (lf 1044959918052671508) (lf 1794263) (lf 1794263)) (node (lf 1139548161054703804) (lf 6789194535126662774806) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1843361) (lf 981896877879017548) (lf 1843361) (lf 1843361)) (node (lf 98530627489893313900199942) (lf 9298140896832749518900) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 1022435873809694758) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244321) (lf 1153035864554209312) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1646727) (lf 3375461) (lf 1153024871048380472) (lf 1646727)) (node (lf 3288719377) (lf 1144040758115811430) (lf 3288719377) (lf 3288719377)) (node (lf 13893165199) (lf 9371927887421373104206) (lf 13893165199) (lf 13893165199)) (node (lf 141303419363561) (lf 6936696424625011425292) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403094675) (lf 1106004) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 131955220676686) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 1022401787203895308) (lf 14430036119) (lf 14430036119)) (node (lf 2023639) (lf 7969669061156398088212) (lf 2023639) (lf 2023639))) (node (node (lf 12550627475) (lf 1035926879402246196) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705583) (lf 1035941170838618158) (lf 69823216705583) (lf 69823216705583)) (node (lf 17248821457) (lf 1022405086678351898) (lf 17248821457) (lf 17248821457)) (node (lf 17249050865) (lf 1153035863883120662) (lf 17249050865) (lf 17249050865))) (node (node (lf 10773348927598900822020) (lf 981897977524863054) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973286981) (lf 8855364996966898057270) (lf 5973286981) (lf 5973286981)) (node (lf 16175145161) (lf 140749300523056) (lf 16175145161) (lf 16175145161)) (node (lf 3408175) (lf 8560136017098110894116) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1153024869840420902) (lf 1597573)) (node (lf 819747502366670982) (lf 131950321729620) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893214411) (lf 9371864826031473524794) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 972880880249536572) (lf 1958091) (lf 1958091))) (node (node (lf 10403045515) (lf 3482023) (lf 1153035866433257532) (lf 10403045515)) (node (lf 12282388627) (lf 112162266251316) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353743) (lf 1135033558256894036) (lf 132506252353743) (lf 132506252353743)) (node (lf 974965) (lf 1153035863212032012) (lf 974965) (lf 974965))) (node (node (lf 10256777027746147745798) (lf 17046683653) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12416639157) (lf 138553095848026) (lf 12416639157) (lf 12416639157)) (node (lf 6107521051) (lf 1022408384407977998) (lf 6107521051) (lf 6107521051)) (node (lf 17248886969) (lf 7674674278363839266836) (lf 17248886969) (lf 17248886969))) (node (node (lf 103364831641740) (lf 1035927978913873974) (lf 103364831641740) (lf 103364831641740)) (node (lf 1597507) (lf 1080990361923141678) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 1022431475360464928) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195149) (lf 6936768493214165762080) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1155205) (lf 3260743) (lf 7674692308155511570480) (lf 1155205)) (node (lf 11342766245) (lf 1035947769988956250) (lf 11342766245) (lf 11342766245)) (node (lf 112713566560397) (lf 963882476215369804) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 1022435875822960708) (lf 16175177933) (lf 16175177933))) (node (node (lf 927820697673220230) (lf 3506557) (lf 1153035866970128452) (lf 927820697673220230)) (node (lf 103915996995733) (lf 138550679928886) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839167571) (lf 8855446081551400173658) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 1153011674090078222) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 119855693643822) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559963) (lf 139654889193596) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846489043020) (lf 1022407285298987028) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 2056411) (lf 8560262109091584475156) (lf 2056411) (lf 2056411))) (node (node (lf 1564827) (lf 1035930177937129530) (lf 1564827) (lf 1564827)) (node (lf 125907571876035) (lf 8265060178308352278580) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288167) (lf 140752723410980) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162391) (lf 7674692299359418548256) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335877) (lf 3211609) (lf 1153030368069730352) (lf 335877)) (node (lf 102266058326154) (lf 1144037459110920197) (lf 102266058326154) (lf 102266058326154)) (node (lf 100949364581849158054887438) (lf 8855446073854818779212) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16175194343) (lf 140753059471464) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715085) (lf 12080701492) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930791) (lf 119860458373196) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788998) (lf 9372081019704308629600) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007221) (lf 1153024868229808142) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 918833289090400308) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 1080966172666970158) (lf 16980091067) (lf 16980091067)) (node (lf 2089175) (lf 1022407285433204758) (lf 2089175) (lf 2089175)) (node (lf 1720444884832141374) (lf 1153018271696814102) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1335331) (lf 1026932874152804428) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 8486529193584326639668) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960214593576) (lf 1022418282294476848) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3178789) (lf 7010510435711887654948) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646725) (lf 3424615) (lf 1153025970560024632) (lf 1646725)) (node (lf 11879645328) (lf 1135039056553410672) (lf 11879645328) (lf 11879645328)) (node (lf 53331750412365) (lf 9298185947122674466894) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363505) (lf 6789194529629104635916) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013723795) (lf 14630821978) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 14630469716) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 1022413881831981068) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 7674566191972782178324) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 1144013270325116980) (lf 14698373275) (lf 14698373275)) (node (lf 17114325179) (lf 123151745450030) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 846761398985261082) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162371) (lf 7010555466210603302938) (lf 3162371) (lf 3162371))) (node (node (lf 810740302977712260) (lf 1035941173053407310) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159881) (lf 8265105215404137693238) (lf 7047159881) (lf 7047159881)) (node (lf 893027) (lf 1022424879901212728) (lf 893027) (lf 893027)) (node (lf 3375413) (lf 7674728330355460833316) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548869) (lf 3473719) (lf 8560081975002093977638) (lf 548869)) (node (lf 1368103) (lf 1144027564110495822) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 9371954895824997842998) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 1044959920468590648) (lf 909355) (lf 909355))) (node (node (lf 1646745) (lf 3228009) (lf 7231979464182001549372) (lf 1646745)) (node (lf 131953274978448) (lf 12482723886) (lf 131953274978448) (lf 131953274978448)) (node (lf 53331750412305) (lf 1135024762163740756) (lf 53331750412305) (lf 53331750412305)) (node (lf 141303419347153) (lf 1153018271025725452) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1220629) (lf 15301910628) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 16912449620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691760790363645214744) (lf 1022424876948422668) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249001657) (lf 7674584206371291693076) (lf 17249001657) (lf 17249001657))) (node (node (lf 12684845205) (lf 918834388602028086) (lf 12684845205) (lf 12684845205)) (node (lf 4228358177) (lf 1135024762163740718) (lf 4228358177) (lf 4228358177)) (node (lf 811075) (lf 1022435873004388378) (lf 811075) (lf 811075)) (node (lf 3416479) (lf 1153025968546758682) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3522881) (lf 1153030367398641702) (lf 1204363)) (node (lf 1384489) (lf 139647037456468) (lf 1384489) (lf 1384489)) (node (lf 14698504387) (lf 1144016568389894202) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 140752723607612) (lf 1663147) (lf 1663147))) (node (node (lf 1207006482449645572) (lf 3473779) (lf 1153029269497610302) (lf 1207006482449645572)) (node (lf 33538930286629) (lf 123157382692916) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556881) (lf 9298140915524447191126) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 6936651389728249266190) (lf 679987) (lf 679987))) (node (node (lf 14429659287) (lf 100064484048942) (lf 14429659287) (lf 14429659287)) (node (lf 833265998702641304) (lf 138553498501216) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1126020317460381850) (lf 1022424877082640398) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153056760913395896) (lf 7674692292762348781588) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10805764239) (lf 918836587491065914) (lf 10805764239) (lf 10805764239)) (node (lf 13624729795) (lf 8043600170231632674868) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229124) (lf 1022408385884373028) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162383) (lf 7969786161343779700768) (lf 3162383) (lf 3162383)))) (node (node (node (lf 122887) (lf 3457359) (lf 7674701315354766327856) (lf 122887)) (node (lf 12416524453) (lf 1135026961925505114) (lf 12416524453) (lf 12416524453)) (node (lf 1062963875027697860) (lf 1135019264605585484) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 1022435875957178438) (lf 1957999) (lf 1957999))) (node (node (lf 5435957263) (lf 3441023) (lf 1153035867104346182) (lf 5435957263)) (node (lf 134702591025317) (lf 117660227125306) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 9371981937213971415130) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 6789194530728616263694) (lf 1728691) (lf 1728691))) (node (node (lf 5973155865) (lf 125353386082350) (lf 5973155865) (lf 5973155865)) (node (lf 9224227824150619963546) (lf 1080962874132037678) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101255887) (lf 1022420479438716948) (lf 15101255887) (lf 15101255887)) (node (lf 14020088513050675347516) (lf 6936696430122569564182) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 855771900466610318) (lf 927853682350473292) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026930679425286276) (lf 981883680853753908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 1022420480646676518) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326231) (lf 8560145022098342395936) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598041) (lf 3391835) (lf 1153040263674527792) (lf 598041)) (node (lf 34637904994319) (lf 1080989263820882020) (lf 34637904994319) (lf 34637904994319)) (node (lf 14027448519) (lf 9298194953222417596492) (lf 14027448519) (lf 14027448519)) (node (lf 1974385) (lf 1152999579327774732) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 13690830853) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855654) (lf 138552156323916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384967) (lf 9372026979807314968678) (lf 14564384967) (lf 14564384967)) (node (lf 8523800663) (lf 1153030365788028942) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269907) (lf 963869285364187188) (lf 1269907) (lf 1269907)) (node (lf 4228341807) (lf 981896874993221678) (lf 4228341807) (lf 4228341807)) (node (lf 6510288929) (lf 1022420479572934678) (lf 6510288929) (lf 6510288929)) (node (lf 17249067199) (lf 7010609507207108591638) (lf 17249067199) (lf 17249067199))) (node (node (lf 11476983971) (lf 1135019265209892940) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 9372080995515052818484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257865) (lf 1022424879364341808) (lf 15638257865) (lf 15638257865)) (node (lf 3162407) (lf 7674638258362913259556) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 7231952430489609371686) (lf 548875)) (node (lf 56628540203047) (lf 119855827861588) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638077641) (lf 9372080996614564446262) (lf 15638077641) (lf 15638077641)) (node (lf 1958125) (lf 1022421581634715708) (lf 1958125) (lf 1958125))) (node (node (lf 1812045835) (lf 3359083) (lf 8560145037491505184828) (lf 1812045835)) (node (lf 3959873587) (lf 14362001454) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 1135026961187029076) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419117745) (lf 7010609501709550452748) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 83418980840614172431630340) (lf 16107217008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 125358687682646) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 1044959917515800588) (lf 14564384969) (lf 14564384969)) (node (lf 17248985321) (lf 6936768486617095995412) (lf 17248985321) (lf 17248985321))) (node (node (lf 12684894349) (lf 963870384875814966) (lf 12684894349) (lf 12684894349)) (node (lf 4094107697) (lf 1135026961187029038) (lf 4094107697) (lf 4094107697)) (node (lf 1859779) (lf 1022413883174158368) (lf 1859779) (lf 1859779)) (node (lf 3178761) (lf 6125057710773940551712) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3227973) (lf 7010591507102250238000) (lf 1597587)) (node (lf 7046766631) (lf 1035945571099918422) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 9371954898024021098554) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389533805) (lf 936853182742134846) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 3187075) (lf 1153040264614051902) (lf 13758505101)) (node (lf 93089501971846011145191444) (lf 138550545711156) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8855446076609906966728) (lf 8486529212276024311894) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007267) (lf 1153006176531857422) (lf 2007267) (lf 2007267))) (node (node (lf 14429905047) (lf 112159112134702) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 138553766936676) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107603021) (lf 1022435872199081998) (lf 6107603021) (lf 6107603021)) (node (lf 2056315) (lf 7231979442191768993812) (lf 2056315) (lf 2056315))) (node (node (lf 1319055) (lf 102263641767994) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 9297978767246163886132) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1022420480512458788) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326223) (lf 7010591498306157215776) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1171591) (lf 3244369) (lf 7305793455477668479024) (lf 1171591)) (node (lf 15637881001) (lf 1026943869403299936) (lf 15637881001) (lf 15637881001)) (node (lf 1062962225558880396) (lf 8412697194487219961932) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210991) (lf 1022435876628267088) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288604689) (lf 98965106622469) (lf 8560262142076933308496) (lf 3288604689)) (node (lf 9002857885867424759972) (lf 126456320278586) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385285) (lf 8855464099248444571744) (lf 5973385285) (lf 5973385285)) (node (lf 8389566549) (lf 7969786151448175050766) (lf 8389566549) (lf 8389566549))) (node (node (lf 14563877015) (lf 139646903238702) (lf 14563877015) (lf 14563877015)) (node (lf 4094124085) (lf 100061195714606) (lf 4094124085) (lf 4094124085)) (node (lf 1843407) (lf 936830092997951508) (lf 1843407) (lf 1843407)) (node (lf 9445872513900345131196) (lf 6936723451720333836310) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1297089471455625232) (lf 112159246417996) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 47834058006599) (lf 1135006070466052148) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1022425978204897318) (lf 1908841) (lf 1908841)) (node (lf 3277083) (lf 8560181050895361425440) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1187975) (lf 3440993) (lf 7674692312553558081592) (lf 1187975)) (node (lf 91277957943850287122169870) (lf 1144039658738401380) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448463) (lf 1035941170838667342) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488510795824) (lf 7674512144379207122956) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 13825531982) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 123159127523406) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1022395190134030348) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1153049057485979662) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 1026919677798285319) (lf 12550627475) (lf 12550627475)) (node (lf 8523341871) (lf 981897974504865838) (lf 8523341871) (lf 8523341871)) (node (lf 15101272273) (lf 1022435872735952918) (lf 15101272273) (lf 15101272273)) (node (lf 141304359002353) (lf 7674701301061115166742) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10773132748219717271556) (lf 113258758045774) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5973286983) (lf 9371783759039157452854) (lf 5973286983) (lf 5973286983)) (node (lf 132506789388457) (lf 1044959919931719728) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309863) (lf 8560118002699601379364) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3440955) (lf 7010609516003201613862) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 125353386082388) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302231115) (lf 8412634134196832010298) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 1022425979681292348) (lf 1941675) (lf 1941675))) (node (node (lf 10403029131) (lf 3375473) (lf 7969885255928744820796) (lf 10403029131)) (node (lf 12148170899) (lf 16912449582) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573325) (lf 1135030259721961556) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445818464107209818288) (lf 7674728317161321299980) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 810731505810817156) (lf 16912523388) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 125358956118106) (lf 3825639449) (lf 3825639449)) (node (lf 1008925627905540248) (lf 1022399588314824718) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443580601) (lf 6936804515414115024916) (lf 16443580601) (lf 16443580601))) (node (node (lf 103364831690900) (lf 1008906381149601846) (lf 103364831690900) (lf 103364831690900)) (node (lf 1441185969646010416) (lf 1135030259721961518) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 64328745918533) (lf 1022421579755667488) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293449) (lf 7969741125347505913888) (lf 3293449) (lf 3293449)))) (node (node (node (lf 172037) (lf 3162439) (lf 1153022671488221232) (lf 172037)) (node (lf 3825606697) (lf 1008926172358901850) (lf 3825606697) (lf 3825606697)) (node (lf 5436448781) (lf 9372080998813587701818) (lf 5436448781) (lf 5436448781)) (node (lf 8389501005) (lf 140754334236734) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961593089371192508422) (lf 3416479) (lf 1153030369411907652) (lf 9961593089371192508422)) (node (lf 101716973740197) (lf 119858981978166) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609906933904) (lf 9372081014206750490710) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023651) (lf 7969714093854136991758) (lf 2023651) (lf 2023651))) (node (node (lf 2214797335) (lf 9060384814) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 139653412798566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389402709) (lf 1022399588717477908) (lf 8389402709) (lf 8389402709)) (node (lf 1007675) (lf 8560172037099036901396) (lf 1007675) (lf 1007675))) (node (node (lf 1269911) (lf 1008908580172857402) (lf 1269911) (lf 1269911)) (node (lf 97926681115941660810297348) (lf 7600977391653600460852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 1022431475628900388) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 8560118000500578123808) (lf 3277077) (lf 3277077)))) (node (node (node (lf 139271) (lf 3424599) (lf 7674737344151785357360) (lf 139271)) (node (lf 3959775267) (lf 1080987063388209159) (lf 3959775267) (lf 3959775267)) (node (lf 44535523106831) (lf 9371927886321861476428) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735119) (lf 1044959922616074328) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715087) (lf 1089582) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424645268) (lf 113263388508236) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704818709) (lf 9371981940512506298464) (lf 5704818709) (lf 5704818709)) (node (lf 7852433461) (lf 7010609502809062080526) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 837768495663366196) (lf 12416458905) (lf 12416458905)) (node (lf 1423205656064114740) (lf 1144014369366392878) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1794255) (lf 140752723279892) (lf 1794255) (lf 1794255)) (node (lf 2089087) (lf 6936768487716607623190) (lf 2089087) (lf 2089087))) (node (node (lf 15100813465) (lf 981896878013235276) (lf 15100813465) (lf 15100813465)) (node (lf 98531217785703672605851654) (lf 9371927873127721943092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 1044959919260631078) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3277089) (lf 1153040262600785952) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187973) (lf 3424613) (lf 7674701319752812838968) (lf 1187973)) (node (lf 7583703087) (lf 1144040757645852679) (lf 7583703087) (lf 7583703087)) (node (lf 8781587041621250719886) (lf 8855446074954330406990) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507192074449) (lf 7231844329804901122060) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 14362386518) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 138552290541646) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650839) (lf 1022405085738827788) (lf 16577650839) (lf 16577650839)) (node (lf 2023607) (lf 5903651739295679725588) (lf 2023607) (lf 2023607))) (node (node (lf 14698111123) (lf 1080962875676033076) (lf 14698111123) (lf 14698111123)) (node (lf 69823216672815) (lf 1080977167783411758) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101206689) (lf 1022407285701640218) (lf 15101206689) (lf 15101206689)) (node (lf 17249050849) (lf 7305631313796454940698) (lf 17249050849) (lf 17249050849))) (node (node (lf 10773348927599102173188) (lf 1008919575154917454) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7047028805) (lf 1080963973643927606) (lf 7047028805) (lf 7047028805)) (node (lf 16175145129) (lf 140754334122032) (lf 16175145129) (lf 16175145129)) (node (lf 3457327) (lf 1153024869706203172) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138823) (lf 3309885) (lf 7231979452087373643814) (lf 1138823)) (node (lf 1035920284480454790) (lf 131950455947348) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13758980291) (lf 8043708259921224646714) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 1022435875286089788) (lf 1958059) (lf 1958059))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 8560262131081817030716) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 113261777895476) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595473) (lf 1144040757645852756) (lf 132505178595473) (lf 132505178595473)) (node (lf 958515) (lf 1153049057351761932) (lf 958515) (lf 958515))) (node (node (lf 84023517546404981246148614) (lf 17046741118) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639145) (lf 139652607492186) (lf 12416639145) (lf 12416639145)) (node (lf 12765696388194831515674) (lf 1022413881966198798) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17248755897) (lf 7969822183543728963604) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805797015) (lf 1080963975187660854) (lf 10805797015) (lf 10805797015)) (node (lf 4765294659) (lf 1135033558256893998) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1022435873407041568) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244301) (lf 7010555469509138186272) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1220741) (lf 3293511) (lf 7969840213335401267248) (lf 1220741)) (node (lf 11879653543) (lf 1035947770123173978) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323589) (lf 981896874993287244) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484325) (lf 1044959921273897028) (lf 16980484325) (lf 16980484325))) (node (node (lf 1187857) (lf 3539325) (lf 8560262135479863541828) (lf 1187857)) (node (lf 99517816152213) (lf 139650191573046) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 9298167939321234718810) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 6936723447322287325198) (lf 2056403) (lf 2056403))) (node (node (lf 3825410069) (lf 119855827861550) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648923) (lf 927840484519739438) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101288663) (lf 1022408384810631188) (lf 15101288663) (lf 15101288663)) (node (lf 2056379) (lf 1153049057888632852) (lf 2056379) (lf 2056379))) (node (node (lf 12819030159) (lf 1080966174210916410) (lf 12819030159) (lf 12819030159)) (node (lf 125907840311491) (lf 8265069185507607035956) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 140754334023716) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211543) (lf 7969840204539308245024) (lf 3211543) (lf 3211543)))) (node (node (node (lf 204817) (lf 3227993) (lf 7969930285327948841008) (lf 204817)) (node (lf 26941189349415) (lf 1144037459580928096) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758551566) (lf 9298167931624653324364) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114734831) (lf 140754334580840) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456909) (lf 12214902838) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930775) (lf 123158993305676) (lf 34638441930775) (lf 34638441930775)) (node (lf 12618104419557713788950) (lf 9298194966416557129828) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980549861) (lf 7674701296663068655630) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270046982567772170) (lf 927840488345157684) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16980091061) (lf 1135009369000722478) (lf 16980091061) (lf 16980091061)) (node (lf 2089167) (lf 1022408384944848918) (lf 2089167) (lf 2089167)) (node (lf 1720444884832075838) (lf 6936804516513626652694) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 2617548835) (lf 1035940073407561804) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 9298185932829023305780) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789404901) (lf 846773493613166640) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195173) (lf 1153012775078117412) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253521) (lf 3457383) (lf 7674728341350577111096) (lf 1253521)) (node (lf 16107577512) (lf 1144052852743716988) (lf 16107577512) (lf 16107577512)) (node (lf 62127843434573) (lf 9298194954321929224270) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 6936768482219049484300) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14161207443) (lf 14630838362) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 15033172052) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1022418279878557708) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 7969714097152671875092) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805797013) (lf 1144013270459334708) (lf 10805797013) (lf 10805797013)) (node (lf 17114325175) (lf 125351037141038) (lf 17114325175) (lf 17114325175)) (node (lf 141302345441441) (lf 1022420479841370138) (lf 141302345441441) (lf 141302345441441)) (node (lf 3187075) (lf 1153018271965249562) (lf 3187075) (lf 3187075))) (node (node (lf 1026913085091496068) (lf 1080977169192976462) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 8486466144289054965814) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1022425979412856888) (lf 893003) (lf 893003)) (node (lf 3391797) (lf 6789194543922755797030) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155655) (lf 3522871) (lf 1153018272770555942) (lf 155655)) (node (lf 30239724216359) (lf 117656670355540) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270277) (lf 8486529194683838267446) (lf 14564270277) (lf 14564270277)) (node (lf 811051) (lf 140752723574840) (lf 811051) (lf 811051))) (node (node (lf 1646761) (lf 3260777) (lf 7305766440476973973564) (lf 1646761)) (node (lf 1466419) (lf 13690830894) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 1008926169741606996) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419314385) (lf 6936804511016068513804) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 46732801155093) (lf 15435874309) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651826838) (lf 17046683732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438467608) (lf 1022425976460066828) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577798361) (lf 8560027921910960783380) (lf 16577798361) (lf 16577798361))) (node (node (lf 12684845197) (lf 927841587856785462) (lf 12684845197) (lf 12684845197)) (node (lf 4228325425) (lf 1144031961552699438) (lf 4228325425) (lf 4228325425)) (node (lf 811043) (lf 1044959918455324698) (lf 811043) (lf 811043)) (node (lf 3514795) (lf 1153030366593335322) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3547567) (lf 7969930279830390702118) (lf 1335435)) (node (lf 2751782949) (lf 981902375571374166) (lf 2751782949) (lf 2751782949)) (node (lf 14698504331) (lf 8265105217603160948794) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 140750105829436) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1207006482650996740) (lf 3539315) (lf 1153030369009254462) (lf 1207006482650996740)) (node (lf 33538930286613) (lf 125356405981236) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579089) (lf 9371927891819419615318) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 7305586271203111387150) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12282159251) (lf 100064618266670) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (node (lf 6510305365) (lf 1022425976594284558) (lf 6510305365) (lf 6510305365)) (node (lf 1108019664322756792) (lf 7969840197942238478356) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12819112087) (lf 918836587625283642) (lf 12819112087) (lf 12819112087)) (node (lf 14161600707) (lf 8264961099116549947444) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229092) (lf 1022413883442593828) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211535) (lf 8560081971703559094304) (lf 3211535) (lf 3211535)))) (node (node (node (lf 188423) (lf 3490127) (lf 7969849220534656024624) (lf 188423)) (node (lf 15637749925) (lf 1144034161180262490) (lf 15637749925) (lf 15637749925)) (node (lf 936861435992506508) (lf 1144026463994544204) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7584211047) (lf 1044959921408114758) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731789) (lf 3473791) (lf 8560262136579375169606) (lf 2214731789)) (node (lf 134702591025301) (lf 119859250413626) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698569923) (lf 9298239996915272777818) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 6936768483318561112078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893333) (lf 126452763508782) (lf 10268893333) (lf 10268893333)) (node (lf 9224218816401005428890) (lf 1135006070465789998) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 17114603735) (lf 1022421578950361108) (lf 17114603735) (lf 17114603735)) (node (lf 141304224719037) (lf 7674566193072293806102) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 927853682484691020) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 1008905279020630068) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 1022421580158320678) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162395) (lf 1153025968949411872) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598057) (lf 3490139) (lf 1153049059767681072) (lf 598057)) (node (lf 25841409253391) (lf 1135032459349426276) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 9298239989218691383372) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 5903624713299868942348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7674638256168252850316) (lf 13691297868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 139651667968076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577667287) (lf 9372081023002843512934) (lf 16577667287) (lf 16577667287)) (node (lf 8523800631) (lf 7969930266636251168782) (lf 8523800631) (lf 8523800631))) (node (node (lf 1269899) (lf 1008905281503756340) (lf 1269899) (lf 1269899)) (node (lf 8523341883) (lf 1008918473160097838) (lf 8523341883) (lf 8523341883)) (node (lf 6510223393) (lf 1022424877619511318) (lf 6510223393) (lf 6510223393)) (node (lf 17114783935) (lf 7674692293861860409366) (lf 17114783935) (lf 17114783935))) (node (node (lf 12013854883) (lf 1135019265344110668) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 837769591886659638) (lf 1646665) (lf 1646665)) (node (lf 15638257833) (lf 1022425978875985968) (lf 15638257833) (lf 15638257833)) (node (lf 3211559) (lf 8560081973902582349860) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286739) (lf 3326265) (lf 7674674288259443916838) (lf 286739)) (node (lf 88858040197222780681601030) (lf 123154362794068) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638143177) (lf 7600977394952135344186) (lf 15638143177) (lf 15638143177)) (node (lf 1941731) (lf 882808887701962812) (lf 1941731) (lf 1941731))) (node (node (lf 1812062219) (lf 3391851) (lf 1153025970828460092) (lf 1812062219)) (node (lf 12282405043) (lf 14630469678) (lf 12282405043) (lf 12282405043)) (node (lf 101553901283135817486237712) (lf 1026943867054456916) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9445818464107210014928) (lf 1153024868095590412) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10182981059645284720644) (lf 16107044871) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772813353) (lf 138552827412566) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384921) (lf 140752723214348) (lf 14564384921) (lf 14564384921)) (node (lf 17248985305) (lf 7010555462912068419604) (lf 17248985305) (lf 17248985305))) (node (node (lf 12684796045) (lf 981884783251111990) (lf 12684796045) (lf 12684796045)) (node (lf 4094107681) (lf 1144034160575987758) (lf 4094107681) (lf 4094107681)) (node (lf 1859747) (lf 1022418281220735008) (lf 1859747) (lf 1859747)) (node (lf 3211529) (lf 6493992592248802672672) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597603) (lf 3260741) (lf 7231952435987167510576) (lf 1597603)) (node (lf 3288670245) (lf 1080981567373705302) (lf 3288670245) (lf 3288670245)) (node (lf 5436448837) (lf 9298185936127558189114) (lf 5436448837) (lf 5436448837)) (node (lf 7584194637) (lf 1022431477373730878) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 3219847) (lf 1153049060707205182) (lf 918813498284261508)) (node (lf 93091568025198314593337380) (lf 139650057355316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8265082710607389065360) (lf 9298185951520720978006) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 6493974567954688507918) (lf 2007251) (lf 2007251))) (node (node (lf 7896026202252887867526) (lf 113258623778862) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550665770) (lf 139653278580836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389353557) (lf 1044959917650018318) (lf 8389353557) (lf 8389353557)) (node (lf 1024123) (lf 7969849205141493235732) (lf 1024123) (lf 1024123))) (node (node (lf 1564833) (lf 963872583899070522) (lf 1564833) (lf 1564833)) (node (lf 55531042086981) (lf 7600896326860307644468) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1022424878559035428) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 7305739403486046912544) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1237127) (lf 3260753) (lf 7674728336952530599984) (lf 1237127)) (node (lf 8560118009301034123428) (lf 1035951068523839584) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1062963875027648652) (lf 8486484170782192386124) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523735143) (lf 1044959922079203408) (lf 8523735143) (lf 8523735143))) (node (node (lf 5436088337) (lf 100064618266629) (lf 1153040265822011472) (lf 5436088337)) (node (lf 9002857885867424759956) (lf 131953878499386) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852466261) (lf 9298185957018279116896) (lf 7852466261) (lf 7852466261)) (node (lf 8389566517) (lf 1153018271159943182) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 139647037456430) (lf 10805780629) (lf 10805780629)) (node (lf 8389107771) (lf 981884780365135918) (lf 8389107771) (lf 8389107771)) (node (lf 2089185) (lf 1022431474555158548) (lf 2089185) (lf 2089185)) (node (lf 1153060609606975676) (lf 7305658333195195957270) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319065) (lf 963882479369502796) (lf 1319065) (lf 1319065)) (node (lf 56630687899719) (lf 1144013269855010868) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243941) (lf 936839988602601510) (lf 62129454243941) (lf 62129454243941)) (node (lf 3178785) (lf 1153030366995988512) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253511) (lf 3490145) (lf 7969840217733447778360) (lf 1253511)) (node (lf 1450033) (lf 1135033558861054054) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1135020364117213262) (lf 13893198023) (lf 13893198023)) (node (lf 13577312605488242360368) (lf 6493974566855176880140) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812127763) (lf 688133) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 125358150811726) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134423) (lf 1022398488668962828) (lf 14430134423) (lf 14430134423)) (node (lf 2089207) (lf 5903633724897170210836) (lf 2089207) (lf 2089207))) (node (node (lf 12550627467) (lf 1026919680147488820) (lf 12550627467) (lf 12550627467)) (node (lf 34638576148527) (lf 1008919572671741998) (lf 34638576148527) (lf 34638576148527)) (node (lf 17248821465) (lf 1044959918186889238) (lf 17248821465) (lf 17248821465)) (node (lf 17249067249) (lf 1153025968278323222) (lf 17249067249) (lf 17249067249))) (node (node (lf 10773348921001831055364) (lf 963883579015348302) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028807) (lf 8043699250522946633782) (lf 7047028807) (lf 7047028807)) (node (lf 15638241481) (lf 140749300326448) (lf 15638241481) (lf 15638241481)) (node (lf 3326247) (lf 7010609514903689986084) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 7305757421183091310630) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 126452763508820) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107537483) (lf 8855355991966666555450) (lf 6107537483) (lf 6107537483)) (node (lf 1958115) (lf 936852083230507068) (lf 1958115) (lf 1958115))) (node (node (lf 11476770955) (lf 3441009) (lf 1153030368875036732) (lf 11476770955)) (node (lf 12550856883) (lf 17046683694) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595533) (lf 1144037459110920276) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464106941382832) (lf 8560172032700990390284) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1237015) (lf 16912449543) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 126458467762266) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 1022405085873045518) (lf 1794139) (lf 1794139)) (node (lf 16443449529) (lf 7010591491709087449108) (lf 16443449529) (lf 16443449529))) (node (node (lf 103364831690892) (lf 1026920779524898870) (lf 103364831690892) (lf 103364831690892)) (node (lf 1441185969646010400) (lf 1144037459110920238) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 107598678076773038304280644) (lf 1022424878290599968) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326217) (lf 8560036935707285307424) (lf 3326217) (lf 3326217)))) (node (node (node (lf 303109) (lf 3211591) (lf 7010609521500759752752) (lf 303109)) (node (lf 7046832169) (lf 1026940570734198874) (lf 7046832169) (lf 7046832169)) (node (lf 5167947789) (lf 9298086866831360507980) (lf 5167947789) (lf 5167947789)) (node (lf 16175177957) (lf 1022425980218163268) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961593105863934074886) (lf 3441021) (lf 7969930296323065118788) (lf 9961593105863934074886)) (node (lf 101716973740181) (lf 123157516910646) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609772716176) (lf 8412724223781565628506) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023635) (lf 1153009475066789902) (lf 2023635) (lf 2023635))) (node (node (lf 3825410071) (lf 117656670355502) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559987) (lf 138554572243056) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389402701) (lf 1022401787740766228) (lf 8389402701) (lf 8389402701)) (node (lf 2072827) (lf 1153030366190682132) (lf 2072827) (lf 2072827))) (node (node (lf 12819062927) (lf 1026922978682372154) (lf 12819062927) (lf 12819062927)) (node (lf 97926681115943860034904068) (lf 918833285667848244) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563297027211302) (lf 1022435873675477028) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293461) (lf 1153022670414479392) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204807) (lf 3473751) (lf 7969885249331675054128) (lf 204807)) (node (lf 12550758563) (lf 1080987064931844192) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 8412724216084984234060) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523735087) (lf 140752723837016) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456911) (lf 1105966) (lf 11879456911) (lf 11879456911)) (node (lf 1499191) (lf 13690896460) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 9298240000213807661152) (lf 1761367) (lf 1761367)) (node (lf 2072821) (lf 7305757407988951777294) (lf 2072821) (lf 2072821))) (node (node (lf 14563942553) (lf 837768495797583924) (lf 14563942553) (lf 14563942553)) (node (lf 12685107381) (lf 918836583665713198) (lf 12685107381) (lf 12685107381)) (node (lf 2089179) (lf 140754333892628) (lf 2089179) (lf 2089179)) (node (lf 1720444884832141422) (lf 7010555464011580047382) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 15100813457) (lf 1008918475643289676) (lf 15100813457) (lf 15100813457)) (node (lf 98531217821732469624815622) (lf 8855446060660679245876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 140752723427366) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3293473) (lf 1153049058693939232) (lf 3293473) (lf 3293473)))) (node (node (node (lf 1253509) (lf 3457381) (lf 7969849224932702535736) (lf 1253509)) (node (lf 7583703057) (lf 1144040758250029158) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 9371954909019137376334) (lf 1712209) (lf 1712209)) (node (lf 132507192074417) (lf 7674566187574735667212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161191059) (lf 14362402902) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 139651802185806) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 1022407284762116108) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 6493974571253223391252) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 1135006071070359604) (lf 12550627467) (lf 12550627467)) (node (lf 12819325111) (lf 1135020364117164078) (lf 12819325111) (lf 12819325111)) (node (lf 17248821409) (lf 1022413882771505178) (lf 17248821409) (lf 17248821409)) (node (lf 17248952545) (lf 7969714100451206758426) (lf 17248952545) (lf 17248952545))) (node (node (lf 125906229436579) (lf 1008919575289135182) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 1135007169977679926) (lf 5973352521) (lf 5973352521)) (node (lf 8855486620552901755048) (lf 846777891659677752) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522863) (lf 7969849213937586257956) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 7674701309857208188966) (lf 1204359)) (node (lf 8486322021408760414342) (lf 138547391594580) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698520779) (lf 8265069188806141919290) (lf 14698520779) (lf 14698520779)) (node (lf 1859787) (lf 1044938474623098940) (lf 1859787) (lf 1859787))) (node (node (lf 1155085) (lf 3359091) (lf 1153040264479834172) (lf 1155085)) (node (lf 12550824083) (lf 12080283700) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 1135039055815114836) (lf 123709085556937) (lf 123709085556937)) (node (lf 974947) (lf 7674512145478718750734) (lf 974947) (lf 974947))) (node (node (lf 10256777044238889312262) (lf 17046757502) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416639129) (lf 125359358771296) (lf 12416639129) (lf 12416639129)) (node (lf 14698569931) (lf 1022418280012775438) (lf 14698569931) (lf 14698569931)) (node (lf 15638143161) (lf 8560117993903508357140) (lf 15638143161) (lf 15638143161))) (node (node (lf 10805797007) (lf 1135007170716205110) (lf 10805797007) (lf 10805797007)) (node (lf 13356277955) (lf 1144052852273938478) (lf 13356277955) (lf 13356277955)) (node (lf 130307766132901) (lf 1044959918857977888) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260685) (lf 7231916398394055458848) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1351813) (lf 3342663) (lf 1153024870511509552) (lf 1351813)) (node (lf 12416524455) (lf 1080983766262743130) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 1008918473160163404) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 140752723673156) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973581) (lf 3359103) (lf 1153049061109858372) (lf 1140973581)) (node (lf 103916265447589) (lf 112162668904506) (lf 103916265447589) (lf 103916265447589)) (node (lf 6107619411) (lf 9371954915616207143002) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 7305658328797149446158) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 123154228576302) (lf 5972893717) (lf 5972893717)) (node (lf 103916399583387) (lf 963869282075574318) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101288655) (lf 1022413882368851988) (lf 15101288655) (lf 15101288655)) (node (lf 2072701) (lf 5903651740395191353366) (lf 2072701) (lf 2072701))) (node (node (lf 1237135) (lf 1135009369739460666) (lf 1237135) (lf 1237135)) (node (lf 125907840344261) (lf 8486430114392524308532) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143297191) (lf 1022413883576811558) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227927) (lf 8560136014899087638560) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335889) (lf 3277145) (lf 8560226095687728234544) (lf 335889)) (node (lf 26941189349391) (lf 1144037459715145824) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920480632667160590) (lf 9371954907919625748556) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194319) (lf 5903597691702104670220) (lf 16175194319) (lf 16175194319))) (node (node (lf 14026940557) (lf 12214919222) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 125358016593996) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 9371981942711529554020) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549813) (lf 1153025967741452302) (lf 16980549813) (lf 16980549813))) (node (node (lf 1270064574753816586) (lf 98964972666932) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 138551150198964) (lf 1144016568389681198) (lf 138551150198964) (lf 138551150198964)) (node (lf 1144037465285902542) (lf 1022413882503069718) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 14093884496544902529086) (lf 7674674279463350894614) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532131) (lf 1035940073541779532) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 9371972909123995729972) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257893) (lf 1022420481317765168) (lf 15638257893) (lf 15638257893)) (node (lf 3227941) (lf 6789194542823244169252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384593) (lf 3539303) (lf 7969876246530466807864) (lf 1384593)) (node (lf 131953274978448) (lf 1144052852273938439) (lf 131953274978448) (lf 131953274978448)) (node (lf 53331750412361) (lf 9298239990318203011150) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419347177) (lf 7010555458514021908492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013756563) (lf 15033475168) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 15301640276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 846753702403866636) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577650871) (lf 8560009907512451268628) (lf 16577650871) (lf 16577650871))) (node (node (lf 10805797005) (lf 837769595174993974) (lf 10805797005) (lf 10805797005)) (node (lf 139650796044470) (lf 138546787287086) (lf 139650796044470) (lf 139650796044470)) (node (lf 1153045214162190496) (lf 1022421579353014298) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195139) (lf 7674674281662374150170) (lf 3195139) (lf 3195139))) (node (node (lf 8412526037914533249156) (lf 1080977169327194190) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 9371909859828724056118) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 936849884207251512) (lf 892971) (lf 892971)) (node (lf 3424565) (lf 6936768496512700645414) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p36157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2a5d9ca390d661cf43558c151c522ecc3928e0902ae0e3c6d14bb38bd20c8c5d98c2f069a2f725d9c3230bd20d4c1a78bb2982b1acc355872102b21c8a51cc6b30d5630543928a391882055c6d14c4194721aac3598c150e4617cc2fa91bd165a368c64486230c321a5472991d101c20224889804d1c9611d4699845513f128e635586b3182a1c8c2f085f30bea1c948de8b2d0e76186470491d3239e1a547298c410a1628e2620d1d10c4618646208089222601345318a2b1c9611d41e889f8988303746888e530e76188c2258435189a14bc62051d98ace394a8e7c68b072637d2644c73b19121cec2978535239e28da8e9c6ab0d66305439185f30e4a46f4596873b00ee144c28781531aae47648ed84970792390426a8c89a3a614ac64451db8e761ce42af51d98e76394c51cc567196e14bc6474a37947228dc04451d5841a1ce439e837f23a9475e3ee878ea3ab08846e451cf8e76129c2558c570a6232da60ad1cf0e3e39648de8b2d0c32305434a91d51b46475c39d91d90a56474a8ecc73b1911475e268818b1aad475630c86951cb21cec8ea85650a5e14e465b84a318991e4e3c9810b11261ed289fc50900d244fc42f51d58c321a5472c873b0aca474e6448c8f0a62128c6204c15a39e1c7c72c91bd0d1630540c6818f1b4615fc6ab856509a2323a60ad1bd239e1a2c8e8826f0bc217cc185834b0c46305422583c898c701a42498c618f2222a44264c159a22394c39c86230e7a1124720843318c230546318367238e46028e8ce530c46010401d84491c82344421989daa39f1864348868f01ca4736124827a8fbf22a43ef51cb94d629b404451bd8e7a46f41af51c981b202228e3d0dd07294716463914f2345470e1b38e34a383056404451bf892e157a8dec6bb0d661b6c2f48723057e169a8ddc137028a13728dcc4c1074e0f72438c7390dee19843b4425584aa07b242ac8ab10a9211e4388846a36f056412491b581ca022240dc827103546ce402914f913621f2305c60b229e205a8a5c73506e2452a1edc3db0b85204645f881123631cc43ac86a1065d46be25988b0a35b1cd41b1914aa357021c14251a987a239228aac58322a9469e371864f0ead469630f86c10a49468e1e885b2a343125c23a519f881202228bac73d21ae0d1c86c829d053e45d23e3c8ad0f8d467689f8068a1af1cf4312825704b2435a8cdc63b0d1d22ce32487569123224430547858f0a22ca8ccc47d0cd9465e14b915ca32b128c225478b8d961e2c4588744a32705a48c4475d8e621d728c8c6550eb943de39e90f6a31f22cc45a882290df1b9c3ad47878f0e21ba8c6c6490dce1d5a8a6c73d052e45328c5c4fd09b9462639e829706ee0d0a3f8d1450fe10a06125827a84fb0a0403f827ca30f1bfc0968308a30b195c39886e706ea1d628c1c7f723031cc4371864f0eb116de2c185b6a2ff162c33183db0df6172a8bec2410476169a446c78b111a182a8bdc60b1162230444651798b16163c10e48678f0e219a8b2c73d22c945de45a8864a2eb109c2128030a2e7108420e8030a2e34564462516f8b1a163c018516d8dca1d5a8b5c17302ee00c28b4c7490c4d1df63be87a50169459e86d8894a2cb0d6c3a951638c9245863988758a2bf162436e863d0b4d457637f812d06051fde8a288be8f131e243fb515b871a0b928acc8ab10f5455e129826a911f223c305515587a216da8a9c87d1136215a8a8c0dd0505453e44d8890a29b0ddc1a0514b851a0cba8a4c4bb09b51d5e3988756a28f094c13a826aa28b230445847f591361fd28a1c0f102294506028821aa27f224c3c9513d873e0f7a89dc03f0476077c0ff42d585de0c92165c2cb0d620b5289cc051047a086a89bc7b102c722bc3e8416182c600240b0513581ee03d4363513385220d02898c28f060544be27084e70d8d44b68968f9904723e9a896c235046e3ed2895c1010a42132a894c03d02a2022288bc5bd0806445a893c1df03fa07ec37082cea24b077c0fe51238db60b3a890c053074a106c1ee511f8b1216341e14fd1a23e3f2c1f88fd088df11bc1d283dca23f0fe41fa8fc89f2f3e5c88e83e307c211941cf8444a23b0ff41ff84449f2f11bc86a4f918836189a7c6cf8d1f2e089c7c84f8d845a08cc7c6511780a2445a88dc051047e022288cc41f0c4d445e10f802f07c144561ff84650969444e029840301113f5e7eb86671fa544462c587390dee1b1a887c325221b1b6c169510b8312063416947dd915e1f72884c23b00a2077c10f510780a208f41104835915a20d2882c49f0111440e39b863d0dba1d32880c40d011143fe45188ab102943f603e851482f312ec27e84da82eb05d40bc80308967230440844ad895a020425950fb85220b4a87cc5890b4943de1a183450d6218543a950f58f7e22a43d450f38dfe1b1a878c73b083e1492877c7370c82107c3a986af0a4943b64658399104b1e2441250e7880e1c82871c3bd0061204e39890e70f1622c487188130f0a230c3ad875d0d3617e43a250e386621a7487150eb918643a645a8812a1cf1cc440888bf06621a843ad50e585160cba871c3330bfe1d125cdc6571735438630588c3111f22d444750df873e0ff436c83c4a1bb208486dc8c1117d436629286c5068d435e29284c7099200c286ac3a507c9434e03e80830509) (ReplayFast.packedGroup 6 0xb42630c2271ba930c66468068948701a464680a69473197c24d868e943f19743b449bb807e01047ec90110b26403243dc65b0b8921de259882090bb160401f80411fba16d42c990228f2316243c847a590f622ac42147918db217a42d245998b3200ec0208623089a1cec3d28791148614b450f47918e7614e43c847d9913621da3d2c9e513a614bc3c8c9c90a62282a3bec0450ef91d7e454879100d11cb642881cd103e1f6235fc4910d67318403445999aae1aac3598c89137617d430c8c310d2a28e43af8e3523e217842e6872d0d7e19946d1885d0e3e1e9404481530b3234447044e4180d2475c0f645998d9618c42c082d1059e07ac1a585990e8a21d445588b69a231cf41af8e408f4b38240a08e53019e037406b8d111a66022c02280b50f4a22b43e791d9039939061c78e2890bb394c35586b323e2368c06787251cb20fdc0a185690922213442488a9115a21743d285090a0e135c72583e1073e13347204e4b9c96012c26c8d710296022406e80d71a2234cc04580b49aaf1aac3598c89137617d430c8c310d2a28e43af8e3523e2178433284511ca6368c06791f70e4a39641fb81430ad247e41f191ed1c96035c02580892252052c6ab91ef1ae147e67298e5907ee114435e86b309ae141c42e88a9109a124c8fc91ed09f2035c8fdc14b011147e621583df227a00a472084331a22037405751f7a3ee143c04480d709ca47b28fbc4510e761ce41f191ed01ae0224289855ea3eb476c28351f3863e02228f8cdbd182a1c928f7c0eb09b2141c08d91eb90b21eee45687baa3d3144c0444c1582aa305271ac6190bc217342c08623009a014c23a8e350e3e47a48f691ea914322d445086a6a3db394c72584551a6547ae35e804f00a61acc27c89ef1cb2136472551e9809e35c271ac623009a1864029847500a2013c39d87390d7e1acc3558725060a38d46b891e905be38228f4c0511bb138d627d89a31322266c4c3864f1c6a142c4c684bf07a2454a71ac52b1329317622a84d913dd30c64dd8c8918ba1acc3558c310e4a1a2c2fa8df523d202240aa831f1c6a368a3c9c79300d147560e691d50f7d38d639c873d06fe0e2c71a51e99cb237d435e86b3009e013402880531ae234cc6ec8e4b09f2098c26c8938a3cb32f408591d390b61ec645787b0a37f14bc65f4c5d991228e44dd8c3101be038c25584a718b939762988c5e997b0fcc2844c5d8b2239646d18c5d1a21325603480a1191b473c3c74c5d8792390426684370aca30fa618c68b0e3e30c40718e0918ba37d2629c52b18a530c638f868b0bea30c2643c5310a562762618ce091bea30c4044815718bb0e4c6d14c4b990e14e46254c538a6214bc61f4c31809a014402786b30d7e0c147048df51ae234cc6ec82df04c6249a5aec0eb02351d7e4dd85e10bea173451c8c890e761ce439686bf0d6618643558c310d2a1d7c3928b5d1cba471462e80890a1e46fc6294c5d894e314e39d879b8f36314c62e852d1929314e293852918891e6e65e8c530a6632320b1c1630f35471628991c38956022272ec581009e01445408a71060a193c371894b133e08348e285b48ebf1d7c5aec7390e7a397461a836d16b939761b391d2981b0d8c6064bb3918a200e45588028ebf26ec2f085f5147232245d991e50ebd2ece30c8c310d2a127425589bb0e3e17842e68a390b021cec39c872d0d7a1acc71a8e5d05de2ccc2af91c316751d7e38f85810e761ce439686bd0d661cf404491132236013c5228a81137e29c427c864f0dc628c45d984bf06361d7c4bc88c50516479e36988a39156228c35347fd916a1ff28f2c31f1cb9478e454885ca3c31f3c8efc8ad0f49476e42e91d591521f4a72ec7390e7a4752618c9bb1cba30c28eac37f1c692fae1b3836b17d5470e371864f238613e28e2d1710ebd470e1e5875f22e216ca618c5f50bc21acc3558725238a1cf48ed831b220e2ecc8e18c3116ba2fac1b691d4a3871ce439e837f23852ece39c873d06fe29c44a5899f06da2eca8eed14f102d476e39e8ad10e7a0d7c556834d1c51471639c8b3a9cbb39748e291daa2a71ba426d91530b65476e39c873b1992328c2938cdaa3a70d945cf51c5991226ec2fa87391cba2a0434585130112328c06e87390e763324311844b0a5a31a272ec9bb0d1617842fa85cd147216442c08c890c46199472e85610a26142c58791d30dca1cb431186190e7a013402989bf14e20d9c23a864f0ebe471450151d3811202f406e80d708960f247298d111a663904019843501160fc424980a323a3212c8e7c8af0f35463e18281c10601397639d918f197a291472e518f964a2f7472ecc8913761a2c2fa8dbd1ca6159c6d14dbd82ae3056070808897bb149c51049bb9472322435d86b30c321aac348868f0e46305412480e5137636f4044911b00a617145ee8a70937726ec6dec03f008239746de85931c8137261a888d89377039435586b30e4609241378c150112446c30c86bb0d66171402986cb0c621aac391830b0e721cb439e8bdd137629dc1a78367072a463c3a24bdd9cba37642d88e4a976708346e44a3999121aec35986190d5628e45d98bdd0bd21a4434785a50e46092407280410112246439e8e29237b0d3c4714c898d66186435585f30d1e31062058720985f038c0444bdd94721cf45968e29069e)) (q (ReplayFast.packedGroup 6 0x16042cd43a580a60e92209c7390825287e39c8a1e90f7162c43d49298c7624a210dc63b0435166639b8598a373014c8dc51f9847645028bec58922f9450e01e9142a27b014c89e51f78caa45b2899c73d226511be029846ea24b08ec89251178482445a10ec0510439087e028821e8447014411143e180a60f821f2c05307c90f7e02983de87bb014c1ee43e380a60f8a86ac05321a91da639c87688443014411041fd807e07f21a4c73d0691149639d85248e9f1cdc3a743ab8b1a0eaa05dc04d0175172e2c585ca825f013c09740af807602ba08ac03d0229169e2c485a68b5716242d545c98b1617222e3c58b0b8d17162c585c48b87162c2e141fb807e07ea101c03f040507fe01f81fe840300fc10043c380820f0a1e0c04107810f1e02083c6878b01041e243c980820f221a0c73d06810d0e39e8342868b1cf41a243478e7a0d1a2d4c5890b5116b62c485ac8ea71cdc3a947518e6e1d423a6c7370e991d2e39b874a949f1cbc5274943807e250a3c8c6370f21469639d91a4a2f301448bc511f8082447a86fc04121bd1dee3bd80128d7f0fac35f51ef80d204243d8878ea3db2cdc13a8a94a3d30f842c683a70d8d47763638103217d4516310825904ae1b1c873c4c3098a00c285fc621217d3f7609f80391fb942fe30f9023813a45ba80ecfc120e60e4c81f4429875210a401284ca8b6b066c0ca8095015d118632785b4874b11841d283de9fb71ab435a87209fb31b642c485a70e4609144c74e538db217a43904cb1852e0ddc8c34a4f8e661cc466443db8de6197c2c585e107b5270637186e5196126ee76f82632041255618f89548e573f6485f45a58db2439c2d247298e521aa439549b98afe26ae28891e8932705340a58724931f1c8439181590649255618e8088928f1bd42fa831d0e45250e038802103fd24fe0278051061124a632f84970d29248637a831f02460c0a45fc5830ca61bac45f485d84a60dcc42e48bf841a16d242ec65710231cbc408478b934a14e44d547598d9618c43a2c72f0e89182e2c591ec88271bbc50f43799fea3cac1549072843700ec02084a3089d01ae48a80410f22166410d837908261ad42c5860b00d6287c4e090ff1c6501ae1bf85570a9e01ac03c91790b16375c3ac893b0a5624fa3acc98f041a293c2958a3a8c1732244aa860a8827086c1bc82a3122a0d4c1af861700ea00f402080791c223514209827b0d221c7c70e84d311e10de610d83791ca61e2c3ac887d12411e2e1a591d911b11d66035807922f2162c71a87591bae08341ab89708eb3162c6e291d9041a25c21bcc21b0b16245402087910b320de48f786b500821e442c591fd1375104e01e803f1a8a36b41548df886f324541a986cf04361ad42c580410f2216641bc891d08260db44a189470c62408a209c3771c65086e48a80410f221664209899310ba1d54035801900f243fc4aa8c8904360dfc8f690210eb2250c49489470c621b2c1a7900a8eb31d641a789b9041a25fa3acc6570e5e3f6c373820d0eb2298445f86310f15255687f872f12d624844aa86310d96195c1a7914490fb0d5c8ec485d932601043c8806b003201e4729821b23da21741b5836d1249217603580790032086c42e8943128e248431886cb23b20d2c805485d9212195c3719181118e226c43e885d23b20d2c80e485d92d62544106885ca3b300f401f86db21f540768c088c7113621f437186571fb6083442e901b06ae25aa7edc9970d964762729cc8911b1264e8fc806b00f20064729821b23da01043c889c10dde287c0dd81af23ed263e4c7852b1325270603580790032086c01f8041134225345358a7306fe27041b485810ca61bac106901d1fb60d3c1298593235a47742da51f9a3f21bbc8fec37b143d38d601e803f1c6a25428fcc03d007e25ec71ac6db1c69394e37a8c890c17182c4bd4413922a01043c8806b003201e4209821b23da47bc72950dda1ba0e5a8f7c077054601e4192806b00f2006410d86cf06a647bc4a18925128e18c41b5900aa3df0d4c367836d23b20c34809820d121147664cb89990c62402a729c06b00f20064209821b23da01043c885991ca626ec37791d8937701dc1518079064a01ac00c821b134225345358a7306d20a2418685810ca61bac10689bb05ca173440385b5104e21fa729c06b00f20064209821b23da01dc15183250b3247bc8fc89a106fe253453983691ca547e63778a1f037647de01e803b032547c612991aca1cb094c87251ef8b3224743778a1f007a00ec8f7833b032547be01e803b033547b62f086f110f547660d78a1e882701043c884131209182e1be8a1e88271bd448a807500f21664318827b23ae47b48ec86310b02006400a825b0e5e247447088d5121219741a7825305160d943298627065e104c30551ed8c620de48ec891ca3cb197c24d8694a3b31b3c46a890906a60db480551d78bc2460e32d869086f30de450f514584a620463a29145102142d685a908c908b226c42250ff86da0d9c49450b58b264212811c72f0dc6193c3a288b1118222fc3ab500d917a20941ca500b8e5e460c3a24fdd89a647927ecd0230b6242d272cc2a10d8d322636d8c889ca70834186900a9c9746cc7044e3585220d5c1694e0985120c341724d578c3a1a52688c7f5102d323687f86a6991300f401f828f0636) (q (ReplayFast.packedGroup 6 0x4bfe06792fd8fa607327c8c3c5078218fc7c852fb8f7604622cec03301961e0221ec59d087a0f0a340c6150c4a112a33ac6810cea189a97cc2c302291fe641f87c484f31e3c3fc827897db0db41b2836917d94bde1d888330f45482e206840b010e021490552f581ca12da979c0df09694bc614192ef810e020c28a52ed8232003c10752eb869a0572974c60d0c36112a973c8330f714b96043807f09691df6047877ca5c7199413e52e187de1d7a8d5c0e5235612d296fc62d0d9e0d4c3a2529b851e4a6a96ec6df0ea54b6e21c84410c4d0c1e1188037008e04dc8ce42ff860e1ae417f52d984961a2c13f4797a29e1e5a648c0d3192103fe07f86c6a5af03ac08552d583c607fa969c5a103fd4b4636c85a6a59f1f8c3d05263a4c6042a966c5a307894b2e076810aa593119427983dca57b0aa495e52c78f7a4b163d8810aa587002405152c181d64afe08587af0f76224a95ec06500ce07c495b810ea577084c95cc7e50fb54ade3f187b6a56b0b7c0ee8212a5670e7c45785df07894ab604592aca563473c3d3526b821249ac08d52ad816a4ab43d352af81de057c08d87bf0f954ab68e780a2a5571f1c3cc51b1a1b612cc8d852a99046208487490db23614a9e36186b506094a9639a869f1116205c46391b08d3f1a7c35192a3a2c243ae875832ea543090c0ff529f848a07f294ec289061a0aba94dc6f506014a6609a928b01de1ea43df811aa33f01048cf5297a33a01a43e0883f023a00441e952958b460f2265cc34d15a1324604980ae991732e4648852b191532e629a852f197132366468898a5271a84197529181de0462947c229044e3f92946c0c301823e8a945c08f01694a2606780c51d5d3c0e01a8039006e3c0a943c3f71c9d4a161249276a50739146e985b11ca94a06268810aa4ff03748e6527d8f1e21ac2ed527b84a609b2457c3fd115d49e60ee81eca4ef035c13d5275869e0d4c54c5273808200ec2245271849249be040827aa4db0424935c7b10f7949a632b9160a4cf0a24920526584664672925c343068a1ae430e87688c6718cc92552638f3e1ed2930c28b069a0cc292fc6d70e4149768a28340a4a31bd4928525b8dca1d6a173c30d05120b9a60bcc2108f6305a92cc2970d8d494636d9250a4af195c3ae5255851e448a929c2990439494618d8724a49f0a3c18d82cca49b18c4595524b875e166a899c357226548fe1ab923ea49318fc923c6e121f1488e36c9222a48b024c01852438de2172a8d9d1b305c949062c186eb114548fe1488342a47b09641a2523b8ebe1ea28c5c4bb231548e611f8220a46f01f425b523585220b3a919c63f078948c60b89174a45f05c4878522d82e243da915c2910d8d1ace359848ea1ef0d6c87b52238de2488a914c3a30781489e413884ca44b17341e585c2a447177c90ec5c30b9218348be921d228148863fb8744a43f078c0fd521d83be169a90dc39f07b948663a291af0661485e37b85e50e42485633086f70802103c2e1521383b215fa7e7cfd31f9e115475b5211906e20ac1d9520f84824502906c1510649482e39086db064948261d89207906601a2902c63d0dba1d2a2d2c5ef0b490efe31f83bf21f1480e45088c2a1b318f486c52018dae3e5a8ffc24d0bed47f61ab8346a38b092419251a38f1e1fb41074f77845a1d7a7bacf7509b23dda8a9c5f70e41230631988c088c308e41158460a2571dfc3d35127823a43963dd8780a1b31b7487c47518c821d427cbc6410e953056121820296bb1b5c3914a43849617da460c3af0b2d0cd612983349087210c42a84da915f0e7c1f046bf80961afa456c033148522ae2c19152915312a48e248a7807e449a2d2c5890b49229637491a2913f014c7cb489b8e7a4362230c58308c1226639a90e49127011c5ae48918492305212ac03704a90b560a582d490df1cc4437488789c244aa199c7350665165e2c08596821300d408445b38b0616ca0f9c03703e507be01b81ee83e300dc0f841ed806e07b21d9c03907650ec601c83b0876b00e41da40a580660292050c0330141028e01980a2814f00cc053411d808e047208dc047023504860238120823f011c08f4119808e0462086c035021902ce02280b2816b011405a40b9808a02e205bc045016d0846024821084270124109420f8092083a10bc049042d043e01a810e876f00e41db41f5806e07d210ac0490429042e01a810a87ab012c1ea43d780960f5a1e9c04b07a51d6e398875a8f2b23043ca40139126004a417c893105d1fae44987ea8fc3224c3f0479f91261e7a442c893110d1eae44987aa909f224c427483b912620ea41cc8a9110920b6454882c8fd322a43f447bf91521efa3d9c8a90f65209e4548838900f209c403488b9136224243ac89b11311ffe45587fe90d322ac43a481f903e21a2419c81f1065222640f888a90c7207c4314851903e214241fc81f107d21ae4358888903b21ac40e47f990d61fe23f6c86b0fd91f8e43587e28eff22bc3bf482b915e20aa3e4c8af0f911dee456877a8fcb22b43f246a7914e1a9a3cbc8a50d4d1e5644f86a680d31e5c034478f8f2a01a23c6c78f00d11e063c6806880271e0400947838f06004a3bfc77f002522d6465916090cb230c45a88650a3946463989190865f1cd419743358e6a0cd2198c73506611476399851c8b37) (ReplayFast.packedGroup 6 0x26405740a5814a4b3c93c540781da0aa408451db8aca13440e691db0a0516862d0913aa80b01241f785b10f1e1fb41095403805e00ac1e280850229500601b8139008e0fec93253ff826a03bc8ea8118a3a7042c8e98502a1fb020487e53fd844e07740f852c182664b02002c83b233a00141e953fb896a12bc9fcc63b089944de0e6913702154fde1fe8473243544060729100a7eb087401380baa7e700e41f9919ca7e3023c05953ef9a7a16c46a553ed89b235ba6efc38b070a377a9f5c593191d37e69f58ddf072637e29f5c38f0722376a9f4c09b22dd4a660609298a7cf0c6c9b053e5809e014495353e380da0a0a9f0cc0506c630b25f4c36706d62fa29efc04f01f24f760b3916ea77b4ef46d48df9055635029edc0c11a554f663338d9aa7af34e409f8d9ca7ab10cc06580a6a7a70a9c09e8108a7a304cc9e7c0eb02314f3635a86c30356069418453bb8b2636b29dbd3b71c7a0fc47274c61a77631846dc53cb855649e29e4c143027635429e3c2f3043d4f1606393c3811a0282950c5890b1e4a829e0c0d1018634aa9dfc2ab17914ef69de8d45054a34ea9dec2a7055236b29ddc233045a36929dcc039006e36ba9dbc3f907ea38e29dac1dd1c814ece06380cf1a114ec601a80391a914ebe1619360a75b01240228d1aa757024c05d53a9a75237b41148dd4a75308dc1168dbe94ab012452a8dd4a70310049c053a78d1647fa9d2cd4b09b234d29d1c0ed1fb947ae08d91eb0a054e8605f919ca73f217c284539d818e0234050939b82c607329b0c5890b1e4d829ccc5931b2d4e5e09a811aa72b012c0238d68a7271ad4360858b0b1a13e423283dea72313545e45375a71e4dd46ce538f8ace1594726538d8b12163c12381fea71738fc2698e56a713365c2698d9ca70f16242c683c4a70b16242c591ff14864d7a9bfd37f1b154e0e435878ea703162c2c684e507c14dfe2d88d98a6fb43a41974e4b8dd60da445f820d1c954dee72b8e510ad236829bcc40507854dde16f8d58a6eb158c6cd535b807a4d6a9b1c6b50d86162c2c79362a6e736e46a982a91c094dc620283c4876f01a441983b6a6df101406f843f096d4db62c4858b193232842e78c9c8663230c8748330a6d716242c5807300e217da9b4ce05072637b29b3cda90b2637ea52ac5890b16292c52885cf14a94d9606f84aea6c708741824c418d6a1ab42068c40a6c309140ff535f9b42381c1c98df0a6bb08f410e535b81e602548b753578b12162c9aac085010617da4b0c40d0d16039425a45c18dba1d4a07dc04701f63aa22dfc14d09d604ba07dc0fb0db6012476185bf05e63b4c07d804b1dca450c75089611dd6437c36c87131dc644ec2e08eec92c3450c75080491d8616fc1798ed301f6258426993551dc525860248ec312c20aa475d86d922754d5607d804b21be3b929a9c6db22854d2e1cf83c48b7f012c77284f30b7d25b6417885e8b7f03ec0248ec300963b9488b8eed12da3bac9a58085010e04bc01580f10b7e087a9a5c96d1dd6012c77280491d86445c776934b26ae04ba9a5c0fb00963b94016802b01e20f842dfcea100963b940248ec30b7e1aa436d90df0db24d2c7718ebb09a6164c509496d80963b940248ec3222e3bb407d814d025e03c436d90df0e2e1b647508ee31da644ec2e0cebb0552164c4b640fb80923b0c0258ee51a6634c407d814d09d610049a9812f005a4c0c2e083e0a6a7013c17e82f905e61c8c2de91e881f74d4c75b80491d86012c7729355269e0124761804b1dca34cc698935b005a00ac07d821f09ee021c1f0535b82920124761804b1dca34cc698812f09ee069c0f38edf043e08f411f8ecf070e3b4a9aac04926aa3b0a9a9c04b1dca34cc698935b09ee4d4c0258ee500924d3c76144f789e213dc363535b80923b0c9ad804b1dca0be40f3934f043d4d6e11e823f1d9e0e4c76953598fa21ec4084535380923b0c0258ee526aa445c9a9935782961ca29aac2fd05e61c929a9c12f222e00ac3949351847e087a9a7c5bd0b821c828a1c14722854d360ef81fa9fff09a47ff534b83fe44ec12385c4a6930a7412b8340a41f172c90785c296c3121c2418b60a68f03740728448a68b1c1438886c6a687176443587b6a6831b9c8b0533f848a080a99ec1bb068d4cbe01581fea3af182c8eb933b047a4cba99dc65b0bc21a3a99cc7ab0f991d5e28e8867119247da34cd2210ead1a5e34c860d0d2d4cde31d84a30d1d22962c188a48a431b1429090d706911e5614486ed0f294cd67d18fc3070e3ec2999c7850e8945d62909174a4b31bd439e9258916b206c45a5331843a0c02997c0e504f54cb68b08605065d4cae1e49052a653091c101532788120f22952c64906ce4a92992c5df0e4d4c8e1e891f7118e211422c532190ee0e5298fc28f0d8d4c76324862f090e19a298dc1df22814c6635c82cca62f0a5408882ce8b2f173c2cb53158d6e1c9a898c6f5063644c2989c6cf06a21d12988c1530a294c3e26090f0a61b4c349878afb0a562c12987c5270a6a2c6a986cafd162614bc59240fd81f603f4985c7130e0e1b1a984c269041d07b615481eca60f052c38f87170e1617141799305825e4c0e07e80fb0d8d1eb641f87ac889f4bec3c04447889e184c223472d819e1cb42465301853a095c1a352e787d20e7408592e70761)))) (q (q (ReplayFast.packedGroup 6 0x14c1ec8030aa3308fc10e55178b9e339aa8ac477088d544e125828487530ea4265551184ea2a5aa87c35b0b8154360fd85a6aa1705a41a25509888e112c0209172aa0f05a4a8250e383ee438aa82c29706ee0d22402c2e504d61fd440253198d524c625f3cbe706ce0d8c5fc4be7984a0dac5f355038b9a19aaa53c64d294d0e9e01783a7296144162529104aa0304440ca51af869e094c3ac91af235953fe1a78745116212cc1b386e7235a181491054eb91621814a7554fd8ca6173ca5354fb82e20a5c1a354f98cae09d4876875ca44348848b051c38952470a92ec73d24b9438639890e0a68318b49a0400387da000a4b6c3f312d9476e0a191da9f230ff47c852c5827e4b12a0fc3e9283d4bee09b92fa814b089c0525405845a5012163c151058d4f8e03893e2a26f04ec89b53078b164c1a8a2c73d228947a602991e8916b1b9c45a5321869a4c82a64c3fb2991530605f94c0a94f18b4a53543d81de50f2a3fc0ef28fd51ee062947aa85b031ca165323826a073234fc65526451806300869e914f08ec45354b18cc252c2002c1390009531601f94c4821f04f40874c2f809e30baa03c13d280d52060629480a9ef03240515413818a504aa06c3f5281950761fe941ca59f04e496753cb844e4f2a9cec13527394fd606b93f4a9eb04ec08552ad817e4ab20f6c23103d94ace20492b2a9c30374a7054dd829a5372a66c4032999532e12394ca887b103421e44678806119a96ec35d25b94b4e12392d2a83315b4a0c545584825152a11c57b284549e61139278a5f3054497c529b86364a6a452c65111494b261ff92c8a9e7090c0fe528d818a4a32944c0d1251111863718460a49b18b492648938266224a443c3a3110d53c61249150a9df1dd490040fb808a03ea9a5c3fd26954eae06993aaa437101c9c351f987fa486a1d2c3ff074916663088598a297077c8fc513d87fa44f2892c03f224922d61b888b5229552c637b920ea1c3160c8709180852b0a54a585341a4424d028e9c13f23a54c861b2932118a553b60e881cf011153ae259832ea9d3044416954e78bf217fc95154e58dfa172a8e0c2492381538e1e18029015d53861218284a9bf090c0fd54dd89da04ba980d30122812006450880105c9522e1e0948b0789536e1fb80d10f0153664158882a52f0ffc23283e2800b1364077811c8007012c26c9297000a000c3e0811ca9af021c0429141005604baa6ac04702721d7a923c1fb248e07f2a69c08724dd53460ee81eea99f1bc42e154cd8b7a0f7a94ac4092529532e2d181fea50303b409f9280a99308e4a63c1450ebd531689294150dc20efa000c0010006057a087c2a9021d530e8e7948ca98310dc95654bf84c64fc2a5ec023078952ee1c98f5ca973055c071919ea927037ca49510184964402a5bc42b28914b6607292d88b73038c25b44678b72119c1ef54b5887e5122a59d17d043952c6149803084ff039413f54af88da52b606c84aea957197c20d863b0c4d30be0a48c2e92db25b41d8522b8e7a48aa0b7c16f295305b48b754a784ea19aaa52c6af0d6e1c92a51c3ff07bd515e94580ef28ad52861bb923e8b8318f42e0549f91961d72919d2330895165e3158596a93b196c2e1549b87a2173c455549983461492963c0eb258d4b5e09992d69f23486c1cf8f90a92f473ca1f54958c6e169a641c5931905524e21f80aea9231ea49f852fb862e4bec404541ba706175a080c3dd28360f8207fc10101fd523e21a948d811602fc051548b8c7e169aa44c1dd041d521e01c83f1233951f63de91cf28f95216228928aa90710040445481811e504aa3fc08d0066033c09a80470f0246743c687c70faa473c0af81cd28fb14a4051547b886a4ab2a3cc70b0e2e44d2a3bd39b014551d63e881cca8e70ffc23483dca8e3134495f546f90be141aa36c83f00d151ae202843f078151a621580a2a8cf4674a32c7d503994c0e38787032605518e2b381cca8c310ac1e0545f811a032c6189440a8bb102c0ab80e32855516e26a83b4a8b31fe41eb5457a1ea0462a05c15728154b1628292c510b525b64b68502a8ab16f410f5359a6b20732a29c3ff08ca0f72a28c4450f35513e20483c4a89b100c1f0544b803e005c2028c2ea8930e7c1fe83c0a88f10fc2575445880e1452a21c7c702bd51060658433014550fe04680a2a86304eca18543d826a475408d53cf849a0222963c133258e4f3aa1dc2f3047e0c92a1cc08b017e02d2a1bc5e9286b18dc34844138ede104aa19c40107b950c6075913685e310bc1d842e985e20ba4363542f848e444aa16d1cf105610dc1d8800d01454b8602592e0a857005c00f8088a853078c15042c5802a007404442b5858a0ad43635427886e028aa12c07d00fe0ba41598324a847102c07184aea843102c23284e507b9507e025839d24110b1e08a82b7058e1b1aa0ec39f115e0f74a0dc6630b89026609d92ca812f025c04c8626a833102c0a684e90a294b3620492cca82f09a4059541584764d32a09c4550169504603f8087015e00a41e04793806a1e4aa07c035027e0fdc3c9540d873a16c41ea540b8076036c0445409881615e425b4c53869a0d9444c4c4b8dce0dac18691c722c130f61d183c68f37314c3cd4a398c6e28e23cdc79b189614d429b8c3c98a7314c3cd52cf89b2046a21cc0df0872) (ReplayFast.packedGroup 6 0x49b6075813324d91fc6324875c84db094c1a782750eb21fc4136527b8b9e42e22e8c2750c9a1cbc3158581069e0d941298759117222c445e87f510ea222c259882522ae49ecac995272a9e0e541cc822d018a114c2e8928b028248eab1cc4832b2558de2e79602ac6b1b9c1b846838d06189ab19c04b009216dab18c63b15bd58be14688a0ac5b22e443a94a68b4b1b642d2562b8bd21a5a2d2c65d0dde16929c1d3830bb150de20083e0a36f1bcc39345a58c6e17a4a1b8e530b4a1a3c8db8722ac5303841424f7388aa3dca9e7c40d279d589e3ba9204ac4b18e436b9624a9f30db4a7c56258ee61d2ab11c2890daa2282b10c2750731587e0f29140a76b089c9da52ed8f7e1fa4976561d811602cab0dc6d70e9558662038041009a035c8e05617a0ca3c4c2699052ac2b0e2c83d55a9ab525812b09c0130f9a0572b08c4970cbe466a618cc312789583e43a8816ac1318ecb0455db81d61e4aabbc41d2bb555263999548a9ff0fd4abb51198e764462939c6e529fd086e10d92728c671b4431945b78dc616daad0c63b2b4152a631094a891831b44460560586b605c41a386b12c0a226a227c049089d583609d8792ac17102c25755978dee565a99bc4a30896111c974841d289e4cdab04c4a30d2954768a5951c8dbf0d7436f56078c7a5642b02c6130ea5580e32584830cd1580604792ae8f0721ac3c1526b826603ac93555ff84a60cba871c62f21c557f632f8474abf7120c33655f9890e18bc33655f795ca14cc58255f58c5e2b928f5c13923d554e601b953927f957ce3ee88828dbf1b7c3a7554d827255325dac487176931f60dd819490cf0fec3af4819a2c2460432a8c7c8c07206c465881910ce12fc8b086030a3957c623e8c6ea9ff19548b04b778cae2dda1b8c28d06e253fa5bbc65516ed57be079951aabdb128c34b48bf8b061e5c45f55eb87961162af4c0ab02ce065aaf3c0ab0842112aaf1c63f22e6578c01855e5828e04baaf1c3bd0889575ea7392208df71becaeb55df803e577a0ffc115010607faaf0c649268149ce31d80410076568493955df80de0452aeec2492251576e25083b98772111263ac6490caa31d2aecc04f009a0712aebd0f928924872aeac8c522c1489620a8669244a1162ae9c14b025d574620684aeab9f0d6ca8555cd8c9245b2ae5d125060957263208752a5470dcc32b82532545571e36f835d0e99223632c84151119559e20c9566a97f18dc87c43ab877a0eaa2dbc64f0b6d4fd69a4821c88230f1c2084bbd847a4fd25ddcbbd17750a6e06194be85330a6414d4bd781820732409c36710252ef65eb847d17791db631c876d0e950ae615c86c68d4743a4351888eab8b00fc01e82d2a4d30db493450e18c9e4382ae1c1f704395706acd8b22ab5b56b456455bf98a62e5aadec65f092e1a4a353c7310d4d53fea7394feab670d6c8c955a58e6a43a4ad2532d8cae56f2303c8150c0d1a9e30086a71146206c303c8c526591806303860096b356cc616836d16b156f632a8b6eab772c941a98aa4ab73427c84984d31e5552860b494a0ab6f10249c355b582ca040aad9c36706ca2e5aad8c23d04f555262c184192a9156be2669092ab5b0d3c59255ab89420f12ad4c17121ad569e37c837d143d569635188a0a4e701ec020803b00ea4fec93955a38c76125ca9855a1892e106c224559f880a0f22acec56720b9566e13a8a90ab331d940e2555781d604ccaab4319851e044c18c82ceab2f19842e1552784ea549aacac40707915536aa6811aab2709d4326866cab23010401f85acab1f01b4018558d883e112a262c151022904ae09584c5020552a635a829706ee54140bb893f2951562e37f9144ab131ecc426523f82d248faac3c5390a5e315224fc44b093e1132ac2c6f30db60a448a291fcab071dc454b5581852a1b1aabfc6cd0e5e55f625d953a8d47181c351832eaaf71dec3cc55798dea1b6c18d8726aaef164c1d9556f8a8655baabac3f928cd55ce289850b025d55c66018369171d4c563579314aadf41fc3b8852f163947f614891fcaadb05eca82556b965e173c59a477d8efa2122ab4c6b10d721c9aab3c6591115559602880530b95558e10787eb8fd61f028e8d1d1091955860ef821caabf0d5c918555d816a556e8f081cca8ef02340639476aab318fc87c5557a4da0462aaac0ed02114d66076813b26b1554e426882d076516a631f85a8aa77160ca9d55518fda1e0a72cc02d005e3962927c6db249d553e1b282530665553600987c0aa97130436355498ca2223214dc29b0061551e37e85c8aa8b0f1422355438c824b72aa0c38d07263efaa9fc361072954f6067943c9d133a2c2178e88aa771ba445155398fc61e0aa9bc6610dee1712a9ac0f30229041e08382b0a5ff101c1e04f1d8ebe4bfa78ccf1d1e3154ce4118394893f127c1e255318836112a88cc63b223154b6041807d04f5466606e80aea0ff1dc4a964f1d89a2135483f4f199e32133478e50e38c964662370c6e121c53cbe26a8f2e887710ec2218626aa5f160c375820d10013eb6834902d07223eb2a96c775167554ae306861b088954a620383c4aa4f193433555258bbe548e37885c4aa43066c06e85b4a1c718fc87c90e30b4d547e1d083c0aa3b169c2d583fd073e18fc1e047fd8ffa208aa88d5111671546e0a9811487b3)) (q (ReplayFast.packedGroup 6 0x1c8c3bb8a6b94d63342660c58b0b1e4d72535c58914d6330265fc16f069125f648e95170b9a183c323861712fa1a443bb869323e6247c4aa84a7197d545e2e6860f0c8e185c4be86910eee1a4c8f98073094232fe9fa8cbea4e310149c3497d84de0c2c8f986470c1e0c6c4be927100d61ddc52e8535144525f635a86c30b1225f4536893f06a60d84806d00d0eb149c693886470b9a545c346826f0b122244597871d0c8e1ddc18d91f30c421b0ca9f95bf2cf305bc1a355bf8d9618c493a8e1d0e8a38646c988b10ad212cc5ec95bf185954fe8f986cb0c620c6c18586210d860d2c1af8745117a20940b7953f0691545e30b860f0d1e31040728954a3e7173432386b50c2e183c3568a8114fa545c3478691128e1c8c62080e523e5545e32387772a2d4a9e2c5858f26ba4a9a9ccd3991b1159de0c4817d217d59d60d38304aa2f336c53e8a8127ea33242938ca29cbb545c6714cc18a564fd46604cbf997e14ac72e4cbf997e14dc62a553b8c3e183ca9d53f58b1e1634b3b46478b12162c32393f523fe1c7c38d84091cae38fc2668b06a9fb183c356874aa7eb191c18d967516721ad4356967927ea1c843ba956f0b16328c5e78c9d25be22e443a94fd17014fd638e93f51cb559e618e86b50d861aec2c4858b0d5a337c64c956f1cb63f6c288850b23d239242d891791bad59d632396790e3659d2b3ecd3f09a63792b3dc60f0d5a06343a956798c8e16242c5967923fe1c7c2068b271cae158c7285679967255ac72d53f5a7ce36ec2c9921b1c7d191e35a86c30d5a59d432393f4913b09048bc4647acea162c2c486b50d86191c2fb8241231d191e35a86c30b16163c04393630c8e06f49984647810e4d8c096967508061034b3c858b2cf61dd430786ad0ea6191c44e8825112e45641a587190b9a185c30f84752d025444b3e5681995633544528c76acff16242c5808100fe17dab3ec6b50d8637ac2b28d8d07320d840d483028c8f16242e68b390b1a59f4a278646acfb162459746478c3e183c2c5862b2cfa2b9c22284770cd2191c59a567d966a18ac3238669090e2c9ab3dc7792ade2c1ab23c58b0b1a591ab3cc58b0b1259d41258a4301020a12b3acb392ad659d2b3bc175234955ae2c4858b2ad559d613e95111bd959ce9b48d9eace3199c6f84df99bf2364c6c7838d1b1959be2c4858f29e54f666cf93d91b194fd69fa872506020c1420781a7270959b62c4858f2bad59ae30f85890c1e1634202966988960f1a618cd971a0a3604063813b186153d600494f4ab171c942078a42a7d303e49f453f58d6a16242c586ad04821c949b6c40f0bed497eab7936ca4bb55bc3bc51c9881612d28cbc50b24bd462630a861d0d21453607091cc9963102c8e445b7a34e45c42db412bab6604aa1ecc36d067f09d4825412b867e59941bb9197025a0a5c658823f0dfe24fc2a98169053a0d249fa86150c4a562c12c86af0e2e13e42a490df07b204ac0c79662867f599437f829706ee24fc8cb812d2312453492e833f0d5e1c5c27c53f5853a087219fc17302ee59946588377232e08fc19f825707b24fd2b33c717225d59960b49664a19f159c2b290ceaccb00ec0208377052e154c1a183490c2a18942a4835b2cc711343cd566181760712b2fc2c1064943ce14c90f2acbb17cc2fa8088ac6f0834495556580e601bc28a51a18cbe014c026841b23411db63b689a92aca01bc03985590a291db63b69636936f105434f476d8eda18f436c802100e21d2c3a9871906ba07ec8af476d88a2559403680730eda12d44db89bf0ee626dc4df845100e601b4ab2876d095e12d431d961a8edb1db4b1bc9bf136f55944d3c9b50a6a26b23b6c9b72aca26d40388073134e270c37b8acd0ed61db44de85f70906173c868476d8dae1db24d3c9b7134e5594b1b89b50aa626c429389acac6f26d40298051135e47dc38c87730e06231c2e489bd10ea2b343159636934f1b5cab2806f00e614544d68553136214b47cb89a6aacb55942a189b0aacb15bcb2e46f78cc21bdcab2565d935a14bc29689bf2402269ab2dc65f0c26118c34756598bc2533aa17c03f285d595e20085bf09d600b41ee5655847e4502aaec6e706d63822a41d12b016947c6045955ca2b70e441c5908e90ff0b7c109480780a6520a3c4c659051a0d8c376820d22aa21e443f90e90f12201c8f8915b22ad200614486d5061a2002408c6571021180e3728602aca70c040d98304aca30ffc1f051558dd24552ac0c6db0e76187c21395808d4f12ec37286a6aa930d94825553b815611328bdc4bf0e6a54ec1969548a1d71604318917b0eb1204640896510d3a43aab28d1610d362042b27c871043959363168744ac971b6c8a59141047e0b32aebc24703f90a7614e8257069145563289154aa97025401854eb8e76552aa73c36729ce575ca758744aa3b1b6c01f803d05a148760b491fc8b8b177490e951d0b89592606e827aa1233c9c26a9090a76b01249da519b8cba466ab23c40307bd591632985b28ba3078412d426d8c9a1744022826cac8718942225641a0a6164c7f4563f81ae56c2af8c34f06ce488260ec34f183909ce139919c988b57c4622453b8a3a14ea437c36b10dd4a4e32b836d0eb91fde3fb875c8c0b1d743ad86052525559e1299566ac7b128c2bf563b82d643c285ad0b51fdd) (q (ReplayFast.packedGroup 6 0x55ac59c4ce1849209fa604d3891a712e6672d8e3f0b2636ea53aca750b16072c2c78249043e09cc2c48e5b1c7e36ec6eb859319be30241068b98980b4e646cf4a7584e6162472d8e3f1b7637c42c98ce104ea2e62323c34b14ea4652139c1cb0b12162c126871f0e36191c139936b26ae47fcb3f919f081a0c9460282c31aaa1b0c356910b0afd355630f860f0892394471f8d0f08662b9a602cc05049a072c13993570b12163c36181fd221d311e70e8e1109a63512602c24d039609cc9ab83250b12162c8ff840d26d659fc8cf871b0e3e0b0460294f1188d3016139936b2cfe09349ab919f03960c9416082bf05461c6c2c4858b23fe10341f3871f0b1e087c6dd8e511be24ec40688e571bae355409f93b4972f59f46f54a33a74635da180c6210d8659e2139c71b0e3e09cc5c383010d6a185c30f86c10b16013c026805314ee11d427c8a05235228ca180c71b0b16072c2c7824d043e375c54b871b049a072c31086c3172e01f4180965f180a0d047194c058c421b0c99e837e86031c7c38d858b039616242c6944f06022ffa5cbc58b039617cc1269129172e2ffe64e820d17f12e5e38d871f0b121634a27830084e717cc32385610e361c7c2c581cb0b1e093410f86170b12183c2c686952c12479425583c32c8e2e5c894827317fe3014106958e980b16242c685f30e36191c30b96090786093430786950956162c0e5858f043e1c7c8f29647172e44a41808c9c97ff16242c685f30e36191c30b96090786093430786950956162c0e5858f043e1c7c8f29647172e44a4b1f4273a762374c6df8dcb1b9a34f41f9804b027e134c5c0850904e209cc42f4b978396162c02789a314ee253c9c9820d1466374c6ae84d91b992e1e2c4858b081a4e9a4a6c1cb0c421b0c2c7858d129a2d544a7836316be45ac1a4464797fe191c5c08b971c961c6c38f937b2b622e1a5ffce4b0e361c7c0e58c0517f24decad88bfe8c8f392c38d871f0b16072c2c7824d043e17341bf86471bae083464e937b196656c627e8e56a6f71c6c38f81af26f610340e093928c8f072c310858b243a191a725ce4b2b621c6c0e58621226638ce5f68e32ab63392c38d81cb0c422d548998b5f06c638ca725c58d0b12513c38d871f0b16072c2c7824d043e173435a86ad064a02144c9815502a2191c9bd93931bae56c4725963f86022e02ad8c71f0e3616342c4944f0396563e1808bf89c97162c1068c9d19660da427e8e308c8f2f6466a8b971c9630120e5c1cb0c8e1ab43b9860f0e95541630792dca717341421a8e38a6b71884361935b068e46529bfc6170c1e1a4c38d8694a6d3340470884331c314cc67108b3b232b0d3c5694c478c3e183c2248e511a1e38fc6238301a71635520e5c1cb06024cc418d835f167649d4710871b1c49311e2198c469af3163c2c680752b1d29d63618621068e247c48e816e917735dc6bc83931ae50c0645d86c30d5a191c9f28a75060246541688df906be4cc648e94a8a32b37e430f860f007a063c9fa8b3b2d1a2c74298919515cd381eac38c46860329d40e586470602381c6cf86891b41381e998838f1c0a1a247034301a54e22ec9f286b50d861ab49b4835f2a3a0b440c28111031e42fcb1f81bd06014da6310950527ca1ad4361833b02de0c0403a95b0a66338843448e24a3e7038413d4a75839622ec9988a750c8e162c2c791f30bea0872998c8bb26614d7e120821ca6631b0c356818b05a25a1a8f9c6b50d864dfa668c231046a369a53ac6ad0d860b347028db91c420a9455748bb9176191c30b860f2cda59bc34948bb8c8e25f4b3a88ba92fb1ad435687270d0e1c9245dc647039625f435a86ad11761c8c346936892fb367c45dc68b0d0e4d7a0e5c6470d6a162c35685cd23e625f4393872309f61ddc668933108ee1a34b4181cb14ea3354b3a8d8f1b1a0e343ac88bb0f0e15aab3ac03f08164f9435a86c301c6055c044823b26ff59d41804a758d5a173435a87270396102c35a86c30b12449418083052b7e069c9bf41cb8b12163c10081eb0d6a173435687270816191c391868d0d9618c43bb86c32d0a0b3c1a5875911721f642cd803907ea191c33286b50d8616242c5858f03fa449411283052b7e5a3c53a85d919aa22240e581c900d15a3e6fe83931bce16c46df4dfd9b8216c46fe5685838e0b246fc56838d6a17344be86ad0e4e4cc432387230d1a33443619685249e0b440c59682ad0b1ad42e6897d0d5a4cc432387230d1a1ddc8f996852d16187c3608df9030a1494b46cb270a562c72b45c61f0d8205f4b44c52526195a16b42897d2d0e4ef455756878c420604a82835ead0b191c35a86ad0b9a25f439193310d1a33443939683a4364d9c9cc8393280b369c2c98de4a663334432386b50d5a17344be87270c2e183c34992a7266256fcb37921b28095a062b38e42a80b185c30785cd0c8e1a4c332858b0b1e4d749b385cd276e4a9c16b86b50d860c040d39404ab7f162c2c684eb07c14cc635a85cd12fa1ab439386170c1e191c34992a719a2199416b858b0b1e021c1f3840708024cc49ae81a72cde4d9ca02c23927724e640a0953f009250146da8db1019e16c49c154058b26077471c8e37019e5012a9fcda50b26372a998c6b50d86162c2c79330aa2f14d429b8c4699a347cc4be93e50b12191c35a86ad0b9a) (ReplayFast.packedGroup 6 0x352409e822b1b5e0774154820f0fca202418b502381d647ba806c2a3254236bc15490229c9738ec2be8e3e9b8b16c471e4d69845637146d781dd1ad23794725900d1b2e1f948b5820ea01b20247258d97201a349405f8d05226632fa8b5c2df05b6359c0d38e2aa267392c6cb8dc51b5e017411582a507020c5c71582df034e359a811c2a51a92062c708500d9c96365c4048dc51b5e017411581ab1c560b6c1c083171c220aa40c58d489c97033c71f8e391b8f1a3413e4dc5acde37946b4c0cd01920e346cb8d05197f063470843cf8c3e183c2228c9084471ecc0a0822319ce372c1e78d4902120a8c1548daf254232fa1e7ccbf006605040638d25008a00f43f4809f0c3e18841c48e2b2cde36bc0ee83cf1ace013c0d980f12045355612586890bed33a609d810899cf311c65a8dfb197f0e4c6f24223813e088c0dd8cbe879f1efc35a86c30d76162c356822b05be084c3af811f07ce135c1e78ce3a3d238da65fc0e91b0203b40778d491ace00f402790be8447349471589a101d2162c2c782231b9632fc6b380ef05c63604493892527b932fe074809f009e06d46c090bf01da00f46a44b4986d62d224d0c58b0b1e09a41118dca929b03040668d1c84e700f4b3b41cb839609cc1b4827306c225320e5c1cb16aa072c4d089a304e60d8431086c3197e2fb266fcd41072634fa55ec689181509ce0e582731579335635a85890b161ab4ac58722996b162c2c7823d043d17662ec8d8e996700f42c7858d013603cc018427384e62a5a651c1bd0205302eb3f951294e7162c2c78241043d296e6ae8d6f0b6235a22ecd3771b1509ce0e5858b0b1e088c139837f0bb2371a139ca5b0d86188453983470b16163c0e5822304e637041868357155d29ce2c5858f0396088c1398a731b82371c19d81a11b8a0e3c6c54a738396162c719820d14e605ba52dc58b0bb3083459a427384e6176452d86b50d5a486c3904a5b94b6072c62382731cba31842ec921b270e0f9c202877724be37546dc8e551c9e012401b85610aee367c0a180cf233a55bc9cf4bdf810a021c1924a7fa7de354a52dca5b0bb2072c6058085010e0c94535c5890b1a550c1e34a5b8bb216242c683c704e6072c623858b14d6339c2ec8c0b080a0ff464c8bdf24364a0c1f3866519b629fc72e8c610d6a1b042158ca309fa32d427c8a5b0352318a64ccc9d1c85318e64c8d9898174e1c2ec4bdf99d21de46aa8e5a94d7176490d82731fb617642c4934b14d529f653e83fb07f2393253ed2871ca929ae3bc8bdf18c609bc124868d196629f472e85d90616072c6058a6b0649302e60586c30d5a0d2c9ad82d2996716242ec858d078e187c307844a9817162c2c48cdf0396302c310900d06c20d8c8998acc98c7176413986170c1e49c43494bdf8ef217640e58c4704e64a0c5ef8c6324e23272631c3ed009619940e58c4704e6397463085d90c2e187c36185890c1e163435684770d2609249c38085064a0f1c215844b14b6442c64c4a5b828615a40678a5b18c5327672785b11ba132666c585b11b3d325e21583c697bf29f42ec8041270e1014721856327ea46fc64b4a7d8bb229d6039938694d702149c346478b1e16240fe45d98c8e1764348c2bf26c117663238a7504e6072c30b85890c1e17645368a7d1106092434887730eee29ac6714a7d97be1c742c485d9193229f45c0c4cd09aa354252ec3f507f638ea2eccbdf0b162e040e58c472a7e191c725888314ba2ffc2d883ef14ea199435a86c10e3a3274ab7933119aa38ec27e8cb30bb213e4151814b0649220e0a8965e8bb3162c0e58c472a7e09cc6308c9d0e3a176499888831b5e1f7493c4e4b9702072c623953f14ba2ffc2d8858b04e6183c53a861704921a4464e956f19aa1dcc29a8ce6988f162c2c7935094fb35242688e3a94bb29d45ef877717be29d47258053188e1e6c9fa8a5d2a2e29f2623c61f0c1e162c2c6844507fe125c1ef4bff9c6e164c6d84bdf84e6183c53a86170d2259bc34780e50492072c35a920b0b123f6c0ac8b992395191e13986b50d5a2ffc3908b8114ea1dcc5ef93af188e45ac5ef93af14ea1dcc5c0866504e6072c2c5858f05460c8410f8c610c8e38446d68dc507ea164c9fe95f30bb5311e5ff8c4726f6133470e537b94ea1dcc3234c4794ea1dcc623536ba34a1e6a623c6471c212f7e53a877317fe2e0436185890d5a3974169916b188e2f7c9988daf1a920aac55753318b264cc25efcce306a62f7a998cdb709a634ea8b5c589194632645e783532776384272ec5890b1e4a7a5ffc71d02b22e0453a827303961ad430b860f0b16163c2c686ad0d1e1a443a6920b0492039410f942b058a01ac018880714ee375c2d88e48970309cc72d871d04e638f40e5858b0b1e39548b5821f17fe37540428e5d2cbe2e0272ec2731cb629d40e5916b17fe02143bb832500f601cc72e86c30b12163c0fe910f022245bc9fa9195aa761e6a323c647167545ae13981cb0b1608fc6ea8abd166a083454b4bff9cba09cc0e58bff02a2597c710803d22d602243238a80a2d700f4036830126612ffe139858f0b16072c10f8dd51caa38f45c0cd5309a62ffc5c04e5d84e6396c725c77314e938ce4d18a77041a253a53ac58f0b124a7c53a4d558b12162c72e4a7594ea09cc583871d1aaa38f42668e549aab))))) (q (q (q (ReplayFast.packedGroup 6 0x4246c080e919c644ce2c7858d0076552a720c0b71c722e1c01a827904e637ec09e8ca31a4a01143c691cf059e1ed4027858f0b1a00fc88982a3021203a407680311b020254671cd0527165232651c2cf0f6a013c1398dfb027a16242c78ca31b5e00fc9f48d8101da0424151820099470b3c3da80b71c722e1c13c82731bf604f401a82a90212001c0078e40970f0314067925e859f02dc6b480b71c7209e41398dfb027a00d48ce80491b960b3c0439178859f00d405b8e3904f209cc6fd813d233a0114692804b1c6e162c2c6847307bd09e61f383f707d646fc71d40b784e637ec09e81050d861ab41678d8101da02dc15182d1021259bc3d78de523be09e46928589053644946e5427984e6041436186ad016e0b44b378de51bf60e4c1c38d97035638aa05bc2731bf602dc13c8d96816f09cc6fd813d0b16163c5c380b726ba372a5c3c2cf1b0203b41398dfb027a2e1c08487b50f3e37946518ce31a09328e6f282731bf6063465151138b12163c1004ca3871a38425c3c2731bf616242c78689855208046d742cf84e637ec3448d97059e0a9c0c08e10859f09cc082861f0d86183c2c7858d0d5a2e1c16782d111b623640ba844d15462a7c2968a9a859f16242c7820104e61b0c08286ad059e1a246514b878d1205fc6cb468984e637ec13cc3931c7e371c6f242739c7e09e46f28b871b2e033409d8689006a1c6c71e823704e6359c8f7919d10be1c7471d84d10aca1422139c2730f624b5c268920a9c9708dc9704cbf811602825c3c2791bca2e1c13991cf02fe341406480a1011606e46924ca38302365a13ccca304f12e1e13991cf1b022e1c6828ce31bca32fc9c44ce381924f0a65fcd81170e341413991cf2789328e12480e5050a1a3471f4b879b0203b4344827904e61ec465f8d970276042415193611b5e338c651822f046637945c38e3c99c709e42c5858d07ce0184671871f1c7a47bc1f7935b1c6e1f041ef87ab08a211a49458d2499c7037c01d8e3b14ba338c1f68e3d029638dc12691128d1301243448c471b9532fe7258cbf01da09cc3d8810905460aac9b08dae9c97055413c80df007609cc3ee813f026638ec6b3840b223630bc6e582451b5e06349bd4ca3994649fc6f24ca39b2e04ec6c08035019a1d7c3d48ca31a4a4fc413182651b9638ac1768c46994700ec08286c10d86163c2c6804d012600c4618c1bf020509e608280350d821b0c2c7858d1aaa372c0248d69226637941148e4b1b2e04ec1c58e2b04f2098c692804d247630c401d8093194600c2618d23b1c9635546e591331bca08a40249287006a30c291dd1331bca35546e58035009235a41148e4b1b2e04ec1c58e2b04f2098c0db8d2484f338e491d928704f148ee91d8e3e9c9709cc6b487b1239e187c30792851a0a05fc6c0967b088a46949408e4b0f354a1604f938b014d44ce13987dd1aaa372c93f92851b2e59bc8998daea73353543d45285a50a349493f8d05011609cc6aa8dcb1ad201249438e39239e00d409d966f1b5e5234113875f0fa61ea405a847b03994e268a68d9699d303b46745133a2664dee9e58e10a26734141398d69239e06046c0938b287d35a671c80c5019634941e78d049aab08fc8bc42738f7a09cc6b48c4684e71ef408280351b9601246aa91331ace04cc139935b0f1a4dec71c80cb273234129bdd1331ace03ac9bd87bd08160ffc9c48e3aa7331b0c2c4858f01a2033c6f28d97049253cc0c68155221d4dee8998d670f7a03ac35a86c30d76162c356937b1c764e4c8f49389a59e38da9bdd1331ace1ef40ac889326ef135c2b68514a6b7359c2c5858d07ce4a1c671871f1c7a0fbc71b83e12663135c4494ce387ce1ad436186bb0b161ab471d83ed2726338a943d2871c714a7e05f961ca50f0fdc9db871f1c7548ee333871b1c7944ce71f8dcb226637941148049006a1c6c71e91ef24761e3406680c324bf365c0d28d24a47704fc905c71d1c7544ce71f8249029635546e58049006a1c6c9058e3d064a1c741168e3b027e1e3405e91331c7247ce3468282a2671b0c2c4858f0d5a033c0658d971a0a53cc8854d559b9644cc6aa516b819e0732899c2ef1c560b5c3f385890b1e09cc89981dd253e36ba899d309037e3492139c22d04e638f2806cdaf2cde37926aac2d70f7a35526b4c2f305ae35569e88d6690130124116878c8d1301240238dcb05e6359a139c71b1c7d02de05b827305ae0b7c6b381a7034a38ac4d08d2484e759bc1398e3d1b5e0774115830b0d6a162c2c686ad23e6021c393900d062e20243dd87e5042616c471b83e12b7e135c08f8d6684e703841258e3f0d120a0a05bd133016e050409b8d971ace013c07881a504e502de6b48d55016e08acb37916aa347002c050516b809236bc9dc81dd2345355605b822b009216242c782df05b6359c715916b037a06cc6cb8d251b0253cc0a0925f27e24ee491d40b7845616242c583e71c7e482c6b382df1aaa482c6b3806500c20f9c71e93b714ba0fbc072868d0af238dc25a845108d2349405b92ed0f51497e06081bd1a4944ce185966f22660b7c6b38d491b5e0774356813d276208ac02486b51ad238fc90587810fca084455e8e3d0b6238dc92f84010e4d497e2c5858d09e60f82905c5890b160f9c8f78d551c7947be1f38a5d07de46feadf8e36a267) (ReplayFast.packedGroup 6 0x43e05b8589021e1df49a58d988efb02dc938877c95e305949ee477d816e16242c6944f16e202c430b861f0b12162c46884751c8e3074645842b02fe360c5778af107f203142e7877d091d2dc62c4934b1c85043e05b810f188e49c45b88bbf831230725b8d5b724e2393c1f7861f0796185c05884750b16353c6368e2f177e05545b880e119ce32646e8826916e5339e020911b196a101c16b82f31c9a35ac64ec4d1258d2dc67178e4f0c2e1624307858b0d2637a41328b7116e6173c5ba4bbf9c5e187c1e58617016211d47008bbf070e37a25dfce011a9e010435a86c30b161ab4b378db505a20aa45df895d193a08f439384071b7931b66a7861f0c2e02c423a86c30b16163c3568ce726ba32646368e012cde36d416882a9177d31b62c589fb1a9e010444884071c9a13446364ce79c9e01140588de9278208dc90d8e4d09a231ac0d38d6a99c7486c669c6b50d5a1c9a635c1332bb5290e2c4858b148531761f694c6988f49c46cd4a438d16290a167c2f3188d043e1e5847707d6031402280b70c1e043c1678c1d02fe062469b8c8b2bce4e1c02085890b1e163403980870812101c01881fd1b0e36140748d75027e13441198792983b187c2c4860f0b1a59a2167cd73059e031423b861f0b12183c2c6844b19ea0f0c04584350146101c3d18d9d10a2158c24642cf8c3e185c058847708ea010430786ad030e1d4c1678a0302ca44ca167c6891ab2060c69c861f0c2e02c423b8475018a163c2c68da1059e05d460e852f0a6214ac96b958909190b3e30f8617016211d42c58051059e27ec38c8c62983b061c6c989f302de3072087c61f0796185c058847708ea1b040ad852518ba043c295853518d5043e360861f02b614941e58617016211dc23a8aeb18ba158c30f83cb0c2e02c423b84750c1e149c645844b18de023c2c4860f0b1e1ab4535874b0ea659ec100818f1b3a362469c94130f521ecc087871d1b1d322e2c4858d078d31762c4858d192e0fac062848d1092477ca404bfb8c621b2c80549a19cb659c472848d18b124d2a344c04f01f244ca167cd9b1b3a02c430b861f009e014c1678d5908ea31746cc4223a56202820b3c455255902de0b380b70ade38fa10fc11b0f8a218c28340b782ce02dc2b98e3e816f38ec10f8d970286059c2b080b71a9238e406782231b0209e40c18d251a0a4e2c9cd948c8447087c6cb8e39019e059c71d81430ac2162c2c681cd0f9e477c2a4854d07ca38dca408d25037e359c26c943c843f074c0b3c0b71a92088c0788147043e059c167803d27ea322a111c21f02ce0b3c35a861f0d82183c3568d6709f2088c34487530f36111488e93928d13059c71d80b71a92087c16782230d12365c2b284d7030a063c6c08d05018e50f2167c6b50d82013c02984f882cf087c26b858b270213a471b93951ace0b3c02680511a4a372c4d08d97026a03045fd8e3d07de16c411688d10f02059c3dd8d8101de046a5fdc7191c7d268605b8d490c3e1b040be85250d110b3e05b8d4904461a246cb8cd3270238dc30f860f0b1626845de879b19c611346fd818f059d268605b8d49043e13a46b382230d12365c5fd8cd31342339a344c61f0c1e1ab43444c8b807a183c8b781152a764b743cd4bfb99a6087c2748d6704464e0471b80b71a92054c01e861f0b12183c2c5858f0b1a1ab45fd8e110ea62ef43cd84452a761134205803101be03a408880890402322c671cc470e3e37146e54cd38c1e087c2748d670d5a0b5c5fd87531c22088c05b8d4902a600f430f85890b1e16343cd84452a761134205803101be03a4088808904022554645c2251b5e37ec15292fa97f7087c26b80b71a92062c0c2818f1b2e36046828135018e03bc046811927fe51f49574bbd9916334c64d85271985268630786ad0e3a1d2a111c0b71a9200f49fa421f816e352401e861f0c42087c02780f1035206d40e081bf22de365c715809d031e0e14708421f816e35242c5858f0b1a359c0b38d81044602140418151029e054c1f08dfb26c6365c71d8e37043e13646e582df0aca2fea0b3c0b71a9200f435a86c301e609e40b381bb22de34947158051127e372c4d082e3124d088e67180b71a92187c30786ad04461a260c4818b089a1a22111c15b19c602dc6a4861f0c421b0c30786ad1b2e088c0c78e11068e1d4c5de8d6928a1379602692449ad3379416b8135016e35242c592971c6e35a40e6943d0fa6136471d838f1bf64ebc623871f277231849708e3c9bcb4ffc6b4c565071e38ec71f871d1bf52ef605b8d49007a162c06780cd018238e46f28d25252e01340e1846d1c6e44047158bbd1c7a0ca46e585b11599088e1118d9699cf37ec16f8ce71b95088e30f860f089a341409a80ef278a4e743ce85670aca1efc71c8e3b1c7e046420582d7295e1c741118dfa99c705ac8d24cb388161452651c68d25e92e1e078916e8d131d4c3cd42cf871e384213cc04d196509ce2c5858d2ca102de05b82731bf608d4118900c816f02dc1398dfb027a09e46b380eb0d1204246b482ce8d1309cc6fd85890b1e0a8c34442cf81d6011c71c82731bf604f401a858b0b1a1ebc3da87bb233a0f9c9db83eb1c6e0f8426b811d05ae0b7c5398dca84f302dc71c82731bf604f401a804f04f20b3c3da8b8719463494022878d239e39046d782a9280e)) (q (ReplayFast.packedGroup 6 0x4e5a671cd371a0e135c26c8d0b0ada2eae205931094c70f3c063877d19e201849d980c119da113c6608cf91486343469b8d070b62298c04d839d009a02f4361858b0d5a33bc67184d91a16102c8e0966f19fa0b449538cf705520b7c5d54ce3a8b2224a531c09b0b12162c01f8a610b2633da3bec3cf018e03040df8cec879f298c3be809b075a0f3a531c0c119c6298c2278a43017a334c12491f31a61298e0608ce31a92349c04d844f148634bc2c7858929e634642c9803b017a162c20594191a2a353c68d85b114c647049538d1f05be301a6b3c06100be21ac2eb4d4f80a232d48e092a69a9311946824d3788d23412692c09b075a2ffc2d8953e9a0b162c2c694a2948710345214ce38126333e05e846d017532ee1ce83d2929b558c08c444f819a25342278cbb009a00ec049916f199e070c6f14ccf9bbe333c0c78d3e999f045c36086c3020a56d265dc1bf1abd322e11282370466322a65bd1cf0f6253d40514ca98d0e12d264cc3eb233902de1f7919c813702dc90d809a991716242c781fd1b4d31b687a93d0986308942c4858f03fa31825dfce55046636da5c3d4970f192c5e24f82cf272929f607687928da716242c586d294d708dc11782351b724ebc70248d1849a467a369c97d0bed191e67b93af19f9165e0278b86813702dc2c4858d289e02dc938809a889f03340638cfa836f050c09a8d6c8137026c05b938f14fa338c32381b70efa1b4c2278d2d1a3232a40a18037046601a44288d2b19c616242c6938701020ff41e3842b0926123433282850b2d113e04d80b700821624307858f0b1a113c0a193c9026a35b4078804f0062579c1e3444f8da6026c05b8ce30c8e06dc3be8a7d271e01045df844f18c208cc0288af11ae9113e05b8ce30c8e113c022809b271e519a227c037089e31b40c18d748da7026c0db877d016e338c3238a7d271e34bc72a8db9008a050c01b81cd0fa629d43af45978cce347422a8de6836f02dc020804d270e06dc8b780932cd5127e02580491b9906de05b9387093e06dc6698fdb19c6165c93b937e8b2f1b04361860f0d5a1de43a98a6b17be049c2cb966b030e040a2cbc61f0b12183c2c68c98836f02dc468804d0082026c7ed938f093e1dbc3b593f50b1206fc57881b70b2e1b4c2e78c8f196e14bc66746d381364e3c6498cbb0a5e335a2cbc58b1779127e24f854f0395127e7ed8775093e165c2c58b328b2f02dc026849f00824fd42c585970a5e2c5a2cbc58b1601127e6698fdb234e230c3c285970da602dc671804d0c8e1ddc020861f0d82188436185890c1e163c2c683c7093e579c0188c31060205bc1a4818f06ae0b540814c318b12493461887450d9a2bfa618c6c30d5a0d2ca7492748da702dc0268ce30c8e010436185890c1e1634356875906960c0493a82d3078e0444af3916e8b2f02dc7ed91a7118e1f64671804d0eea0104323861f0d821b0c307858f0b1a1ab46828c8b0896579c018859702220b4c0c38c308b2f1ddc55686d30b2e2cda645cc8b016d34163ba85891659338e04393869953012c4688d269933063cb344c978282380a636c037006633da5dfc045013602dc2c581cd0f9e1f548ef928b08a244f453a919d006e36d4a408db094eb08948bc8c60921f556c9f8477d819e4f6a227c035006e34ea0dbcd871c9e35bca9e8e5527da391a04dc0b7013606dc9c3844f031259aa227c041270e2dc4b3541b7813602dc0db8a7500821ad436086c30d761ab4578844f031a06a48ee444f9916010436086c3033202ac8b781a9020506de9388bbe821f03bc8f5409b8efa043c05b85890b1a345ca2792711b3e31b46c48233006e162c2c78d9b07f2026c90d8d9d036e36349ec8c9901a2113c3ef94d51ab2243c11f93c6921f362c93c88ad8546450a227c0d1109a486c6ce85890b1a158c64b8492836f486c35a86ad0e4e026c026858d0b1e01046cd81b7019633d4049803101e2356490d8d9d0ac6330406b82790d6a1b0431086c30b16092489483fd1b32318c27c84d91952153c0e181cb1b2a0d241b38acc836f31b46c48cc11b16035c04d921b1b3a09e46cf8d9b07f208cc01b804d00821884361858f0b1a06dc67a8093006203a40788d590272113c17182d705be36546c7824911060a0c1a3876f06fd06de6c580491ae6367c6cd83f91b1208cc01b85890b1a02340db878d239e51a41e341b79ae602346c5921b1b3a04e46ac8c8b0856450c15180a48137367c6cd83f91a72341467a80cb115a026c09e813f1b1e58646ce409b98da36246608d8b0092367c1198037008216242c6878d239e026c6b98c97287d026e6608d8b009a163c2c6809b27d200c46ac80e9089e0b8c0db8d94915b366c6828cf5019634e46cf83f918da36241198037009a010430b860f27b21a4c4878ce327d2356409985890b1a325c4564ce3921e33d469c8d7327861e743af813f19c53416026858d0b1e010404980310d821b0c0df8ce795e2040a671d21b1b39326635a86ad09f61c9a636ce5d19c5311e1269128983b0b249c64b718b1e1634026809316e11df605b921b0ef92dc601886c10d8606940cf81028efb02dcadb8fda821f02dc087877d016e4e1c202858d0b1201cc1e380b1016e2efc02086b50d821b0c35d86ad15e206a48ee8103015645ba3bec58b08a244f46cc8455188d) (q (ReplayFast.packedGroup 6 0x586a53fc6dd2c0d298e36d828f2b892856028804f0d8a1adc18448bfa91a11548e8477d806601149d041ed83da176695b94068a8b02bc0c94503818a521a227c2a91e510b4e37588be80ab0f3c04d86c10d8616242c786ad089e01546ac818902fe063469a81031aca13544a88d1501860b4c6af8d6f29e6356c8858593277d0b4e02a80c5018635ac5218d5e80ab113c1e7809b075a187c36086210d86183c35682d30312060c0c78d730ea614946c9834700aa366c22280c5085e345c4a881110a06306419481c31b29140e6c98353177214bc5db4055879e113c16981890b1e162428194f31b12060c6b980ef0d8618840c783471b26183c356875300aa026c1d6858b148630142a28d17011e35246cc839d0bb236843be8d8b18c6077456683512a711df63468cb519c24a9a2ecc5890b16163c66e935d18c515162c7858929e6026c1d681891486301436181830c42063c1a38d930c1e1ab43a9858b1982254469b8c6302222b345ed835119b9140e22782d303060f3c0c486c30c42063c1a386c10c3e149430786ad0ea6026c6c680c301a2345c6cd89510222140c2668d9d0c1e1ab43a9930d0af23682281cd93153e2c141a88ac285a7113c01d83cf0136140c0bf81871a7213541698d8d0186345c0268af085a70f3c6c98d3901360eb436185890b1e1ab4a79877d1b120b4c5318d168a07140c22783cf01360eb436086c30b12163c08189510a8a345c06280c31b36363420594f31486301405e844f0076353c1e78d390136162426a8a15258e47042ec45458d821b0c0818503089e00ec02e80bd0c3e16242c786ad02ae0634b3d85250a8a030c5ff857b0816145426b8b9729e6290c6a7910b01360eb42c58bbd0f3610aca9d916f00a629fc029809b01d6135497389631c2a0aac6d84b97813635dc69f80ef09aa4afa2a2c6c10c3e149404d815712a216242c78d1309aa1514a798d1d278215ec205851509ae4b022a2c09b12a213540c68d232cf600ec361858f0b1a1ab48858d190556258c5e28bcd006214c40558ad68a071b0c22785030efa2e5c603818d0d5a163c2c494f3221659ec04d8bff1486151472a8d511b6e38742c982ab27212ffe360861f0a4a026c1d6860f088a074c3cd45458b1e1624a79809b0c8e09cc52185451a764e946a984cd1905151604d83ad0b12134c2a28e471c2a36c45ff93be8a8b03ac2a24c07879e017404d8d9d1a72345c26980eb018a042c6cd87af0c8e09cc3dd92cf1b312e5e2c7858929e6026c1d686ad079e1b0c0bf81871b3a34e46c48d171b260b4c2698a63855603145e48d9b148630123bec44f00761b04361804d19ce2542281c3cf0a0636346ce8d39018603440758d171b3634dc6cc854589b21512281c44f0c3e1b04361817f2cf6149408189510a06298c69684d90ef9298e26b80c5018637a46f5827309b2379a281c06114c61df406280c31bd2191c281477d9a3a349c3be93c094c71b0403086b5079613e428180c31a2603ac2a28d2c92a300ec2c7858d1bc91516030809b09a64b12281c09b075a37ac69f8b9701d6474c642852b1901113e22780c90a061514323827312a2379c6af8deb09b2026c1d6861f0c1e113461d497189a64b1a4a8c9510a8a140c05e8a431fb625ae12491f292a31514521850319a5191e35a86c10c8e13e2281c5030a8b113c06580bf1a560f3c0d68d9a8a07113c06480bf0a8a140c0d68d1c8a07113c05f80bd0a0615149c0897112a233041248a4308160a0c3468a6312d525464b88a43254e32d452d8951196625ae6978d270b62346a4a8ccb50d86162401f951d12a234946fe896b061a265a4a8c6c32a3a00f401f8dd526e6381416f895092e3290c20586c30b12162c6608cad254e301c659803f007a2984a8e899912e24dcc671c09b075a164ca9f936705be356a659c04d1486102c35a86ad1b7a1c8c346846d25c9301e953809b0b12162c68a8d2f1a36347c16f899b180e26642c98dbd04863462656c24908160a0c3468d3114c7055c124860f009a4f348e083252a0a01aa2a2c40b0a06113c06480bf079e02f468b8d8d08da12d43468da08a07113c281856d01960f3c6cd857d1ca1140e22780cb079e1ad4360850309f215146828a628a07113c1e78cb319c632b467685030aea3562676c5751b3932b604d83ad1893187c307844c8a07158406483cf00ba018404d85890b1615d46c68d99148633041ce84d918c60f5c6248cad106a0ebc42c850299c732cc22780cb01360eb430f860f089235ac7218e4d09b2393404d8c3b886e133461d4cb3889e032c1e7827314c7074c6cd444f889e341c1e78cf5270206b467680c51a121df6139864787fe4e4a227c3cf19ea113c0d68cec889f113c677809b073a33c403080c50186342467d8a431a1a191c2c9966f19ed191e04d84d5076a20cc3dc92d6889f33c41e78cf5029e191c26b84d91a1615c42278ced018a32cc68446478c8e3424062844f19d9191e1e78cf5007a026c1ce8cf100ba01842278ced018633ec5218d0d02fa33cc077811b0f7a1f043e2882b1076218c1eb85b119f2014465a823d217e4a9ca2e830b1a16191c283859329fe14cc1da444f879e06b467a43cf80c2026c06380c1089e0f3c9d98ced148633046868cf91a6e341c1ce85b10efa33c40dc8cf301de298c67183d70ff2) (ReplayFast.packedGroup 6 0x28443268936807700ec470403d802a22c445e84b3104a0cbc1ca82870616547201dc87d0029006e4ac890c802f005c48a4015802e006c03d806b0a960d6400a803b0b9a00f453c89e50b52299c2e78a6f2b2e156c1ee403d8076173400a803f008200f403a8cf313b501d600a803d0a96271403589e1125a18b403b92df117221d4ac9848313ae09d401d807500f20a0c1ac803f00821dc4b20403d8076173403a807900d60a0c1ac854b00ee00fc02085a9179a243446a890511d609d496f964111721dc443a963911fd00ee035890d11aa01dc00b89152c5a4b7a00ac03b0a960054497806b13fa193400b8a010c6a01dc10d92df04ea22e443a866d090e27d4ab789ea807701ac03a803b008201e401e825d0506339a12ec54b002a01ac4fe8275125d00f62a5801500d627f4497827500ea01ac03c82830a9601ac03a807b085612c4830401591aa01ac00b890d122a11f4317807500f601ac2a5842b096201dc01e803f00821cbc36780150e8a097421b8ffb05563cca12ec03d007600fc73682ab1cf1005623e862f0cb2105403a807b00d6152c21584b106b2005405d8077003201e445c88b1108a21d433686690b9a097c22d8d2907962234acb825d043a3b0212fc47d0c5e00f400c803f00f2099412f8263111a373c7168d4d1b66450417682a91bfd17de31284488a9715741ac454785523e3a03bc01712ee01dc4b3853512bd01de10d854f12f501ae00b891504362474035853911e101ae00b876f19ee01aa00bc07500f201dc14180170b5901de00b80770b5a243203bc017007e235439f8cf100ee00f402082750c5640fc7898fe92c82549c155889711b221a4aa188e7118223c203bc76b06b1005e1ae83590dde1dac36b801714fe01dc03c807b0a8e0df4ad388710ab614548a9454786b21dac37786d700f201dc1928725002e01ec2ad8514889f113c83882ab1e3d0d6610d891c802f1dd400b86392c35005e1ac877529de1b5c53f821b00ea006c03c807b0a8e288c4e48a1b0a821bbc2a5801713d612c450b83df0bee11f42e7919721860f44503454784362474a7785410a9619842a3892d0a5a24ea330c9c50a5a27c22a3c07914fe01ec36b87750a821bbc00b85f700ea53bc2a584b106b2010432c86c913a628fc51d83af176d005e2a580170032006c03d866110e2151c26583dd2222483c17b85ca8d9312f437783590eea53bc36b8a7f00f201ec2fb8721232e13ec29689e1139e526c4ee435994fe086c03c807700ea01ec2a791ca843723541ac897f06da086c64488d918a6206c46587f084370d6419388d512fe09d41b6807500f21b24141821b14fe1d5401f804106fe3f8c82088fb112a241431585932a4d23ee86d88fa86b3086c4cb835911c1265e46a897f04ea0db403a80790d920a0c10d865711b223844cb8c4b11ba0d6c1bb9036932f1b5c03a803d007e01ec1a595c911ce262447f84b7090e3c441558fe493131b5c3ba874e9307436c3f8497f8d9224324acc27511a9086e10d8914926f00fc02095910b5618a4a814933a3ea0732484c435209d217614592a28f170d6c2d646c98d92086c48a85ad8c721b5c2d646c9843624541ae88d90c720d2c46a836d0ee6475c4849181118643a444c835b11c116b63b9874c889f0a94227421b8d9216b410d835714c516a601f80410b51086e10d88d90f16265c461478b84361e2cae688f48f1716b4b3286c88b5b1b243c585ad043618b446a8c8910ba2382364c21b11aa237413a89328b5b1b2436686cb0b5a2842499c78b043618b4324803b0082461446388752a2a19b247dc8d5230a23723c5c93306da1e2c4ac88fb23b20d2c49b86cd11e124de10d86492682237247dc97f12b2086c49b86cf0a62260c29c898911f657824c1c539141525fe4ac878b043627244c186cd2bc20d2c29791d911f6274a4acc78b043632244bf89591332230c8b186e52cca273a4ccc21b132f1e1496f497f9912086c4bf88c30f0a14e496f895e92ff086c8b186e512fe14e4503497facca1e2e3c58933925a14e449949378a72257a3c5c21b0c5a1e2c492c34f06e30dcc1b848fb869600f401d819902e249d210dc21b11e121766e4885c9023196cb2c437184a6204210dc90d04361b341b8892506da195c03c8019228201043c8860b132e266431886e317f657c41a98e3512fd0dc647d8c8906e222c446a90ff0cae2384129834f236123ee01d804119120dc445890db252623ec49795a10a7224b247dd1f72cca24da1b8c53900821e4439f8cf700d61ddc1b883530eb214d452443718a6a259a10dc90d11aa23ec3668041230a230c3c2853914c21e4410d837112b1086e20f821a86e31b6c01e803f13b60dc43ac89a5069643ea530d185118a200c32b837500f2006416b91410dce33ec3188a6119fb0834aae4cfb8d9a0d4c9104cf78c76239a530c0410f22182c53048fb8a5e23ea679c6d90b5533c648a8a7f120916b601f80410c7e16b21b8c6e7069e0dc2677d1c70eb933b6324866a99cf414c2198e8498d7011c6354cb3a2ce4632656c6f10bc21c82641c90d0c162422640c047224d2ffe5ff844c98c716048f34a658c5218c4316959114c930ee219948c980f0d7c0cd4bff883612d21acc35923b12f6e1e89148979b18c44824bc5811602fc111961c976f11f493d4b978eea)))) (q (q (ReplayFast.packedGroup 6 0x36e657f89890a662c7a6d9c29303f92bbe6d98b1e83df07bc95b92d693c32c542978afe8f1314cc4f043d9867e2cbc3328a9304fa0f6219fc33f0f122c7c3aa8db88f132bbc19fca930aae2c542ad854f163e0cfc3c44801897a200219fc37d067d1be636d831b0e450cfe54986f9067e1be43b4861d15260d94a838aca9b7355bc57f4cf38dca1d6c46190e918a62a4a55cc28b069a0cba3c4c78915712ca62128cf295df1dac50fcdb316592786aa18ade8f130da43778b0d067e0dec565855d15de1e245948a1f1656475c31c89e10a622cb250fcaef0ac2199413a852b090609f48308b2d240212b219fca1f165609f419f4db58a4e2bfa6d9c53515fd36be03e83249b2f0a3c18d82d09b2b07f41664173853e05cc1a146a78daa0a2c3534d87810a48da6c1c247049a0b426c0c91d0d2935de1458c629aeb1774a5f4b9b8c9e19245cd4d6f857e07ea6b6c3a3078935a629280f70229357e046815c9ab702cc16682932281353e07593d29a9b02fc9e14d49806603248ce4005808e00141f690e49a7704e41f684d90a0d25b62b2814312d9087e09c821e92cf0dac86e886e86a30d444b34d37a88210cc97b4d2f81de057a696c5890db21b1a4a6c30b040a594a059c28f0599002e11492ed0f5202cc004800b129934ae0a994449a5302fcaad929e9a4f090c16643db91921d6c46483db0eb92e1637885df17071b6439143db91921fc429583db0caa195c3728b8296ef0ffc23494ac87b70f6cb1288c916ed0f6e69383db2c4a232492d8b8487b75894464918107b62e74693c8c924ad2e0e5ba855917052dde5bb875c9a4b08ecab04223a872022c111489982260b4243bc097015d0e661cc8877113116ee2dd9108972f18dc2f48692923710fc0558cb691df1c0c68e45418bd21a3a0ebc1d70a8214bc4774903880a12c2472c245064918ce25592128a83150c47c41d7920e244c47794ef006e2e5c31e88e5120614b431988f910e6150486d91a7123507560ea81d70111347e452917123ed347689a951a947317a451c42e190aa12ec170957e9a370c2c39442e185c2137a511c37514453466077815c9a2b09944f24d1385be555a686d3cb05561f84683c7b502112bc607791df0f764fc402e811890871ba41e88651083212fc4218458802b00545784597802a165a658c015196105be00a816e860300541804cfb802a4fd25b8c01516e133de00a965c99e70054ac04cf1802a53b2403c015100d339e00a90f28b4b00542d24cbb802a56a265bc0152bc50a6600a829899470054ac24c99802a557a644c01529511b8600a86e099070054a904c5d802a4412617c01523852f7600a8c2e852b005414a4bcd802a47025dbc015246105d600a8174970f00548804a7f802a4f7a290c0150a4129e600a917494df00548734a67802a45122dac0150b69299600a91dc937300544dc4955802a25524d5c0151355298e00a8dbc9123005444848a9802a22a2530c01521ad292600a9172947f00548b74a3b802a446a018c0150061022600a8088921328ec21b890894773a0c2178e809447083450dd15522e249ca3fbc7f72c99285e00a840b2369284609b8118941b10fca08426d86ca09b22e2c65b0b8925fe025897e91e308bc4784a0b818e32da503c04b18b9280639790ea93fb00dc9da47338e66559a446d21b1119116e23e845a8a07011428146d3881a1b4a084c133021127d607693d293e30fa465d401b8802006a4f5c2272911279606093f093c318dcb1849dd8c7655da18cc6db0631276e36d923493af1b6c91549d38db64c5a166c6db05991aae36d92d28d531aac35686af0d520b1a4e7c63b266d272636d910a800704e400149c58072507a4d2c015081e092c6de410981d604224ccc3a3289d265e2de91e88b431b6c2d0497f819e32624bdc4330cd125de7e0838920e5259e3c290e905164c4c2ff832e92bf1b94a7349598dae459249dc6d70ea524de49b852b17b924de5068535148924be2f48a6c925b01b400e80ae923b18343098474922b297c487c5351449243626a80eb02664b9a482c63d25b923fe902871921b107b60ee81ec85a31b6c16848fb828615940e645e38bc6460a47ac015279d23c6a7b800b03dd23ae0198b8691cf0304487400d8f5620ec05a800d07a523861178261291123761ce83e90769236611f8151056e0c9246ac24505864cbc97c42f1873a135417848bd806602fc3c0489782a6045436d92f9080e1c7c385948b07460b1a446c153080e145438b870b0e3e51e416392f90986522a43ec1570ae21454385947909c20b1a434c6f50e4d1e9637f812d09f116ce2d987a508b10c0e17f925306051b262058ca28cd3031ca1f466187e20fe485945a9806a00cc733454b8c9621d4422847d2449116e20a864b08b10d6612f8fc7070e3eda12fc3932c2909761f983b0843700dc932407b8272046a03cc48708fa307a03bc7772bd901d600a80892382092c391406b802a039488091c10e4501060c58185038900fe7d88eb108aa3eba01ec6370bd24b4201dc015009e47ea00dc4eb0b7e00b41f0401985ba4f4200bc0290842579c9b8844c802b235401d80170cca0d6400a801900f232248a088dd0ab6157464188f50f1223aa00bc03b00360d9400b834f04a6005436d8a65007a1d643a2869d0d9a57fc40b88751436) (ReplayFast.packedGroup 6 0x398c06880c91ced39a601a8037006639a217bc1e705ee0a82602cc05067d3db604d8ded1596369a7afcfc50cce3f0a23ac41b08e93d467a890751eda0b7c80f4f51a01e3d7c16d8f50a01f0b74171900ea20b15749d550b38c2a590a81dc13502823d7a817c103147d39662c68e589fa30e3c8174fb1819e011c09a948728c93d2e7a086671e953ac67588efa98af011c62b4f478cce55047da4effa07641b41c890309d633f448968eb11e8d3b067d18ec11f61198606781cd0fa61f543af897f0cc13a8e0238ea29d3f03348594e37819e030474f8e371da13bee77f8efaa1af01c414c4fed9fda42ca828d0d907260e2c7d6504d87260e2c78b500d8276435a7f6c0d120193a5e11b822f046a43947f64e959d2e199c74a4fe79fce441278fcf1f20a20fa482c4f1f87ea0fbc8264201a1ca3c7a0f1c1e30402163c36350e5844a4d3471f4fe787e20fe48284f1f846208e47f34eff9dee199c77f4eb188ee3ac433390e49e173c2c3338f1e9f6b3e643338fb4a0770e3c1c9903a9e9f031c21b88ea876f00dc2c983f5076d3a2e1f78e8a9e8f3f446358f469d47012c0248f4e98af01240228ea2963f2c7c62b5183885e315a8bac7dd03e145ce028823d01113f3623b8fd107f20faca0e8fcc9fe73fb41538ff29d574f0c050808b1d5545c60da8f7ca2df032c05f8ee8a17f033c85f5165827a04ec0998f42a2a737d46f886c69cfb39ec1c78e7ca2930fc41da50f3a1e63c428a2ce9b197e3ba2899d3d50142022c771511b9e160e3c7864be9809a2fa24bdcf7d1d0a25ec82942c5858a02ba885c0510111441682f83f5209d440617192c6a1ff3ea487dd03f071e40d287cc55d0ef143d616f8316a1e740c47ac8d132005432e86590d107de4312865c3f907d6432a759c0bf01963b2a757cecf255a3a12731ce63018e033c7414e639cde032c7d14e619cc23abc05f8e6e9cbf398c75980cb018a397a759ce77017e3aca731c0c7019e03047314f0f9e1e3c2a875d03107124112873d03105ba411237cc6f50df143967d18fa71e820fe46355049a0660e2482450d99ea60e247ab4f0f87123c3a86bc141026a3bc25b9c5b116e5431e02680d3011142fe0608ee8a177159c85450b3a51a4a2476550718aca5672338c6711fd13cce2028f329cc3031c0608e60a0830b74aab4671a7fa401a337c6710bf219ba80ec56720c1404e81a8fa90712412a547c275151d3cce06f8f3297ff2ffc25b46118c22188c225501184ea2a227dbc275150d3e2e56f8add09062b525b3c26f203a0e441c68fb696c304ec7c54aff8cca2d8457f8b66a01b030c75950059ebe0e4c7a346438c8621da7fec3eb218d0ff602983fd01113fee0a582f3025d3a9e0228ea69fc7030c0648e5e9f2703ac08e4f8f84ca2f127c5c13f02663d22779c13502863bca7c4c27511ad3cce16294929e53008404440b7809602da760c38d1f7503e607c812e9d73037c25b4eb19dfe31ac7a54e998db243e2745c047006a1e043dd93310a2939e601c92089cdb055ca224e678e72186430887370ef21c643494e5d87e2517a72dc45529021eb44f84e4f81961e043af91df0f3a50e423d80a29c831b6c15e86c69c7f38fc720823704524042720ce3f1ffa08b48194e3f845608e411a90049c7b404c11490349c770bbcae94e39a5b602ba71bc2a30552537c75c4e35a47a00c269bc0c7009623aa005c2630015004613282e3001500267ee84d30012004469b4e2d84d22f12715ce8b178a3b42708ce11086a10bc74c4e11a17610dc74d4e01835e1da26ffcecf08aa416a6fec76b0dae1bbc0d787690c1a1d2a6fdc231046a3fa20b3c43502cd37a626a8c6a9bcf12e4b1d4de595ae13f456c45a58ede16926efc15501c623d215cc6db057132c6294948c83eb013465841f382121ed43cf87e103ea07cc02f91a29b9f07840fd421f81de0fdc10f4dcd847200d409e92e09b97187c30b84749b731154a4087ad07a936d606f8405288d32a62068ca89a370fc4aa9848c89630394345840d096133ce2d1912492bf055c28a44dd85160d34367895e87330d941a68398872f46ec1cb81350286137262cc3d11142214c8a44b2b804e2caa615cfc9086e39da60bceb31f26098c7d14af388f62bca5fec6e70dc61b945fe4adf890e2b7a607c3f70a112fa606b808896df2dbc73680cf1ccd2dbe06580c71df52cbe2d19328965b013c02882fe965700941504b1f8b9e316258ac05104820222586c28905a5078e0f1820095ff2e4c23e8b6e95bf11f45764acb8b260cfa03cc079182e30aa03cc0791826120c6074aa79efa3e243338f8a952706c40c84a1f97d24f82172c6e705c91e262e68d1a87b3164c1fa927c867f0f6458f833f15961e2459689e186b626223c4c9e11b960f661ec8db4882f19044ac43d99b72287a19fc417163e373457f833f0f122a9a19fc417163e0cfc5978aff07b20d846798b0d0aa6149c58a4417867e2cbc6e69625165653bc56f862f0a86262458a834b082e4a941298a929b9b2bfc596852f0a6a2c546e5c543163d2bbe7f7906905523c821ecc3d9165a2bbc4f04dc9a75607126e2d29b224a365a577c54307b22bbc59643d99b8a58943ba83d91655371658f8db91b6b36d458a4db9867e2cbc6dc835b15960d9c1ae8aa719e6154c5864db99b722b7c6dec6d72b91)) (q (ReplayFast.packedGroup 6 0x48142038fb72b293fae1fc85d69e173c2c7f54ff3a1ae487a5abc36d06ce2d5a744d16322ce33b273ace89086a10dc83e4c2b9cea30aa7f8c24304053fb6315833e9e530bfca1482a1049e3ca2101cba904053f9e0c78b669fc7103c28a4fd7818a03447674fd182d20d7a7cdcf5b28623c4a759c0c91d653d4e0e9895e85671b6c38f8321057e3d4c1594b83aa524b345c14e619f3639827e6c40b088d39d621a842f1ce90af615e824725a9373e6e7862683d3153c0f44de99bd235627e5c1590a293ed606080c71cc91da68258f5b200e440478943a7874e132a0f4c76903d23ed262bd20126191da637781e918ae06ec3b4860d0aae36ca62bc54f18ad3e7e33094671f3e3f427dfd1e129013ede2238641240a112c20e83c49ebf3d7c8334c5783d2315c7dad2010aae4c3271fce3f200d299635686c30d8229927cdc0cd1fc53d8e1af81949ebf401c2d8905a8ccf199c8574f57815a07440cb4e9f9d3e3fb27a5c723226a0b1a62bcc5703d2155c2a7874f0f353cf618693209e733a744f3852914893a764ec8a590a6228d23a7c6d70e9d2d9e5b390fe80eb037403a4e9b9d0a3a743338e9a9e0f159ca334efb9e263cf43338f3898af4b8c62b42bb82a64bfc1e49229005a34b415d81149bfb1b6c160872298af315c37781e90e7219942ae85570a9e12b49778dfd0f3639c636b8e6d86ba3472735c0dd125a01d272ecf1309aa414a71ad2ad1d9d263eb20906685671b1c39182b3131d37f6332858b0b124db44d04c5798ae153c2ae85571bfa0df471a4e3f809239ac7429053206a3df41158e5c9c6b43f40f48665032638d420785150f36481405793550052009ca1994b09c6b4bbc37781e90f360d7436b898e9bfb07a437787690c1a36ceb0d879a98af153c2ab8dfd0f352ed6acd8a8f0a523eda5d7c0d700e92e9680f90f2974334448ab45e78bce02225a0cfd71f5123be3338f0e83d315740f4443b8c7e169caac8dcf0875221e09b8ff08ec3025405745f78c2a17da2d4cd97051e572a2a3d21b17a510867f68eb084db111c0148421246507a6332856f21fa472413685a903d234ac0c1844683d31d94136856f03d21c6438e85a921fa068c33292ef050a4724ab287610a8e3c3a3b0cba913a6448c7e592490526246a2a3c56f21fa1994977828504da068c0dc92890eca06d40f4913105461d8438c871d0b522ec48e48739030e111c90d91f9110e565c15c82211cd2315c71f85471f8a113e2b3957483d315bc3b5826d0eca1c6438e870f0b5205a41af90fd034606e433292ef050a47247e58f0f06be06d43b2928903d23ac4aac8203089e3a5c59f8f0720a23f9c6f48f6283d30d7c0da87630ec21d9439c921b110e10ec07f86c71b9e07a415082d7089e23bc783955720a123be738866717423ed41c08f9c889f0d7c5a08667089d16a62b7826d0ed605ac3cd426d8ade1c3c38c866521fa47243b087650e7236cc13681531a5614545e988ef226a16a4097929b298a493c0c784468b5334ac87e86652392111c05581892cc1151e73185a91f990a967da8f5f0a8d09b62b787650ec21c6438e870f0ed636cc1368195032643f433291c90e720a9488295988a8f3bec7a58fb50a8e41047ce42a58e1e1c640a68515080e0efc8598bd3260604bca838dc506bd09b687e866525de0a148e484fb1cda257c0d49215077e155c22390b3031a0d145d483030442080c7818ba5054a09b25d2cbb5175e2e941b18b3f205a3d5c16f9000976b19945da8b4196862d026d9c56f0ed6155c3cd4a0b941651d25e9c60f0c3e11125ddc3871f352ea66d9912297432eec7df4b3da69205cc71a426daa6e0bfc7a88bd317422ea41368b3c9b6736cc1654f478d861b048174e7381e25792738d0391f8a3d1c7d34e6f9ce639bc1c68e709fe30b7c0054fcd9f9a3bec7a5804720453f2e0cd8fc983460662753c0471d4d3e7e3308ff128cd3ac677d8eb109aa3f2c7cf86671f913f8614982d09fbf38fc751875e9d0300e40198e809ea7101c1d1948a9e2b0fac1fc905881f3053407c4f0d87ba00bc8a04e979ea63a5c7ef823320653c1e88d839307223c5277fc24b17d13a1e1c98e869d834e046e54cb99dfe3b025ddcf9b0cce3eea5d8d00d17752eb620083e2968749d465c4b419fc240ac1548f0c889f113c7f98f06967f09d45414b3d96862d0459e8843167d2e9e8738f58974b2eb45d3852b17492ebe5d7848317613d767ae906905c640225dad59b151e14ac8f64affab36120c80843998cca2ed403c8aff04ea0e6281ccef926693fc61fa83ef21613a465e28e909e1704ec7854ef99df241d41c2906c9e17050478540078ace001a7afc3871ebd3fae09d81411e353c3e99a90eb07260e2c83a42a5854a3fac79282a91fe1001e09d9137000e1982782d04d1e1d151e77b85471f310a967f582a7054a3c1280fcf1120620aa47f2500f8c5a57d25e9cbc117c22f4c4218bd094fb04ec53e4feb9fd63c6c155906c9d7f012c02480451d7d39ae01a8039006639aa73bc2eb22f21b1a731ce631ced3f4686183e921713be61c4838f21113a9e0258ea69777459477781371df12ed63328bbb09062ed27e2d04907160e4c83c4fc3844a088471f4f639fa240e274ace9520753d4e74b82009d2b04d40a08f530cce3d8a740ce951d01398e0668e629cef) (q (ReplayFast.packedGroup 6 0x3bd2330c83507ad0036449800d0f8118463e787d10f76473c961811a8b7303bc9cb45b399f61e6a2a2c6490fed005e05580168a1f486c44b424f87d6093a0f3c13b03cd120606480a688fb011445e42f187d20bc2210c22725690ef60998f92875704ec7794399844e53421acc41d07550bde3bb8a3885d309146b742bb8af21b22035c40b00d50ace32885b2854b031c475424f819622fa0f3c0c723e1078e63b847d18bd06ce29a8a8a81eb199c854407d9c5a412a005c5510f35001e03e8007031e154c160871d0e161c7c38b800b134234745a886110f35002e332848100fa001c160951b01ee03d4012802d2bbe450c38b870b0e3a063c0c5818502b219941ac8e610ab24b942569153064a0e6416b8ce705da368c6b88dd91a6604d4005407d836606b403e41b3836601f42a981e30126034c62b80ae83c706e40c941b38e3a001a03ec00700fa063438e871f03663bec0c08553154e4c34003871d0e3e3a6c2a98eb309ae3edc9008bb5121250fc3ce87bf112615642748f8b1eb106ce003871d0a1a19942dc9201040101f60d9807d000e0564286871d0e3e26840c3855306b2078c3cd8e97015a0224190835f0e7a0cdcb3341e386b21c5c38e873724020d741ad84e1225e0ba4a128b2b0a8906ce0c9807d01ce3a7c00381590a1a1c74385871f1476268477d8b41027605ac0b484e503661e6c74b84470c222554159835e83673afc38f871d0e2e48147db874b24020d7448e8f8b267e2ed4801904f1fca242482f928f09aa0eda03ec66508160aec03e413d971204f203ec665032605ac003807d261904f65bd8b7f0a562de203ec71d2402287a003c201027a063c09e818d000e199409e850d24023ae46488e9f240a56542a984e90365001e00386650ab61de2003c13d031e04f40f38c9103ce1c3c09e818d0e321d1c3a4835d000e143c28684e909ca139c270813d09ae093c47f842100fa3a9c5d8873705ee159c33081e31e05093e39b911f07921b1c2d39411243d079e09e818d0e1e001c38c850f0a1a139427384e10e8e1d2439b842b06ba0d6c127952b11fe01f42e181e31e0613a427283bd03862ec478782a50ace079c7e28a4b0b9e29421dec4e91762139426b8ea71d3e10847cf856705ed093e287850d0ab24eac12741e79e1e3c1447780cf03cd093e05684e109ce151c363855b06b20ef4a9481e3049d0ef605583bd0b4e3fcc1bf42f79d3e3a9c5d887690726401417b8f1b1efe420c84083ef287a149c53e47699eb23c4482a8e8b20bd0bde1c990051efe5804768424f804600b404482f7049d1c3e332813d08160aee2ac92f2827b1c3c2a9879b0de60aec09e94fd0ed10aee09e818b0e8e04f438c82bb15fe398c3798b5124360d7403e914327b23a5404d803909ca070c9ca900d1f3d2d4639b8e6c85770aeca7e813d09ce1da639b8e70857704f40c5813d0ed22bfc731813d0e321cdc38784d709ce1394753850d1ce20aec9ec93b71d023a541ae951b00fa03a48ce8f9f0f82159c08d8d6a95ff19943878a1f8ab212b23b4c55322860d74986470f827a154c387930c89031564240470f8e6e1bcc7388399a436312209ec13d0403154c98641678db217c4391413d800e154c0b38201032614343798b5d02ae3edc22381d1162a2ed47899061206a04f471f4201800e15643328e690325059e2ac8769035a1da40d487691d5e19947348e670e321c3c0e385530ab61de4800874912b2143427284d702ce0e647538e2b20be3b2c7888e831eb22e9c8189055040202fc01a80eb027a0fbc893416789ca139c223854725d209b4225912f0b860e84a4594151fe62d4457f8167143e120c5f68be70a4e2db20b3ce7f2086059c7644b519ea238ac822905f20aa400c5f685b116a138ae13a8e91070e38aa748ce911db93abe0d787689d2f24dc5078a590a5e28d2734c40b01c612d23b4c00703250d6627481c4800f06e400341b3976a39747cd400782d615640da818103661bcc287850d000e13940dd8187030a039c1ac8b5d24023edc58a8bb51cba1da21acc79b08560d648308dff1d5d34be0dd8680867b412c7ad82dd206906ce33280072392038c19e81b30d030d64809433d8d021c4c0038665095a48048e480e300da061426b833d06be0a8c0dd8d2f04be3c1493590d88d031bcc00387230db6199425692011fa1120606c91c8800f06e40c0818502d6001a0f3c035090101f68728e96800f06ec273870f00fa05940c38169036a143c38c850d09ca19942ad84e12002079c73387790d0244bc8ae858b223e4edc9ec93b11f86001a340c0e71d3e3ca402894150112457c73482252b2a3ac44778e9f1d623c7c00341e78cca400407385470d024ba430886c71e5201440f38a4922d21de2762c33b06fd39ee0c38bfe80fb1564205866509ae472497984ad00fa02f438c941909ca06ec78a8e7b176244b47d38f411dee3a2c7d04e7b8856436478288930f7a473c77083891cf652347624f1584ea566c547852715150cf639e833d02de44ba785c527160d3b8673f948d1d9134be1ac8fa891df23bc7e24b95811e34ba240c5671e2a1204a3340079e163a7c7828f0f0ace001ca3384d5009601147704b899712149c29a8b8c97132e242978b949f373ea480e8f9aa01b159c78750098ace45aa800c35d0ef13c5678a872c9f6f) (ReplayFast.packedGroup 6 0x1bb4106836923664552786c23f1e1918be33195228a9718bc2a54f11897635aa159c3d105651e263c4952e8f2f12ec3cb4a4b8d9a292a787c6f10db24c92432c41910c93c1677084449ad71b546b54efd861a0a241b4952e9df71bb414688a286630d9c198875c9def1b34af84ef592ee423a779c41f27f13b9e0179432910f030c4434ee18c26186c3474edd8d721c8a768c6af0d6e1c8a766d65b2bf903d607a904a9d9302fca2b4eb987562d8477e4eb5845608d48034eb39f6a02fc75b4eb18a421492745c08701063a2a670c24503f509fe13f8ce11d5f092c3934e9b86060882101c247040517b685a833e8bd717b42f580889d2b10149144e91811a023c7324e8b94760402743c6130c361a4a740d1f922424fe273fc71514421c5429989e69cfb17849af4e71892e197ca1a93789cdb1bd46b8440988122c5238ac5350a6e2732384c7150e121b1a5ddc6150c3a1a4a1c0c3811f722eec7d54e69a2b640fc1c2904a9ccf39f41c88e869caf2e5499c928a9c8f0b745084e3f8bbe1b8271cd1e1251538b684884cd09a23c8a715cf2f2145376609c81451e8530e661c8fa51d6a3ecc7a488871f2936e60a081351ec1305e6d18c170ace158c75a82631f291d5e25f84190ead36c6320958c9b4741c46d18fa2982f305c8388565204e098c7734da38ac63e92380c70d0e021b1a6c3c3ef218135c636d931e987330e406680c11d9930e67d280c31d692fde85190ab15963fda5e4c0df0ec12de609b8f4895bf1b3436586cf1791170663785c116fd025e31380970ba117066428bf71446326a1a8c23f2c3d01e61a880790d5a183c3a9930c86a333ec03c41e39cae15946d0407980f2078c1a8893b0c822c4c57e84ad8a5a2b721a8cbb700f20d440b5893b0c2619042e085250d6e1b140cb8195192235c418d924f224a463a1a8c07903c616b449d86410c2a184c306873702d614940cb81950aaa13241a8811521a6054465c843995ba2b7c59141e380f212b40f1893b0c821854306873702d248740ca834704fa2de435c86c5053e0b1c65c8563197230e42b384391f652de66c38351032e066c0b6811486a32de475c802506a112b603c84ad1b7a368c294852715ad368e56d8d778a662bea6b5c28b069a5692607c7351aed12b660784ad0c532b9c2998b06895b303c2568ac30a662afa256cc0f0b8224ec2d6860d0c2618a42568d6b15f214cc56c4d6b867e16041a683670e621b943ad88c510aa35ac6d184bb0da2462c4518117051a16d42998ab09b470d9c372875b118e21d45818ad702d64c742aa85250b9e2ba435b854b160135ae54f8533153533360b58524981f05ac87744ad8aaa12b461c45b5851e0c6c92786f52b9510e61c68fa486a3020404281150b69078e2d68079a61a2edc21c8351261a1de40b58555032a2c94ad68fc100f258ec7ab86b70d5e427ca52872115fa054446895ae80f3427c0a184ad21360fdc067946312661f4c8f181e3095a426c03c909f18ea0d9c372916111861e1460786cd0a72593462d41e383c6336221cc3510ef23334986855502d612b48d5819521e23d5c5b381510d5e1adc47a872086a34c345db8439159235ac21c930d164a2c9c2aa881302b60d9c0cb81951b6257a4056932d0176368c3ae81c511860dfc3c283510eb22a9419f85e92af136c657e853915b9368e7398147228633dcabc4d6b887256b245fc323117d35a635786b70e411a2e67b872088734c345db8438894f129c2508088887335a4666930d02d6065c0ca843901be149435786b70d161c842f98c469ad34c346b48c390e7605ac0cb81950872037c64f8db10a4935a62aa873b02d6065c0ca8d6b083e18ecb1d80ad2bd21b1426484c700624eac6d884451b4635a4a0181510bd24c526d8c41f0d0e128498a912902a20c846b44d6b82d606540cb873b1922327c6b58db10d8a147c6d1cda30e3619cc33f85e9059a189c0f095d69b631494309861b084e2ca48cc87010d25327e33c8c9e9b4755e46b8ce731adf0dfc0e24d6ba4ea57da61ccc390aca159c84c43d984660f62699c2372339339e85685651f8d0e06673838307023e62673cfad071a3e72345cb670d161ca2666d0cf1faa158c7e94c9f8d0a31de06f8876937714d44dd4c578dea394a3b4c5f30ed130e67de85631f752f9e84f8bc78aca3f0220ec5f308392dee33c8b7a917b2f1c29a88bc978f319c2998c9e876f026c1db89c51b612ed696d8694975f0db486e9268974f19e4a954b91813610dc2178d08971310e45bdc6850c4d2de606f8e3896db102ca574b5d881e102c34b4b5b880e3f325a8c09b07ea0fa47234a0f941e29341d789d8968333341d78c5a96571d2c0fa869495ff206ca4f4aa78cbe11d253ec07104f52946038806d04f5292e3678bc694730dac8c291811721287e2f48fd884031cc43719203234d001e0039625040126ee2958afa91ff24a438c88ee883b18ec2f4841c91df18ecade48eb86ca57fa45fc3210111107667b84a7015a107245ec5371885001e2a980071606001c59180070a4e2c6244bc36706da2d6a3fbc631067d1da62f494bd19ed107620e844a8e9701345d74749a196519a0f1c74903c6120c61c441d883a5512003c66504fa001a3a4c48703c51d1e4dd826104ca3b0a387c3eb1b711b261ce83e907ad199e449811b01de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28aa081c0090d6a1ab467a8a730012040c0a886b50b12162c3568721188209348ff8c2f1856065c67cc2c12bbd30ae35a86ad0e4209340a88c2a8207002435a86ad020633d62b987248207064c081831b06420c8c00485610c4247f461587711a8d30ae06f86b50b12162c3568721188247fc25182c48207064c0818a738ae6002244ec0df015d040e00480df26c21b042b086b50d861624307858b0d5a1c846208a43049a47fc01d91e5020634144a88b1718120714635889d05da29ca604cf4d0135025604d83ad1b3633d46158d99049e345a012c09b075a4da470c8d011a46093c70a40098d5a1ad4012872519a6002455e8df8804b38bc2b0858b0b1e02540a893af004a33e407982791cbe15fc08a871b06364d4464b8c61275a302267cc009032e009604a809b075a2f4c71785610b16163c0c1857f0e36009418d811126a2254461893ad18d6325e2a48e7298d70154604c1b7191100960a89143022a00946048daf015d302660482ed19220712604c1b700aa31aa519cdbb044e375a04ac0950012066a04acdd11c5e15842c5858f181228cc3448055012a4f9c9a88c6b9862325a04aca3318123f6c3ba809b075a00242b08bd30129302e02a809b075a38846a28dad1aca38b41198c6a812b02543b0806d1af20c040748c1d16dd28ce6048fdb0ee21dd400485610c421b0c1a38a3318163072668cd9d1a724e8c6b94c1d8d8644345a1d27516862ab2605d3e71a8d302638d857e96df026c70e8fdd1a8928ce04d8e1d1a8a4e8c6be489d81363694178cdeb146634fa004c009030a33e4669857f0eee302c67c8cd3113a0bc242fcddb19a208bc6d442f18afe00245b78cf919a630743bb93570ac2302417880f10a9204ba178ce6f1cc60bc404d8e2f007235745c8878d233a22ec8e7885f17ea36743348d0a99f300242bf8e2f0ac2162c2c7871b275e0b048a19519036e01546308c979aba32220dbc1b71ab1322604d803928ce46746ce885f17e92dbe0c7800885e3399c64b8d9c801315841788d3d0012334cb368e2f16de15fc6e88775191229cc67c80491ba638bc04d803928cd34f6717809b1b3a366c69e8d389ba708ac1138da899131b0c669966d05a2374a178c57f0eee002466987710eea38bc2b086b50d5a3abc0c38c8905e2351a717c09b07e20fcc7264d479f4a072a178ca730ac2374404d83ad0c3e183c222858b0b1a0d5c9c68c911cde3a7c9d682f10a925132644c6c30b123224604912505a20d7a604c6b50d86463a178c09b00721e348ce882b10be2fd47268e4505e235425fac4cd1979002604d83ad0afe1dc43ba85610e364edc5fa81931812340c0e5809b1d8a2d240044d0386ae05bc038806f0649302618d833b06bd00267188d471c5e0024681433b8d6a1b0c0b7833b127d2fd604d83ad0afe1c6c9db830b0c3e183c22287710eee158435a858b0b1e1ab47578fa326a24ea46e881cb069630245fa4fa586fe2d246bf4c09879e026c01c8c91275a519a5facc0912ce2fd27d1c57f0eea0c6c6e9cc8906bd37469e493d696df026c1e78b6f1b3a366c69ec00919e933e604d8cf91ba637440048d3c9813026c1d68c089aff026c7188d47274635fa75cc2470599367e6c48acb1b3d39be6d28dda9ccf05140a18d8e9bb733446ed4d599b3a04e46ac4d5d8092011c6ae4da5845e08a46d24d6f80e601b425b4d61818a1a0a60dd3ab1add2e667338e6e85bb3ae416e826116922d525b5cb99067d2d5e5ab8d8f026e35625abc13502823582359cb5716d60d9460d468388aa1aca33bc6770d053ad627a8e728ba317447f0825a9c7b3ad471e4bb58cba2ed27d0c0e322293e661f583d5244e12427aed09f0ac6426a7a6c3e907e63912763c63b2b193766ad58ef29b730fe41fb8ffc96f337646dc8b791f6505de59e8177006109861308ec69e2f08b405b401181860042784c1c10d010d0699e834085bb0b747ae8f6505be405272dce5b20c13bc63a3904b200e09a47674e5ba0b63b3c8298e5b1ef9355e30a8d5685bb3d7416e82db1e993bbe2de935e9d7b3bc478482e31e2d09861308ebc9d7341a47cc903696c3405481b82631da90eae1d58b609d5f53c4757915088d303642344b6196c23ae409c8eee9f273e4c7d090cd07ea42da7c9c3f71f453c0601a80371e0137660a18dd888d311a47c94fa387e20fe485e45e58bca548a7d0c3f307f642e27cdcf9b20793a962ef8e988bcf011c0228ea48bcb17942f34f9ba0de3da476c888720313e6676a8f65110e405275ec2651d792d261b38b489f2b15a410f4b3f967e2aaa7c9c3ff09693e2e1bd84129d8f3ffc7634f7f89b23eba6d7c07f1b5d373e99482470c7e373a5e5ca2317952fd65a694f917e92f6e3748bda97c3288c5f04aff86e62bfcaff4f6188f626da7acca612ad91ace1f586b28a8318dc2a04f518db217bc1df4865897e21927a4c02f07c10dd63728374969f0db41b58b4e86eb195c1ba828924825752788c27d2095112e251863b0895195632a83d11436098c22f494d8dca0d9c9398f11118508062c1820090430d9c35344b382b609d41b2954f102e12cc3fa8821228e25341ca4f41ac1e564a606cbeb18193ca636d8f289e5f0a3c1684f29917e1c92791c14b26092d261b68b48991b12ec39a828b0daa323278fd11d07c53c6e25f82d29e2b) (ReplayFast.packedGroup 6 0x26c1d68c49030e54ec7a341e38012001c0f681c9aaca183cb0d85b2836f06149b5410384e607b4004800703c61c7408196730c1e185c349809b075a4edc5e9858b0b1a50dc2c4858f25de061445d924710be063c5c88c05036e159cb4081c91a6e34220dbc5890b162c7c62d410384e600240f1871d2ce6183c081809b075a2f4c0f6858b0b1a001ca1b85890b1e4bbc1788b911916491c60281b719be13544e583b685e3002400381ed03c6026c1d68bd3030e46943cd876b19223b042af41e38c1e185c139869301360eb45e981ed2c36268445e81e3192509ce0f68009000e185c307840f0e321a549ab851482534ebc09441ed801215bc004856d03da1ad435687230d2204a20f6c6170c1e1a5400485112709001e285800683c7026c2c48b40836f04ec0a08d408253026c1d6858916d502a60038fca8013026c1d685890c1e163c2c680090152334c09481b703c607b4369893b17a64dd450781750f3507b63618083048e0b34a9a41e3836e061409441b78152078c0db81290152334c004809b075a183c0f69374836f04a40548cd300121b0c0db9123271a4ef44b48014836f04a4054800919a6026c1d6860f036e07b6369897d081a01fc73d41b781360eb42c48bd304e504a60548cd305e2290c6fc80090152334c17886d312fa026c1d6860f00fe10345ff8129031e02a466982f10da6091c12081b71a7235cc6c78d8903da362a0dbccd3148615940db412981360eb430782f1001202a44be8cd30da601fc2068bff031e02a466982f112fa290c09442f18d5a1ad4054872519a62af40548df905e200249ba809b075a2f4c34442f180124dd404d83ad17a646940c7879b05e25894ae043cfab922d0a13cccc1093d078e6fc80a919a61ab435a8abd0e4906de70183931bd504a60048a54815300242c480a9275e04a40db818503c63f6c13c8a3f14e60e447b641e3815206dc04d83ad0c3e183c0c1844d0012162438d81e304e7283c00a41b7879e065c04d83ad079e04a405493af0b120b048a18647036e09cc58b8c0908921c6c5398c0512a22dbc2b28c8b1b0a3d3c6854951825202a4160844901364ebc8a1864704e62c5c38d8a73181206dc02a803912a2369c6f58ded046629d24a8c0a90582112438d91430252191c1398b17181229ac635444981360eb430f860f079e11348d280091b650f3e05493af01360eb42c484490e3630142c5858f0152063c31086c3068e112400481290c1e24ec38d8a7f06364d440888951275e31841518a3f14e6469404d83ad177a2dbc1e791950b2d0f3e04d83ad14ba0f3c9d68039036e1e341c887dd1b4e36fca0293fc977b026c2c483911b4e37ac6f68593099a323a53fc00901524ebc38d8a3f0c1e24ec5a14a3f813616246c98e1d1b5a3884266856527d5112630780a9031e24ec09480df234a054400486b50d5a1c8474b88f4825302a4004809b075a16243078129030a2f4c9ba893b14fd04a6004809b075a187c307812908924dd4344cb9115b909e604d85891b3d04a6054800901360eb43078bd3234a063c13c40a9825202a40048bbd033628fc38d827f001202a40948a3f177a1a24323827318121c6c60581690c1e24ec60e4bbd81360eb430f860f030e11345de96251ade00525dec18701360eb430f860f089a2ef473f85b2977b026c2c48a7e96df159472a4a3f825200240f18b6f03c604a4004819b0b121ad435687210c1e586c2c78689147e575c361910d2b752dbe307961b01360eb430f8589030e113453fca0f0b6528fe6a28b6f01d63592509ca3f1be104a60ca812903c61c6c04d83ad0b12163c1748c0501360eb42c483cf0aca2efc6a88d851caa36dc26a80ed14ba164c509960c947f0e44712433b86f6157a094c0a91ba2002419d8193025253f43b986ad0d6a3abc52a412981be46941e7809b075a162c3cd8bbd1d2e54ec7a38a3f02960b3c47a8c3114fe04a41394a7f813600e458b8c09250629d6266913e94e703944b54a55ab820bc6178809a8677334404d40a98012026c1d68bd326ea02a419d8b91170230fa19dc09b0b12283c67d860f030e09e649d879a8153469404d83ad17a60024307879b29fa1dac4ac833b03820d84004809b075a2f4c0c98195234a1e6c35a86ad29fa1dcc757876b03961c6c2c48c910c1e4b742c782e90696283c7178dd106163d1c05482790ab231d4ae08cee86772d646bf427f81360eb4307858f048a491a13cc103013600e435a86c10d861aec2c5858d0d5a157c6e58e8b23d22f7c73b95c114ea2954a338d8c82070f3c6cd80d11b1900263618009020609e466986d30106091c13f9535030a0b3213fc27919a6002436980710d5a1ad4392877502061b0c6c1816f04fe1a24603427f84f2334c00486d3048208942b080550c8e35741398c0914e509e600486b50d5a09e45218fdb0eee09fa13cc33b020618840c293af0306002413c8e610b16163c0a8953506364d4453f864704e630240db93ad0ac21b0c2a78341185529ce6e88c88867729cc00486b50d5a1c84521860f1792066cb36824d188216242c591ff095600ec02a91e51a0a302458b94fd1ba2040c2b0833b06be0c8c18d8b150a9e30ae0dd8c89039636945a48de286770cec6814bc980121ad43568721188216242c591ff09462f2408149d1813616244e88a09075e)) (q (ReplayFast.packedGroup 6 0x2443b45b3801234722cbc00910f9163e00494ea8b1b002488c458b801252aa2c4c00913ad03fe00480fe8afb00247c8457980124c0a15ac00905690b1e00482c68a8f0024a3c44f7801213da24fc00924b103f600480fc889b00249854449801244d21ecc0090c4d0ede00486c6860318ec99d42f1873a0f5a175c6150c3a1a3a170c88528dd0b3e1fd939882ef4d240bb427f851e0c1204ec09d1fdd09e620191b884e7195c57f424fa1aa3c7a125d5a31d01088e738869683db027c75941e3817e088a0e5c34f1025026e09b809a812b193404a41c98ada2db20dbc2eb11b105be0228e4e82531bb41704103828624ca04ec03707b1001609c8004813708ac87a409586ca451a02ac4cd12d901063308780804b10bc249401581ca102c5e6400981360eb430f86c10c1e002400a8025008215f402a893b012a1134a4c809c812b183c02a893b002a009402080090afa025204ece9d1e72321c29b89d48083002430f801501360eb401280410af60274307844d2c3604a204ec025001201042bd860f2c36005404ac17f0129010602a860f2c360024020809d2d163f24004409d81360eb45e9892d002901560128007002a01cc7a98008804b00540048055004a05fcb3d8095a34a3a5a012c09501360eb402a8025002a01b4039861f0c1e11345ff877302510256356809b075a015400a860f17a604a404a875280ab00942bb8008804b0054004809b075a1ad431086c30c1e1ab4392961b004a04a4624818d031205fc02a4025801215d40048561002a014c0268025031206da012c09b075a2f4c00a8025139a10bc7284095801200540c5818d004a2e444e64055868e1b0c00a80710b1e16240fe910d00de013c04d910f16860b5c70e8d4512e2359200ac01519f6002404a857b00aa183c49d809b075a187c04e81892cc5027600a81030e32015404e860f12761b0c89183010136162488993bd168607b49c88d4482070154180809d001200540ab809501c6102c044860f12761ad436186ad0e46091c081409d8012005404a80e308160154307893b0e3a22fc04e401580aa183c49d8009012a038c0b781c9002a334c4be90f9195100560e48009012a038c4b5816f012a00240aa80e311ea0154307893b04fe005467d830101360eb436185890f363124a9d818916e227247a3802516860b3c0d381ed1c1a09845be41c9812a002435a86ad0e42377c392416f812a15d4004409d86020272081c2cd0139025602a8cfb01360eb45e9860f127601043cd4055801206340c0818b0d6a1aec0d681a914c901060e98008804b2e0404d40098d86010404a810302de010404a81030012009438c81c900a2072c0298b51013600e4021804f00aa2d5c3c687b12bbe078a0f6c09b1b5a164c71041e3a7ca014c028804f0d8616242c5966f05a24ef44a9896f12e6338c52d8e051c42353c6a941c9804a02546e380410c1e24ec67d81c901360eb45e9879a8397072c11c822d1b81072e702822b1ba90726004856f004b010404a85890b1e040c361802529e60b320dbc09b075a39447248d0f1c22093c6984025804a002400f951b012a4a8435a86ad02061c8c5218009004a0134760804101360eb49de895d036e25a40e48bd312b5072604a86b50d5a040c3918a4308f639420dbc025012a1ad435681030e46290c004804d1d8225742c5897300a6142c8d48964804b025435a86ad02061c8c5218041004a026c1d68bd30c1e1ab43a685b282df59bc1664025812a1ad435681030e46092c5218009081e3354020860f0e9a185c361858b0b1a15842858513286e2cacb378075059a00941808b428253026c2c48e7f141d040e004871f0e3a04a4307809501360eb430f8103268e4732081c0950082320a04ecb431c490256004809500821c746fc40958082284c6d0404181360eb40b782f102de00240818041000e06dc87e92ef03910106004856f0082183cb0d81b702dd0106004816f02a6040c35a86ad0082290c0358dfd2bbd01060b78009030a054c35a86ad020614443a5862103c6187c04e85970c1e09bc2c5834b0c2e0254391868f0616153c02081cb06c22e6c67740958b1616340048007286e09cc0b781530d6a1ab408185110e96078c2b08095030a188430f809d0b2e015413c966f0e3e2d5c9538cb503d909ce04d83e907e2390a0f6c09b007228cca33416f82060024003809b075a1ad430f860f0d5a05bc2a38c49268e290c0f687230d1a15e497841ed88163f2c25194f082df0024003810302de43f497795650b660726b12828482df040c0b7877704f905be00480070392162c2c68009000e50dc08182792cde026c35a86170c1e1ab42b0851103da05bc5a8868f0e4603946aa82490076318402a82731bd234e2139c055013600e4a33813b026a34d20b7c0090206078c0c985130d6a1ab4288874b0c1e586c2c5858d000e50dc38f8a431d8259bc36182d10136162c0b789d1172227344e389df09aa0f446a5416f82de0d7a0f6c1030012078c0c993e30029078e28885130d6a1ab473541038012001c0f6810308164c440f180090206102c0f680072aca14540a683b70ee609cc2d943b78012001c0f68103081614540a6956521fa078c139940885e3063c62441e383c6002400381ed1756040a0f1c0090206102c0f680072aca14540a681e304e7) (q (ReplayFast.packedGroup 6 0x1b4483290530a922684087905b1e26136440940d381a615fa368cfa9026a15842b69065099a1b4476780c1039a1f4c8f18cbc8da315b48328fa9037211b47be86d127563a122cac18f1cd114661cf947281a73ea409a906120121f3c3e887bb239e1ec40698f7d03723b3ca478e850306061c789903f01d604249e893d305460aac16b90351fd2056447240d39f5204d483080cf0ac2056c4be93ff13963a1428d85190b2a034c7674595819e50f49ff86ed09ae03bc09a90090fa220ac3e787c723be13ec6f98def2902023c473928b20b6136c0ae865904a6114420091f907ba215c429828d20a60e6c44588a1085e0fc42ca83b281a7045c02680d30386412c19e82e3200e08fc4dc49cb9f5204d42b6906120121f3c3e385611efa033c4be8e850faa011c5ca80011d9e01340698823233a08944dc410f880a15944e58e85087e060c7be89a120b60fb426c810f15b214e429692292a3e567c29292051949272e2b28143018e1b440e68f7d0f9e1f4c0dc91df23c63b3ca1c845123f234ec82d46d18286159406381cd0fa2272c82987b10f9e1eec0199281011a51dc789842b0da23d6c077943d259e135c82d89a188ca47e2368cdf5192e03c40a386d1139e13bc27a89a0939f03c40a181cd0f9e477c3e981c1209606fc07d8ecf28ce505c8038ffb206a53246fd929520cd272e1f984cd285926863238114931341942b289a103063c4c26881b91d9e03044c449a19d0a41940a18565018e07343e891cf037232fc7674989a862251e0da8f5a915706ec4554945a6363fa2455c40b0ada14540038e6890470fdc1f583f120ca416c829847309ca47e23a5c0c10e9306fc76746d187e60fb4829905b073e4b22322cdf501be10fc202860f8c1e18dca7144cba2de45148b7913288970a9caab43018c6e00f436c803f0eee166450f8823128e487a169d14d0d2d01de4f48a250a5a291a01fc5490eee1664a7784a3060200fc2e685f50be601dc22586450e92144c27d85e9015a150c20e854d2856008c265844d050e293c285874b05a627e44c389fb13e627b44f786d11e350b4e1698797943214bc51e42d38f2e289c515898d14121b4425e82d28f2f19641e888ab097623ca3a5c945129224c449c89350da21e5a3a4c1d32c7919163bb865d2c12112c01f85f52c9101de03b844b807e17a43bb89ce80ef1bd401f94ef0eee166403b844b009e0144b1e871f0e262cb41828297051e16cc1af8c7c889701dc01f85f509461ddc05689b880ef00fc2f985f503aa1ddc01f806f00ee582406d84a30ed254aa03bc0db007e17d413d403f83a601dc3bb84a31dc2112c06e8a7d007d142e518894b1502280c5388a23133d00fe03b877709463b8422580dd0afe144c288917313562f3401f86f5128e1ac48c7403f80ee128c3bb857f0a261444770844b0c76111406e89ab04864b441e2802f005a2f3411291730a160c04b08913d0d1e191430e919b03ae53bc2b095730a8600fc36d921d00ea306c0c39318807f4eac08a8bb113420d841bf89d113120d2c75f874b13ae278c57a803f1c6e1d223a5c7f715be272c507830d05121d2c2978b06941f2f542978bce93c70c344ebcbd117ca2d1c5f08bc0934307144d08169030e1d345a18f6493a30d841bf898906962aec3fb8adf13962fe42978c0293972ff491049a1838a05a40c3874d168641a457790151a263c824c4d21d02d204540ca497d886a51da4b6c061039925ae04780eb0f9e1f448ef87bb0f8e1ec49f8889302ba042496b86ed191925961948d1892bb03bc171811882df022c02280c7006605bca33495385c631b4a0b49519d860b7c754485f847a217a2d3c44925f2169a499c0eb09aa042a490c55715fa1dac90084ad162523660fc803c917705ec7ac451d8ab2152445d855311b22484591833f0c56160457683670fe2231c3998a90865b0cb428e49218a92154c58948d9962623644828b250a5e2bf246ccaa505160d341398a90917715242ad8b2690f7177443d941529290d761448950868f2b6437288d91176458c462835d06b6248425f89330c2a18f40b4921d068e0a1c54d89518e62318c19f493392b20d72490c35d15b623d6b02861512b123661ae835b0b5a278c65d8c5113c2316c2938c4286bb2afc1ae88d925ba18e457145b58eea1b7a1aecad90dca22ec8b188c3118a215455f88d906ba1cc456b84bb13122b748c58117120a16d419f8ab10b021b44b1748d9953622ec56c834d0d4e1b9442e8b6291771d541b5836d0d660d6c8c98b4a90471bd43bb87911a5a394c1d192fe8bf30c341a986cf18960e542fc9333104521f614792510df224847f147978b061ba43cb88a490ef0bf475a474d97da1d3242fd14b1ab51d1e3a3904a8e9b2d243a64813827203aca384789a45234b23a9c36b06da2d323a6cb5506c62d7a3a5cc0318e62e3c6628f15194d1c26a9691c48e030a243c48b0c8df7177c37d45898de629bc2c446d3951e2c62363c367069a1a9a259c64d096519d613a8a8a8013002433a4677801219da361c00917691b060048dce8d77002479146b580121c22356c0091c811a4e0048e6c8d2300243804689801231da330c00916f5191e0048d708c8700249a240978012025a313c009193d18860048b888877002421d461f80123d2a30bc0090c850ae600482b88c1f) (ReplayFast.packedGroup 6 0x40744be4479803600147d4814100020c2c112808701a60a949b29061019e40243ea85ab01f6521c40942a59f521144232847320c23b3c74f8e3920110016002824f835a3b3a002c01b03523d6c09b86d10616089403f808701a6001474281af20960cf47238ec90f7a1f0422891cf0efa12bca46847920c100160d48f5b061606340c4903f1e260a9caab81af0679000600d82a51efa00047d481a91eb603bc2df87bd0f92001474281ad035e3b3c825808f031a259481f40058066006c82d80011f520a947be81a91eb603bc2df87c10f56093c1858225035a06bc767833d017e4a2ca40800508a24184a1190648b7f06a47ad80839c8e272a000c0011d0a031c01982a5003605047be824f20b60894041807f00e2021c06985c71d9e16fc83084af096e114494594c10f52414c97090670bd64c9a2e3c01b071211060e1904a800300042208f5a8b7f3efc80444418036071c2e34001803605041528f7d049e416c00084410c89000600d8141054a3df4127905b0096089404380d30a2e15549b29061203a0fac067900928ce1f3c3e380008883045c025822500fe021c90294e3114232448298ecf00720fa42df8441233a14a43e68b948c8b034c3cd42a583460a922f1c01b06161a02127c24f0352006c2e3c30b1e1116fe025803907d2519a127d05b049e006c185842b1eb604dc7d482a51efa110476785ab83861a02220cf5b044a034c06084410b724a64b00943d0f7a114480e8527239e271433490531b6a3a12220cf5b01a6135c26c92ef20c90a9600d830b1a5d093e12781a31ef9093e0d68ecf1eb610ac00d80ef011e06bc8258e470f7a473c3e4948d12ca215c742424da5de01f60038b6680ab06b46ff401b844a020c03f8087206a28ec122824d00fa3ea400d80a900aa093c1528f5f20c2033c7f48037200e01240698df5203a519c09a814302763d6c8328f1301e22234354898f2a5616ac2e38cca854b4184067824d015209147f4803700fe021c0418a3b200e012411280d31bea4074a338135028604ec7ad90651e2603c444686a920a6263c2d59182849f40d4126801b015209147f4803700fe021c0418a3b200e012403e8fa900aa41840678225049e034ca33856920ca13947e5424f80fe01c40438135028604ec7ad90651e2603c44aa85be80ab40d4126801b015201f47d482451fd200dc03f8087010628ec8038049044a034c1119053131e0a949b292f30856110433285e327563b3c06086452946093c1cd84d70766015441590650f1a13ac09a8f5a8c8b419c82d8f5f073a1754a6c83b2854b40d4122824d0036088c4c79053015201f47d4906700fe021c0418a3b200e034c22882a5096e10ac322905b073a4844a064645a06a006c111807f01a601f47d482a52229176e0c18f7c854b1144122824d131e02a403f9067044a19944948761114232447be8ecf25161ea441c85da8447034c6da936f0cbe1912054d06701a60fe41fa83ef20c2414c82d8db526de0e7c111401ba06a01f47d482451fd200dc03f8087010628ec8038049049a419c742801b015207040dd81c31eb63df476782a507f20fec1fa83ef20c24194829905b10cf13944d042a5818e089403f808701a61e04a3f82a523be4184215943908a212ba3a8ce85011a3fa481f93c50f3a1e643ef87c725d649e2054cfa9026a07047ad401b80fa3ea474282451fd200dc03f8087010628ec80381dd049a0894825801b1d9e02a40df8f5a8153089403f8087010628ec12682451fd2401c0ee803700fa3ea4742904b00363b3c0639067026a02a483294010f8225740dc8f7c8153021c06980a91cd1006e06390070092419c0458269282e1ea43f4930904220b5c17185af1ebe3d6c00d90650286219a03ec07f010e020c51d90070ea2067c0bf81a11d9e01f4742475180fe021c0418a3b200e3df43a8818b031a3c4c742808d03523d6c0d681af1d9e412c05f89528ea306a47ad82451fd201fc04380831476401c81f87511e260aacaab82e3139706bc8254751a07e3df406986d1048a3fa401b807f010e020c51d900703ba0124126906700e20624742808d0ea2272c5a183271abe584c3e6839b0f3e2cf46a681ab1d9d272e1519279261a1f6c28b94428ea348143a88acb26551b460d48f5b01de03ac3688f7c8e970a9c81f4503800e257a276cb4f2ae1034e28180d320ca050c0e98fa881a7140c0698f5b1bea074c7d48141027640d478980f109da140c0e98fa9028240d40698f5b02763c4c0788e3b22860b0473444ed89da138e27182c68a07034c7ad91710e9641942b681d31f521d2c83280d31eb6158483080cf201213a43e787d10faa477c415884f139611440e081bf20963b3c6ff93f1286647e4134802f0736414c803842f0a060fc41d98eef0926174c83349cb83a63ea483090090f9e477c06780d31eb64a2c3a4474b83a63ea42b080d31eb61d2c7898c97036a07040df8f7d20963b3c4738269200e0bcc34049b9881a2c523a5c0d31eb6158426889b91f521d2c89b80ed22e126e606981a91eb5228606380c11d0a324476740d383a6034a429c4fb1e2603ac06793230f9e50f489b91df09ae1364b0b885320b5222e043822507ba0e6c73c4857831a40fa429d3f723f23b3c7eb94849027512482946d182fa3c4a087d263291d034e7d480d30ada)))) (q (q (ReplayFast.packedGroup 6 0x1ea43e580b502ba057c10587bd0f62076a105c00f04a619640ad80b1000a045c0e2836101da3ea409d8035011e030402285b900aa1bb41468f3d19d21ed40099157100a1fcc1c7937c8027135c22882070416467400983e7079a0e6c108c3dd20b502e60028fa91e2604ec06987b30f7e0264aaa85b900aa13f4151830d09ae0b5c832903502b22f7c28a400f82b600147d480b11be637bc4f287a90f4e1ecc3df87c9001e081405c8f5b038a04d42dc805506c21bb41088f13013255544008b948423084481a80051f5227943d3800f071e40fc1258dfb1fd202e47ad87a90f7e015416c85b90dda056c05881c506c203bc09a87c9011e030402288e7172a057418684bf0431092e16494148433135c3ef80d3006e09543af832f09fe205483288551a56136c1f49052842300147d489e50f521efc05c8f5b00aa0b5c2dc84d701de04d400791df0f4e473c0608045042a239c36d82c31fd200dc9e1820f0e3e3a1483380a904661e02107c0051f524194967905b0ad241849a792968173070405c800f000a1a0443b80f11bea06de0db8ffb09de4d4c1db40b9801e00147d489e50f521ecc789813b2aaa0a8c05c8681029650ea05cc0051f522794789813b0f521eccaaa82a3001e000417d82d5206a501c7f4913b170a4422041c2df00a9003e0079007017240d416d82df010502e60028fa90182023c4f2800f200e02e47f487a90fd2089c0ee82110dd6083c16b91df0f9e1f7c0698df5042a0a8c33888fb20ca223438f898e842b05440008324841f1e9c3e487a90f6600147d48df31bde3c4c09d80ed01325554a03815d02be12f41a6962306c654ca05cc0051f5227943d387c90f521ecc04781eb01723c4c09d80ed013255540ae834d05161b541868363072a1ff415740b9800a3ea405c82c3059243ea05cc2d722863d6c16f903502a22392007d007000a3ea44f287a90fd21efc4f58fe900aa3d6c10c80b9001e03b41078f13042a38f210cc0051f5227943d487bf00aa3d6c3f489eb1fd204ec0a08f13206a08561619142817300147d489e50f4e1f2404787a90fd2401c4f58fe902be1efc02a8f5b0f6602e41b088e70d0239a415f91431e26076e2938098830323ec83240b9800a3ea44f287a90f7e0154041cf5b0382412a02ac135252100160d48f5b034606b40d78f7d1d9e412c0478055200e0b8c00287a90f4e1efc3e493d11e2625940c5903e800b06a47ad81ad03463df40d7904b000a0154803808320ca055c7678269011e000406993f1253e02e405e8fd71d0a1144403906120b6102c25a83d12816182c4a4408385c63b3c13484d7027213644ae905b0f861f043f687ab27e2017c7eb821520c216bc94b405580a206b476781a31efa000402a9065010608742d7824b0816101c2008180810701548328051000a135c0d48f5b03463df407781ad1d9e06bc0238001005e076c14e81df1fd200dc0418219286e416c678808f0816101c830905329020e748954083835e412c00080830441060682d906120a60e74387405583463df40d48f5b01de06bc8258001027201543e08e47023240d416b914124720a74041c8710e99015600284d703523d6c26c905b00aa419c09c81a31efa03bc0d7904b035a3b3c00080d30f56060404183ff20c23f5ca008fe903be09348a5408381de06bc0d180832282093616b964f02321ef410fc7c90abe145c5ca41819d9e1144232928b1fae4182041c02f053a0f8443882190e9901562018eef0b7a3d22002c1a31efa06a47ad80ef00aa419403d87bd000a418410f81ad1d9e1f043d5808f1fae02d423d824e800b06bc82581ad1d9e020c0c08051000906060c0824b800233c20c0c1a91eb6068c7be80ef00aa419403d87c1107606b4767808f008e00040c0408383523d6c0d18f7d01de0154832807b0f8220ec0d68ecf011e011c000808303030f9c206840507fe414c82d8039073a0bc400985af1ebe04860ed821c8107156407181a91eb6068c7be80ef00aa419403d87bd01a612bc215824e80ab06a47ad81a31efa03bc0d7904b035a3b3c0e3800101a637d427d81570302015423b80e30112442c803826905c6250449c8af1124e04842b5855309ce13843d78b2d230e04ac32387c310da24f418582870eda248c3f687ff0a4e0ca496b89eb055901560d181ad0302000402a805319e101560d690611fae06a47ad81a31efa03bc0d7904b1d9e034c6fa905b1cb601541f58083001a1f047898e47111a40d20c0c40b080e100472d40838f5620eca1c948113e23a14830822320a5001680382691271000600081a9000900062f1800103763df200dc9891f5100167ad80011efa006c18581a102fa060419e8f13089640fa000c001003601fc04380d3000a10ac041824d1f5206a47ad82a503123a142729121049634ac22393fb08d2114471a424d8106006c18580d3038e0932152c0d31e264bbc26b80070e9649aa041c01b0616020c7ad81a91e11020e00d9065000a10ac18580831f520a948e787b10cd23a149408fe71e250a9600d80050856020c7d480ef008e051411287bd1c8e284482582df0386401c7678241047603048338fe907f600dc3c6408381de093c3de8082849f473c3d882a51d0a523412742a583124a04789400588f23a1400d80051f520504000807f010e034c15284af20c2) (ReplayFast.packedGroup 6 0x3b8a0e2c38f1db5026e04d81b78546008403895df1d420aa40b1c1fb1d75026e0b181b7009e3aa40288ec302c60714406809a838b014c7728ee907d601440278951119e3aa426c8eeb1d8608ac09b80fb12fe467475b8571132a12142458489130e26745538984836f3ba40298ee5009e014418582ff1d523b0c11581370dea026c182880d051e23344bf81af1d6d0606aef8ea082c7014c772804f1d521364775807300de4dda0afc0511d86013c754806d00e225440af8ea12bbe0a8c9fe87df0f3a1204141800082bf0aa40aed26d0779045e26c80b881ef08ac16f8c8081a7134c05cc71f1dd502d615581f281334dbc32f9364803711c48fc401980923dda009c8711759003e23f919c800b1f143dd88630f9e25b42834001800a3ea400c800113123df2000c00f1d9e004c83080d9000a3ea404c8e85018e00cc00087c9239e0064832801b1eb604d402380d301de0234334815d08562ddc82d83ed259e1f048ce81c308da52bc734904b2ba210141b1906720a625c410d822d1e263fa412590068027026400091cf0032419400d8f5b001e3b3c0028fa900263df44bd8f9509ae13649fb905a8133006483280051f5202648308569016902660078ecf0132135c00c906500363d6c26c905b27ee414c000882b01a62ddca39842b0736133412e40b5801e3b3c00c906500363d6c0e181b91efa00147d4859510a502c622893aa813302643e28863003241940028fa900363d6c09a80131efa3e54830822320a60fcc2b2850680270064009409980363d6c00280b11f51000600d8f5b000a3ea43de8001013202c644985b90bb63c4a04cc01b1eb6000400c9065001e3b3c26c905b08e64eaa000c001000a0262000c0051f523a1406387bd0fa2006c7ad8135001e3b3c00081cd0372070c7be904b1cd2015404682d706c6220c05a4019800a3ea400c80b1203902d668c80b90f9502c6002800f1d9e00040fa815901331a0400781c31d9d006600d8f5b001e3b3c00080b120c207d40a981591e2640d404c80190881026600d8f5b1e2603ac81a80051f521ef43dd87b10f9e4f4c81f80b5018e3a1411181871efa397404c40b580363d6c00293231f5102c600d8f5b000a3ea40678135008e003c76780010372070c4118f7d20964c8c1c493ff0faa40d416b82e30e3e401c833821b128902a63fc85b880371d24007c00f1efa06ec0078f7d128e006c0078f7d000a3ea409a86811cd205640c388ab1d0a418403ed48f02c6402200dc00f1efa004e002801a801f01f436d815f1eb603bc0028fa9026a056c0588117001e023c06080450002034c05487cb0f9a1f243df87ab0fa216e402a80b5039a135c16b80f7206a054416182c11fd200dc009900726020884107837f242e145207bc45105ae135c002800106160b7c5b39007059245047f4802f060e0f9c1e68210815301f4151800502be3d6c0778fa9026a02c41b08117011e03040228b9502ba145c19380f7039a02a494c928b28ae135c37684bf0f520b5c14687df06fe1d9c0c0903516ce0e3c18882c904323fa20c0c6db1bea1124151800105860adc7f481c5076d02a60028fa902be3d6c09a80c101ee073400780ef011e05741298327172a145c03e86db054602c41b081171bea114432c8181206a0b0c15b82c11fd240fc19581b705ae0dfc3b3855b08920edc0ed85b90dda20144fe8751015213fc38f906483b700043e187e3038b49e480383a7044106de1618fe9056e1b6c1518f5b02b600147d4800100aa1f0c3de87e3239e49e49e190071d0a0bb460d91410442156c01583a722210606007865900fa0a8c0af8f5b01de00140588361022e3ea4185838f16ce0b246fd92fb04a60b7c5d091ac81ef003c0af8f5b01de023c0ae825300fa00147d4813501620d8408b80c1008a1f3c3ea91df0f7602d42dc80550cb20a340db86ed0cb240d440282c3002600dc7f4407d801e060432c80d3000a3ea4058815f1eb601f407b80ef026a0d8408b808f018200049069035038a2e540ae8b67036e1ef43dd91cf0f9e07340c78cb11d0907160028fa9026a00043e587cd0f921efc3e885b9010607348039141229600ac7f4951b060e13fc83241b780aa0a34041838f22ae3444aff418181a600147d480b102be3d6c03e80f701de04d41b08117001e023c060804525324a2ca2b8e57097e1ea43d391df0dda1efc3e487cf02ba073410a8f3d051a40d4041838f0622401c10c914b1fd103de09a80c105ae0df402a94570f7a114410f407d800a057c7ad80ef1f5204d40588361022e003c04780c109ae156c2dc943d253258043de87c902ba0c9c1bf818101ee106432c80051f5237d40e281b70a8e01f20e2c841108e43a41ed852718a62f3a0c0c00502be3d6c7d484d70b7203043dd87cf022e546c0c041b7a0ca1e942b495ea82bf0704058c117001e056c05880051bea412c0e28269200e1a0443b80f1036d045e007808f1e2603b408b8f5b02be1ebc3e3815d038255220afc0051f523c4c09d95550546045c7ad800f03820014000904b0d0209a40a5900705e60c9208bcf1301da00147d4813b006a056c007808f018201140588def022e07141b0815f0f9e1f443ea91df0f761f1c3d880b50b7201540ae86590dda25ac146801304a627d4402415f9e2603b40028fa90276023c06081cd0172)) (q (ReplayFast.packedGroup 6 0x2652127c297127d093612695d902d605a40ad824f0a56291a127c1cb0a5626c2126ca5f2bb2056c0b481cb1369092e2ab818702521cfc74b4219a45a014c026855f2b9e1894afe41878432092c488812912021dac126806d00a60144010804d009e01c436b824f123a247c12a95432b92061ca9881fb050606bc0c78f891b461c745d24255849e01b4028801d009a01c43248285015e3e2476590031d060954afc889521b657348d387f104d225248bf893884ab1144956424f91da093c48f825511d2192c1b39191118e21d47c495f884ab09541a38553139a149c4ea425591c623d429488fc849f1b5c32095432b9225641a588e3123e236c145827311ad09363b5848311da04a4126806d00e20a0c7c48559035e55946d1424d890e120c47686d7030e27a42ac8346830f0134029891d2b9254c40c681872bb1092e10c812914f6296412586f70ec629c42ab8a45049a15742ad8a031462210c27e8a20849b014c0268483090e280c23a89e6849704a43bc421982521dcc3b7821594422a04029881114e2296410a8a310a4e154c5224215a34e231442a84fd17b6280c8d08e7e82530864107856f0eea1ddc0948a7b042a150c520412982522462111c2e9032904a631691a7118e21d432781291f1219aa094c1290a9a23b2094c12911ee14f4110c8f30a5e23f2094c5cf0b9a469c461878525be231c42283d108b60884abc91a7118e453c8aa83d1118a23cc09488de84430084038896f12b61b6431f950c841f1dc410742198eee08643b887750442088c4fd8a710a7e1e5a111c05300a21bc42e585c90cc617344ff8a0312620db4a5391670fe108860298051140a29dc10fc6632485086610f877514e2086450c421f8ade1bdc02980510eea1ddc37885c90b9a177c38d820f043e088446b836d2322231c43a94a71221088653d8a69133e0dac4a5862b0dce09d4744421f80a601440278b2d060a0d84362828f052e464427c88c7118621d48748785043e26fc4a58c5312f1087e10f8a2f137a13744ba421fa94e4b7c49142198a5e150c51e42158a5e2872108c81114e1083eab78a2484170c6c13f41f580a6014432d94e483db192cafd41db832e57bc0cd41c584fa544400041b78db60a541db41859e82314a0c0c6d52af9058e60788c482bf25e41a7895682bb16841db40f78c6e287a069c817118e181205cc275016b09f400040a78b46266435640a581e204bca6e84e28137026c0278ea900a23b0c05282e303e902960528edb009e3aa40c58ea100e64b1c2688eeb0ae2140a04dc0a51db6026c7698eb701ee029c67c8ea0814f013c75480eb006a04d405382d7258e555c08c82a301721f02053c03501363b4c0298ee500a23b0c0278ea900de01c419282a3021249ac3da84d91e2e3bac38f8eec814b034c1a780b5014e3adc05281891d4205fc0298ee5009e3aa4037806d00e201cc16288e3085647f4486827b1dc600047c48f331aae244208bd1ed0001034e05a86df123102d60538eb7014a062475080511d86013c754802100e234340b140a5816a577c73280a71d6e02d40698ee3086e05f47568e9101363b4c0288ec305460b0c0528eba81a7029c75b80b502fa3ab47488e6501363b4c0288ec3004601cc06982a305863aec1e0842b0149034eaef80b59cca0d2c04d8ed300a63b940288ec3009e3aa403780211d42343475d80b501a6250ca6591031dda16c4472954712e60d4c53840d3804601cc1e28ea1009e3aa415181090f6a22140288ec31a1a3aec09980a71d6e014c772807101f616442d18eed045a16c41f78d490baa00043329628816b39940538eb7016a0a8c06940b5809e3aa40288ec31a1a3aec05a894281a7014c7728ee307d2013c75481331cca04243d787b50f7220d43cf88630996034c77584d909a61412069c0531dca0e741f4804f1d5204cc075809b1da60144761857b01a64b9c215942308a20f4ca0681171dd9034e0298ee507d2026c76980511d86034cab28eed09ae16c417840b5809e3aa401080710b2202d40b140a7804201c4053816300a23b0c053804f1d5234340c040a780a63b940278ea900de01b40388073014e3a840ae8fb5217e3ccc162842b121a3b8a0aec2a3009e3aa40538ea102121ed44178035026a026c76980531dca014476180231e2e3bb40ae8ebb259a3b8c0af859101a623720afc02100e207f20aec2a3009e3aa40538ea102121ed43f0805124f23b0a053c2a3009e3aa409a809b1da6014c77280511d86008c03982c31d7603dc0ae8e6524f227f43ef83e90f3a3b8ca3080a682bb03dc0288ec301363b4c1618ebb044e00dc151804f1d5204d40298ee5004603ec08e8ee928d63b8c1f489fc823b0fac78340f7819a294400040b9809e3aa4099809b1da6014c77280511d86008478b8eed01721c7c1138eeb1d76134c0ed40b980a23b0c0298ee5009e3aa40998f171dda026c76980fb233a0fb405c409b80a2013c7548951013606dc07b815d1d4103de0e28e650066026c0298ee5004601cc08e8eb703da03dc1f783e91dda3b8c1e092cd289e10ac75d8591007a057a07bc09b00a2013c7618ea9026e03dc077838f1d5a061476d411d8136014402789511d5204dc0c5817d1db63ab474880ef023a1ef43e4896503eb06bc76f41c58312063c0e28eb683e70e3400041dba996) (q (ReplayFast.packedGroup 6 0x3e30d861900ee1d54001805300a2013400780090cb619e41bf90a7204242bc3a385b11291003e03b87550ef2003a108c021041e01dc471821f0dce0a3410882231295084612992a3069e084210fc99f132a249c2958925132218b431a899d0b1a261210cc05300a2490a108cb4900a601444df894b133e0a3437391852546231c46287f51006084492180188423195c135838d05c90086107801d0042096a107c15f23fa3a5c036861d06ae01dc3aa800300a601440398555095e4c3c87891930d6e172c28589010a6a24d44c58a1913da288c50441cb841e000a0afc15f0422238a0afc1cb02be000c036807312b2589432084b68423086403b836702be056c001806d00a6014403982111036232c12584b52302087c485424bac4a072a10cc15f0006072c107c6df2a864b743428d6e8397057c48089190a5605ac47e415f82b601dc2a6816b02d215240af820f04960d9c0e58a450432280a125c9b10eae26a20afc54902d205ac2a680030ae6056c03b86df11ee057c47e8603042226a410cc86524e5084693088da841f26bc0e58a30841b58946b741f58e6e0074010864104b60f620afc75506da097203bc077041e01dc0af81f50ee6245454041f58006057c52f806d003a008403984b7096a106c23581f515021cdc32083d912b2096a0fac90f02bf01dc3b8876f00da000c039855d096901de03b854f123d003e00789108253057c094834d137d061e80d82df20e504a61a9815e81371bd40c34077923e157403b800300da01cc25a809114061bdc538805300a2569c2ad8a3107a200648124091800601b40399625096901de2ad86f700ee294c0018477145215744fb809109f6210c04d409180ee28a437b8a530aba27dc1e880030dd211dc04885cd0566106404dc5571469024602990c90e72007c57e86ef0e5235a426882c71e6d01de39f8557126d000e0948003008724440368071050a003a00cc94b14e208344cf400f9f120002001c129001e0934001841300a601341258a0506da24c2001c24d001e1994094805300460134039809b2152429c1f580031e620244215842f07824292001c0190546003c09490a900a6429c1f5804d013603140278f6f0006093433281090f6a213c2488537091d006600781292152014c853804d013603140289021009e3dbc001824d0cca010c01080712bbe3cc401a813300321a0c11381fb1ff1006602990a707d6013404d80c50cca01dc00c884d0a6e124200cc04f1ede04cc01a8051204200642f490ae8123031424788491096477c8e7928b291a3e140c18e9280ef250c7fc80512042089c01b8053214e013404d804f1ede010c03b95df1e6101de06281330d7e14dc3414003849a003c332812900de014c0288043003e008c026804f00e6026c00186392b8e104c902811512860f1478180771ede42a481090a71e623fe485280c507d603ac09981dd044e0e743c980690f1a1a0c3bf883f085a0ebc218809107aa438453640778006104c133836d126209742a685590431000e03b8a03009a014c766809b2152031402990a700a240840278f6f129608444cf81f5165a29c410480030e3e42b2108c0512042014c106821084cf253c1b48365134656cc4e1407792960da41b68077150109360298129001e013404d820b049a09fc171826904ce252c493878b2b4e097213fc04d0136014c027827e84cf003c094826684ff3dcc7b8426788260934026809b00a6082c134822303a657640b4825d929e0d9c4954223928214d449a420ba1521154853418780a2013c1054077ab4e267a007c129030e003c03b865d00da01c4111863b04f61a52111c129030e003c03b865d0a8223a4037806d00e601c41628023078604a47084077ac4a2a02007c053102201dc1b08129001e19742ad85570a9e569c1bd85410446261c4d48931235e27e2111c24d04462b34b1b898084470d3c12e85810c621d6411188b913221ccc493425d80de01b40388073149a14ac51b4223851a0d3c31887590d9646bc90c88b7116224e449e917b1291003e03b8187140a04a4126804d00a606bc7e790bf0376204453b88d30136010c027894f1c660824133820d06ee270c1a782231ee243147c3813500aa4ffc00787c08447014c4088a770ca2013404d805108aa115c1118a01125e4342126c04d0136014c028902508aa40a203bc187009a014cafe84232342157403b422388aa16c48144215a7fa4ae44f541878eaa04a40c39201007e085401f8222830f04a40c3804d00a6092e32f8a511b01061e0c3962513ce04a40118073125a0f0470841878252088c2a4802300e60f04029881106c209744628855118e453c02881870b9a24b47088ad913be271c4e6872b099a2f6a0c3c1870a7228644f68d1f1411061e56c89df114a271a094c129030e1cfc12587790446093212ed1a7232227ea111c73f1d2e154c0d782230e2a276412ac53915f9088e0b5873b00de01b4010802300e618ec20f963b088a1abc35b85150ed20f14a4587270b4e088a126c129030e1cfc1258779049a3a5c48a81a300a6204439785550aa6095438a8a5313b228a44fb85830c9e469c31a841507a2231c461888f0b6e211422f8267128109560e3806f00da01cc31d841f2c763b1c22286af0d8a1adc50a8515031a1da41a18727237a0c2c4b3898b0a6a) (ReplayFast.packedGroup 6 0x1c7c70f41a180ba350c01a814d05ae015c2c385830342370c02482130fca1f3c0d28d91025a0bd469080c10f020f9c28a856100ae2f5a17ac1a500ba06c40ca41a585ae161c2c181a11b86084c3f3804900ba350c01a8585033a35ec07682f50efd068617982fb1bee382c0d08d91033a35ec0a685850b060e1c6ee80e1047a201c12681a51c26385c3878d20878b13ac709804b00ae01941f7946c83430bec70582f3071237da0aec0cf019a385c6ee823d049904c6675822b047208c46e18e1f1b560be417e815c814b4b2c6bd40658b0a160c26b84eb1c260fbc1eb405d80ba06a46c840638712382a02ec0591bee0e240e08e0a80b30bbc179929b2285015e2c3858300c6015c6c8813b028204d46a18df71ac6016416b82f32286370c95d81a080b3015c6c881351ac604ec6a181411bee050c70d813119d6029202bc057033a358c099817d1a85015e02b8df7026e06a46b140579af601746a181331ac604fc70d80ed00b2015c2c3858500ca22043bd82f5811e05160d28d2080cb1c7c70f806500c6028e2c185810bad01760a2805d00b2015c0988ceb0b0e16140c48cff011a0bd41e28d63027203bc70d877b0f32509c0518e0f086a22342bd8e16878b062467f81a7034a382c69091c51f1e377217ac18919fe02340a2805d00b2015c03185870b0a04440d087db0fbe1dec3ce80ef081a3ad46b141a18b0e16041e2414580ba018c2c3858305ae068470d813f027205146a18d631bee05f407882f305ea35ec6e182130fce473c20643c585460b0c1e2440d99d6062467f808d0146509c21584351c1e385c74a82c6834306a46b181371bee04cc6a182d700b2015c2c385850342370c11f821102fa0624203840b1af633fc7078e1701de0234abd9440834304cc6a1805900ae018c2c385850b06084c3f387e90f520684690819f1af603bc3bf83e1811a0f6e0c48cfe834304cc6a181a107a7023c1e8c17d1af50f160f88daa8343017402c80570b0e1614a0b877f1c1603bc0d08d7a877b14d456b43af819e113a1d4c4d125ad05de264801e82e705cc0bb43a786b62c1c2978b3b29de149c593437d8ef207121adcb070a5a2b9a158c2b10f162c0a188c5292a862b5a158c66505621dac18842b1960e0ac41be88c706b6192443a86d70cea57e4ae48ad686fb1fc4ad987528563278457e42878562021414343638976160c3748c5886870d1c62f42ed85da02ca19eccb32bf10cbe2948ad68657112408a43298cca0c4633a80b485ff204437885e10db632b439184e525de43f4191880685d317c40fc92d085cf159cac942e59aae0ab48c4411f826a475408f42d98d22100c38685bd09e247a216ac3f707f6430a164c14d04990b16145834d04e506de22484c48007000c0db42bf800622ea159c0030b1105de0018176802b000c00a42b180063ca2156c0031bbd0a9600185e48533000c71f429580063ac2146c0032bb90a1e001868a84ff000c45f4079800601e2135c003094d099e001841c84bb000ca844075800601d20eac00303a9096e001891a849f000c468424d8006285a125c0032815088e00189a480d7000c03542218006311a10fc00319ed08660018b288423000c678420f80061692106c003196d07d6001829883df000c65141dd800632620e5c0030dc105d60018c5c82bf000c6174129800652e204dc0031799024600185208113000c5db4077800605d2039c003170d01c60018a7880df000c8cf406d8006299a029c00312a9014600189aa809f000c531404d80062242021c003115100c60018a608047000c5244021800644a200fc003006100760018088803318ec2c683a907b1003e85d8fc68007000c007854304422462001c003001e15d42b980190946010a00cc15f000601bc00f801d0dbe045444e8192801f006446f802100ee00643aa800f064e0dfa007c8f3003e01bc00781cb022a057c036801d004601344ab402380de003c0e5801f022a057c036801d004601361ad81991b7a02ba011c30d0042057c007801900e201bc0e58325003e0454001802300e61db478c83c1087e06bc0c9402182be003c00c802100e201bc0e58325003e0454028804f21ee01340298957135a1db4186907709a23af2029c00f02be006401088f300ee072c48088db0a4e0d34353809111fa154447b404d8032237a010c07706c20dac1b390f71301006600795b300060244231846b03ea0832007c003001e008400c809b14e201dc3718979129649a446190e918a626fc37a820e8033000c026802100ee267c1b5800f12f229c48c088c510060064aae4021801e008403b800f02520844001804d08ee1b3c1a981dd1336193c371805303de261c2958699132217f42a9869f131907be00184970a6e2612029c0770eaa1de4021404d80da014c0398811009a08620eec0770dce0dac2fc886f061a0a241a986cf118a230c3ff88030f0a4a7415882e71c1214d43ac822f03ba07ba108c05312d22654367835306d6578452b881114a6250451c8bb319f904a637a8129134e083e1bb824e8253000c04d800f00ee00840948a5309ba14ac5168553147904a603b800f00420a2c367832702521b8ca73409b80da014c028807329ca2044026c663096900864b4853512c5003e04d820f001e2d2403b400f8042083c001806d00e20844007867d0509))))) (q (q (q (ReplayFast.packedGroup 6 0x1b22092c0c70247060c67f410380923644415885b00ae13342b28cbc809320a401c804881db20cc41880451ac6011c02b85830b021004403822500d203140688d211bba3bfc6b38e1e814b01146b1858307e60fc41fa83e91c36385c70f8e1302ae038c4dc82ad285e01be6e18df7084236aa02ec0451ac6011c2c38585031205f467f8d7b011a03bc3bd4049808a358c02385870b0a068c0d68d7b1a4203bc03740458352017470780390b0e16146c880491a8606fc0e081b51a42382c6bd80450182023c07696130efe1e9c1b293f08093364402e8e0f009233ac2c180f11ce6135c27481bf038206d475a84ef09e6386c6908e0b1af6384c1f980c1011e0bc441387a91a2a505c6ee8dc322860b1c42f405d80ba37740d481c1014a3642020c5850b060fb402040f9873e119c21e94550b7a07941d283d8814b0e2c705406f811e1dea032c7b1250101762c3858300ba101407281231bee01bc6c8814917ba01cc8b982251c3e370c0328e1b026222043f2821305b6069c7054065829201246758065025e15e4711406f80ba048c6fb8049014a39cc6a181031c360b2407c8225048635ec0378daa8207017402480a51ce6350c02b856509a2040c215843f19fe031c505410380ba048c6fb8049014a39cc6a1856509a20394711868d120611440a2886b0262387c0818124828b01247398d4300ae1f5c3db8bd7250234840d88d7a8207350c6fb85870b02040c95e8daa824b015c2c285830a1221648f188350fa60f545eb8e130a323482052c05d024637dc0328e1b0aca0292032c14d059201cc11282431c3e01946d5412384920be2052c05d09ae029408283fb1c3e0494039410580ae141a081c5a31fe1029602e886110d604c496c8e1e80c70fec170813080bb06a4052805d09ae364470b8e1b0ad20fdc0678e1b0206364202ec0631a4201140248e731a8600d40d48d911c2e029470d856907ee033c02e8df700ae4bf402b94c90ebe387c118822b1b5603f66798dc280c706a46c8805d1bee06f403140a58352364402e8df71c2e0124675814d080e029470f84e901fa04ba052c14d019e012402b85870b0a08e41fc80a51b56090c00e8be901ba348467f80450066167404583c50ef603a409740a58472012401b83c501f239cc6bd8d4300df17641544065806e160c2c08065078a359c41e405d9c2e16142c1814b04920174127803b07fa387c2038e1300de36440ce8d7b0e1e0512037c24900760f9c02485870b0a160c2c0806f1a8639cc26b914307ae0a8c16188371b561f7411981f080df386c70b8569019e012c124803b07ce015c2c28583006a01bc67f81bf1a4211541ea8f99106a19943c0823329c236aa037c1051c36385c2b481c7013e01bc5498d2080df11540f3405d9c2e015c07080d701ba36446908cff00de386c1fb805d02dd01be0a5804919d616142c181b509d235ec097870f005a384ca1b801b260d017603380dd19fe035c690808b01c2364405e814b1c2e01242b4805d1a86471415181b526b235ea02ec04919d616142c18e7309ae450c36d82b709ee384c1eb87ad2825012602b81a11c36048c6e182f502960bbc70580a51c1e0124112822d0452387c6ee806f00e6038406b80dd1c2e36446908cff0ad209a4694404980ba350c01a80a51c1e0bd40918dc30092068470d82d700ae161c2c182130fda089c12282411bba0be470b83f703be1e3a17cc40501ca00ea120c2f5044e091416b85870b06048c6e182130fca01746a18035014a383c1778e0b0092068470d805729b6385c2028bdd07163642113c2d70b0e160c0918dc304261f9c3ee8581073236aa10bc7dd239e1604a5a944919fe10ac478412d8bae387a052c2f50246370c0528d4301e2090411392f91b5502960d08e1b07e60bd41778e0b0246370c16b80570b0e160c269812d106220cc3f687b9042e09a469081b101490bd60918dc30342386c16b85870b0637dc11582130fce20ac17a8d4305f2383c1f9812c85f337dc0918dc304560b5c2c3858304261f9c3ee82f51a860aa46d592550342386c3f7888902622cbc70f42a98b0e160415481f085eb068470d8df705ae161c2c181231b8608ac10987ef111204c470f8ceb0482383c8a182d981661bd4053424185ae161c2c181231b86084c3f3882b0342386c2c28581028f0fcc26683b48263160c2c0823907f6175a091c2f31bee0be40d08e1b05ae015c2c185810246387c11c83fb0bae222440783170546450c6a182a9114e36aa096c5850b02134c1da4123825a04c41798df705fa0be416b805719d6161c2c08123076e191c2d091431b56350c15481f10fba202c18b412385fa0be467586af0246051c7098403132d048e0918e1703bf033c06281451b21048e05e81231371051e0d08e1b07da012c09882f31bee015c2c38581028e383c67980b31b56450c01b8d430f1a0aa48ba41478342386c1f6804b05ae015c2c2858100724fcc034880d10660ed42698317115a350a098c2f31bee08c46d5813119d608d46ee8cf31c1e1abc02f82fd05f2068470d872505b2384c0ef8241114e07f40a385ef0b0a16040398eff003a385c69080e101ba11546c88cff0ad210cc68d41a180ba068417a8dc305e637dc92a8131047208c43578e1f1b5644ec0ef8cf30b3e3a94a5942f5834208ac11681a59bee) (ReplayFast.packedGroup 6 0x219c709405580aa010202ec05d008200840228d63008e015c03187e500d23774064878f10d601bc02a8e1e80df017405140698082054c0248e0f00b610140228d630b060054072824d22e6090c037406380ba010401080451ac6011c02b85830b0222043c080c7019236446ee8223025901760248e0f0082054c02d8225049a377411a8237045e37dc70f8dab0b462352020ce1b00ba010467f405d80fa016c0248e0f008a358ca5a81890306384c6c88d7b07da02a4034404180b60124707809f008236ac02e82450149017604f80411b56029c0248e0f008a358c67585870b0637dc058805d1c3e4b342d1802f07460e7c15e81ff0d56384c1db82d907da01a42dd883d1b861fb443f405d80fa008402b806302621594440805d1b2102c601080491c1e01146b180470b0e161401680e901e64b346bd8e1f011a1e0c09840a780b601247078225014a37dc11c822b01fa387a052c15125f203cca25819680830124707805b080a010411782311bba37dc072828c808301042b28d9102fa02946bd404180fa015c0208e1f07f6018c6fb946f00420124707805b080a01146b1804700ae46746a480bd051a3772020c02100b6012470780451ac6011c2c385850b06029c6fb80411b22038c0a7817d081235ec6e180ef011a5544210404180fa008402d80491c1e01146b1804700ae33ac0638041023e384c16b82df01f2370a053c07d00420124707805b080a01146b1804700ae0544156822100e6364405e8ddd0082073470982170fa1029603e8021008a358c02385870b0a03bc046954c80fb135c02d80491c1e01146b184d91342384a010c0491c1e016c01a8d43006633fc03e80df087e160c4838405141a0f240108f0e80fb037c2028153141a007202dc0491c1e015c67585830b02385c0528e1b01aa364403e8035006e016c4838d431b561bc480487d310723fac70f8713014e16ca03ec07d037202c203ec0b11c2e01146b18d2100fa350c0758147011633fc0228d6301d603546c88d211c2e0124707805719d640243e787d1106a1eec3d893970212135c15181050206384a082c3eb0295040e8fc88af28924d2c86f92b308e218bc221917d087501f606a8d911c2e015c0c1807d19fd02c670b80451ac635ec07780b11a42023c0a340b181aa36440228d631af6385c06780491c1e04140468cff0ace50f426b81031c2e03546c8805720121f3c41a85850b060fac05883d4820b01146b180ef008e161c2c2877f0fa203546c88e1700ae402206ac0491c1e029470d84071c2e01146b1804700ae161c2c28157020a35ec077812319fe00cc065808d0efe1dec3cc812f1a42035400e82250f1a0faca1f94b71c2504be0228d6301de051a091c0491c1e029470d8407049650440248e0f014a386c2038105088615c44af930f12764c32082c0491c1e029470d8407020a135c7a94105808a358c0be8d4301d600d402385870b0a224c3de877f02fe33fc045819f1a4102960528d911c2e04146a180451ac6048c07783d08247385c0528d91020a350c0978d21024605240be83e11af505260228d63008e161c2c2807b0f7a05243bf412f9c2e02946c881051a8604bc0a3814980660f6a0a3c0c50092383c0228d63008e015c2c385850efe04943de845108aa046c70984d723f104be08283d31a8504160248e0f008a358c023803501d6041426b84d90246384c69091f9018a1144092808b011e33fc0bf8d7a824b161c2c29482820b01146b183f711261f1443185630209029670b80cf0ad202946a184d1008a50c46b141238092383c0228d6309ae1364081d3f71c25029670b8569019e0fdc0248e0f008a358c02b81cd0f9e20d40348e13289210ac396845123f2135ca1e8611024635ea034c5850b0613641eb404980d2386c2c085850092051a041d2cf0ff204ba034c0490b0a16040348d4328b6020c70b840b020636440ab80e3003a08940348d4307ea0fa40528e1f1c261f9c156942f0fba37dc1548daa8207040c6fb871d1c45020e0348d43009216142c084d5229101a602480390b0a160402a8e1f07ea0ecc0418d91024a37dc03480451ac6011c02b85830b0200546ee8237019a506a092c0831b22040e2c285810092015470f83f5076610ac1c98ddd085e385c15d8e2281db1bcc28a40838b02161402480551c3e0fd41d98189086e33fa034c42f1c2d015638c8e22809320c441488330fda477c3dc804907ce019c1f983f107ea0fa470d8e171c3e384c02a8ddd00d2350c04180d901be348467f929f2872098c2288dc3299a00bc77740698f7601a2041c0451ac6161c2c1815304422c546fb887f1b8501a60228d6327a20424186871f1bed015602483f51c3e0fc470b83f31c3620cc3dc80451ac6015c03981531266350a024c0491b2220a43dd80451ac6040c70d81491a86054c02a80cd019e05740928ddd1c2e370c6bd8015010637da02ac0391066040c70d80451ac6011c02b806900aa05146ee4055808a358c0238057106600e403482250206386c0a48d4302a601246c888290f7620ac1268e1701da34845f4840f1c3e20241198dc31b5606e48a58d7b05ae0152076c1031c3605246a18153105a1e7441488350072052c70980ed01ba30ec67f414b8b0a160c22a83d4829320cc3dc80451ac6015c4994145846a08dc0d2412f89b2)) (q (ReplayFast.packedGroup 6 0x101c0be814f111a03b43a784e1014e0e84b4440a78312101ca9492ff17061b640b3948b0b6604a4136800280fb00dc747909f09ae001402d80591ed603bc046807b0f821eac002814f035a06bc76d908f017e4a7ca0b8265203640fc070823d22160ff420290972826426a032c17d0009016e0be8f82806f0624002402d87e60fa484f84e5212d00964d09092800b01647b58fc1026a009484f802d1f0600142b080a9287a073426b84d90fa6425c8f1857f13422fd484940059f8200940168f8300b23dac84f81350aca2bf42669093006e00142dc4037a13e01647b584d709b202c484b402d804a427c7e0802d0aca060c3a78e8f018e01647b58135039a05ac0dc87d10f36019476d402d9f8202a42b08025213e01647b5813503723b6c0e687d10fa6473c8f181831d1e523421584372126512469d9096804b00948498407006e15b484d8fc102a6029c7c1819700fa00b438f871300ea2d9a016cfc102a600dc2b6909b004a424c03e80a90ac201647b5943d09ae04d40e687d5008e38a485083f904363fd407c8b831da200b402d811480fb01647b58135008e1c1c378870b2142075c03e83ae80b71b6c02c8f6b1c52187c35692b31fea425c1f5805a804b3f0401b80a90ac201647b5802509ae50f47c180a78306029a012c0370ada426c21783f11f8202a42b0815300b23dac09a80a703063e0c9ff81cd0e5a3ec43e887d5044a20ac42780fd004a425c1ce845507663b6c2e980d6814f00dc2b6909b1f8202a42b08e8f032e01647b58135039a1f448e7948f00d706e476d403782a601647b58fc1026a011c714806b2136033c01b86af0d6e138428a8d2b07ce10042079093212e42843918039073a10bc07c8ff50466481ca7f40379c5200dc83985470e160b1a01bc06b213600dc0a980591ed63f0409a8047014e14546958401081e424c84b90a1007208e402a40a79f8201ac84d80cf006e01647b584d7287a3e0c0c18e8f086a040a035c03702a601647b58fc11c52102c28a80ed09ae138405b806b2a3603cc7c1943d0ab2029a035c15300d500de0a98fc11c52159c84d840b0a2a03b42708037016f151c163403782a63f042b3909b081603b428a84e1012641cc0828ff5006e08c405b81db00d71b6c0358b66816f054c205851509ca425c26b80591ed63f0409a818301be3e0c2dc87c10ab202dcb0592f304ce4282082ce290d5a546c2d9802b0db253cc5b3410380b23dac09a81cd287a18447c181831d1d03f602c8f6b008e38a407890a10472086c8398ff501f3151c97c40f185ae01647b5871f222e061a074c4d52125035e863840f214102a606780a9213503562688f2a816347e445790df25664d3c3174093818e024c74740a9818e03040538e8f1db6125464840a7818e030474793ab1db502960c48e8e80b306a402c40658856530a02ccfc100b201942b2909e80cb02c40da819480b302a47e080a701aa425c05281b503823e0c8478065037e3b6c06b813b1e56016473940d7839a239c3e7826923be406c94582f308a2595a06ac0d520e601940da8f8301623cac7e0813b029a029c9ac81cd06f21f3c3e991df1b9a5064850909b081e091ca40801d07263b6c06b903e81ab01940da8f8301623cac7e0813b006a053405480a7039a1f3c3ea91df28321c7c84d90a1290225fc78b82371db6089480d903f17d20bcca6b40b1815238a407881c11ce606fc84782d71db625dc7fd91430a1e406c15182c3212609a438f8ff52142164c10a406581523f0484f814300ca070473981b5037e423c7c18edb11ce09a480d82f312ed019684f8fc10286029c79581b51f06073403287d080fb41cc118807d1fe902a60548f2b09d2427c279909707da3f0426b80a723b502a627a84ef1c5203c416380a4814f03040df8eda814b070477a40a3870e0002049c0c11db6024c0678ccf2135027e7e09073028200d43c687b10f021eec0a68f6b01d6042404ccf6b1f8241cc0a0830d023101f6839822b0472406c67990a080df04dc0238231006e05f40c48f831d1e01a43c691cf278501a605f8063835a3b6a02ec5390a662c9202dc037080e3d4c7e0805b1c52011c09a806300ba426c69581530ac201a47c180f30a1e41cc118946680d304d4023803712fa519c7478225045e007406e903e80bb018c84d84071ea63f0409a8047006e016c02e871f214208cc1d7405d9e5607ac02e406383d6101c7a98fc100b615b46958fcb1e5601768398379060e341a02dc0cf018e030484d8e8f1db610fc0e440578356067c8478f8305c625743f588e080ab033c1f58f1c809f013c57d85391985013e296853119350126121804e808b102c2bd895e808310fc20280df0132183c9b74021808a358c0208d4301d6008470d807d00f61ef40228d630082350c3d880210752386a010c041004201540cd4021804206b469040218b0a161c0228d630082350c0758021008e015467f808b0efe1ef43d3877b0092384c02d805700ba224c9e8929f079a0b5c23e82071b86452c6d581450462377400a8df680bb01146b180411a8603ac010804700aa017467f40498092383c1cf942100b5017605f808b024901560248e0f00b651ac014805b0092524c70740418092383c02d84050082054c02a8cff087e037ca08801c80ab01740248e0f0082016c02a8e1f07de) (q (ReplayFast.packedGroup 6 0x178425885430a9e013c5b3868100ce0d2c1b0852f2b0e31345fd8c4e80f71ddc2bf807b00fb1ca42f985f503a901ee3bb857f02aa01ce0398633043d01ce3bb82d30afd017e3bb85e900be1ca4039857f229a58aa039c03f0a9217a43bb805f0e5201cc29c8ad909761b34297872f18ae1e44a248811041e12ac254827f0a862fbc5b28c4f09da1c045dc40738a92589417b820f007e1e44a2488110eee017c62b80670a86013a033c06715b1017e2a1805e80df082c76f405f8bd21ddc01e856d2c561444121803f00be1be43c894491022083c17b96250a9201ae0278ad900d2019e0338c3680d314bc56d406798d22fc45b48a2318c9013e2968539009e32946648b8d18e2288c600406584fa045a031c35f16860012030c6b11db9017e0fd8c15005e0f043c8405b8db60a1a02cc7351df5015e060943080930c9c60640398cf21882008c37b002100de018889a805b0fb416a40259bb23b1a010c73106e9004e31d84448023068c925400d83260b040cb4005801a00140498fc0800b018c008909f00b23dac01084d9212e135c006806100be00147958133018a030c84d903f0aea26842328fa1252e424c4b086650b5e24cc9a190a0801b00440098f5d0026004484f8bc7002615840068025005a425c1ff8011213e01647b580051e5603ac09980471c52038c7d084af0856008426b84ff23f20f7494b846f21260e6c32d888b1cf20ec400e883302aa1ee4839810d04720a8c1bc86c1214100b6008909f00b23dac26c802180420096008909f000a0352006c0251db6004484f80591ed600147958451005a119484b84d9001900b60098011213e001479580591ed613fc28092c0804b004c0d6801117cd004e008909f000a3cac00984d1004301647b5800525823caa009c011213e01647b580051e5603ac099804709ae136484b801302161ed4010940f27e6009484d402180b23dac0028f2b01d604cc009810b0f72218c008909f00ce1422009c011213e01647b584d9212e135c00280b12b71004602c8f6b000a3cac07581331c4e0084005856100223f040548013226e07343e787d10f761ec444993d1021212ec36a8289061e1e5483987fb0e3e0abc11990a08027002c0088fc10152158402c8f6b000a3cac0998035008e519c009856d2135004e00580111f8202a42b080591ed60014795813307d60fe484b90a1039a1f3c3dd889327a2135c078401183a6002e008800b213601647b580051e5603ac0998013005a067c0bf8edb021e3a3a016c00b21363f04067801100b23dac0028f2b01d600b2009c0110016426c02c8f6b000a3cac07580131f82033c016c567226d004e008800b21363e0c02c8f6b000a3cac075813302164b1c3d791df0f8e06b40d78edb211e023c009836f1a31004e06293f0802300147958011080e03a2008c00b213601647b580051e5603ac099801112be135c08d87c1005a004c935402d80b23dac0028f2b026600d4023804d0e3e000485080d107f234ca009c2a300b23dac0028f2b026600d4023907306f2012400080d1046a4674a4383f921262cbc85040118016426c02c8f6b000a3cac07581331f8240243e787d10f761ec4449810909ae3f2c04c400b801600140ca8011035e423a008c40b01c6055c00e80591ed600147958133002600540298a3b04fe2394000901b1fea004402b8eda802701647b580051e5641cc82083790486028a005c02d02fe3a3c3a7801309ae01647b580051e5603ac099800b0856046c3de91cf291a067c76d400b8016508a016c01309ae001479580591ed64b0401680371d1e10fc0744037885601647b580051e5603ac099811b0f7a473ca46806a805b004c26b80591ed6001479580eb0266046c3de91cf1f821d3c205802d1d1e031c65f806a805b002c9b240138346102c28a8fcb0026428496c8b66802741cc7e08093000a3cac02c8f6b008e08e4009809f21260fbc0344013a0e6001479580591ed6011c1fa8239013d0016002805b00b23dac0778037002600e484940138026426c016800500b23dac032909f259e01a64d0909680cb15ec6954039800a00dc02c8f6b01de004c84d802d0072004c84d800503123a3c21b80e3005a053c02c8f6b008e04e496783f3099a425c1ff8465003a01a444540378026426c0168005006e00e6022909e806f00dc03d8eda806f001401b80bf014900de04780591ed604e43e087bd01de0014009909b01c6053c0238037207e01cc85094011fea090c00e840507fe424c84b8039073a020c78b877f0b5e048480d403780b23dac09c87ab000a004c84d80e3029e0a6c80d89b921420fec11b877d0149004e03d8edb018a01947c1808f00de00b400280591ed615c46959093002600dc747942725562e52009c00500f63b6c28b801328f60292009c00500de15c403d8edb005a114422a855f212e06bc009407b835a0012037c037213e0fdc74780cb086a11dc7ae80651f0650fc3d18851091a114402c8f6b0f3a1efc077802d259e425c8fc9093088e133456b402d800a05f402c8f6b1f0603bc016807d2126135c00281891d1e023484f80591ed601ec3de91cf00d2509a016c50d000a05f47c1807d212600e402c8f6b008e38a40c48e8f086e165c016806920e601bca1f81371fea1e743af8049046a000203ec00500fa15c4714800500fa) (ReplayFast.packedGroup 6 0x3c406a80fd09ae02dc54c9543068e040e2948d7681fb1b5c07880d509ae03e429483472a865724b12834b01f902f6241845d08b202f4a4840fd81fa192432b8b4481fb0d9c372875b118643a48bb84bf0c021cc446280fd1146040c19981050a361a8a082cfed1555040e304832c81fb1a744758a8281f3135c05b8afb0a660d1caa18aa281e303543728731016e03c407c834d05160d9c303833f18c612fc57d40f981aa03c407c80b70a522bea07cc0d509ae0d1c32080f1082e589449d8c2306963fb4ae688c710ea2a1417394f881e3135c3638533068e149c05b8417158d035607c80f101d21b5c07e80d52b92105c593834b01d22bf44108ac881fb03a455240d581d22bf426b8343016e03a406a40f981d22482078c0e9124203a426b954306862bf405b80d58a5a2c4a065c381019603541c48393206d02de05b855301f203c447a9543158a2a841628a8c816f03c42a98ad9016e14cc57c40f189ae03e408283472c761adcaa180b70dca042c45988c510aa231c43a810301fa58940868a9f09fa2f6c0bc8aa9079603c47f68b3f03d904364a682c51515041607c80b70dca042c45988c710ea041407e410b816e135c07c810b068e58942998b028217589458180f90dae57241a59543020623d4b1288970d4e2aaa081c8f52c4a2b3c07c80fd0dca02dc26b88b3118e21d40818347020b14cc33a90e2820758ec35b954301f202dc37288b3118a2154463887501fa120c47a8ac309fa2f6c0bc8acd079603c47f69593150903f647a855515821b5c07e95c90696550c07c85550206208454e41038aaa2ba207ec4d701f20d1c05b85550a662ba205bc55301f21d542aa80e92c4a31d407e81032a864b741a1860d0c260d9c666875d0d6e231c5918b0b15da02dc4db854b1641040e2a980e901fa2bf407c855515da03a4552894d161503f607488f5159103e607480f9124203a459380f9ac4a154c2ab8b1101f2107c2ab80fd2c76131c35b855311ea15540818b072a862abc56986d509fa1cd4145836316722cd4aa1810528a603c47f68185152d0416aa18641088a47e407895292a2209f482e410382d603e4320841f0aae03f4b1d84c70d6e43bcaa1855311ea155423b84831b6211146508c3317c606348fc84fd0e6a1b54145836319ca03c4a94951104fa368a07ec5570aaa2bda07cc5570c5102de21c80b715aa120c57140f38a6e0ef2078c5df0b9250548af40e98a9e53bc07480f106b615241a340f18b6a03a4b138775008614b41588b070a922be437284bf01e20ca461140f196060d9c3f8833f02c62a7a076c36706da2a12074c543163a27843ba86df01d2150c3ba874f0696152457d836715461a9c58440e9ac4a150c3ba80e9185103ae13e86d3000103a605c8a8481cf039c85e84d51e75039e26884cd1e69037e37f858e81b32c141a78ac281af09845b040d586160d2c1c7838081970e047d68385071640aa060c9d3039500d600e832507ce0a8c01a40bf8e36533a05ec1ed1c96580a05bc48715e502a611b803301920b3c94f40a58ce619fc1ec40a3810e01fc6c1801d04423ae2040c06d01020a446ab834081030a44052816904f603740cb406d80da01c6191811313b501b6051806d064217d498a8071245e01b419080a30db617d48db8291014a01c44778043016101c60368043010e01fc2d684af0aaa1e6a036c6db00e21bcc036407182be09ac1488081003a101424c8791016201c41a0827b04ae02a46ca40818b5a028c33282910db61cf404080bd01c6037c06c849d01ca02c403883b7093e02a437889db059a0f8c7399109068205ec12b81fd0b2217a405b8b991f862de475380c1017e0e341c88c391efe3d0a060c0331d5603043ce903320b2281c83140bf9f3602fc26c8ed7202e221c83540c1a4fa0fec1f79056816f02dc56c40bf9e8a52ec7aa40b795f214e458740b18abe0cec20940a985221cf435a864323120d02053c23f04760b32051c0a708160a440b480a90146037c0e881908153054c0f78514814f1cf42bd84a3243a05a40cb86150c3a1a22052c2491a4d028e13f9122813f054c03c4035808e00d481140999e620aac7fc4093843e1a5a036c29100da0d02047c789079102360b4819680eb04540cc407382a254d2035c63b00c3101c2078f0480bf31fc63c91af17e5013e1f28410808758940218b05008600fc56b85310a862bea021d6250eee166401f8549009e144c28881d30a9a0184389871f0e0e17842a1804300ea01ac02f844d011a10a473e81e50ced017e1478297011d010eb128777009e074c03085f50086144c10f871f00be355c5b386810386039c0c780732a0e0d7c6cb828f224a0232039c0610bc215340354061809e01cc027856d009e1ddc0e9854d2c4a1524175806101ba024c04c860b00d5026688391391dce2042049c6f92a0e023e1af81da811b15340464061809e144c28887770a9a026c8b98061011b182c035807b8dea463a039c7770ada1a5a027c04f00f60c7418f815f0eee01ca03ed08b09a23c8203dc777007e1ca403d857f093612c434087770e5201ec2bf803f093612c402792512c4a2d9c1bb835e80f71ddc03e40698a7201a2027c54900f612a424d804f00d6182c786881080d7589401f85490a86153c035404f8eee074c03d849b00be589401f85490e52)))) (q (q (ReplayFast.packedGroup 6 0x15542a981a30e761c74a4c86610d8a00dc18d805d031a27240c4914b0c160c6c3a6807d010a035429a8105021901f6013807c80bb3b1c0418afd00ba2b72041c0f302bd013e06b8f651daa3a34845908d015240da013cac9069e03c2010c0bb02c202440d780270176058404883771b5e05ac8e684c1099238ec38887050e7606dc38e83ab17be0ce41b084b90aae0c9c1a585170e360c2c2aa81932372147c9d58ea70a860524408866124723a7c010858d172e183c99f8f031f26020c09781310cae305c57e804f19dd04c660b8b2680430ddc2ab8021025f04bc0d98a90825f04d40a28131028604bc36a8289040100862aa83770aae0084082c0d90252041c07f8a23020900860108c17154900860a486cf033e03645858b2100422c9a0cfc6790cf6070c60b416181761cec0138643066e02de0b5803681073a8c1d58f8d0f021eec3e3816101063cfa033c0b700cd017e05b805e833b02dc92e4197816e0df20c8c0b71031012605b8048830f02dc45e4185816e17020bdc0b7168504f605b813c82f302dc7b1416f816e403a0b3c0b70c2d058e05b8c4482bf02dcafb415d816e1e6a0a8c0b723d9053605b89c0829702dc5f54149816e1de20a3c0b71719051605b8b9c828702dc5a34137816e335a09ac0b716fd04ce05b8cda826302dc5a9412f816e2e7a096c0b7186904a605b8b3a824b02dc48b4123816e244a090c0b718e1047e05b8cc6823702dc1af4119816e2ab208bc0b718cd045605b8c18821f02dc572410d816e2a52085c0b71635041e05b8b0e820b02dc57a4101816e2b4207fc0b7166503e605b8b3681df02dc63d40e7816e32ba06fc0b719b9034605b8c9a819b02dc64240c9816e2c1205fc0b718dd02ee05b835f004d02760648c9480eb38ac26684d11e59013e06680e7046e3e7a01bc031053a0a541a48425084e0a7c00f40278aae02dc38887050e7606dc013877902d615dc0ca40278e3a1dbc3bb80270aa6453403c4027816e00dc013871d0aa61c443b7877700ea1c6c5dd94fb16860c7c16b873b0e0a06a40d7832b009e196c05f857d00fa38b404e8f27258e3da2027c0b70e221c1439d8027063e05ac19580750e362eec01b81af035a06a4a7d8b430aaa0c7410885531d0e013c2638524809f0f9438d8bbb0e3a1dbc3bb94fb1d0e0b5c33287050a4a1b141848d25007a3c04027842b00fa02742f3909d1e4e40f484c8f691db2425409982371ac102762b18f67193a3c92042d0890ac6422a03ecafd16b201f201bc71d0aa61dbc3bb8078804f01d438d80270e1205c4743803681073dd4333404787f20fec6c3402780ea1cec38287110e36009c22480ff17be011c0268194808f13247438524804f02dc0418b4317be01d43b786650e761c14388871d0e360dfc3a69089211a422c1fb8709206e034411b80270542190c2c784c70d763d940238139010a16345cb83c319c2027484240858cca197c32d96552372405484385b1120e4e0a013d08d21122f7c6d7802f004e021432f865b017648e41ef8ed5202a035c843845516e502162c68b9707864cfc2f6408380ea1c6c3848bba80eb05ac04486790d0a01d404280df020a1c44382873b0aa61aec1ec876f0e3a1c6c07c84c7020e07840f2948b02020dfc3a69085211a422c7b290151f02421c2d880ef0105041e670803d29160dfc3a685ec81f31ddc03a80df1b5e155407c4105816e02245a140f9ac7612ba06fc55300ea014c07187770ede1c7403c408580ea1ddc3b787110e3a108c20f8425084e12bc0718daf03ea037c03c40758e762f7c0428625007201d2042c085094205ac292873b09920454313819880eb1cec0428425084e07d432184c90a4601d2062cedf018a42a204fc14f013d03c605b8b2481d302dc98640d9956602dc06c8ab7157614bc2a18ab481b32acc05b85351575035605b80d880c702dc031405d816e017205ecad915aa2a1c5708ab114462b9a032c0b70ef2019205bc0b70ab602f205bc0d5016e03a407840bd816e03a405e80d501e32c2c584852715f102f605b80f1017a589458c40bd81f202dc0788105158e02f457d41058c92199405b80e91626105cad98adb156a1b4c19e40bd8c9202dc0748b1311f20d9c085810515460a2c1a6855915d646441398331118a230c46490db0ffe43a455c85ff0c12041c423889503da09dc05e4107862a041a082c0b72a862b6c3f888c7016e03a458986490cca21d4082410b8c92199405b80e916261a6c36a91631546231caa1887515b6041636995f881e303e4074810515fa03c4aa184ac81e303a40789625164503c60748afd154a12f433280f10256147456440f181d22bf436a86d70e622adc1b586e7231a2314461926706ba35ac5908ac9082e03c2082c0f90a4e1b5c082832f082e57241a58ac3153e0a2c1398a8a820b149c18840f981d203e459340f18c7a1bea06ac0d501e2041407ccf0b01f1041606a80f101f2149c29486d70ed63e5c56b41039e1e52ca07cc103016e03e49004103820602dc3b58d7718a9040eb1280b701d503e63b58b1c81e3035405b80f101f2040ca878ac68207543c2938ac281f3040c07880d509ae03e429483470a4e1b74ae4834b0dca2a7c42e8a8a81f302dc57d80d50d8e03e2081c90501e103f6876875a81e3035407884d7082e0d1c05b810281e3) (ReplayFast.packedGroup 6 0x1554367802d15120364046853723221b9c1448a871bce0072003c05d1f162a5a002c0050002001c03e4069a43a02d40e880ba80c3010c02ec0a300ba01842a4806480c3017409580a3002a00b454b808d00d10176051810d00ba065cac181c480bb2a3402e802d002a18b432486e500c21a6202ed23f00ba0ddc1b08015021a00b4034c0d92bc21b3454540618d9e2a0a02ec0a3152d00862a1802080671ce40194057805a402a029c35700d10136205806a809700b45fd404586ae01c201dc04b023900d6373835c80331af400c40338c761b0a013c63f03ee024200ec72f118a230c45187850bf61d1200acb0301f214d4591854301f214bc58c400b80160012008c0c11751003e4dd81470a4e04d2005c00b03463f1c1c7907b04920044151815b04de00b400a818305863a4c7fc80c703723b7c04581e3178a028432c879d0f421e8c3ef881d103e49e41aa926f22ae0a343f980e522ee43a4854800f066a10d422986a50a750056798800b03463f1c1c7907b04920d2c0cd80dd002a026c01d90ad19ce3dbc268805703723b7a00ac01103463f1c1518015036a3dba00ac13b021249ac3d887d1201242a420583ff215a13648534011802a05f400840159f8e0e3c83d8073002305ec798800b0696004400a907b054e00b408c40158696002c0089349005a09240fd80990231004613789db1e224534040400b802200541a58e691f8e07447498033001642b40aa8001034606b40d48f8501f63b7c7488f6f178a04e41388ef1013a0f9c51d4011802a0d2c7348fc7001642b40aa800101b606240bf8f311f0a134409f92810f5e477c0d681a91dbe3dbc00880c327e20b5c1388ef1047e00d200ac1f320f500467b792c71e61002e0e98011008a1c74003800b035e1c742ad8011055a001c26b840b01c6014c13f8157003a1c2c38b8245002a1664172832b2832009c261950b1cb1009ea4581730261004638e8011000e143438f804d0d2e002e005855b005a0192008c02700c2004402e871d0e3e06bc0ab90fd25de01d456e8283030e1acc07a4075a47e05a419295070062035a030c011004e01d438e81af02ae4bbc4af840700c2002c03c923f23260c9203cc17b005a0c6c0a590a5085e42a203ac629010501860c68e1080bb1c7c38e869701c2534c04d40278e3a1c7c01386970c760384030809a804f1c740ab92ef12be009c192805d031a464c031405d880e17dca838062804f43f4977802700221c7438f81af063648fc142874d01e9009e385802700ea1c7c0ab90fd25de257c40384072a56170a013c0110e2e01e438e871f035e055c013800521fa4bbc4af8807077e155404481ad079e37143a6806f00b901d60088b310616071c032802d00ea336429a8ca080eb1b8c03a852b175e2e4a03acbaf1715009e0c68b5b12bd004638e81af03d21c2c2098e010aae074403a8011004e54ac203827f00c5009e013802d001501d638e870b1c0206bc2ab841303d206349748075004d04c60bd837f0e9a3d94790908509aa4b02097c6db00b61c8c205827e823f449417640998132001203ed0fd00f9017602e8c2080a3074c0fb81f900a218fc056812f02ca064a08ac043014601fc02180a30389024e36c8093022a1c9208bc07721e104562f48148814f0d5c00240a38aae153c074408d81b20da41b58a96805b00b408b80e8805b045c1a9802d154614bc54f407f833a2c1a016c34b022a01c40e98069005a4872034c16d2a0100b608a825904ae0acc021827d0c4a187430a834b03a60a443a087430ac2023403f82250642028c17480a7054a01a416680cb16ce0cfc0eb889f085607ac1b081c1038615bc2b98ebf16f2111474f8cb9005a3f7ca3383ad187221342cd913f092621cc4c1956e811b045412c8257003e189430e861503a6010c046811f02620072046c11506960234098c069025f1294056825c80d3045c0348afb0a622b5a046c73d003a02340b381750771047e2f783bb1d31045e08a834b0111045606a834f0a5e2b1c29a85431591040e75291f9244503ae36c803f0b321e4401e85e91ca6101c391830124520ad206bc05f00eb03ac13e80750001011e12983730cae46c2016cdb9008e00b486640bd8db2040a05dcd5705020baa05ac357010102a608a8ad70a6a14bc60985431821024e393800d0e410246af3820c810b1b642f4886880f301e40ec90fc80f3074c03e895f081e053c6958189008a111c0be818b035e01e40d481ad010a024438e8093015102163328149000a02140004091888e02440a480a99c22061c62d40918802103c22392ef16ba20447438bbb0e0657f41a28e9b06060b7405e8909071a39d2042c38301e901e62ab807881070954099407da5de09ea03cc1891a560114223815c80eb14acae0405f82a202d202ec05f16e9009e09b811f0a52045a010c5570aa601e2006c02103ba008402e876f06360dfc38887050042009c18d873b0aa615540b5800d0d76372202ec5430aae0522006c16b0019013e39d81770005009e02e862500420c8418d873b0e0a1c4438e871b0aa652640d786bb012205ac0e982110aae06b48a6835102921d345dd84a11d2a189c3c88027058201d455980c915860cfc8d78a8a804f066402782c3004e2fdc06a85331bc90176010870500ba147c10c405d8a8600842ab8149035e)) (q (ReplayFast.packedGroup 6 0x16bc016802b00962bf4366853900d258ec05486b7159258d419f80d9026600f418d95c3231d00ae05180bc804707745528b0b15fa1b3c39784bb1dfa0afc06c400f801e1c8a00ec13701e1004604580d723f203ea007c71d0017000438f8011001e03e4005801300d249fc70840158aaa3722008c00102b2102c021851480171c2c0008159080e145401f80eb2b29000e2b0800b0022000c005801506fd0046000871d009a3f2a005c0890055000e2b08001000600d4008800b083615842af400b8002158400180350032027c0ab819502f61d340008fb90ace032c00580371df100462b080350002107c00c809f02ae05ac0ca400393a64bbc001912305960a4c011801902ae066c055807b00210066977851501ca101c0094003a5de01ac0898d2b01ba1454072952b2166111407c80a72bce006431187030005005601a81bb0a9e155c00a842b02b9005600080750dde01b400a80690066007201ac55d0002153c2ab80b100ea018a019c035000201ac37780b500ea153c00b8193015a016c026807d1f9617440194035822603746fe401d800201b40ca800100d61bbc03a807102263d5c06e812f003900ae015801b006a000403e80da806b006c0ae402b80360004058401b8086000601580990056031c02f80810a92041c02a8131000204043638119008a0d9c3248543021645b446387f5118a12f408692e3012a3784102856f2536411c06c84cf00b10006063805500be04c401580bb013200ac063805f0102150c08580d30a920154098800106ee4b8c82280c700be02040e9802b00aa04c42a485430216000497183771f3a033c01d40018002046436a8649020e45b446288030a5a01a425e873101b200d4aae92670c7e081407f8ea52446006ca92403b8056000408c8169018e015402f81310c9202042a1810b0a92041c8b688cb104a231442a86e5097a048c03282d706ee464c9718f7b06964ffc677839709be0c4c01d40d3818e017c2b9808080bf00ac02f40658056031c2b08064818f00ac2a780f100aa00ac2ab852702150156064802b8056028c02a83a7163900ae016802b0176151205ec115164d00ae05186cd0056000436786cd153d02ee05e80ec8173001c54240558aae0152054c6b90d8a086429240558a860152000c001247d01a6087806901522b5c05c853518bd02e605480690a86381a054c5570a9e0572034c0a90175011e02380688153010c05480b9017b0db400340b995ae04f408740a9817602e405d804301522b5c087862d0c921b9477b40bb821e2b5c29a8adc8173152456c40a58db607dc063407f8e4a0294393407b8106080a036c07100ea1bbc7004067a86609e498a40538db602ea028c53704a9011e1ab806c805718b456183291516249403f4001827600ac022800100a22b0c09f804680030d84000802d00a61b342a2813080a70774003805504ea00b400092e30c9a074c90e835702d22bec029825104ae09647bc85310a362b5c5008573041a0cfa000d2e300020774194852f151d015697180810002566c29a832880a302e4542404782623092022c13b008e19241b080650132014402a800705220ddc90e8357008a05a40ee861d04ae592c2a6875d118e21d403d816f0cda33b40b185cd2a46019c871852d024101ee7ab82a502090156015810080a315240324047808e0192015c13b01aa00ac0324047a0fe0472015c0d50056150c085402b8286036406a831b021a04ec147812901920d84023802b00f6081408f809506961fd4069402b82760354086812906c20514015834b10f2456487488c511d61a848b140478a5a043a015c1d301aa1bd4086825302760a3c04c81290c9215841b0863f05d205141a58047255212cc44a9621072a00ac02a80ab2bce064c0898174805718fc18d86f5051e00ac0938111060a365c02880bc80ab0504092812303960a642e680ff0cde1b8c23080552c89051631f82e903a60c6c927831913a657a40fb81750419050e09d832705ae0dfa09fc3610279035609d80d500fe047206ac3610c5a035409ec6cd005a151206ac32701aa0dc4545413b82761d9402f413b8aae153c09cc9bb026f2bf42978b12802b3e2c00a406980d20052032c66500c904be0978014810b021400a401380260052075c0eb002901fe332807e80bf199402f40b98cca02e2058c0b1002901b60368014814b029400a404d809a0052021c043002904d662b80148267236400a405b80b60052098c665033904ae17f8014823b19940e2401980320052084c87b002900fe01f80148013002400a4025804a0052019c033002903eea4e801481f33b8400a40f79de6005207ad3f900290396135801481c703dc00a40e1974e005206ec267002900e601c801481b723fc00a40d79aea005201ec03d0029031ea4a80148187087c00a40c19022005205dc5c5002902d61078014814f277400a40a18b1a005204ec58b0029026e8eb8014813319940a840918f220052046c60b0029022e2ee8014810717a400a40818cca052203cc5e1002901d63b7801480e71a1c00a40718cba0052035c63b0029018631b801480bb17cc00a40378d1a005200ec68f0029003e34b8014800f0434003800f005a2a4402e8777014d003e00781dd000f05a402e800706ee010c01b813c800f01840038a831522003c086805d1f16) (q (ReplayFast.packedGroup 5 0x1400686c5098e009400e802d001639cc0b58189002900b64cc9529262900a600080830122131c97f93148047000404180a50022008c35b8029022e00ca014c0010022008c35b80910de222bc1ac80328047000401180050106029401e8091001a1cec01b805321fa101c69588af12be00ac15c802d00520d64057819a805b045c97f402b898e1324914807704b6064a011c001000a00f40fc8083014a0244030800d0e761bd43498085098e132420392ff009e01dc4af825b007e579a007c011005614d4011400b800201ac39d800d083e0b4407b800981c2025a002c0010012011c00780090aa605ac0028011005a03cc00090f10016529419180dc805b000400486db001e154c0b5802d009201a420f90f100321adc0e78113132600540c9402d803a0024007855324a20c6c87e802c8013018c022800f0aa60ddc004804900d10026000816b0e76107c91780310d6e002c050800901c62664a95404980a20012022c00f016e018a016c00102561bd414786f9231e030c6928898801f04e4002c0e900021554008802b0aa600140308083001e002c081963b00660612002c01100560014086836d0aaa495c46387d90aa600b40058001021a05ac29282bf0c26026c01a400b9ad2002c768402d800205ac39d802b0b9a017403c8045005a01a4035841f245e00c41ec8d6d001254aa016c02b118202fc0668f6101a100160028062801f000437a86d90106003c09a4005800a00b4928801c805b000400281c10aa6002c87e802d0dea1be404180c3022616a2016c01d000b000401585550aa604ac0a6816b0022145c43e802d03223e144648787009213ec0058bad20f6012c1c7825f0009012e2b58fc708ee06b40d480c51dbe01bc72b8f6e8093154c43e802d009200440e88ce680930004008805b0d6e58ec0af404581be039c68f80ee808702cc0c78f2e807f00040728113032500ee00880338a6601a2016c14b006600b201bc0a3012500d605181048067028c024402d814604b2015c0a30251008e0518b06803b028c1bf4011800203c4016802315222c84008802b2526230c3c28759067e1bc40468033007a52848a540118146000400e80f11522008c59080bd0cae00b4564825306e222d431a87f701b201a42aa85530dfa58ec357801080671b640844023952200742a980230aaa0072011c0a301e21cbc00e800100462d640198035185a32ac5ec828b18a620540c08afc806b1b8c3299161118e453cb1988cb104a231442a88450046160c016872f15fa292c29c805700d217f4b1d84b911462a941458c27183e26cc32a83971436347c34f80fd04120eba019c02302d6) (ReplayFast.packedGroup 4 0x1b0002154c074400181d200040078731000a0034001800700d2002419381dd057e48bc2aa80b90972131c033875324ae0304462818515d2002c5e18bcb1745002e36780d924ce2c02004c001000a001c034841f001a1cecb1d86c50992004400c815702a605ac0bc81930012002c44c8041004d0046000841f000a003439d86af0d6e131c98a803700fe01cca2790b2800f0144064800380020044002800d00061bd40b58007012200cc000873b000a01ac20f90f101c2005c36284c709920f6400f81e5231d001e000816b000a000c37a8015001a001c87886af0d8a131c0168109007a34948c74007800a003400380291879001e0008005001a000c37a8015000e004c01e803725de487a009d595264e55a2003c00128920304002800d0e76023c6968087078e00bc10e918e80070054009817b000a003400e84c7000e00b4008811b0066000420f80f5000638b40c4802080270044002800d003a131c003802d006600040b8873b083e03d400980310071001e000801d0d6e1abc00a8005001a1cec0088091007a00a401b8f51000616cc4af802b03c2046c084809d000e14d401a401dac7600ea00ac011004600cc004c001000a003439d806b083e077400a8693098e0094016800900850056b1d800103ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36157 : (runProg 6 (evenMask 217) (s36157,get4 s36157 0) p36157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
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
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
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
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h32 h46 h64 h78 h79 h86 h87 h96 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36157 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7569,(R u1 Z4 1)⟩,⟨(R Z915 u86 86),Z4546,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1853 68),Z5486,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6510,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3793,Z7712,(R u68 Z170 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z4732,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨Z2036,(R Z5753 u106 106),Z2036,Z2036⟩,⟨Z2897,Z6821,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4164 u22 22) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R (R (R Z5152 u22 22) u86 86) u106 106),Z1389,Z1389⟩,⟨Z2253,Z5990,Z2253,Z2253⟩,⟨(R u124 Z3083 124),Z7085,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z681 78),Z4316,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1607 32),(R (R Z5276 u87 87) u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6262,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3323,Z7353,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7604 u64 64),(R u65 Z26 65)⟩,⟨(R Z968 u87 87),(R Z4584 u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1907 117),Z5538,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2748 117),Z6562,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3835,(R Z7768 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨Z1282,(R (R Z5079 u22 22) u86 86),Z1282,Z1282⟩,⟨Z2068,(R Z5785 u106 106),Z2068,Z2068⟩,⟨(R u57 Z2922 57),(R Z6900 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4190 u87 87),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u124 Z1435 124),(R (R Z5173 u22 22) u86 86),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u111 Z2334 111),Z6061,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u124 Z3099 124),Z7128,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z734 79),Z4366,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u65 Z1692 65),Z5313,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2601,(R Z6346 u64 64),Z2601,Z2601⟩,⟨Z3378,Z7427,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,Z7652,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z4636,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1966,(R Z5666 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2787 117),(R Z6628 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3881,Z7818,(R u4 Z339 4)⟩,⟨Z1326,(R (R Z5104 u22 22) u86 86),Z1326,Z1326⟩,⟨(R u121 Z2121 121),Z5827,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),Z6965,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4228 u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1495,(R Z5200 u87 87),Z1495,Z1495⟩,⟨(R u111 Z2430 111),Z6126,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R u46 Z3177 46),Z7190,(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4418,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1760 u106 106),Z5371,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2659,Z6406,Z2659,Z2659⟩,⟨Z3427,(R Z7452 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3730,(R Z7677 u64 64),(R u4 Z154 4)⟩,⟨Z1134,Z4674,Z1134,Z1134⟩,⟨Z2004,Z5693,Z2004,Z2004⟩,⟨(R u117 Z2843 117),Z6719,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4134 u22 22) u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1355,(R (R Z5133 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u111 Z2216 111),Z5859,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2981 121),Z7009,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4275 u106 106),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1553,(R Z5247 u87 87),Z1553,Z1553⟩,⟨Z2454,Z6190,Z2454,Z2454⟩,⟨(R u111 Z3243 111),Z7243,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u65 Z843 65),Z4498,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,Z5410,Z1815,Z1815⟩,⟨(R u124 Z2697 124),Z6457,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3493,Z7502,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3581,Z7578,(R u1 Z12 1)⟩,⟨Z924,(R Z4556 u106 106),Z924,Z924⟩,⟨(R u68 Z1860 68),Z5498,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2735 53),(R Z6532 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3799,Z7735,(R u68 Z174 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z5062 u22 22) u86 86) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2045,(R Z5762 u106 106),Z2045,Z2045⟩,⟨Z2903,Z6831,Z2903,Z2903⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4170 u22 22) u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1393,(R (R Z5157 u22 22) u86 86),Z1393,Z1393⟩,⟨(R Z2268 u60 60),Z6006,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3087 124),Z7096,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4330 u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1612 32),(R Z5285 u87 87),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6294,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3339,(R Z7387 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R Z7622 u64 64),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4596,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1919,Z5562,Z1919,Z1919⟩,⟨Z2753,(R Z6568 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u78 Z256 78),Z3854,(R Z7786 u64 64),(R u78 Z256 78)⟩,⟨Z1302,(R (R Z5083 u22 22) u86 86),Z1302,Z1302⟩,⟨Z2073,Z5797,Z2073,Z2073⟩,⟨(R u121 Z2930 121),(R Z6916 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4198 u87 87),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1450,(R (R Z5178 u22 22) u86 86),Z1450,Z1450⟩,⟨(R u46 Z2350 46),Z6077,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3103 124),Z7135,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4380,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u65 Z1703 65),Z5321,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2609,Z6358,Z2609,Z2609⟩,⟨Z3385,(R Z7433 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,Z7658,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1013 68),Z4650,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1973,Z5675,Z1973,Z1973⟩,⟨(R u53 Z2808 53),(R Z6650 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3885,(R Z7826 u64 64),(R u4 Z346 4)⟩,⟨Z1331,(R (R Z5108 u22 22) u86 86),Z1331,Z1331⟩,⟨(R u121 Z2128 121),Z5837,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,Z6973,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z577 68),(R Z4236 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1499,(R Z5208 u87 87),Z1499,Z1499⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6138,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3199,Z7197,Z3199,Z3199⟩⟩,⟨⟨(R u32 Z777 32),(R Z4474 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R Z1764 u106 106),(R Z5376 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2663,Z6416,Z2663,Z2663⟩,⟨Z3443,Z7462,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3749,Z7688,(R u4 Z158 4)⟩,⟨Z1146,Z4688,Z1146,Z1146⟩,⟨Z2010,Z5707,Z2010,Z2010⟩,⟨(R Z2880 u64 64),Z6734,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4144 u22 22) u86 86),Z387,Z387⟩,⟨Z1368,(R (R (R Z5138 u22 22) u86 86) u106 106),Z1368,Z1368⟩,⟨(R u111 Z2222 111),Z5871,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3013 57),(R Z7026 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4288,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u32 Z1558 32),(R Z5256 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2472,Z6206,Z2472,Z2472⟩,⟨Z3259,Z7252,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z854 65),Z4512,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),Z5424,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2703 124),Z6470,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3501,(R Z7511 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,Z7586,(R u1 Z16 1)⟩,⟨Z940,(R Z4566 u106 106),Z940,Z940⟩,⟨Z1865,Z5524,Z1865,Z1865⟩,⟨(R u117 Z2739 117),Z6538,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z187 1),Z3806,Z7743,(R u1 Z187 1)⟩,⟨(R u121 Z1268 121),(R (R (R Z5066 u22 22) u86 86) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2055,(R Z5769 u106 106),Z2055,Z2055⟩,⟨Z2907,Z6850,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4176 u22 22) u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1399 32),(R (R Z5164 u22 22) u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u124 Z2285 124),(R Z6028 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3091 124),Z7112,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4340,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1620 32),(R Z5293 u87 87),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2560,Z6309,Z2560,Z2560⟩,⟨Z3353,Z7409,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7637,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4616,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1936,Z5579,Z1936,Z1936⟩,⟨(R u53 Z2758 53),Z6582,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z281,Z3873,Z7797,Z281⟩,⟨Z1311,(R (R Z5090 u22 22) u86 86),Z1311,Z1311⟩,⟨Z2079,Z5809,Z2079,Z2079⟩,⟨(R u121 Z2934 121),Z6935,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z546,(R Z4212 u87 87),Z546,Z546⟩,⟨Z1470,(R (R Z5183 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u46 Z2356 46),(R Z6098 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7144 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4392,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1734,Z5333,Z1734,Z1734⟩,⟨Z2623,Z6374,Z2623,Z2623⟩,⟨Z3413,Z7438,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,Z7665,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z4655,Z1023,Z1023⟩,⟨Z1977,Z5683,Z1977,Z1977⟩,⟨(R u53 Z2818 53),(R Z6670 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3954,(R Z7842 u64 64),(R u4 Z353 4)⟩,⟨Z1338,(R (R Z5113 u22 22) u86 86),Z1338,Z1338⟩,⟨(R u46 Z2149 46),Z5842,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2954 57),Z6986,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4254,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1507,(R Z5217 u87 87),Z1507,Z1507⟩,⟨(R u111 Z2438 111),Z6150,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R Z3208 u110 110),Z7221,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4480,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1782,Z5388,Z1782,Z1782⟩,⟨Z2678,Z6426,Z2678,Z2678⟩,⟨Z3470,Z7477,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,Z7695,(R u68 Z162 68)⟩,⟨(R u32 Z1187 32),Z4704,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u111 Z2020 111),Z5730,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2885 u64 64),Z6782,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4150 u22 22) u86 86) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R (R Z5143 u22 22) u86 86),Z1374,Z1374⟩,⟨Z2230,Z5962,Z2230,Z2230⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7042,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4294,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1566,(R Z5262 u87 87),Z1566,Z1566⟩,⟨(R u111 Z2487 111),(R Z6232 u64 64),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R u124 Z3296 124),(R Z7277 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z888,Z4522,Z888,Z888⟩,⟨(R u4 Z1831 4),Z5452,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 Z2707 124),(R Z6490 u64 64),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3536,Z7525,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,Z7592,(R u65 Z22 65)⟩,⟨Z958,(R Z4572 u106 106),Z958,Z958⟩,⟨(R u53 Z1885 53),Z5530,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2743 117),Z6546,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3829,Z7754,(R u65 Z208 65)⟩,⟨(R u121 Z1276 121),(R (R Z5074 u22 22) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2062,(R Z5778 u106 106),Z2062,Z2062⟩,⟨Z2911,(R Z6862 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4184 u22 22) u86 86),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1423,(R (R Z5168 u22 22) u86 86),Z1423,Z1423⟩,⟨(R u46 Z2302 46),Z6046,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u124 Z3095 124),Z7120,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4350,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5302 u87 87),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2582,Z6322,Z2582,Z2582⟩,⟨Z3372,Z7423,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3645,Z7644,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4628,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1954,Z5662,Z1954,Z1954⟩,⟨(R u117 Z2781 117),Z6606,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3877,Z7806,(R Z307 u15 15)⟩,⟨Z1319,(R (R Z5096 u22 22) u86 86),Z1319,Z1319⟩,⟨Z2083,Z5818,Z2083,Z2083⟩,⟨(R u121 Z2938 121),Z6953,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4220 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1475,(R (R Z5189 u22 22) u86 86),Z1475,Z1475⟩,⟨(R u46 Z2365 46),Z6110,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7162 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4402,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1739,Z5355,Z1739,Z1739⟩,⟨Z2645,Z6394,Z2645,Z2645⟩,⟨Z3420,Z7444,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3725,Z7671,(R u4 Z149 4)⟩,⟨(R u117 Z1069 117),Z4668,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1998 u47 47),Z5688,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2822 53),(R Z6688 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4126 u22 22) u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1344,(R (R Z5129 u22 22) u86 86),Z1344,Z1344⟩,⟨Z2198,Z5849,Z2198,Z2198⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6996,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z592 68),Z4266,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1533,(R Z5228 u87 87),Z1533,Z1533⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6174,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R Z3233 u64 64),Z7232,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z799 78),Z4488,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1805,Z5402,Z1805,Z1805⟩,⟨(R Z2691 u60 60),(R Z6448 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3475,Z7490,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3786,Z7703,(R u68 Z166 68)⟩,⟨(R Z1205 u22 22),Z4714,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2031,Z5739,Z2031,Z2031⟩,⟨Z2893,Z6800,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4157 u22 22) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R (R (R Z5148 u22 22) u86 86) u106 106),Z1381,Z1381⟩,⟨Z2239,Z5978,Z2239,Z2239⟩,⟨(R u121 Z3038 121),Z7071,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4308,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1592,(R (R Z5269 u87 87) u106 106),Z1592,Z1592⟩,⟨Z2497,Z6250,Z2497,Z2497⟩,⟨(R Z3314 u96 96),Z7333,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨Z905,Z4532,Z905,Z905⟩,⟨(R u4 Z1837 4),(R Z5472 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2721 53),Z6494,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3550,(R Z7538 u64 64),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7572,(R u1 Z5 1)⟩,⟨(R Z916 u86 86),Z4548,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1854 68),Z5487,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),Z6514,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3794,Z7721,(R u68 Z171 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z5057 u22 22) u86 86) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2038,(R Z5755 u106 106),Z2038,Z2038⟩,⟨Z2898,Z6823,Z2898,Z2898⟩⟩,⟨⟨Z436,(R (R Z4165 u22 22) u86 86),Z436,Z436⟩,⟨Z1390,(R (R (R Z5153 u22 22) u86 86) u106 106),Z1390,Z1390⟩,⟨Z2264,Z5994,Z2264,Z2264⟩,⟨(R u124 Z3084 124),Z7087,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4322,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1608 32),(R Z5281 u87 87),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6266,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3325,(R Z7361 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,(R Z7611 u64 64),(R u65 Z27 65)⟩,⟨(R Z969 u87 87),(R Z4586 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1911 117),(R Z5547 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2749 117),(R Z6565 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3837,Z7771,(R Z250 u14 14)⟩,⟨Z1288,(R (R Z5080 u22 22) u86 86),Z1288,Z1288⟩,⟨Z2070,(R Z5788 u106 106),Z2070,Z2070⟩,⟨(R u57 Z2927 57),Z6904,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4192 u87 87),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u124 Z1436 124),(R (R Z5174 u22 22) u86 86),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2339,Z6062,Z2339,Z2339⟩,⟨(R u124 Z3100 124),Z7129,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4368,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u65 Z1694 65),(R Z5317 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z6348 u64 64),Z2602,Z2602⟩,⟨Z3380,Z7428,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z7653,Z88⟩,⟨(R u68 Z1008 68),Z4642,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1969,(R Z5668 u106 106),Z1969,Z1969⟩,⟨(R Z2805 u86 86),Z6630,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u4 Z340 4),Z3882,Z7821,(R u4 Z340 4)⟩,⟨Z1328,(R (R (R Z5105 u22 22) u86 86) u106 106),Z1328,Z1328⟩,⟨(R u121 Z2123 121),Z5830,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z6970 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4230 u87 87),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1496,(R Z5203 u87 87),Z1496,Z1496⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6129,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R u46 Z3178 46),Z7191,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4420,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1761,(R Z5373 u106 106),Z1761,Z1761⟩,⟨Z2660,Z6409,Z2660,Z2660⟩,⟨Z3428,Z7455,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3732,Z7680,(R u4 Z155 4)⟩,⟨Z1135,Z4676,Z1135,Z1135⟩,⟨(R u111 Z2005 111),Z5697,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2844 117),Z6725,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4136 u22 22) u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1358,(R (R Z5134 u22 22) u86 86),Z1358,Z1358⟩,⟨Z2219,Z5862,Z2219,Z2219⟩,⟨(R u57 Z3010 57),(R Z7015 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4276 u106 106),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),(R (R Z5248 u87 87) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2465 46),Z6193,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u111 Z3245 111),Z7246,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u65 Z845 65),Z4500,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,Z5414,Z1816,Z1816⟩,⟨Z2699,Z6458,Z2699,Z2699⟩,⟨Z3495,Z7503,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3582,Z7579,(R u1 Z13 1)⟩,⟨Z928,(R Z4558 u106 106),Z928,Z928⟩,⟨(R u68 Z1862 68),Z5502,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2736 53),Z6533,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3800,Z7736,(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z5063 u22 22) u86 86) u87 87) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2050,(R Z5763 u106 106),Z2050,Z2050⟩,⟨Z2904,Z6833,Z2904,Z2904⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4172 u22 22) u86 86),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1394,(R (R Z5158 u22 22) u86 86),Z1394,Z1394⟩,⟨(R u124 Z2274 124),Z6010,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3088 124),Z7107,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4332 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1614 32),(R Z5288 u87 87),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6298,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3341,(R Z7397 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,Z7633,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4600,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1924,Z5568,Z1924,Z1924⟩,⟨(R u53 Z2754 53),Z6570,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3861,Z7789,(R u78 Z263 78)⟩,⟨Z1305,(R (R Z5084 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2076,Z5801,Z2076,Z2076⟩,⟨(R u121 Z2931 121),Z6920,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z535,(R Z4200 u87 87),Z535,Z535⟩,⟨Z1453,(R (R Z5179 u22 22) u86 86),Z1453,Z1453⟩,⟨(R u46 Z2351 46),Z6078,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3104 124),(R Z7136 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u79 Z739 79),(R Z4382 u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1706,Z5322,Z1706,Z1706⟩,⟨Z2610,Z6361,Z2610,Z2610⟩,⟨Z3386,Z7434,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,(R Z7659 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1015 68),Z4651,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1974 u110 110),Z5680,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2809 53),(R Z6652 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3886,(R Z7832 u64 64),(R u4 Z347 4)⟩,⟨Z1335,(R (R Z5109 u22 22) u86 86),Z1335,Z1335⟩,⟨(R Z2131 u106 106),Z5838,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2951 57),Z6976,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4248 u87 87),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1500,(R Z5210 u87 87),Z1500,Z1500⟩,⟨(R u111 Z2435 111),Z6142,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3205 u110 110),Z7200,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4475 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1765,(R Z5377 u106 106),Z1765,Z1765⟩,⟨Z2665,Z6418,Z2665,Z2665⟩,⟨Z3445,Z7466,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3756,Z7690,(R u68 Z159 68)⟩,⟨Z1151,Z4690,Z1151,Z1151⟩,⟨(R u111 Z2011 111),(R Z5709 u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2881 u64 64),Z6740,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4146 u22 22) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,(R (R Z5140 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2224,Z5914,Z2224,Z2224⟩,⟨(R u57 Z3014 57),(R Z7030 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4290,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u32 Z1560 32),(R Z5257 u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6210,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u124 Z3291 124),(R Z7256 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z864,(R Z4514 u106 106),Z864,Z864⟩,⟨(R u4 Z1825 4),Z5429,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2704,Z6474,Z2704,Z2704⟩,⟨Z3503,Z7516,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7587 u64 64),(R u1 Z18 1)⟩,⟨Z941,(R Z4567 u106 106),Z941,Z941⟩,⟨Z1871,Z5525,Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z6541,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3823,(R Z7747 u64 64),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5067 u22 22) u86 86) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2056,(R Z5770 u106 106),Z2056,Z2056⟩,⟨Z2908,(R Z6855 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4181 u22 22) u86 86),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u32 Z1405 32),(R (R Z5165 u22 22) u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u124 Z2287 124),Z6030,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3092 124),(R Z7117 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4342,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1623 32),(R Z5294 u87 87),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2576,Z6310,Z2576,Z2576⟩,⟨Z3355,Z7417,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3641,Z7641,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4620,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,Z5583,Z1937,Z1937⟩,⟨(R u53 Z2759 53),(R Z6598 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z302 u15 15),Z3874,Z7801,(R Z302 u15 15)⟩,⟨Z1315,(R (R (R Z5092 u22 22) u86 86) u106 106),Z1315,Z1315⟩,⟨Z2080,Z5810,Z2080,Z2080⟩,⟨(R u121 Z2935 121),Z6940,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4214 u87 87) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1471,(R (R Z5185 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u46 Z2359 46),(R Z6100 u64 64),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7146,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4393,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1735,Z5334,Z1735,Z1735⟩,⟨Z2634,Z6377,Z2634,Z2634⟩,⟨Z3415,Z7439,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3718,(R Z7666 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),Z4656,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1981,Z5685,Z1981,Z1981⟩,⟨(R u53 Z2819 53),(R Z6672 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3970,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1339,(R (R Z5114 u22 22) u86 86),Z1339,Z1339⟩,⟨Z2151,Z5845,Z2151,Z2151⟩,⟨(R u57 Z2955 57),(R Z6991 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4256,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1513 32),(R Z5220 u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6162,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨(R Z3209 u110 110),Z7227,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4482,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1787,Z5395,Z1787,Z1787⟩,⟨Z2679,Z6430,Z2679,Z2679⟩,⟨Z3471,(R Z7478 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3775,(R Z7696 u64 64),(R u68 Z163 68)⟩,⟨(R u32 Z1190 32),Z4706,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u111 Z2021 111),Z5731,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2890,Z6783,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4152 u22 22) u86 86) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,(R (R Z5144 u22 22) u86 86),Z1375,Z1375⟩,⟨(R u111 Z2233 111),Z5966,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7048,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 Z637 79),Z4296,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1568,(R Z5263 u87 87),Z1568,Z1568⟩,⟨(R u111 Z2488 111),Z6234,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨(R u124 Z3301 124),(R Z7282 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R Z889 u22 22),Z4524,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u4 Z1833 4),Z5460,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2709 124),(R Z6491 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3538,Z7529,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R Z7596 u64 64),(R u65 Z23 65)⟩,⟨(R Z964 u87 87),(R Z4574 u106 106),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u117 Z1900 117),Z5531,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),Z6549,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3830,(R Z7758 u64 64),(R u65 Z212 65)⟩,⟨(R u121 Z1277 121),(R (R Z5076 u22 22) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2064,(R Z5781 u106 106),Z2064,Z2064⟩,⟨(R u57 Z2914 57),(R Z6873 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4185 u22 22) u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u124 Z1424 124),(R (R Z5170 u22 22) u86 86),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2304 46),Z6050,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u124 Z3096 124),Z7122,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4352,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1659,(R Z5303 u87 87),Z1659,Z1659⟩,⟨Z2585,Z6326,Z2585,Z2585⟩,⟨Z3373,Z7424,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3647,Z7646,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4630,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1957,(R Z5663 u106 106),Z1957,Z1957⟩,⟨(R u117 Z2782 117),Z6610,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z330 u87 87),Z3878,(R Z7807 u64 64),(R Z330 u87 87)⟩,⟨Z1320,(R (R Z5100 u22 22) u86 86),Z1320,Z1320⟩,⟨(R u57 Z2086 57),Z5819,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2939 121),(R Z6958 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4222 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1476,(R (R Z5192 u22 22) u86 86),Z1476,Z1476⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6114,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7165,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4404,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1741,Z5356,Z1741,Z1741⟩,⟨Z2648,(R Z6398 u64 64),Z2648,Z2648⟩,⟨Z3422,Z7447,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3726,(R Z7672 u64 64),(R u4 Z150 4)⟩,⟨(R (R Z1070 u86 86) u87 87),Z4669,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2000,Z5689,Z2000,Z2000⟩,⟨(R u117 Z2833 117),(R Z6710 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4128 u22 22) u86 86),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1346,(R (R Z5130 u22 22) u86 86),Z1346,Z1346⟩,⟨(R Z2210 u47 47),Z5852,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7000 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨Z599,Z4268,Z599,Z599⟩,⟨(R u78 Z1536 78),(R Z5231 u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6178,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7237 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z811,Z4490,Z811,Z811⟩,⟨Z1808,Z5403,Z1808,Z1808⟩,⟨(R Z2692 u60 60),Z6450,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3488,Z7492,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3787,(R Z7704 u64 64),(R u68 Z167 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z4716,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2032,Z5741,Z2032,Z2032⟩,⟨Z2894,Z6818,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4158 u22 22) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R (R (R Z5149 u22 22) u86 86) u106 106),Z1384,Z1384⟩,⟨Z2242,Z5982,Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z7076,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4310,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u79 Z1595 79),(R (R Z5270 u87 87) u106 106),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2498,Z6253,Z2498,Z2498⟩,⟨Z3317,Z7334,Z3317,Z3317⟩⟩,⟨⟨(R Z911 u86 86),Z4536,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1838 4),Z5474,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2722 53),Z6502,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3563,Z7540,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3577,Z7576,(R u1 Z7 1)⟩,⟨Z917,Z4552,Z917,Z917⟩,⟨(R u68 Z1857 68),Z5493,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z6526,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3795,Z7733,(R u68 Z172 68)⟩,⟨(R (R Z1234 u86 86) u96 96),(R (R (R Z5059 u22 22) u86 86) u87 87),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2039,(R Z5759 u106 106),Z2039,Z2039⟩,⟨Z2899,(R Z6828 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z440,(R (R Z4166 u22 22) u86 86),Z440,Z440⟩,⟨Z1391,(R (R (R Z5155 u22 22) u86 86) u106 106),Z1391,Z1391⟩,⟨(R Z2266 u60 60),Z5998,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3085 124),Z7089,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4324,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1609 32),(R Z5283 u87 87),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6274,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3331,(R Z7369 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7617 u64 64),(R u65 Z28 65)⟩,⟨Z970,(R Z4588 u106 106),Z970,Z970⟩,⟨(R u117 Z1914 117),(R Z5550 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),(R Z6566 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3839,(R Z7775 u64 64),(R (R Z253 u14 14) u22 22)⟩,⟨Z1299,(R (R Z5081 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2071,Z5794,Z2071,Z2071⟩,⟨(R u57 Z2928 57),Z6907,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4194 u87 87),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1441 u96 96),(R (R Z5176 u22 22) u86 86),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2346 u110 110),Z6070,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3101 124),Z7131,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z736 79),Z4374,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1698 65),Z5319,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2607,Z6350,Z2607,Z2607⟩,⟨Z3382,Z7429,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3684,Z7654,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1010 68),Z4644,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1971 u110 110),(R Z5670 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z2806,Z6634,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z341 4),Z3883,(R Z7822 u64 64),(R u4 Z341 4)⟩,⟨Z1329,(R (R Z5106 u22 22) u86 86),Z1329,Z1329⟩,⟨(R u121 Z2125 121),Z5831,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),Z6971,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4232 u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1497,(R Z5204 u87 87),Z1497,Z1497⟩,⟨(R u111 Z2432 111),Z6130,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R Z3180 u64 64),Z7192,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z752 79),Z4470,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1762 u106 106),(R Z5374 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,Z6410,Z2661,Z2661⟩,⟨Z3430,Z7459,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3735,(R Z7681 u64 64),(R u4 Z156 4)⟩,⟨Z1137,Z4678,Z1137,Z1137⟩,⟨(R u111 Z2008 111),Z5700,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2859,(R Z6730 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4141 u22 22) u86 86),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1363,(R (R Z5136 u22 22) u86 86),Z1363,Z1363⟩,⟨(R u111 Z2220 111),Z5865,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3011 57),(R Z7021 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4280,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u32 Z1555 32),(R Z5250 u87 87),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2467 46),Z6194,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u111 Z3247 111),Z7248,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u65 Z849 65),Z4506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5417,Z1817,Z1817⟩,⟨(R u124 Z2700 124),Z6462,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3498,Z7506,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,Z7580,(R u1 Z14 1)⟩,⟨Z935,(R Z4560 u106 106),Z935,Z935⟩,⟨(R u68 Z1863 68),Z5508,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2737 117),Z6534,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3801,Z7739,(R u1 Z180 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5064 u22 22) u86 86) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R Z5766 u106 106),Z2052,Z2052⟩,⟨Z2905,Z6839,Z2905,Z2905⟩⟩,⟨⟨Z464,(R (R Z4174 u22 22) u86 86),Z464,Z464⟩,⟨(R u32 Z1395 32),(R (R Z5159 u22 22) u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u124 Z2276 124),Z6022,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3089 124),Z7108,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4336,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1617 32),(R Z5290 u87 87),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6302,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3351,Z7398,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z7634,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4604,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1925,Z5571,Z1925,Z1925⟩,⟨(R u53 Z2755 53),Z6577,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3866,(R Z7790 u64 64),(R u78 Z269 78)⟩,⟨Z1309,(R (R Z5086 u22 22) u86 86),Z1309,Z1309⟩,⟨Z2077,Z5802,Z2077,Z2077⟩,⟨(R u121 Z2932 121),(R Z6931 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4206 u87 87),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1464,(R (R Z5181 u22 22) u86 86),Z1464,Z1464⟩,⟨(R u46 Z2353 46),Z6082,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3105,Z7137,Z3105,Z3105⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4384 u106 106),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1712,Z5325,Z1712,Z1712⟩,⟨Z2611,Z6362,Z2611,Z2611⟩,⟨Z3390,Z7435,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,Z7660,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1016 68),Z4652,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1975 u110 110),Z5681,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2810 53),Z6654,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3910,Z7835,(R u4 Z351 4)⟩,⟨Z1336,(R (R Z5110 u22 22) u86 86),Z1336,Z1336⟩,⟨(R u46 Z2147 46),Z5839,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2952 57),Z6977,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4250 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1501 32),(R (R Z5212 u87 87) u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6145,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3206,Z7217,Z3206,Z3206⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4476 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1770,(R Z5380 u106 106),Z1770,Z1770⟩,⟨Z2666,Z6422,Z2666,Z2666⟩,⟨Z3446,Z7472,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3760,Z7691,(R u68 Z160 68)⟩,⟨Z1153,Z4692,Z1153,Z1153⟩,⟨(R u111 Z2012 111),(R Z5712 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2883 u64 64),Z6742,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4148 u22 22) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R (R Z5141 u22 22) u86 86),Z1372,Z1372⟩,⟨Z2225,Z5954,Z2225,Z2225⟩,⟨(R u57 Z3015 57),(R Z7036 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4291,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1562 32),(R Z5260 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2485 111),Z6214,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3292,Z7259,Z3292,Z3292⟩⟩,⟨⟨(R Z885 u22 22),(R Z4516 u106 106),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1827 4),Z5430,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2705,Z6486,Z2705,Z2705⟩,⟨Z3505,Z7520,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3593,Z7588,(R u65 Z20 65)⟩,⟨Z942,(R Z4568 u106 106),Z942,Z942⟩,⟨(R u53 Z1874 53),Z5526,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z6542,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3826,Z7749,(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5071 u22 22) u86 86) u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2058,(R Z5772 u106 106),Z2058,Z2058⟩,⟨Z2909,Z6857,Z2909,Z2909⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4182 u22 22) u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u32 Z1406 32),(R (R Z5166 u22 22) u86 86),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2290 u106 106),Z6034,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3093 124),Z7118,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4344,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5296 u87 87),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2577,Z6314,Z2577,Z2577⟩,⟨Z3357,Z7418,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3642,(R Z7642 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4624,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u46 Z1939 46),Z5586,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2761 53),(R Z6600 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3875,(R Z7802 u64 64),(R Z303 u15 15)⟩,⟨Z1316,(R (R Z5094 u22 22) u86 86),Z1316,Z1316⟩,⟨Z2081,Z5816,Z2081,Z2081⟩,⟨(R u121 Z2936 121),Z6941,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4216 u87 87) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R (R Z5186 u22 22) u86 86),Z1473,Z1473⟩,⟨(R u46 Z2360 46),Z6102,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7150,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4396,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1736,Z5352,Z1736,Z1736⟩,⟨Z2635,Z6378,Z2635,Z2635⟩,⟨Z3417,Z7442,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3719,Z7667,(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),Z4659,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1984,Z5686,Z1984,Z1984⟩,⟨(R u53 Z2820 53),Z6682,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4122 u22 22) u86 86) u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1340,(R (R Z5127 u22 22) u86 86),Z1340,Z1340⟩,⟨(R u46 Z2154 46),Z5846,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2956 57),Z6992,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4258,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5221 u87 87),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z6166 u64 64),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨Z3211,Z7228,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z791 79),Z4484,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1788,Z5396,Z1788,Z1788⟩,⟨Z2689,Z6442,Z2689,Z2689⟩,⟨Z3472,(R Z7482 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3778,Z7699,(R u68 Z164 68)⟩,⟨(R u32 Z1191 32),Z4707,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2026,Z5734,Z2026,Z2026⟩,⟨Z2891,Z6785,Z2891,Z2891⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4154 u22 22) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R (R Z5146 u22 22) u86 86),Z1377,Z1377⟩,⟨(R u111 Z2234 111),Z5970,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7053,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z638 79),Z4300,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1571,(R Z5264 u87 87),Z1571,Z1571⟩,⟨(R u111 Z2489 111),Z6238,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨(R u124 Z3302 124),Z7300,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z890 u22 22),Z4526,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1834 4),(R Z5469 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2710 124),(R Z6492 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3540,(R Z7530 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3603,Z7597,(R u65 Z24 65)⟩,⟨(R Z966 u87 87),(R Z4576 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1903 117),Z5534,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z6550,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z225,Z3832,Z7761,Z225⟩,⟨(R u121 Z1279 121),(R (R Z5077 u22 22) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2066,(R Z5782 u106 106),Z2066,Z2066⟩,⟨(R u57 Z2918 57),(R Z6883 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z517,(R (R Z4186 u22 22) u86 86),Z517,Z517⟩,⟨(R u124 Z1429 124),(R (R Z5171 u22 22) u86 86),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2321 u47 47),Z6054,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u124 Z3097 124),Z7123,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u79 Z732 79),Z4356,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u1 Z1663 1),(R Z5305 u87 87),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,Z6330,Z2598,Z2598⟩,⟨Z3375,Z7425,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3649,Z7647,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),Z4632,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1962,(R Z5664 u106 106),Z1962,Z1962⟩,⟨(R u117 Z2784 117),Z6622,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z334,Z3879,Z7810,Z334⟩,⟨Z1322,(R (R Z5101 u22 22) u86 86),Z1322,Z1322⟩,⟨(R u57 Z2089 57),Z5821,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2940 121),Z6961,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4224 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1479,(R Z5197 u87 87),Z1479,Z1479⟩,⟨(R u111 Z2428 111),Z6118,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7172 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z748 79),Z4408,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1744,Z5366,Z1744,Z1744⟩,⟨Z2649,(R Z6400 u64 64),Z2649,Z2649⟩,⟨Z3424,Z7448,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3727,Z7673,(R u4 Z152 4)⟩,⟨Z1130,Z4670,Z1130,Z1130⟩,⟨(R Z2001 u47 47),Z5691,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2834 117),(R Z6712 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4130 u22 22) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1347,(R (R Z5131 u22 22) u86 86),Z1347,Z1347⟩,⟨(R Z2212 u47 47),Z5855,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2977 121),Z7003,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4272,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1545 78),(R Z5233 u87 87),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6182,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7238,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,Z5406,Z1813,Z1813⟩,⟨Z2693,Z6453,Z2693,Z2693⟩,⟨Z3489,(R Z7500 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3789,Z7706,(R u68 Z168 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z4730,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2033,Z5745,Z2033,Z2033⟩,⟨Z2895,Z6819,Z2895,Z2895⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4160 u22 22) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,(R (R (R Z5150 u22 22) u86 86) u106 106),Z1387,Z1387⟩,⟨Z2243,Z5986,Z2243,Z2243⟩,⟨(R u121 Z3040 121),Z7077,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4312,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u79 Z1598 79),(R (R Z5271 u87 87) u106 106),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2499,Z6254,Z2499,Z2499⟩,⟨Z3318,(R Z7342 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z913 u86 86),Z4538,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1848 68),Z5476,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6506,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3564,Z7567,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3579,(R Z7577 u64 64),(R u1 Z9 1)⟩,⟨Z922,(R Z4554 u106 106),Z922,Z922⟩,⟨(R u68 Z1859 68),Z5494,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2732 53),(R Z6530 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3797,Z7734,(R u68 Z173 68)⟩,⟨Z1235,(R (R (R Z5061 u22 22) u86 86) u87 87),Z1235,Z1235⟩,⟨Z2044,(R Z5761 u106 106),Z2044,Z2044⟩,⟨Z2902,Z6829,Z2902,Z2902⟩⟩,⟨⟨Z456,(R (R Z4169 u22 22) u86 86),Z456,Z456⟩,⟨Z1392,(R (R (R Z5156 u22 22) u86 86) u106 106),Z1392,Z1392⟩,⟨(R Z2267 u60 60),Z6002,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3086 124),Z7093,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4328,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1611 32),(R Z5284 u87 87),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6286,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3337,(R Z7382 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,Z7618,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4592,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1917 117),Z5552,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),(R Z6567 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3841,(R Z7781 u64 64),(R (R Z254 u14 14) u22 22)⟩,⟨Z1300,(R (R Z5082 u22 22) u86 86),Z1300,Z1300⟩,⟨Z2072,Z5795,Z2072,Z2072⟩,⟨(R u57 Z2929 57),Z6910,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4196 u87 87),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1447,(R (R Z5177 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u46 Z2349 46),Z6074,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 Z3102 124),Z7132,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u79 Z737 79),Z4376,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u65 Z1700 65),Z5320,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2608,Z6354,Z2608,Z2608⟩,⟨Z3384,Z7432,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3686,Z7655,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1012 68),Z4648,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1972 u110 110),(R Z5671 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2807 53),Z6646,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3884,Z7825,(R u4 Z345 4)⟩,⟨Z1330,(R (R Z5107 u22 22) u86 86),Z1330,Z1330⟩,⟨(R u121 Z2126 121),Z5833,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),Z6972,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4234 u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1498,(R Z5206 u87 87),Z1498,Z1498⟩,⟨(R u111 Z2433 111),Z6134,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3197,Z7196,Z3197,Z3197⟩⟩,⟨⟨Z758,Z4472,Z758,Z758⟩,⟨(R Z1763 u106 106),(R Z5375 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,Z6414,Z2662,Z2662⟩,⟨Z3441,(R Z7460 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3739,(R Z7687 u64 64),(R u4 Z157 4)⟩,⟨Z1141,Z4686,Z1141,Z1141⟩,⟨Z2009,Z5703,Z2009,Z2009⟩,⟨Z2878,Z6733,Z2878,Z2878⟩⟩,⟨⟨Z384,(R (R Z4142 u22 22) u86 86),Z384,Z384⟩,⟨Z1364,(R (R Z5137 u22 22) u86 86),Z1364,Z1364⟩,⟨(R u111 Z2221 111),Z5868,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3012 57),Z7022,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4286,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1557 32),(R Z5251 u87 87),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2469 46),Z6202,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u111 Z3256 111),Z7251,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u65 Z851 65),Z4508,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5421 u106 106),Z1818,Z1818⟩,⟨(R u124 Z2701 124),Z6466,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3500,Z7510,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3587,Z7582,(R u1 Z15 1)⟩,⟨Z938,(R Z4564 u106 106),Z938,Z938⟩,⟨(R u68 Z1864 68),Z5521,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2738 117),Z6537,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3803,(R Z7740 u64 64),(R u1 Z186 1)⟩,⟨(R u121 Z1265 121),(R (R (R Z5065 u22 22) u86 86) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2053,(R Z5768 u106 106),Z2053,Z2053⟩,⟨Z2906,(R Z6847 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4175 u22 22) u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1396,(R (R Z5163 u22 22) u86 86),Z1396,Z1396⟩,⟨(R u124 Z2278 124),(R Z6026 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3090 124),Z7109,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z695 78),Z4338,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1618 32),(R Z5291 u87 87),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6306,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3352,Z7399,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,Z7635,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4608,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u46 Z1935 46),Z5575,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2756 53),Z6578,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3868,(R Z7796 u64 64),(R Z277 u86 86)⟩,⟨Z1310,(R (R Z5087 u22 22) u86 86),Z1310,Z1310⟩,⟨Z2078,Z5805,Z2078,Z2078⟩,⟨(R u121 Z2933 121),Z6934,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z543,(R Z4210 u87 87),Z543,Z543⟩,⟨Z1469,(R (R Z5182 u22 22) u86 86),Z1469,Z1469⟩,⟨(R u46 Z2354 46),Z6094,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7140,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4388,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1729,Z5329,Z1729,Z1729⟩,⟨Z2613,Z6370,Z2613,Z2613⟩,⟨Z3412,Z7437,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,Z7661,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1018,Z4654,Z1018,Z1018⟩,⟨(R Z1976 u110 110),Z5682,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2817 53),Z6666,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3914,(R Z7836 u64 64),(R u4 Z352 4)⟩,⟨Z1337,(R (R Z5111 u22 22) u86 86),Z1337,Z1337⟩,⟨(R u46 Z2148 46),Z5841,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u57 Z2953 57),(R Z6981 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4252 u87 87),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1504 32),(R Z5214 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6146,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R Z3207 u110 110),Z7220,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4478,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1773,(R Z5381 u106 106),Z1773,Z1773⟩,⟨Z2667,Z6425,Z2667,Z2667⟩,⟨Z3469,(R Z7473 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3762,Z7692,(R u68 Z161 68)⟩,⟨Z1182,Z4702,Z1182,Z1182⟩,⟨(R u111 Z2014 111),(R Z5715 u106 106),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2884 u64 64),Z6781,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4149 u22 22) u86 86) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R Z5142 u22 22) u86 86),Z1373,Z1373⟩,⟨(R u111 Z2228 111),Z5958,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7038,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4292,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1564,(R Z5261 u87 87),Z1564,Z1564⟩,⟨(R u111 Z2486 111),Z6226,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨(R u124 Z3295 124),(R Z7264 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R Z887 u22 22),Z4520,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1828 4),Z5446,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2706 124),(R Z6489 u64 64),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3506,Z7522,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,Z7590,(R u65 Z21 65)⟩,⟨Z943,(R Z4570 u106 106),Z943,Z943⟩,⟨(R u53 Z1879 53),Z5528,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2742 117),Z6545,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3828,(R Z7753 u64 64),(R u65 Z207 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5072 u22 22) u86 86) u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2059,(R Z5773 u106 106),Z2059,Z2059⟩,⟨Z2910,Z6861,Z2910,Z2910⟩⟩,⟨⟨Z493,(R (R Z4183 u22 22) u86 86),Z493,Z493⟩,⟨(R Z1418 u60 60),(R (R Z5167 u22 22) u86 86),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2295,Z6042,Z2295,Z2295⟩,⟨(R u124 Z3094 124),Z7119,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4346,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5297 u87 87),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2581,Z6318,Z2581,Z2581⟩,⟨Z3359,Z7421,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3644,Z7643,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4626,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u46 Z1942 46),Z5661,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2780 117),Z6602,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3876,Z7803,(R Z306 u15 15)⟩,⟨Z1317,(R (R Z5095 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2082,Z5817,Z2082,Z2082⟩,⟨(R u121 Z2937 121),(R Z6945 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4218 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1474,(R (R Z5188 u22 22) u86 86),Z1474,Z1474⟩,⟨(R u46 Z2362 46),Z6106,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7157 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z745 79),Z4400,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1738,(R Z5353 u106 106),Z1738,Z1738⟩,⟨Z2639,Z6382,Z2639,Z2639⟩,⟨Z3418,(R Z7443 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3721,Z7668,(R u4 Z145 4)⟩,⟨(R u117 Z1067 117),Z4660,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,Z5687,Z1990,Z1990⟩,⟨(R u53 Z2821 53),(R Z6686 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4124 u22 22) u86 86) u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1341,(R (R (R Z5128 u22 22) u86 86) u106 106),Z1341,Z1341⟩,⟨Z2189,Z5848,Z2189,Z2189⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6994,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4260,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1532 78),(R Z5223 u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z6168 u64 64),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7229,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z793 79),Z4486,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1789,Z5399,Z1789,Z1789⟩,⟨(R Z2690 u60 60),(R Z6446 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3473,(R Z7488 u64 64),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3780,Z7700,(R u68 Z165 68)⟩,⟨(R u32 Z1202 32),Z4708,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2030,Z5737,Z2030,Z2030⟩,⟨Z2892,Z6787,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4156 u22 22) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R (R Z5147 u22 22) u86 86),Z1378,Z1378⟩,⟨Z2235,Z5974,Z2235,Z2235⟩,⟨(R u121 Z3036 121),Z7070,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z639 79),Z4306,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u79 Z1591 79),(R Z5266 u87 87),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u111 Z2490 111),Z6246,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨(R u124 Z3307 124),Z7302,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨Z899,Z4528,Z899,Z899⟩,⟨(R u4 Z1836 4),(R Z5471 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2715,Z6493,Z2715,Z2715⟩,⟨Z3543,Z7534,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7599,(R u65 Z25 65)⟩,⟨Z967,(R Z4582 u106 106),Z967,Z967⟩,⟨(R u117 Z1905 117),Z5535,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2747 117),Z6561,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z228,Z3833,(R Z7762 u64 64),Z228⟩,⟨(R u121 Z1280 121),(R (R (R Z5078 u22 22) u86 86) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,(R Z5784 u106 106),Z2067,Z2067⟩,⟨(R u57 Z2920 57),Z6895,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4188 u22 22) u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u124 Z1430 124),(R (R Z5172 u22 22) u86 86),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u111 Z2332 111),Z6058,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u124 Z3098 124),Z7126,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u79 Z733 79),Z4364,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1689 65),(R Z5312 u87 87),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2599,Z6342,Z2599,Z2599⟩,⟨Z3376,Z7426,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3651,(R Z7651 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),Z4634,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1963,(R Z5665 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2785 117),(R Z6626 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3880,(R Z7817 u64 64),(R u4 Z335 4)⟩,⟨Z1325,(R (R Z5103 u22 22) u86 86),Z1325,Z1325⟩,⟨(R u57 Z2095 57),Z5822,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2941 121),Z6964,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4226 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1481,(R Z5199 u87 87),Z1481,Z1481⟩,⟨(R u111 Z2429 111),Z6122,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3158,Z7173,Z3158,Z3158⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4416,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1750,Z5368,Z1750,Z1750⟩,⟨Z2658,Z6402,Z2658,Z2658⟩,⟨Z3425,Z7451,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3729,Z7676,(R u4 Z153 4)⟩,⟨Z1132,Z4672,Z1132,Z1132⟩,⟨(R Z2003 u47 47),Z5692,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2835 117),Z6716,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4132 u22 22) u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,(R (R Z5132 u22 22) u86 86),Z1349,Z1349⟩,⟨(R Z2215 u47 47),Z5856,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2979 121),(R Z7008 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4274 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5234 u87 87),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u111 Z2448 111),Z6186,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R Z3237 u47 47),Z7242,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u65 Z840 65),Z4496,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z5407,Z1814,Z1814⟩,⟨(R u124 Z2694 124),Z6454,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3491,Z7501,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3792,Z7707,(R u68 Z169 68)⟩,⟨(R (R Z1231 u86 86) u87 87),Z4731,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2035,Z5748,Z2035,Z2035⟩,⟨Z2896,Z6820,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4162 u22 22) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R (R (R Z5151 u22 22) u86 86) u106 106),Z1388,Z1388⟩,⟨Z2247,Z5989,Z2247,Z2247⟩,⟨(R u121 Z3041 121),Z7080,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4314,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R (R Z5275 u87 87) u106 106),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2506 u110 110),Z6258,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3319,Z7347,Z3319,Z3319⟩⟩,⟨⟨Z914,Z4540,Z914,Z914⟩,⟨(R u68 Z1851 68),Z5480,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6509,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3566,Z7568,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36157 ok36157)
