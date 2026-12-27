import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s22093 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126455514972206) (lf 286725) (lf 286725)) (node (lf 11745452171) (lf 140752723574840) (lf 11745452171) (lf 11745452171)) (node (lf 48933972254741) (lf 1153018272636338212) (lf 48933972254741) (lf 48933972254741)) (lf 14020088513050675347516)) (node (node (lf 13624254603) (lf 12483264570) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337380) (lf 999903580276899852) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712289) (lf 1153040264479834172) (lf 1712289) (lf 1712289)) (lf 3424567)) (node (node (lf 118209782145171) (lf 15301836900) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911276699) (lf 8191029990041315360788) (lf 105015911276699) (lf 105015911276699)) (lf 893027) (lf 3539307)) (node (node (lf 1319065) (lf 1022405086678351898) (lf 1319065) (lf 1319065)) (node (lf 1646665) (lf 8191102050933888303130) (lf 1646665) (lf 1646665)) (lf 132506789224625) (lf 117656670355540))) (node (node (node (lf 1335443) (lf 1026919677798547508) (lf 1335443) (lf 1335443)) (node (lf 11142328842871013425166) (lf 1022425980218163268) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 135804250415303) (lf 1153022670817132582) (lf 135804250415303) (lf 135804250415303)) (lf 9445881521099197104318)) (node (node (lf 783705509597364358) (lf 1144046255204073548) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857885867424645268) (lf 1153003977508569102) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 107598678076773038304280644) (lf 3490115)) (node (node (lf 10268893333) (lf 1022407284762116108) (lf 10268893333) (lf 10268893333)) (node (lf 1024061) (lf 7674692292762348781588) (lf 1024061) (lf 1024061)) (lf 1958115) (lf 3416479)) (node (node (lf 8412526037914533249156) (lf 1022420480244023328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 8560289133987883630618) (lf 14564270277) (lf 14564270277)) (lf 111830139851395718072385586) (lf 1035953267681312868))) (node (node (node (lf 1171591) (lf 100061598548022) (lf 1171591) (lf 1171591)) (node (lf 401455) (lf 1044959922616074328) (lf 401455) (lf 401455)) (node (lf 1549287205854838808) (lf 7969840213335401267248) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3195149)) (node (node (lf 10805715085) (lf 16107044948) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 8191075022739054264334) (lf 105015642742935) (lf 105015642742935)) (lf 57731273252903) (lf 3260753)) (node (node (lf 12684894363) (lf 1022413881966198798) (lf 12684894363) (lf 12684894363)) (node (lf 3825606689) (lf 855771900197208086) (lf 3825606689) (lf 3825606689)) (lf 1024109) (lf 98961684070407)) (node (node (lf 6715398561535624495238) (lf 1022431475628900388) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027415751) (lf 8191147090228696973344) (lf 14027415751) (lf 14027415751)) (lf 2007157) (lf 17046683653))) (node (node (node (lf 1253509) (lf 12482871354) (lf 1253509) (lf 1253509)) (node (lf 12282405043) (lf 7674566187574735667212) (lf 12282405043) (lf 12282405043)) (node (lf 17114587351) (lf 855787295641927736) (lf 17114587351) (lf 17114587351)) (lf 3260711)) (node (node (lf 12013756563) (lf 1080981566635507798) (lf 12013756563) (lf 12013756563)) (node (lf 101717107974313) (lf 7969840194643703595022) (lf 101717107974313) (lf 101717107974313)) (lf 62129454243881) (lf 3490139)) (node (node (lf 1548437) (lf 1022420479438716948) (lf 1548437) (lf 1548437)) (node (lf 97926681115941660810297348) (lf 8191201127926667378710) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17114718383) (lf 102263507550266)) (node (node (lf 11879653543) (lf 124807321878576) (lf 11879653543) (lf 11879653543)) (node (lf 1712209) (lf 7969930276531855818784) (lf 1712209) (lf 1712209)) (lf 17114783975) (lf 95665833738286)))) (node (node (node (node (lf 548899) (lf 9372026949020989390894) (lf 548899) (lf 548899)) (node (lf 2885984269) (lf 1022431477239513148) (lf 2885984269) (lf 2885984269)) (node (lf 52232775721031) (lf 7231970443788607258660) (lf 52232775721031) (lf 52232775721031)) (lf 1720444884832141406)) (node (node (lf 11476885643) (lf 688204) (lf 11476885643) (lf 11476885643)) (node (lf 103916265447589) (lf 5903624714399380570126) (lf 103916265447589) (lf 103916265447589)) (node (lf 17248755873) (lf 140752388079710) (lf 17248755873) (lf 17248755873)) (lf 3277113)) (node (node (lf 963870386017198214) (lf 15436054630) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150619963546) (lf 6789122476433113088020) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1007727) (lf 3457393)) (node (node (lf 11208532131) (lf 1022420479841370138) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 8191147086930162090010) (lf 7047028807) (lf 7047028807)) (lf 8892402629997261095088) (lf 688135))) (node (node (node (lf 106501) (lf 12080332852) (lf 106501) (lf 106501)) (node (lf 97318524477583) (lf 1044959921273897028) (lf 97318524477583) (lf 97318524477583)) (node (lf 118211661586583) (lf 1153024869840420902) (lf 118211661586583) (lf 118211661586583)) (lf 3162371)) (node (node (lf 3288473615) (lf 117653784674388) (lf 3288473615) (lf 3288473615)) (node (lf 11437233557518980268054) (lf 6493947546356924235790) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 130307766132901) (lf 3260741)) (node (node (lf 12416393365) (lf 1022420478901846028) (lf 12416393365) (lf 12416393365)) (node (lf 105015911309487) (lf 5903651740395191353366) (lf 105015911309487) (lf 105015911309487)) (lf 1859755) (lf 3539325)) (node (node (lf 30239321546787) (lf 1022424878290599968) (lf 30239321546787) (lf 30239321546787)) (node (lf 15638143177) (lf 7674584212968361459744) (lf 15638143177) (lf 15638143177)) (lf 2007251) (lf 15301927012))) (node (node (node (lf 204817) (lf 117659958689846) (lf 204817) (lf 204817)) (node (lf 925745) (lf 5682236762817187397644) (lf 925745) (lf 925745)) (node (lf 119311374549144) (lf 972881984928546864) (lf 119311374549144) (lf 119311374549144)) (lf 3195157)) (node (node (lf 14027071633) (lf 139646433460308) (lf 14027071633) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 6936723447322287325198) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 135805324288199) (lf 3490133)) (node (node (lf 1269909) (lf 1022424877082640398) (lf 1269909) (lf 1269909)) (node (lf 175925618933792) (lf 6936723451720333836310) (lf 175925618933792) (lf 175925618933792)) (lf 7584210991) (lf 12080701492)) (node (node (lf 8486322024707295297670) (lf 1022413883576811558) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027382927) (lf 7674674284960909033504) (lf 14027382927) (lf 14027382927)) (lf 7852564565) (lf 139646903238780))) (node (node (node (lf 1384593) (lf 12482936890) (lf 1384593) (lf 1384593)) (node (lf 12550856883) (lf 1153011673955860492) (lf 12550856883) (lf 12550856883)) (node (lf 1827025) (lf 999903583229689912) (lf 1827025) (lf 1827025)) (lf 3440941)) (node (node (lf 46732801122323) (lf 1144031961553010774) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717040857240) (lf 999903580411117582) (lf 101717040857240) (lf 101717040857240)) (lf 132506789404901) (lf 3375461)) (node (node (lf 2214813711) (lf 1044959918052671508) (lf 2214813711) (lf 2214813711)) (node (lf 125357748953220) (lf 8191237156723686408214) (lf 125357748953220) (lf 125357748953220)) (lf 62129454063665) (lf 12482723845)) (node (node (lf 12416524453) (lf 1022435874480783408) (lf 12416524453) (lf 12416524453)) (node (lf 16174948553) (lf 8191327234213792120864) (lf 16174948553) (lf 16174948553)) (lf 16577781943) (lf 11677630510)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (node (lf 4094042125) (lf 140752723607612) (lf 4094042125) (lf 4094042125)) (node (lf 52232641372183) (lf 999903581887512612) (lf 52232641372183) (lf 52232641372183)) (lf 141304358953151)) (node (node (lf 5167521805) (lf 14362001484) (lf 5167521805) (lf 5167521805)) (node (lf 134702591025317) (lf 1153002877996924942) (lf 134702591025317) (lf 134702591025317)) (lf 843875) (lf 3473723)) (node (node (lf 3825410071) (lf 139654083887216) (lf 3825410071) (lf 3825410071)) (node (lf 4094124085) (lf 7969714097152671875092) (lf 4094124085) (lf 4094124085)) (lf 811051) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 1022435873004388378) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 8191183115727181119514) (lf 5973352521) (lf 5973352521)) (lf 974965) (lf 14362386518))) (node (node (node (lf 1155205) (lf 126455917625396) (lf 1155205) (lf 1155205)) (node (lf 96218744414351) (lf 1130525565549002822) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 855785096081768496) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3547567)) (node (node (lf 5435957261) (lf 1144031961552699476) (lf 5435957261) (lf 5435957261)) (node (lf 101717107957911) (lf 7969687072256372719630) (lf 101717107957911) (lf 101717107957911)) (lf 134706081079461) (lf 3227975)) (node (node (lf 14564139161) (lf 1022435872064864268) (lf 14564139161) (lf 14564139161)) (node (lf 105015844192430) (lf 855768601662275606) (lf 105015844192430) (lf 105015844192430)) (lf 7584194661) (lf 3441023)) (node (node (lf 88859811120682653817520134) (lf 1130525562998865952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107521035) (lf 8560036935707285307424) (lf 6107521035) (lf 6107521035)) (lf 2023635) (lf 1144040758115811430))) (node (node (node (lf 598041) (lf 125356540198966) (lf 598041) (lf 598041)) (node (lf 131953275027600) (lf 8190993956846249820172) (lf 131953275027600) (lf 131953275027600)) (node (lf 12765696388194831515674) (lf 8191246178216592326704) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162391)) (node (node (lf 1812111379) (lf 1144031961552732246) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 6936768483318561112078) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9076870068535266394310) (lf 3227993)) (node (node (lf 10805747853) (lf 1044959917650018318) (lf 10805747853) (lf 10805747853)) (node (lf 13356277955) (lf 855780696290361366) (lf 13356277955) (lf 13356277955)) (lf 16175194343) (lf 1144013270459334708)) (node (node (lf 3825541159) (lf 1022424878693253158) (lf 3825541159) (lf 3825541159)) (node (lf 14966939791) (lf 1153022670414479392) (lf 14966939791) (lf 14966939791)) (lf 16443539636) (lf 98967723868206))) (node (node (node (lf 1646761) (lf 9371909862027747311674) (lf 1646761) (lf 1646761)) (node (lf 12550824083) (lf 8191147079233580695564) (lf 12550824083) (lf 12550824083)) (node (lf 17248805081) (lf 8191291218610912624696) (lf 17248805081) (lf 17248805081)) (lf 3408175)) (node (node (lf 12147925139) (lf 126452159529050) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 8191291195521168441358) (lf 1531963) (lf 1531963)) (lf 132506789388457) (lf 3506533)) (node (node (lf 6375612431) (lf 1022420479572934678) (lf 6375612431) (lf 6375612431)) (node (lf 98531217821732469624815622) (lf 1153043560464629782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 141303419363561) (lf 1144016568860000314)) (node (node (lf 15637881001) (lf 140752723509296) (lf 15637881001) (lf 15637881001)) (node (lf 16174948497) (lf 1153043561135718432) (lf 16174948497) (lf 16174948497)) (lf 1007707) (lf 117659421818926)))) (node (node (node (node (lf 1335431) (lf 98961684267060) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 124809469476958) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 1153018272770555942) (lf 119311441748119) (lf 119311441748119)) (lf 140204310257855)) (node (node (lf 3154255887) (lf 15301640268) (lf 3154255887) (lf 3154255887)) (node (lf 9002857885867424759972) (lf 6789077437138304417806) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1859779) (lf 3375425)) (node (node (lf 5972893717) (lf 1022398488668962828) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860085) (lf 6936768486617095995412) (lf 68723570860085) (lf 68723570860085)) (lf 1941731) (lf 3187075)) (node (node (lf 88255274414891845003001860) (lf 1022407286104293408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 1153024869035114522) (lf 14027399367) (lf 14027399367)) (lf 974931) (lf 8322236423))) (node (node (node (lf 122887) (lf 139650057355316) (lf 122887) (lf 122887)) (node (lf 8781505959783715651750) (lf 1022439175163199568) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076798002144061472918) (lf 855787295105056816) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227913)) (node (node (lf 9731956877) (lf 1080989262411497556) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669479) (lf 6789122473134578204686) (lf 135802102669479) (lf 135802102669479)) (lf 8707908163813707907236) (lf 3457357)) (node (node (lf 12550627467) (lf 1022398488803180558) (lf 12550627467) (lf 12550627467)) (node (lf 139650796011694) (lf 1153006177068728342) (lf 139650796011694) (lf 139650796011694)) (lf 8389501029) (lf 11678031918)) (node (node (lf 100617059360931) (lf 1022413883442593828) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388872717) (lf 7231916398394055458848) (lf 44535388872717) (lf 44535388872717)) (lf 1859795) (lf 1015813))) (node (node (node (lf 1253511) (lf 139650191573046) (lf 1253511) (lf 1253511)) (node (lf 3691421747) (lf 8191029985643268849676) (lf 3691421747) (lf 3691421747)) (node (lf 6376087639) (lf 8191327243009885143088) (lf 6376087639) (lf 6376087639)) (lf 3195173)) (node (node (lf 14161191059) (lf 9371972927815693402198) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 855785093800067086) (lf 3825655849) (lf 3825655849)) (lf 62129454243941) (lf 3359067)) (node (node (lf 1319053) (lf 1022405086275698708) (lf 1319053) (lf 1319053)) (node (lf 1613893) (lf 855785094336938006) (lf 1613893) (lf 1613893)) (lf 17114718439) (lf 12214902838)) (node (node (lf 7046766629) (lf 140752723427366) (lf 7046766629) (lf 7046766629)) (node (lf 999913480043151502) (lf 999903581619077152) (lf 999913480043151502) (lf 999913480043151502)) (lf 7986798679) (lf 102266258800686))) (node (node (node (lf 1812062219) (lf 1026922977944174650) (lf 1812062219) (lf 1812062219)) (node (lf 33538930286613) (lf 8191183108030599725068) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777873) (lf 1153029269363392572) (lf 1777873) (lf 1777873)) (lf 3473717)) (node (node (lf 5838921751) (lf 17046683738) (lf 5838921751) (lf 5838921751)) (node (lf 11585104749883086422042) (lf 1153043559927758862) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1049465172316979368) (lf 3539303)) (node (node (lf 6375530511) (lf 1022439171270885398) (lf 6375530511) (lf 6375530511)) (node (lf 14430036163) (lf 855771900465643546) (lf 14430036163) (lf 14430036163)) (lf 132507057856689) (lf 131948912148487)) (node (node (lf 483371) (lf 1022424879901212728) (lf 483371) (lf 483371)) (node (lf 6107619411) (lf 6936768495413189017636) (lf 6107619411) (lf 6107619411)) (lf 1711436586065756268) (lf 11677679662))))) (node (node (node (node (node (lf 90119) (lf 1035923580129165358) (lf 90119) (lf 90119)) (node (lf 12550758563) (lf 124807321976892) (lf 12550758563) (lf 12550758563)) (node (lf 12544308436063486623812) (lf 7231952429390097743908) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 2089087)) (node (node (lf 10403045515) (lf 139650460008506) (lf 10403045515) (lf 10403045515)) (node (lf 93091568025198314593337364) (lf 8191246158425383026700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2105505) (lf 1153043563014766652) (lf 2105505) (lf 2105505)) (lf 3473719)) (node (node (lf 819738705199775878) (lf 139653278580836) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911211163) (lf 8191048004439824875540) (lf 105015911211163) (lf 105015911211163)) (lf 893003) (lf 3285391)) (node (node (lf 1319057) (lf 1022407285701640218) (lf 1319057) (lf 1319057)) (node (lf 4899528773) (lf 6789194537325686030362) (lf 4899528773) (lf 4899528773)) (lf 141303419117745) (lf 117656804573268))) (node (node (node (lf 1597587) (lf 12080283700) (lf 1597587) (lf 1597587)) (node (lf 105015240155307) (lf 1022431477776384068) (lf 105015240155307) (lf 105015240155307)) (node (lf 119311441649815) (lf 855787294433968166) (lf 119311441649815) (lf 119311441649815)) (lf 9408965512754617893054)) (node (node (lf 1187857) (lf 1015884) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 5903651735997144842254) (lf 1499191) (lf 1499191)) (lf 107598678076773038304280612) (lf 3178821)) (node (node (lf 10805780631) (lf 1022408384273760268) (lf 10805780631) (lf 10805780631)) (node (lf 8389107765) (lf 7969840197942238478356) (lf 8389107765) (lf 8389107765)) (lf 1958091) (lf 3441021)) (node (node (lf 1026919682161262724) (lf 1130506871300915232) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15638012101) (lf 1153043560733065242) (lf 15638012101) (lf 15638012101)) (lf 2023669) (lf 1080989262411497479))) (node (node (node (lf 1237127) (lf 12214435894) (lf 1237127) (lf 1237127)) (node (lf 7583703087) (lf 140752723837016) (lf 7583703087) (lf 7583703087)) (node (lf 1549287205720621080) (lf 8191201142220318539824) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3244301)) (node (node (lf 11879456909) (lf 1144046255204073556) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 1153009475066789902) (lf 135802505322663) (lf 135802505322663)) (lf 108203214782563847118798886) (lf 3342673)) (node (node (lf 1319067) (lf 1022418280012775438) (lf 1319067) (lf 1319067)) (node (lf 175925887434800) (lf 8191075027137100775446) (lf 175925887434800) (lf 175925887434800)) (lf 16175177957) (lf 98962086723591)) (node (node (lf 8486285992611741450374) (lf 1022439172210409508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027415695) (lf 1153018272367902752) (lf 14027415695) (lf 14027415695)) (lf 8389566565) (lf 17046741118))) (node (node (node (lf 1384581) (lf 102262903504954) (lf 1384581) (lf 1384581)) (node (lf 12550840499) (lf 8191075021639542636556) (lf 12550840499) (lf 12550840499)) (node (lf 2089183) (lf 7674692312553558081592) (lf 2089183) (lf 2089183)) (lf 3309863)) (node (node (lf 14161240211) (lf 9372026971011221946454) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974297) (lf 8191201123528620867598) (lf 101717107974297) (lf 101717107974297)) (lf 13282128667113555558440) (lf 3539291)) (node (node (lf 1548429) (lf 1022424877485293588) (lf 1548429) (lf 1548429)) (node (lf 109964384813188) (lf 1153024868766679062) (lf 109964384813188) (lf 109964384813188)) (lf 1958063) (lf 963872580610506759)) (node (node (lf 12416524455) (lf 1022424879364341808) (lf 12416524455) (lf 12416524455)) (node (lf 1513254010118275088) (lf 8191291205416773091360) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 17114783959) (lf 963865983540953134)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11677958190) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4093992973) (lf 1022435875286089788) (lf 4093992973) (lf 4093992973)) (node (lf 65427317923927) (lf 7674692301558441803812) (lf 65427317923927) (lf 65427317923927)) (lf 1720444884832075870)) (node (node (lf 13624369291) (lf 8322187340) (lf 13624369291) (lf 13624369291)) (node (lf 103916265447573) (lf 6936642382528994508814) (lf 103916265447573) (lf 103916265447573)) (node (lf 17248690337) (lf 1153049061109858372) (lf 17248690337) (lf 17248690337)) (lf 3359035)) (node (node (lf 963870385950048390) (lf 139653412798566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224218816401005428890) (lf 6936696429023057936404) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 909387) (lf 3482023)) (node (node (lf 11476967587) (lf 124807321698330) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 1153018271965249562) (lf 5436416069) (lf 5436416069)) (lf 9445818464107209818288) (lf 1106004))) (node (node (node (lf 172037) (lf 98964368736308) (lf 172037) (lf 172037)) (node (lf 105015240155279) (lf 140752723673156) (lf 105015240155279) (lf 105015240155279)) (node (lf 122609976533143) (lf 999903582021730342) (lf 122609976533143) (lf 122609976533143)) (lf 3195139)) (node (node (lf 5435957263) (lf 1080981565829988436) (lf 5435957263) (lf 5435957263)) (node (lf 11437512781245968695334) (lf 6789095451536813932558) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 134705812644037) (lf 3342661)) (node (node (lf 14563877013) (lf 1022424876948422668) (lf 14563877013) (lf 14563877013)) (node (lf 140200551866551) (lf 6493947550754970746902) (lf 140200551866551) (lf 140200551866551)) (lf 1663147) (lf 3359103)) (node (node (lf 56628540203047) (lf 1022431475360464928) (lf 56628540203047) (lf 56628540203047)) (node (lf 8560262142083443769540) (lf 8191093047033168429088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2007219) (lf 1144039658604183652))) (node (node (node (lf 335889) (lf 963870384137617462) (lf 335889) (lf 335889)) (node (lf 132503030849705) (lf 5903597691702104670220) (lf 132503030849705) (lf 132503030849705)) (node (lf 12765696389844703002698) (lf 999903582692818992) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3227925)) (node (node (lf 14027202705) (lf 1080981565830021206) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 8191102044336818536462) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 135805324288167) (lf 3424599)) (node (node (lf 12684845197) (lf 1022425976594284558) (lf 12684845197) (lf 12684845197)) (node (lf 1597507) (lf 8191102048734865047574) (lf 1597507) (lf 1597507)) (lf 8523735143) (lf 1144013269854748677)) (node (node (lf 1384489) (lf 1022418281623388198) (lf 1384489) (lf 1384489)) (node (lf 14966988943) (lf 7969822190140798730272) (lf 14966988943) (lf 14966988943)) (lf 7852564533) (lf 139646433460231))) (node (node (node (lf 1646737) (lf 102262903570490) (lf 1646737) (lf 1646737)) (node (lf 12282388643) (lf 8191102043237306908684) (lf 12282388643) (lf 12282388643)) (node (lf 2105567) (lf 140750240546872) (lf 2105567) (lf 2105567)) (lf 3457325)) (node (node (lf 10182836929063844724740) (lf 1035953265466703962) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 833265998702641304) (lf 140750240202766) (lf 833265998702641304) (lf 833265998702641304)) (lf 132506789404873) (lf 3391845)) (node (node (lf 6375612443) (lf 140752723279892) (lf 6375612443) (lf 6375612443)) (node (lf 1630279) (lf 8191246163922941165590) (lf 1630279) (lf 1630279)) (lf 13577312605488510992464) (lf 12483338298)) (node (node (lf 15637749925) (lf 999895880944042032) (lf 15637749925) (lf 15637749925)) (node (lf 1974481) (lf 8560262115688654241824) (lf 1974481) (lf 1974481)) (lf 16577650871) (lf 95665833803822)))) (node (node (node (node (lf 1597573) (lf 102266661453876) (lf 1597573) (lf 1597573)) (node (lf 4093943821) (lf 140754334220348) (lf 4093943821) (lf 4093943821)) (node (lf 103367511432038389123694614) (lf 8191246171619522560036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304358887615)) (node (node (lf 9887797105876965343236) (lf 126450683035724) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 134702591025301) (lf 5682272792713718054926) (lf 134702591025301) (lf 134702591025301)) (lf 811075) (lf 3506491)) (node (node (lf 5972893719) (lf 1144046255204171888) (lf 5972893719) (lf 5972893719)) (node (lf 499771) (lf 8191075026037589147668) (lf 499771) (lf 499771)) (lf 614443) (lf 3252619)) (node (node (lf 1351717) (lf 1022439171539320858) (lf 1351717) (lf 1351717)) (node (lf 7047094345) (lf 1153022670011826202) (lf 7047094345) (lf 7047094345)) (lf 958547) (lf 1144031961552699399))) (node (node (node (lf 1220741) (lf 9371981916323250487348) (lf 1220741) (lf 1220741)) (node (lf 105015105904783) (lf 1044959921408114758) (lf 105015105904783) (lf 105015105904783)) (node (lf 8191327264458147414166) (lf 7231952435987167510576) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3383707)) (node (node (lf 3288604689) (lf 131948912263252) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091751) (lf 8191048001141289992206) (lf 105015777091751) (lf 105015777091751)) (lf 130307497435301) (lf 3260743)) (node (node (lf 1269787) (lf 1022439170599796748) (lf 1269787) (lf 1269787)) (node (lf 1144019321196298414) (lf 7674539171474529533974) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 8389533805) (lf 3473791)) (node (node (lf 88859811120685952419553286) (lf 1044959918857977888) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1663171) (lf 6789194540624220913696) (lf 1663171) (lf 1663171)) (lf 2023603) (lf 1144040757645852679))) (node (node (node (lf 598057) (lf 126456051843126) (lf 598057) (lf 598057)) (node (lf 1080961229026295952) (lf 5903624713299868942348) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 104576584825607806998102042) (lf 1153030368069730352) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211543)) (node (node (lf 10134659219) (lf 8486529212276024311894) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 8191147080333092323342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076870068535266394278) (lf 3277145)) (node (node (lf 12684894357) (lf 140752723230734) (lf 12684894357) (lf 12684894357)) (node (lf 13624713411) (lf 8191147084731138834454) (lf 13624713411) (lf 13624713411)) (lf 17114734831) (lf 100064484294710)) (node (node (lf 7046766631) (lf 1022425978204897318) (lf 7046766631) (lf 7046766631)) (node (lf 14966907023) (lf 855787294031314976) (lf 14966907023) (lf 14966907023)) (lf 8523800679) (lf 810743598760230958))) (node (node (node (lf 7379454317793767374980) (lf 12482986042) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1482805) (lf 1153018271025725452) (lf 1482805) (lf 1482805)) (node (lf 14967054497) (lf 1153043562746331192) (lf 14967054497) (lf 14967054497)) (lf 3457327)) (node (node (lf 12147957909) (lf 16107044954) (lf 12147957909) (lf 12147957909)) (node (lf 11585104750433446281258) (lf 8191327224318187470862) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 1080992019110461640) (lf 3539301)) (node (node (lf 1812127759) (lf 1022424877619511318) (lf 1812127759) (lf 1812127759)) (node (lf 12027736550504451858438) (lf 6493974574551758274586) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 141303419363505) (lf 1144016568389681159)) (node (node (lf 8560118009301034123428) (lf 140754334122032) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1728595) (lf 1153049058693939232) (lf 1728595) (lf 1728595)) (lf 1007675) (lf 963865986091106350)))) (node (node (node (node (lf 1204363) (lf 12080218164) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 138003609010270) (lf 26941189316623) (lf 26941189316623)) (node (lf 122610110881991) (lf 7231952430489609371686) (lf 122610110881991) (lf 122610110881991)) (lf 9445881521099734106334)) (node (node (lf 9731956875) (lf 15435874380) (lf 9731956875) (lf 9731956875)) (node (lf 9002857885867424759956) (lf 6936651389728249266190) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1859747) (lf 3408193)) (node (node (lf 3825475609) (lf 1022399588180606988) (lf 3825475609) (lf 3825475609)) (node (lf 8389107771) (lf 1153018271562596372) (lf 8389107771) (lf 8389107771)) (lf 2056429) (lf 3219847)) (node (node (lf 125906229436579) (lf 792721501991600160) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 999903581216423962) (lf 14564270279) (lf 14564270279)) (lf 974899) (lf 139646903238746))) (node (node (node (lf 188423) (lf 1144013269855338548) (lf 188423) (lf 188423)) (node (lf 8781442908838841073806) (lf 1044959922079203408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798001593970114710) (lf 7231970450385677025328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260681)) (node (node (lf 10805715087) (lf 15301640276) (lf 10805715087) (lf 10805715087)) (node (lf 135802102669463) (lf 6936696425724523053070) (lf 135802102669463) (lf 135802102669463)) (lf 9003056068993060733092) (lf 3490125)) (node (node (lf 102264984453258) (lf 1022399588314824718) (lf 102264984453258) (lf 102264984453258)) (node (lf 4094107697) (lf 6493974572352735019030) (lf 4094107697) (lf 4094107697)) (lf 7315693645) (lf 1144009971790233646)) (node (node (lf 127005338427555) (lf 1022418281489170468) (lf 127005338427555) (lf 127005338427555)) (node (lf 59928820162573) (lf 7305703374689027883040) (lf 59928820162573) (lf 59928820162573)) (lf 1859763) (lf 1089660))) (node (node (node (lf 1384583) (lf 1144014369366966326) (lf 1384583) (lf 1384583)) (node (lf 3959857203) (lf 6051252709085342334988) (lf 3959857203) (lf 3959857203)) (node (lf 8523604059) (lf 1153040263674527792) (lf 8523604059) (lf 8523604059)) (lf 3260709)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (node (lf 3825655833) (lf 8191183109130111352846) (lf 3825655833) (lf 3825655833)) (lf 57731273498697) (lf 3391835)) (node (node (lf 1548449) (lf 1022407285298987028) (lf 1548449) (lf 1548449)) (node (lf 55530505183301) (lf 8191183113528157863958) (lf 55530505183301) (lf 55530505183301)) (lf 1958119) (lf 12214255623)) (node (node (lf 3825606697) (lf 1022418282294476848) (lf 3825606697) (lf 3825606697)) (node (lf 1071978771065159822) (lf 140750240350240) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 7986798647) (lf 9371783754641110941742))) (node (node (node (lf 9597722763) (lf 126456320278586) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 1153022669072302092) (lf 31339638464533) (lf 31339638464533)) (node (lf 2105561) (lf 8191246184813662093372) (lf 2105561) (lf 2105561)) (lf 3522869)) (node (node (lf 84023517546404981246148614) (lf 139646433460314) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105016045559987) (lf 1153049057485979662) (lf 105016045559987) (lf 105016045559987)) (lf 1080992019110232232) (lf 3309929)) (node (node (lf 1318945) (lf 1130525562327777302) (lf 1318945) (lf 1318945)) (node (lf 15503777987) (lf 8191075029336124031002) (lf 15503777987) (lf 15503777987)) (lf 141303419347121) (lf 1089612)) (node (node (lf 3959808043) (lf 1022431476971077688) (lf 3959808043) (lf 3959808043)) (node (lf 14430134467) (lf 855780697229885476) (lf 14430134467) (lf 14430134467)) (lf 14020088513050675347516) (lf 95665833852974))))) (node (node (node (node (node (lf 548871) (lf 131953073193006) (lf 548871) (lf 548871)) (node (lf 12550758539) (lf 1022424880169648188) (lf 12550758539) (lf 12550758539)) (node (lf 12544308434414017740820) (lf 7674674287159932289060) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 14093884496544902529118)) (node (node (lf 11476787339) (lf 1144016568390221882) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 5534689832924518449166) (lf 101716973740197) (lf 101716973740197)) (node (lf 17248755921) (lf 1153049060572987452) (lf 17248755921) (lf 17248755921)) (lf 3522871)) (node (node (lf 963853893275631750) (lf 1144039658134405220) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029098) (lf 6051252713483388846100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 892971) (lf 3375473)) (node (node (lf 1335331) (lf 1022413882771505178) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 6936768489915630878746) (lf 5436416071) (lf 5436416071)) (lf 9445818464107210014928) (lf 8926216276))) (node (node (node (lf 1597603) (lf 1144013269855010868) (lf 1597603) (lf 1597603)) (node (lf 97318524510351) (lf 1022435875822960708) (lf 97318524510351) (lf 97318524510351)) (node (lf 135804250415255) (lf 8191201136722760400934) (lf 135804250415255) (lf 135804250415255)) (lf 17249067249)) (node (node (lf 1140973581) (lf 17046683724) (lf 1140973581) (lf 1140973581)) (node (lf 31339772796967) (lf 6051225688587089690638) (lf 31339772796967) (lf 31339772796967)) (lf 107598678076771388835266596) (lf 3195205)) (node (node (lf 12416393367) (lf 1022413881831981068) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 1153024868632461332) (lf 12685107381) (lf 12685107381)) (lf 1958059) (lf 3473789)) (node (node (lf 1026919682362613892) (lf 124807321747488) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14564335817) (lf 6789140497428692369440) (lf 14564335817) (lf 14564335817)) (lf 2056437) (lf 15301910628))) (node (node (node (lf 1368199) (lf 100063880249398) (lf 1368199) (lf 1368199)) (node (lf 7583703087) (lf 1044959923018727518) (lf 7583703087) (lf 7583703087)) (node (lf 14564384969) (lf 8560136023695180660784) (lf 14564384969) (lf 14564384969)) (lf 3260685)) (node (node (lf 14026940557) (lf 1015892) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322647) (lf 8191093037137563779086) (lf 135802505322647) (lf 135802505322647)) (lf 108203214782563297027211302) (lf 3424597)) (node (node (lf 10403094669) (lf 1022420479036063758) (lf 10403094669) (lf 10403094669)) (node (lf 175925887434784) (lf 1153009475603660822) (lf 175925887434784) (lf 175925887434784)) (lf 7584211047) (lf 12080685108)) (node (node (lf 8486322021408760414342) (lf 1044959919126413348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14966988999) (lf 6936804522011184791584) (lf 14966988999) (lf 14966988999)) (lf 8389566549) (lf 17046683655))) (node (node (node (lf 1646725) (lf 1144016568389828666) (lf 1646725) (lf 1646725)) (node (lf 12148170915) (lf 6936714439023520940044) (lf 12148170915) (lf 12148170915)) (node (lf 17114587351) (lf 8191201146618365050936) (lf 17114587351) (lf 17114587351)) (lf 3326247)) (node (node (lf 7748434236364146507923) (lf 14362312790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 833265998702641304) (lf 8560136005003482988558) (lf 833265998702641304) (lf 833265998702641304)) (lf 13282160193960348811304) (lf 3318163)) (node (node (lf 846764701211852940) (lf 1022435872601735188) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1026930679425286276) (lf 999903580947988502) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1974385) (lf 102260621656071)) (node (node (lf 15637749927) (lf 1022425978875985968) (lf 15637749927) (lf 15637749927)) (node (lf 1513271052884049936) (lf 8560226086891635212320) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 17114783927) (lf 95663552102446)))) (node (node (node (node (lf 1138821) (lf 139649654702126) (lf 1138821) (lf 1138821)) (node (lf 4094042149) (lf 1130525564877914172) (lf 4094042149) (lf 4094042149)) (node (lf 52232775720983) (lf 7969840206738331500580) (lf 52232775720983) (lf 52232775720983)) (lf 14093884496544902529118)) (node (node (lf 7453250302387237781643) (lf 139646433132620) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859493557) (lf 855765302590472206) (lf 134702859493557) (lf 134702859493557)) (lf 1153043564894748832) (lf 3391803)) (node (node (lf 1677910037) (lf 1144040757646032998) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 855771900062990356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 909355) (lf 3359091)) (node (node (lf 11476983971) (lf 138001461231642) (lf 11476983971) (lf 11476983971)) (node (lf 5973286981) (lf 6936804518712649908250) (lf 5973286981) (lf 5973286981)) (lf 9445818464106941382832) (lf 139646903238740))) (node (node (node (lf 303109) (lf 125356405981236) (lf 303109) (lf 303109)) (node (lf 131404458762415) (lf 1022435875957178438) (lf 131404458762415) (lf 131404458762415)) (node (lf 135804653068439) (lf 8191246172719034187814) (lf 135804653068439) (lf 135804653068439)) (lf 3416479)) (node (node (lf 2214731789) (lf 14362001492) (lf 2214731789) (lf 2214731789)) (node (lf 11437512781245968695318) (lf 6936669404126758780942) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 134705812644005) (lf 3162439)) (node (node (lf 12416458905) (lf 1022425976460066828) (lf 12416458905) (lf 12416458905)) (node (lf 140200551866543) (lf 6789095455934860443670) (lf 140200551866543) (lf 140200551866543)) (lf 9224444023323630321834) (lf 3383707)) (node (node (lf 88858040197222780681601030) (lf 1022435873407041568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 6789149504627947126816) (lf 1663051) (lf 1663051)) (lf 2056439) (lf 1144039658738401380))) (node (node (node (lf 598033) (lf 12214550582) (lf 598033) (lf 598033)) (node (lf 97318457376912) (lf 6936615359831718608908) (lf 97318457376912) (lf 97318457376912)) (node (lf 12765696389844703002650) (lf 140750240481328) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3277077)) (node (node (lf 1204243) (lf 14362034262) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1153012773601722382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 128108608413863) (lf 3473751)) (node (node (lf 1269901) (lf 1022431474152505358) (lf 1269901) (lf 1269901)) (node (lf 4765294659) (lf 6789194535126662774806) (lf 4765294659) (lf 4765294659)) (lf 7449927727) (lf 1144013270325116980)) (node (node (lf 2751782949) (lf 1022420480646676518) (lf 2751782949) (lf 2751782949)) (node (lf 16040730767) (lf 8191183119025716002848) (lf 16040730767) (lf 16040730767)) (lf 7852433461) (lf 7896017207143898185774))) (node (node (node (lf 1384601) (lf 1144016568389894202) (lf 1384601) (lf 1384601)) (node (lf 12282388627) (lf 6936768482219049484300) (lf 12282388627) (lf 12282388627)) (node (lf 1826977) (lf 8191237175415384080440) (lf 1826977) (lf 1826977)) (lf 3522861)) (node (node (lf 10182981044251920580612) (lf 15301640282) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717040758936) (lf 1153029266276384782) (lf 101717040758936) (lf 101717040758936)) (lf 132506789404841) (lf 3424613)) (node (node (lf 2214780943) (lf 1022405086409916438) (lf 2214780943) (lf 2214780943)) (node (lf 12027664485213765386246) (lf 8191291199919214952470) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 13577312605488510992432) (lf 12482723847)) (node (node (lf 12416589993) (lf 1022439173015715888) (lf 12416589993) (lf 12416589993)) (node (lf 1712273) (lf 1153040262600785952) (lf 1712273) (lf 1712273)) (lf 1024123) (lf 1144009971320127534)))) (node (node (node (node (lf 1138823) (lf 837768495059386420) (lf 1138823) (lf 1138823)) (node (lf 11068532865974057386020) (lf 124807724646468) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 122610110882003) (lf 6936768496512700645414) (lf 122610110882003) (lf 122610110882003)) (lf 141304358756543)) (node (node (lf 79174300680324) (lf 737356) (lf 79174300680324) (lf 79174300680324)) (node (lf 134702322458773) (lf 5903633721598635327502) (lf 134702322458773) (lf 134702322458773)) (lf 1876195) (lf 3522875)) (node (node (lf 2214797333) (lf 17046683772) (lf 2214797333) (lf 2214797333)) (node (lf 8389107771) (lf 1153009475469443092) (lf 8389107771) (lf 8389107771)) (lf 109412288176133264657432618) (lf 3309943)) (node (node (lf 6778331173) (lf 1044959918455324698) (lf 6778331173) (lf 6778331173)) (node (lf 7047159881) (lf 855787293628661786) (lf 7047159881) (lf 7047159881)) (lf 958515) (lf 1089626))) (node (node (node (lf 1351813) (lf 131953475846196) (lf 1351813) (lf 1351813)) (node (lf 105015105872015) (lf 140752723689542) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061571222) (lf 8191183127821809025072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3178761)) (node (node (lf 5436088337) (lf 737364) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091735) (lf 8559982882616152113166) (lf 105015777091735) (lf 105015777091735)) (lf 134705543946405) (lf 3293511)) (node (node (lf 6107389979) (lf 1044959917515800588) (lf 6107389979) (lf 6107389979)) (node (lf 139650796044470) (lf 8191048005539336503318) (lf 139650796044470) (lf 139650796044470)) (lf 7584194637) (lf 3506559)) (node (node (lf 100617059377319) (lf 140752723378208) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663115) (lf 6936768493214165762080) (lf 1663115) (lf 1663115)) (lf 2056419) (lf 1144040758250029158))) (node (node (node (lf 79791760605869320014184452) (lf 131953610063926) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131953274978448) (lf 6051198665889813790732) (lf 131953274978448) (lf 131953274978448)) (node (lf 1826911) (lf 8191291214212866113584) (lf 1826911) (lf 1826911)) (lf 3277079)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1153018271159943182) (lf 1515577) (lf 1515577)) (lf 9076870067985174806694) (lf 3293529)) (node (node (lf 1319061) (lf 140754333843470) (lf 1319061) (lf 1319061)) (node (lf 14161600707) (lf 1153018271696814102) (lf 14161600707) (lf 14161600707)) (lf 1974511) (lf 1080963975053443126)) (node (node (lf 3288670245) (lf 1130525563401519142) (lf 3288670245) (lf 3288670245)) (node (lf 16040648847) (lf 8191201133424225517600) (lf 16040648847) (lf 16040648847)) (lf 8523800663) (lf 9371756733043346669614))) (node (node (node (lf 1812045835) (lf 1144016568389943354) (lf 1812045835) (lf 1812045835)) (node (lf 33538661834773) (lf 6936804511016068513804) (lf 33538661834773) (lf 33538661834773)) (node (lf 14966988961) (lf 999903583498125372) (lf 14966988961) (lf 14966988961)) (lf 3522863)) (node (node (lf 810731505810817156) (lf 1144046255204073562) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104750433446281242) (lf 1153040261392826382) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1080992019110461608) (lf 3359079)) (node (node (lf 6375563287) (lf 1022425977131155478) (lf 6375563287) (lf 6375563287)) (node (lf 14430052551) (lf 6789122479731647971354) (lf 14430052551) (lf 14430052551)) (lf 132507191877809) (lf 117656804573260)) (node (node (lf 1400875) (lf 1022420481854636088) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 6789149506826970382372) (lf 5839167571) (lf 5839167571)) (lf 2089211) (lf 1026916379263713326)))) (node (node (node (node (lf 1335435) (lf 98964368621620) (lf 1335435) (lf 1335435)) (node (lf 11142328842871013457958) (lf 127558584090728) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 135804653084887) (lf 8191183122324250886182) (lf 135804653084887) (lf 135804653084887)) (lf 9445881521099734106302)) (node (node (lf 11745239183) (lf 16107044940) (lf 11745239183) (lf 11745239183)) (node (lf 9002839869819446395028) (lf 855766402102116366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1876069) (lf 3522881)) (node (node (lf 5972959257) (lf 1022401787203895308) (lf 5972959257) (lf 5972959257)) (node (lf 499765) (lf 7674674278363839266836) (lf 499765) (lf 499765)) (lf 1941707) (lf 3375485)) (node (node (lf 810740302977712260) (lf 1022413883174158368) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012103) (lf 140750240301082) (lf 15638012103) (lf 15638012103)) (lf 811059) (lf 139646433181703))) (node (node (node (lf 319495) (lf 102266795671606) (lf 319495) (lf 319495)) (node (lf 8781505959233624260750) (lf 140752723771472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777753) (lf 7305757426680649449520) (lf 1777753) (lf 1777753)) (lf 3293449)) (node (node (lf 11879456911) (lf 15435874388) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841239) (lf 855771899660337166) (lf 105015642841239) (lf 105015642841239)) (lf 9003074083391570215076) (lf 3211601)) (node (node (lf 10805797013) (lf 1022407284896333838) (lf 10805797013) (lf 10805797013)) (node (lf 4094107681) (lf 6789122477532624715798) (lf 4094107681) (lf 4094107681)) (lf 893029) (lf 1144009971319816199)) (node (node (lf 127005875298467) (lf 1022420480512458788) (lf 127005875298467) (lf 127005875298467)) (node (lf 12249124497688531386436) (lf 7674638256163890004000) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1728691) (lf 1015815))) (node (node (node (lf 1646727) (lf 102260219150394) (lf 1646727) (lf 1646727)) (node (lf 3557187619) (lf 6493974566855176880140) (lf 3557187619) (lf 3557187619)) (node (lf 8523604055) (lf 1153043562209460272) (lf 8523604055) (lf 8523604055)) (lf 3326245)) (node (node (lf 12013723795) (lf 1035945570361720918) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 1153022669206519822) (lf 3825639449) (lf 3825639449)) (lf 57731273498665) (lf 3440987)) (node (node (lf 12684796045) (lf 1022413882368851988) (lf 12684796045) (lf 12684796045)) (node (lf 55531042086981) (lf 1153022669743390742) (lf 55531042086981) (lf 55531042086981)) (lf 16040911023) (lf 1144014369366392839)) (node (node (lf 7046897705) (lf 1022420481317765168) (lf 7046897705) (lf 7046897705)) (node (lf 1071978771065127054) (lf 8191237162221244547104) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 7986667575) (lf 95663552036910))) (node (node (node (lf 10403029131) (lf 131953878499386) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864341) (lf 855787292689137676) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777825) (lf 1153030368875036732) (lf 1777825) (lf 1777825)) (lf 3359031)) (node (node (lf 100615582834835) (lf 126459138850916) (lf 100615582834835) (lf 100615582834835)) (node (lf 105016045559979) (lf 5903633724897170210836) (lf 105016045559979) (lf 105016045559979)) (lf 1080992018976014504) (lf 3359083)) (node (node (lf 270361) (lf 1044959918186889238) (lf 270361) (lf 270361)) (node (lf 15503909063) (lf 1153009475872096282) (lf 15503909063) (lf 15503909063)) (lf 132507057660081) (lf 1105996)) (node (node (lf 11745452195) (lf 1022435875017654328) (lf 11745452195) (lf 11745452195)) (node (lf 14430134419) (lf 7231916400593078714404) (lf 14430134419) (lf 14430134419)) (lf 1711436586065756220) (lf 125356003328046))))) (node (node (node (node (node (lf 548875) (lf 1080959576402952238) (lf 548875) (lf 548875)) (node (lf 3288686605) (lf 1022425979681292348) (lf 3288686605) (lf 3288686605)) (node (lf 1761367) (lf 855787294299750436) (lf 1761367) (lf 1761367)) (lf 1720444884832141422)) (node (node (lf 13624270987) (lf 131948912214092) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 5682263785514463297550) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564335777) (lf 999907981678854214) (lf 14564335777) (lf 14564335777)) (lf 3178809)) (node (node (lf 7896026202252887867526) (lf 131956831289446) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 6493974571253223391252) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 909411) (lf 3408241)) (node (node (lf 2617548835) (lf 1022418280818081818) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 855780696558796826) (lf 5973286983) (lf 5973286983)) (lf 9445818464107210014896) (lf 1089620))) (node (node (node (lf 7158066364012550996100) (lf 117659824472116) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 1022439174357893188) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609976631447) (lf 8560136018197622521894) (lf 122609976631447) (lf 122609976631447)) (lf 17249059056)) (node (node (lf 2214731791) (lf 139646433460300) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 6125012664882062114830) (lf 31339772698647) (lf 31339772698647)) (lf 130307766132933) (lf 3227973)) (node (node (lf 14563877015) (lf 1022418279878557708) (lf 14563877015) (lf 14563877015)) (node (lf 12685099188) (lf 999903580813770772) (lf 12685099188) (lf 12685099188)) (lf 1859787) (lf 3506557)) (node (node (lf 1368103) (lf 138001461280800) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 6936714450018637217824) (lf 15638077641) (lf 15638077641)) (lf 2007267) (lf 15301640199))) (node (node (node (lf 1630343) (lf 12214501430) (lf 1630343) (lf 1630343)) (node (lf 7583703081) (lf 140753059471464) (lf 7583703081) (lf 7583703081)) (node (lf 14564384921) (lf 1153024870511509552) (lf 14564384921) (lf 14564384921)) (lf 3178773)) (node (node (lf 11879587985) (lf 17046683732) (lf 11879587985) (lf 11879587985)) (node (lf 135801968320663) (lf 1153011674090078222) (lf 135801968320663) (lf 135801968320663)) (lf 131407277777063) (lf 3473749)) (node (node (lf 12684845205) (lf 124807321600014) (lf 12684845205) (lf 12684845205)) (node (lf 175925887369248) (lf 8191093041535610290198) (lf 175925887369248) (lf 175925887369248)) (lf 8523751535) (lf 12080021511)) (node (node (lf 8486322024707362447494) (lf 140752723410980) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 16040730823) (lf 855785095008026656) (lf 16040730823) (lf 16040730823)) (lf 8389566517) (lf 17046757502))) (node (node (node (lf 1253521) (lf 102260621869114) (lf 1253521) (lf 1253521)) (node (lf 12148170899) (lf 855774098549407756) (lf 12148170899) (lf 12148170899)) (node (lf 1827033) (lf 1153024871048380472) (lf 1827033) (lf 1827033)) (lf 3375405)) (node (node (lf 1220629) (lf 139652339056726) (lf 1220629) (lf 1220629)) (node (lf 101717040857256) (lf 1153024868229808142) (lf 101717040857256) (lf 101717040857256)) (lf 13282160193960214593576) (lf 3514795)) (node (node (lf 2214813719) (lf 1022439171136667668) (lf 2214813719) (lf 2214813719)) (node (lf 125357547602052) (lf 140750240268310) (lf 125357547602052) (lf 125357547602052)) (lf 62129856913489) (lf 1080966174076698682)) (node (node (lf 11879653541) (lf 1022431476434206768) (lf 11879653541) (lf 11879653541)) (node (lf 1712329) (lf 1153035864554209312) (lf 1712329) (lf 1712329)) (lf 16577781975) (lf 1080959575597416494)))) (node (node (node (node (lf 1204357) (lf 1144009971320455214) (lf 1204357) (lf 1204357)) (node (lf 3288637453) (lf 1044959920737026108) (lf 3288637453) (lf 3288637453)) (node (lf 48934106488855) (lf 1153024869706203172) (lf 48934106488855) (lf 48934106488855)) (lf 141304358953183)) (node (node (lf 1155085) (lf 1080981565829988428) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 8191020979543525720078) (lf 101716973625493) (lf 101716973625493)) (lf 827491) (lf 3440955)) (node (node (lf 2214797335) (lf 16107143280) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 7674566191972782178324) (lf 1548349) (lf 1548349)) (lf 811083) (lf 3391859)) (node (node (lf 12013854883) (lf 1022424877887946778) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 855785094605373466) (lf 7047028805) (lf 7047028805)) (lf 9445818463007429755056) (lf 1026938371845161046))) (node (node (node (lf 565253) (lf 9371972909123995729972) (lf 565253) (lf 565253)) (node (lf 131403519221903) (lf 1022439174492110918) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804116066455) (lf 6936804530807277813808) (lf 135804116066455) (lf 135804116066455)) (lf 3514795)) (node (node (lf 3288473613) (lf 117656066375764) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 855768601125404686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 128108474179749) (lf 3211591)) (node (node (lf 14563942553) (lf 1022431474018287628) (lf 14563942553) (lf 14563942553)) (node (lf 140200551833775) (lf 6936669408524805292054) (lf 140200551833775) (lf 140200551833775)) (lf 1941613) (lf 3408255)) (node (node (lf 88859811084653856798556166) (lf 1022439171941974048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107537483) (lf 8191102054232423186464) (lf 6107537483) (lf 6107537483)) (lf 2023651) (lf 15436128358))) (node (node (node (lf 335897) (lf 100063880364086) (lf 335897) (lf 335897)) (node (lf 131953275027624) (lf 7674485122781442850828) (lf 131953275027624) (lf 131953275027624)) (node (lf 12765696389844702937114) (lf 1153029268558086192) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3326229)) (node (node (lf 1543675923) (lf 117656066408534) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 6789194530728616263694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135805189808295) (lf 3178841)) (node (node (lf 1548443) (lf 1022435872199081998) (lf 1548443) (lf 1548443)) (node (lf 97322144410151951708749891) (lf 6936768487716607623190) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 8523735087) (lf 1144013269854748679)) (node (node (lf 3288670247) (lf 124807321796646) (lf 3288670247) (lf 3288670247)) (node (lf 13624729743) (lf 8560118000500578123808) (lf 13624729743) (lf 13624729743)) (lf 16443547829) (lf 810743596478529582))) (node (node (node (lf 1646745) (lf 117660227125306) (lf 1646745) (lf 1646745)) (node (lf 12550824099) (lf 855780695619272716) (lf 12550824099) (lf 12550824099)) (node (lf 14967054545) (lf 8191246182614638837816) (lf 14967054545) (lf 14967054545)) (lf 3359023)) (node (node (lf 83418980840614172431630340) (lf 15435874394) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716906541208) (lf 1153030365788028942) (lf 101716906541208) (lf 101716906541208)) (lf 132506789388489) (lf 3457381)) (node (node (lf 6375612439) (lf 1022413882503069718) (lf 6375612439) (lf 6375612439)) (node (lf 12027736542807803314182) (lf 8560289131788860375062) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13577312605488510795824) (lf 102262903357447)) (node (node (lf 15637815465) (lf 1044959919931719728) (lf 15637815465) (lf 15637815465)) (node (lf 16174948553) (lf 8560289137286418513952) (lf 16174948553) (lf 16174948553)) (lf 1040507) (lf 8412679163596036030510)))) (node (node (node (node (lf 1204359) (lf 9371783757939645825076) (lf 1204359) (lf 1204359)) (node (lf 11068532865974057385996) (lf 124808529952848) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 119311441748167) (lf 8191147093527231856678) (lf 119311441748167) (lf 119311441748167)) (lf 140204310388927)) (node (node (lf 1171471) (lf 1080989262411497548) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 6493929531958414721038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1892579) (lf 3350935)) (node (node (lf 3825410069) (lf 1022395190134030348) (lf 3825410069) (lf 3825410069)) (node (lf 4094124085) (lf 7674584206371291693076) (lf 4094124085) (lf 4094124085)) (lf 1958125) (lf 3449251)) (node (node (lf 6778429477) (lf 140752723329050) (lf 6778429477) (lf 6778429477)) (node (lf 13490512069) (lf 8191201130125690634266) (lf 13490512069) (lf 13490512069)) (lf 974947) (lf 1106010))) (node (node (node (lf 1613957) (lf 12080611380) (lf 1613957) (lf 1613957)) (node (lf 131403384938639) (lf 1022435876628267088) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076770979996205891734) (lf 1153022671488221232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211529)) (node (node (lf 5436219409) (lf 139646433181780) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 6493974567954688507918) (lf 101717107859607) (lf 101717107859607)) (lf 9003074085041039229124) (lf 3342663)) (node (node (lf 12550627475) (lf 140752723214348) (lf 12550627475) (lf 12550627475)) (node (lf 139650796044462) (lf 8559982887014198624278) (lf 139650796044462) (lf 139650796044462)) (lf 925805) (lf 3539327)) (node (node (lf 127005875314855) (lf 1022408385884373028) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921869) (lf 855780696961450016) (lf 44535388921869) (lf 44535388921869)) (lf 2056403) (lf 1144046255673950320))) (node (node (node (lf 1187975) (lf 12214829110) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 6936642381429482881036) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 1153035865627951152) (lf 69825364451415) (lf 69825364451415)) (lf 3178789)) (node (node (lf 12013707411) (lf 1026938371106963542) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 6936804512115580141582) (lf 3825655861) (lf 3825655861)) (lf 1908841) (lf 3342681)) (node (node (lf 12684894349) (lf 1022401787740766228) (lf 12684894349) (lf 12684894349)) (node (lf 8338874188302428700867) (lf 6936804516513626652694) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175194287) (lf 12214255621)) (node (node (lf 3825541157) (lf 1044959919260631078) (lf 3825541157) (lf 3825541157)) (node (lf 1071978771065159878) (lf 1153024869437767712) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 8523800631) (lf 100067235512366))) (node (node (node (lf 5033271307) (lf 125356808634426) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286629) (lf 7231952416195958210572) (lf 33538930286629) (lf 33538930286629)) (node (lf 17248805025) (lf 140750240579644) (lf 17248805025) (lf 17248805025)) (lf 3424565)) (node (node (lf 1237015) (lf 1015898) (lf 1237015) (lf 1237015)) (node (lf 11585104750433446215706) (lf 8560289127390813863950) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 8855486620552901755048) (lf 3457383)) (node (node (lf 6375563279) (lf 1022435872735952918) (lf 6375563279) (lf 6375563279)) (node (lf 15503794375) (lf 6936696432321592819738) (lf 15503794375) (lf 15503794375)) (lf 141303419347177) (lf 125351037075463)) (node (node (lf 385067) (lf 124807321944120) (lf 385067) (lf 385067)) (node (lf 6107603027) (lf 8191102056431446442020) (lf 6107603027) (lf 6107603027)) (lf 2056379) (lf 1080959575597465646)))) (node (node (node (node (lf 1597579) (lf 1144013269854945332) (lf 1597579) (lf 1597579)) (node (lf 11142328842871013457934) (lf 17181728958) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 122610110881943) (lf 8560118003799113007142) (lf 122610110881943) (lf 122610110881943)) (lf 9445881521099733975230)) (node (node (lf 11745222795) (lf 131949717749836) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 8191029986742780477454) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 57731139018789) (lf 3547567)) (node (node (lf 5973155865) (lf 1022405085738827788) (lf 5973155865) (lf 5973155865)) (node (lf 8389107765) (lf 7969822183543728963604) (lf 8389107765) (lf 8389107765)) (lf 1941675) (lf 3391869)) (node (node (lf 1026913085091496068) (lf 1022418281220735008) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027399365) (lf 8191291202118238208026) (lf 14027399365) (lf 14027399365)) (lf 679987) (lf 1035953267547095140))) (node (node (node (lf 581639) (lf 100061195894838) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1022439175700070488) (lf 1450033) (lf 1450033)) (node (lf 12691760790363645214744) (lf 7674692308155511570480) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3326217)) (node (node (lf 14026940559) (lf 1144040757645852756) (lf 14026940559) (lf 14026940559)) (node (lf 100617327796375) (lf 7674566188674247294990) (lf 100617327796375) (lf 100617327796375)) (lf 1892455) (lf 3244369)) (node (node (lf 10805797005) (lf 1022408384407977998) (lf 10805797005) (lf 10805797005)) (node (lf 4094042145) (lf 6936696430122569564182) (lf 4094042145) (lf 4094042145)) (lf 8389501005) (lf 1144009971924451374)) (node (node (lf 127005875364007) (lf 1022424878559035428) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124496039062568972) (lf 7969786161343779700768) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 9224480056518695862450) (lf 1106044))) (node (node (node (lf 1187973) (lf 1080966172667117626) (lf 1187973) (lf 1187973)) (node (lf 3959873587) (lf 6789122472035066576908) (lf 3959873587) (lf 3959873587)) (node (lf 1827031) (lf 1153049059767681072) (lf 1827031) (lf 1827031)) (lf 3162407)) (node (node (lf 14161207443) (lf 131955757547606) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 855787292823355406) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 62129454243913) (lf 3473755)) (node (node (lf 1220749) (lf 1022418280415428628) (lf 1220749) (lf 1220749)) (node (lf 97926090784102505085681668) (lf 855787293360226326) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2089199) (lf 1144014369970962486)) (node (node (lf 11342766245) (lf 1130506872374657072) (lf 11342766245) (lf 11342766245)) (node (lf 1071978770662473870) (lf 8191246169420499304480) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 13798732086115580952630) (lf 1080959575597350958))) (node (node (node (lf 11476770955) (lf 1080966173472718906) (lf 11476770955) (lf 11476770955)) (node (lf 33538661720085) (lf 1153024868095590412) (lf 33538661720085) (lf 33538661720085)) (node (lf 2105553) (lf 1153035866433257532) (lf 2105553) (lf 2105553)) (lf 3408183)) (node (node (lf 118209782161559) (lf 9371981942711529554020) (lf 118209782161559) (lf 118209782161559)) (node (lf 105016045559963) (lf 6936651393026784149524) (lf 105016045559963) (lf 105016045559963)) (lf 909421) (lf 3457387)) (node (node (lf 270353) (lf 140752723296278) (lf 270353) (lf 270353)) (node (lf 8486466154191170060422) (lf 8191093043734633545754) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 141303419314353) (lf 139646903238732)) (node (node (lf 12550791339) (lf 1044959920468590648) (lf 12550791339) (lf 12550791339)) (node (lf 46734814781461) (lf 8560081973902582349860) (lf 46734814781461) (lf 46734814781461)) (lf 1711436586065690684) (lf 9371972905825460846638))))))
set_option maxRecDepth 524288 in
private def p22093 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fd415584d70d0a130c34f86f88bfb17b42fe4ca383f6328a6bcc55507d6162a671c3f908ae1132395c5fb19c61caa6bbc4570c0935d6394869d0685346e2f68d1b0bf5105e20b85be8ddf065c3774669832e19a2697cd2f1ae91bbe29e848f0b960c7412c82d709460a04377870b0cf11bb60fc831319d919a62e5848f0a7a09040fb831d0946085437687170cd135d612c82d7055535ce292858a9ae3117c2464d6f8e5a19ba6b6c1cd13ad357e6af8054983f15541f585849837155c0ff832904792fd601a803717ea307c24f8c1a9ad715442694d6984d20b2a6b3c70b0ddd35962fa85f704560cda31cc7130c7201526a8c3e51aa201526b1c6ed0e2e1c8a6b0c2270385194638c86509aaf04b46ab470f8e421c3c2d0463b8c760152324c71b0c91357e320863687e30fc403942ad855a1cc4340c7170d011c4638b87110b411b4638986d09abb0cd411c46418e3619026adc337059535660978d57818e01ca6aac0c900e518ee31d80ed0e0619326a9c44319bb015466e86d29aa318e438986be9a9f1eac3d680729a9b02fc0394d4b826201ca6a4cc9d0b8a140c2fc468b85ee1a2c2294d4785a60b2c06d8125020934362fa85611a191a562f8825f026a32ac226868b8d2a1a7c37146338d1610e4409461d8c661872365c7170d951a2e34588369a8b116c3054d438d3e1a52697c6830def1c2c37b468b8be614bc18d8d2f0d1620a26a0c241043d1a2e34581f90636326a395c72b0d16181e2f786070b360bca69fc5ef0baa181a697c72d1a5d34f6658871c99db17cc6764cb78be604d464d82f50a2632da69dc5d30a961812697c71d1a5d34e60f682ee9a6f1cb434c4d35864209041a34d2599ba015268bc5f7065a18823a4c4cd09f11b662a387488c6716cc1824439906e20a42f884391a4a1b64411881b0c66171429f8d169a67151c30246ff8dfe1452698c5530c3534be68785fa9a5b178c30d471f8bda1754304462d8c5a1c7a67dc5f1075e14fc67d4d2b83fe14b2694c5f703fe0cb42b086230b660c32692c823103634161d78c9c8e9317c43a48d251a09349e2fb81ff065a158418285b30c45349636c86050c66164468bc71d0bf1345639686d89a0b17c4227844d0a163412688c37d191d34062a98620992b17b42a08321048217fc1a3882d8e3e1c8434d47498bda1cac39786330c5a1c7436d844f089a140c2c985f88deb036c085425183de0932127c25100d2093a21cc439104e116441444399052345441c85e308aa17dc2f8855f0c46186c196832b0c4a1f444088835106e09142a485330e92344421c83ad105a325438e86330cde1b6437a8221012e05dc68b859908a120b638287070c6618b4337867d0e3e08842fc81790b220aba3a4c83510221f443a48495092e126c4168831039213cc0d584d913ad10e62f88d11192a1c7438f872d0c5a19bc38382211a02025c1ed4433887216c42194d238a9e34862f785d70c0d347e1da83b3004d34762f785f91a3719d468cc5ef0ba6152c3034d179a2234041ee836b06fa20c4262c491098934061f083eb106a3404122856e9a23069c0d58d111061345622d88289a27125c2ad8d1186fa179c26a4d0f8b8a208a686c32d0c39342e197861c9923125c24d81c28dfb18cc37e85148dc31b84648860c8c5f18bc37042af8b2a0aba684c7210db532be3028caf0db5341e124856c9a0b16643024d038932126c013460b8bde182a35cc70b0d71340629a881a99ff1c7c390870699fb03e42094cfb8e5e18b436d872b0c661c742fc8593089533e624a882c99ef151c67ac5ef0c0d33ce124856e99e3063c13481c88ceb338c39546318c6219d2673c1f719cd33be061825299db097c1794ceb824e040a302c5ef0c0933a609882ee99cf091410e4ce58db2338e396871c8ce71c2c3394ce1838215740e24cdf81a603d266ec7030c75336e13685bf01be0b3266cc03503be06240d042a1856a0b9214bc2970b560a8266bc04503c2089c0e040d781b2035c2df4cd584c60c12669c1030bd60412647c5e9191d10762d985bd0861105620a841d0b7d2fae6698beb07262f82669c39507222f92668c4cd073a3312667c189033e0674666c5cf0535332e0c4819e99930a6c14b85cf03d613e2662c0451989331e1988561066933160e2802506fd2fce023839d00e52f9e5f9856917cd330e5e086151785330609e8141053d196638d8658997b011465e4cbf83be01140c481c4997b07140088072997701140f081c68d5b1c6435646018bda32e422782f50db21654319871d0c0132e62f6868b0d2618cc317871d0dc2113422785930a06180265bc59f08a118362f785d70c1932d61d380728a031404300871d0c661a2c38682f30a221682280c5010a0a168417987110e2e1a3a659c56307bd32c6396868a995f18b43974ca1891e172c29e8ca0896f125425b4cad8bd616fa34ec6310d3932ae09a82f8995317fc28282f2994f171c2a083230bf5327e17a8595193d3296397868d8e421a32651c25b05e532860cb84a4993f0bdc28285fa85d317bc36c86db0c6618b438e872f0bf213fc30242e785d201b41734c9d8be20fdc2254c9b8be204d417b4c998e5a1caa64bc541192b0c842ff4c938bae1822648c62f0e69323e24b855d037e1352646c5e50c4513d6033806d04a913ce279807109e9) (ReplayFast.packedGroup 6 0x22aa447c8871b7e117c2ea888e9c5f14fc2ff4e178c06385a716c0db020938360ff8e0d1b5138ae39a87270c16182427f85910bf11c2e09a870a9c531494186470b862a1c2a712c6e30c5e350c39a8e249c4f156c2f3837d09a137fe1d484fc8947065c2e584a29bd3117c6f4844d089604d41d7885e91c337fc22f88e09c4b182c304850d0b360be2711c3190e0138862a7860a9c3f17142fe47038bca15843814e1d832e0a0270dc3f7089938662b0832d0c45385e23188c3918622846b0c5c51ac138561ae84a49c270c941318dcf1be138461928cd49be30c946f84e0f83fe343430e85b31c1b053c1864e0b8c621452704c53f1c0f17e433a86089c0b36341854dc78ab6371a701c5cf096d3806287844a9bff0fe422583af113d37f62eb89109bf7177446f4df98a7e36926fbc12102051a5609a8695089a14343704df5864617ea6f9c4910bb61c426f8c263060d37be10283089bdb135c2694deb8b8a23026f4c3f907ee22aa6f3c25f05e9379609381089bc7078c0e3461d8ac207fc30e4c238356308a6f0c51308a5377e12083429bbb04b41764ddb84c60a6a6ecc1230205375e32486349ac314fc6b08d049bab17146cf4dd385fe0cd26e8c2630b7d373e18581ff06711bae6e186ea9b9b1cbc31685f89b9714e42e185f89b93370c6824dbf87ee36fa6e3c37d07ad37162f085590c35140e397862d1b3d0ba6174844b0a06142c2fc86750c09370e31787350c1137062e687109b7f171438982e908961cbc28586049b7b19d42fd4dbb9a7a0bd26dcc6b90d8d36de0f281c09b6b3424225469786be1a5c02a4cab86ba32aa6d9c083014136c609281029b5f0c941854dad83da0b926d5c6370cbe06b26d4c1ff0609327e29d8c9e995732ac6824da78c7e0d7a6d2cce50bf51c4e684862d0e25368e07d86510c5536862b08d2c9b3f15042fc4d9d8942366e20186c90de1366629f85f89aff14fc6a48d6199ca17e26abc1ef00e535261fc8d47875e112a685c55f08c6186a673c5e308ca324a671c1e70349333e0f784f69957100c35586dc99530ebc2274ca3886610c41fe8102993f0d742504c9783ce0672649c55f0c350f6629183d88e5b0d441bf472180d21c5a38dc03f1b351a2e2f9868a8e3317b465447178082366238acd7f1a8d1c4e2f68d488e1b00d4667470b8bda327a30ec5f50c391c262f98caa8e0717d468547018be6328a37fc0451ac11bee0f68d568dd717bc67146e78bda325a150c12505411b962a48ce68daf17bc64942f78be60bda250c48f094103ae01580ea833300b40cc435f805e0d7a1b0c02f06c1024e014809281f700ec07d40ef805603ba0d7c03d035d06c601e81b0835b00f40d641b3807a06ca076c02b01d90dbe01f836e86e300fc1b8436d807e0db21b9c03f06e518262f786088d831c8437545a18e5a168233ec72d0cf91aa638186a88cc31c0c330465b8e06196a322c7030c891ace38186c08d631c0c35946a78e261a9a325c7130c951a7e38986b08cf71a7c33d466d8d3e19b21a7c6e7069d1b2637386c88d771b9c35d46c58e161bfa361c70b0e1119de38b86768d571c5c36246978d2e1aaa35bc6970dad1a9634b86c28d431a5c35b45df8dca177a331c6e50df5197e372866280171c6c005463f8e361a92314c7190c5118f638c865e8bbf1c542ef45a18e1a168228ac7010a290d3e350834e80ab18fc02a46378c7a015231ac63700a918ae31a8054801718ac00546db88b604d417a859f0bde0bdc289859b0a1a181439787210db6114a179c5f305e50be62f982f885eb17cc17a45f98bda17e22ffc5ed0bfd113e2f8844e88a717c4229444b8be2112a226c5f1089911462f884508947123c25144a5891e1292675c04319d535ae24b8d6a9a0317d46804d318bea34c268bc5611a2d34b62fa8d2c99a7010c6694cf1808a33c2670c04519c1337e0198cde8deb010c37a4cd58bee3352665c1df199533460f28cd0838301140e041c3808a070a0e2c0450389072602281c886ff011c1bf461f8bea187a310c5f50c41186e2fa861a8c4717d43114c8d8bea32320e3c045038d067e01a819e861b17dc1864191893606421abc49906ad135624b84d4820b010c08241078086041a085c0430215042602181088143010405040958062025207ac03301e9040e02181028977125425d44d3892e134a268c49709a1067601a819c834b00d40d241a1806a06820d1c03503450d8e01b836286cf00dc1b34365806e0d921b4c03706d10c162fb8304860f17dc18343098bee0c22185c5f70615329e2f68ca68973125425c44bd892a12f200cc035003132460228c9094d308441068a688c5318a40054d9b870a35426ccc0a1010a365e043852c9b2b015407586490c6d364e4058245121d36461bf849906aa16fa6c7c5bf01ca02326c6c529040a080c2df8d8b87f60ff4013408d8a52149c0468d029b13305461782a7169d361e5eb8c670682311a6c2c53d032e08526c1c0470865200e2a7854b100536065d58b1304f62f3200cc05b003206826bfc043008a0b4a261c4910a9a176c2614d7d83f635f2261c1ab098535f62a7872b8bda1caa6bdc5c30a7217ee2f685fa8cd71c2c3354d37981e2c9413d8c6697eb00cc01a8961137a09ec4fa466f9a6e19ba37cc55507d60f72342c25905ae123c2a685db0356)) (q (ReplayFast.packedGroup 6 0x1c02788c4651c31181e0fc8606845f0f3c1ea852c844b0894117852c9e1f100432380ec9e1b031404080949e17034413d80ea99b312b466c4f09824e107c0824f07804a06824aac95501d93c1621380df02093c0e06d8cea9e03070c77fc01d01413bf60e68187033132d60658cb49df700bc1c68d2492fb103c4be4ef99df227741a089f49df30cf419f89da9def020c6814ef5808601142ce495b92b626ec4fa827f12bd2536053894c9de7256408c89ac9de30e941eb4eef83d23912776c279022e03aa775c4971da20d7444e8ee989b2226a770c0e51a053b7676e8a29071628ea6b6cee11ada2712773c57f09e5259608e811512c93b9615b81c49dc702e471d4ecb9d9620c24adcee312c209dc4ad4ee384f209ec4de4ee183b2074c4db4edf805e00b44df4edd87260e3c511492f815a02d44974edb805600bc4b14ed98a42149c1eb4ed7851e2a4276ac03d007224fa769c06f00e20bba768c495092e3b3e4608ecd9176136445e4ecb89b220d2764c495092e07c427c806f05dd2a4624a849b152127ee4fd89f90772249a733c6a90ca936760928d2f8b5e16e421b83c508693376289845099b7125424d81eb0341334629d835d1b39290e515840114852bee4d4840113592bd624a849906c92bbe331863695db0b541a144c38bb6130c0d58d2e959b27144b4827b13fd2b1e4ff834113dd2a460f481a0947f267c4cc827b12b128be4da8a01068227c23c4ca2f147e103c4bc4749873a1d220c7c03b031e2a8225accdd087d0a560938423020d063e01f8aef031e12d42e7895315ea1e241ce839715f60a5457647898b9e00f4566803f15de1d1c576874915f60a563d38789158e100414a8a90896b00fc57784b512a62bd225accdf152200fc577878908022bb41cb8cdf152200fc57783510969255632786b7087d1d260f287488e8f0d441b244b5831e00f45668e8515ba1e243a3840104f62bb456384b506c9254e093835588460e6c22442bf899e07120c7c18f1586048c01e8acd007e2bbc4aa8953057e0d542678e8f02050d5601e8acd007e2bbc4aa89531bb2008c01080dd038a10bc038837e857f063c5618123007a2b3401f8aef12aa254c16082c7057e0adc66d842f0209063e01e8acd007e2bbc4aa8953031e10bc1aa8cd105822baa668c03f15de254c0c78955007a2b342678e8f021610be214842f0b7d063e01e8acd19a20afc0c78e671c862b72733c34115aa335c5754cd183c2078c56a834115b9331632480ea86ab00f4566803f15de25544a9872d15da0d5465f8cd1158e12ec57d87a7893e1e9a1aac35505820b1c15b8cdb02090d56037806d06fe33141aa82c71ccd3b1e0f181c499bf048466f4ec583120672182c26f04060c126dbc4d51b6e1342761c0bb1b653b062be85750a593afe1958c8c89430d742504df983e204b417746059bf235222c7cdbd0c0916362c785170b193af609181049d7733942284cfd86d633f275ccd9f19fe341a75bc37d1c4e3acc21d84d519d6079401081c09d6b04940844eb386fa179c2184d778baa35da758c13516713abe26c85451a0d3ab60f3824c9d57092410a4ea984d20c12683c5371a0d3a9e27485510b093a962a98d2c9d47118c6e24ea19ace1b7a250c4a1077a1aee35d86f09d3f07ac0d24e9d87460da274dc5470b2d3a6613085be9d2f09241a14e958bd216fa749c18903811b0636087069d23099c078829a8633171c18c85fa9d1f037c06e85be9d1b02ac04986430d3e0db2745c021003a02ec09180a10372040a734c1271cd13a2620080cf01dd3a1e137820306153a1609281e3056e0baa332c4c1035e0dcc35086649d0700a4058862a9d030e8c1e1852d094f129c1b24e7f899210841bf4e7d815a00a401d80cf0c7539ee14780f49cf30ea427c84bd09f639de2a184f89ceb11ec23c858a9cdf173c25e43dd81ce09ec200829d10410f661ec83dc96d700fc01d8b6a8ab3156431146579cde195a739c0711c71324e2f28c929beb190c049455d8a66171c6fa42d18bd215740df84d285930b442d982c89ce30464067840f01f539be31e81ae9c9b02e47264e6d83d6008406b82951cd712b40d04e6988460412733c2bf0b7d399625783649cc703440764e618c7a195a0d8c2a7030e06c2348c35106c512ae25583648c0f326465886068b3b16ec2d782ce8b2f17cc2cb86c50d221ccc30345978b2e167472fccf51cbb32941794e319a3e38c272dc1e9033d0a0612c82d7050139660c381990362127425f84f89caf0e4405a8d509cab12bc1b44e53864217dc728c31d1c9f0c4c40a4e4d80f602522cdc59b05e50a2e094828b05dd392e15a81089c9318dc33184e69c8f01a403382ee9c8b0ad4721c12505d939061908313110138fe6c584349c7b07ec10f4e3b80f6028271cc06f05d91cb61cb872c9c6f08ac05e824c995b17dc1348cac922709a44894e3582460422719c55b037a1352718c55b0a59201e40388f294bf09ec52f4e0f865a383a70bc1ff1c21343619681ff1a1a16cc1864e158a7638526f4c6450c99244e19488e183fe0c32447c3af077d1876196861c900f223c4038de910fe04d42318e251225201e44788e1111e118c4898e1710aa18bc39a8e0d1c42201a706c2690652383270bc88f11c2230e2eb8dc2911f385c4618e2b0c5e223c6828d4908be) (q (ReplayFast.packedGroup 6 0x844ee89df0e1a3d641518d8b050a0baa256c00f17e60dbe0978bb5058705bc62183d31e8d06860108c4103420672060c0670182032453683b9187d06860d084ad16320ae461e84cb1876043401d802b009e006c007827304ce3a2414d864d1a4a028c5f98095025a29b40568bb483430ae461e84cb18760e7458c810d007603dc015804f019a00840d0827304ce3a24323864d0ca218f469282c3199212fc2668c151b1203ec0d9840d01323d32161c00f01462fcc0968bb5016a029c61f83c915a10ae658c802305860ae4620836f1ebd1a8e0588c3e86df103c0868021069a10041b88e8904e6068424e836106de1a8a1b8c40f0c8e0dbe356836c85730b0c15c8b190752132c61d836f054603dc00b800f0042028c0398131025e36245da81c1014e3d421b7c34d0546043401d80f70056013c010862b0d5a0dbc1b881c505da36221b8c3a9097e0dc4203844886df0a8c07b81311b12071425f836e85870e0c2658c3a85732c6408682c31882132c61d82b90822399e2338c42998b0f2c56842b9869a033415c470d875200ec02780cd02620a447ac80a3080e368a265c0231cc90b0e01080231ebe39c43298649021a133c744849d04e6068215cc0fb0caa1ac41b6404f809e30bc0ee8c4503ae2fe40e88c15039600844ee89df057239b426581c5058630e2267c401069a39c4733836085730ae40278c2f03ae2fe401081cb0339132609780c08573013c61781d717f2074460a81cb04ce1c32149c0210382070c1368e9480a7131c0e1855709f5013e15c8cc5169e072c0118053187a133c139826709920a4c58c8f25053e39940274f2585262c6426484cf04e6014c61e82b9198a2d3c0e580230b9e390c027cc3b009e3d8462042938992133c13382b9039600844ee89df01b20a4c79285bf182a132c0e2404f881e013c74486470d5a3d5a264c0210572014c26481cb188a074c60a81c50bc2133c1338cc50b6207645fc828f01ca04dc19a8c38899f0ae417344c9839631140e98c15038a338426842bf82e62b4206bc4cd0389014e15c8cc5169e072c01089dd13be3d8c6208f6501ae2c646ee82e7176a09cc133829f00a631140e98c15038a133c2df80e302ce2e12029ccc5169e014c02780231cca30ec2008e890c9e1adc21f8cc5169e008c4ee89df080e10347ad8c4309920f4c2df8ad101c605cc5c240d78572072c01089dd13be04a406b82eb1e4a0afc60a4f6585720b9c2d485a313ba277c14285cf17f207340ec8c150e9231127b1c2b903963d8609882ec9ebb04c47944f5780a60d341b642b985722fe40e68f569c870e8c1b242b9854633145a7804f019a008c72185e9057217ac60a81d3188a3d646208f5b187a103c07d86530c9218fc7ae8273051e2c647448f5f9cca30ea7aec053039600840d0849d095e30ec1a6836108022c640948f289eb70e741bf4e439c8631140e98f57982a0acc61c4e439eae390a7acc1311eb13d5e4ee89df1cda2c64151802304e60a1417183fd01c639945c28c3b1eae31047acc3a908913d5e6628b4f009e033474486470ca203ec738840d187a3d560b98f4d98860f4c5684e4393ba277c1368cc5169e072c01081a1095a16fc0718b851c8604b4772c1671769390e0e582ee998b072c4ee89df198a390c61782b7057630540e981cd188a037c5fc4e43998a3b944ee89df03a2075c0ee8c1517f231141638f54998b072c6628c2f024a390a6aac017001e0e7c6aa4cc581a62c64662806f024e3d346204cc583ba31140e5802103a230540e284cd187a008c0eb8bf913ba277c2658e8f19b2399461d834d04e612fc0698b1900a6013c0668cc51882100407786470d5a0dc42038108998b008c0eb8bf903ba31147328c3b075233142244f5599b23a3a662c1cb080e33146178e439c860baa662c0d31632014c02781cb019a00844ee89df03a2075c0ee8c1517f231140e284cd099612fc61e8e8f069a33641b88273198a1aba772ce43185e074460a82c11871390e7218c451dca072c4ee89df1eaa0adc2f48c1501be07345fc4f55824a072c1764f519e6a2b42721c1cb03a6077460a8c2f056e390a772c1cb00423d4462281d303ba30547728c2e9ea309cc0698b1900a6013c02581cb019a27744ef8f511d1e173c27984f90aca0e9c1d483a3187e310461d840101de19347a9c6b307c93d4606980dd0396168c14d812505760bb206fc0df00423a3c1428e6a9e9f071460a4f4d8232008c7a180cd01da193c35b8f4b80a6110a7a4c0bf1e8f2b447a2c16d02d22d3c06d8b849e8710047a0c36318750d2e011834b020a101c1b64f3f86a20e5c1b14f3d827e2e1279dc0b10772024a793c075012511962f184651e291af635f86bd0d3e19047938f39870a0db279bc1f100e505460a88a6c9e6b08d461c4f3382f22b42798ce8f02093cbe06981049e5b07ac5f94f2b8abe1882794c1f105dd3c9e00380929e4b07440e68c2f051e2fe2148c00f002e01ca00ac00d002a01ca142c291050a16fa791c38507c53c861a983649cc707c427c428781ea0a1c14985be89a7156c2694081822a398a03fc07f010214b278fc41f1e2d39961d18e649d8b077c7624f1d8582335a31dc02b0c753c6e0158119072218ea78cc34d09820dba78bc1271c59030601880c100e53c562af86229e27158c71d47018622) (ReplayFast.packedGroup 6 0x11d45da42c3987e02d40588ccd17690ae60608c4116320ae42008f3f18750ae606f8b19019a03b40298c45018231041ca80df025f193c35b844281fb014c62280c118820e5406f8b19009e03345a7803b01fa30ec200863b057210342078c43025e30f215cc0ed0c9e1adc1ca843e81fb2d3c01d8053188a0304620839501be2c64015804f06d603f45da841b05860ae220dc39506e20dac01d802b009e03341cf8c3f016a18ac69286510c9a03ec07582d704e63b4c617437180463d0a1b7cd250da611021b5c03b009e0334011840d081e310c61e8397025e0dba07ec0fd00a631140608c4101be0dac58c436f9e8618ea1b5cc3d072e0e5406680231e86255207ecb4f0076014c62280c118820e5406f8b19009e033401180fd1ce2194c328864901da05645368e8305d730fc1cf8f4281fb0dc407e8a6c85cb1a8402a40fd8042014c62282a306de0304620839501be2c6406680fd1b120bac172827301d6106c32340fd8546014c1b5802119c2071426885b30b6203f21b8c02100a63114151836f169e030462080df16320dc40e08471014a3d42238c03b072a00ac027862b08371ab41b9437185462d3c01d8053188a0304620839501be2c64015804f019a36241758d5505ca30fc13980b11b290dbe25f84c11e9d0b0e05a84b4825f0f141e98c3f01562b42060c0c1176a04bc61e839b05862d3c093829106de3d1a161c2c318790dbe05c8bb507a6310c0b78b4f01b60592097c0c1176a04bc61f83a506de2d3c0938f4905210dbe0608bb5025e0ae661f828582de3d146628c42825f037c0298c45163200ac02780c1176a02d41c4803f019a349432680eb04e604bc5a7862b0c7a059c0b78f45170a310c5688c39026e0a1419a83370546086411a8c15098206ca142c61519d2361a097c0c1176a036c5c2816b1ccd030606084731885030615c8c3d050a2d3c01d8053188a030461f8393025e037c027841106de0e8461d834d06da1ab47418a6d02ea3cf21b7c017001e01cc05d8f3285730a145a7812f002e003c1cd807301762b44239817918850a160978017001e0a1461e839b030601ca142c053188a030461f80df1632008c1428c3b07420d8a142c03f01b62e141c9802b009e056453680750162357c79d40df9632045408c81a1176903061d2828480a72c6400b80530182045408c8bb505723102060c05301be2fe458c8017001e030462083a905722ed41b7807301723d1a1b7c01705722ed41d4804f019a00840938131169e30bc13d80eb0c8e193431e865b058630f461c836f06e20a8c0e082351e8d0dc606680eb0c8e194407d84111b0e11c4621436f982a362472c42eb824604b46c440c180a62c6426480230996030400d809481fb04fc07240c1809e033405180c51e3630fa029cb19099229b41b880fd0182310408c841b019a03b4326804f00460dbc1758291188202b405880a5176a30fc0298ad08837013c0668381074e1a8c31d436f819a0464076864d0992013c01180a305d73bec2558c3a8183132402780cd002e003c01183a9095630ec0608b4f021a0dbc0398449014618ec1c1838b187a30fc20d82ea86df0434027812f06de2ed461e83831cf903061d484c9009e033400b800f024e01cc05180c10c760e0c4a98c3c8183036c5c28075001e0ea400b812700e6014408a8117176a30bc14280c101763d6461f8ad1080e108c61e834d1d1903f658c89dd13be03f40868119022e2d3c6208c2f0e1a3a3a07eca6d06e22c640668017001e03b474480a3015a02c40528bb5187e2b441d3828500e63104029c123025a39945a783a70c8e194400d8021004627744ef8e7101fa36241a680a100a608c47408c3a9d130dc40668b190992013c011863b07023a241c68f409d132c641b884c9019a013c31d8381004631047a08381004627744ef8383071630f461f8e7f050a3a3c5da82c3169d0d6e1c0849d06b60d961b28c3a9ccb0f2461e43719632008c1b88c410997100461d83a306c5132601d84cb169d1096747842508910dc61d48371169e036c0938b85089211f420f8bb502d6310a1b8c47d176a119c0b78c4285730ea426440fd870e0dc206fcb1901fa2ed406f80231cca30ec20081a188fa310206fcb1903422d3c06f84cb01fa2ed409182b9009e033400b800f0c76028c03983a71cdb30fc735c0b1199b056453640df93ba277c08c8117188230bc06f870d884a3d62265c021004600fc01e84cb187a3054080839d099a0dfa256c03f0c7503f60118f5f163206845a781150572013c066801b002e003c010870d095a30fc1d38073024e03f46208401099618ec0568cc9812a29b2265c03f007a30f406b8c14895b0ae40d08b4f01b62e1458c80b50996310409383a90959132e05a8115009e0334265470d963206845a780db170a045415c804f019a01ac03380a3095a3104265c4010c7600fc01c816b1e9a30f2256cb19022a06845a789dd13be0ae406e8b190056013c0108953089230f42038425007e3a3c06f862b1cd6332435684bf06e50ae60d08b4f0702132c61d838d0716310461f812707da0a420d0c2b9187a0e742658c3b03420e341c58c41187e0f14175cc43050a05bc5da4285825e032414841a1857230f41ce8b19021a00ac0108023034239fc2568067050a06740cf826719990a1600d8017001e)))) (q (q (ReplayFast.packedGroup 6 0x29b62fb8d8c93bf011c6c842c3870e0b0a07ec53301f903de29980f68c0f0c4c303429399220a4a267c387099d25560f88e788d2b116c34a48078b9232aa15fc395057d1c3e08b8f0a8e1b0e3c78c46ff822a03b2249c455100d0d3e249834e884b030c21244a7874e129a35ec1211e5d035e0f280d68d63178c78846a7825239ea351c5431d4d1a862f48e328d27079c0cf467f824a392a332c1e10dfd198605c8f128cab077c749418f8072063a2d8c3970e8d15662f0855889ff00d466544e382da05bc56d44cb863e09146ba855c84cf373469041f384ce07ca264cdbd1a4112d6349862f08a112b608c8954895713fc2828e5e88e317a426a444383da352a212c1e704a9106e387867f05550e0e1598cd686e30ca4126436b833a380c0cf436580e201ac126855704a90d6e2aa8252846f080411b8d9686ab011401381bd02050d4e28e83da85cb0e8c72a42c38812110215fc11f08850a1601786a70c7200141af4225817a36ca045c1ef1969022604580890a5907ce1328026834317dc6e84151827204dc681412f844a044e05e871681fb09246cf8cff0add03de122856c81cb152410f40e38922151437e40e184d236a206fc19717f10306215810480a71af47914051824a0ad4081404f86c63cfc1a983d68013014c038806d0012101c07180c1169e034c58c805300e2008c0278f4300a1013e1c3804f1879014602880c1169e034c58c80cd025e03b2005c6411e4d00260058c4101822d3c0698b1900a601c40118f43001631040048c3d009e01440608b4f01a62c640668954801700240058c3c809f014c0388023009e31141c78f40809f008c0608b4f009a01440698b1901b62e140298069019a006c0f281eb03e230545fc8c2f04f6002c62080df01de1934322865b1dfa0d6c7938cc8801703044a98b4e801303045a7805300da01c401189dd13be00241c383830712310461d8c4509561092004c0c1169e034c58c8053001630540f18c2f03be2fe413d805101b62e14038804f00463c2c323864d0d5a196c1b68009069a03940cc400b801630bc02880c1169e034c58c80db170a014c07081eb17f23c2c02980e103d62fe40608b4f01a62c640058c2f04f601c401186470c9a1ab432d836d1dfa0d34072c49d06c903860058053034e01440608b4f01a62c6402780cd004231140f984c106e61abc35a86490cc603ac13984e3093a068a005c00b15a2006c02980690142086402781e903e22fe462281870cc901e60b58b84801703045a7803f00a2034c58c802b009e0334005800906da1abc35686490c56029c0558bb5187e03b406f84871881002e01f805101822d3c0698b190056036c5c28053009e002c1b984c1188a07ac0f88bf9185e01e4692864d1e1501e6029806900360294664400b81822d3c06d8b8500f200fc0698b190056014c03880cd00461abc005834d1e8101460608b4f01a62c6406d8b8500a601b40348071009e006c0288119022e310461781e306aa07a40f88c15187a2fe462281870892101c20f8c4301c205dc56840e18142086433240c18182014c038840700da0384071c44918810386060840f081a30f462183d315a203845c28f4505850386060840d1886103c61e83d3057d030606080fd176a122c62340df80a601c41b840c181fa2ed461f80c102260682060c0c11876014c038802306c5030607080df163203545c2803b009e033401780c10caa03dc07d40e181be2c6407e8bb50162054206fc02b0076014c027802301c2196c06f80c11a4a30ec1c98c4503ca07ac0f88c1517f230bc0c3827b0332127472140df81fa2ed40588a6d1e7a0384358866101562b44026805300d2013c00d80df014230e461e8219046a0a1479c8c15001206b2070c0fd176a195473580cd01f600ac07b8b8501c6038407240f78076014c034804f003605cc06f8ad1187a02841c282e50509039607380f701ca03f4161c14317690a1607b83731e6a30546c484c103e2311207ec03b01ee014c034804f019a008c0878167170a038c07080d5163200ac1428c3f016a03f4692862b0caa1ab407d816f1e8a310c61c8ad11b6608d41e98c151b1230f40f882c306e50bae0c381ac8587130462240c1805e0e2c692405380a603540698b85169e030477242b9873601ca07ec38107260e146228c3d13ba277c1c58391187631042558e7f0b7d037e0ba8f5481830554029c04f019a005c0078b1900a6311406f80c118820e5407e82b90586048c1758c3f019235540398c3b073210042568c3c85d703f416181230182310458c82eb080230ec1b5803f007230f4568839701760a421b5cb19019a03f40608c4101be014c6228395009e0ae40158d250c9a03ac1398021033a2fe413d8c2f054230e2175c0fd0586048c15c8053188a0304620839501be2c6402780cd002e003c31d80ed007e00e4001864d187a2b4432280bb00e60e5c61d8f3b19990b0e07e8bb501b62e14623816b08d6310a15cc0fd0182310458c80230572100461d82c3176a02d417542c38246355473642b9857230f405180fd00a631140608c41072a037c58c80cd002e003c161807302462ed405a80a712aa30fc56884090796310a161c2c3057230f40298c45018231041ca80df163203341cf8c3b069a3c3c356836d0182310415c8c3d0812310c1e58ad1014e) (q (ReplayFast.packedGroup 6 0x39041278b8f1a6a07740bd811b02fe349c11080e485b3171429988730bf21ca434e871d1a2a1c94361866b07ee1da43b68e4104922e3c1a382d905b605fc6938221193a05ac22842218492144c28583b11a96341c2b780930726357a03ccbbf00f2375438e8d15044218cc6da84630cde34a419781331862210a337caa90fad18ce11082d508c6375439286730c6621342f2826915a60b2a319c549048a375438e8d150e4a19cc1fb86330bca09a41658bb9034e04cc2288513043918ce2ac85490a6617b437e422188c6088416b8dd50e3a18cc3fc8e17105118ce16b824907ee3454190866f03fe18cc6d0466f849e1f441928c388443086412784631baa1c943398559044219bc4774221848a312c2998dd50e4a1b0c2a4856f01ee0e4c16d82d90e461aac33985c507ee2eec23d848318922edc05a82208cdf06ac372422188b205c41b7803d044101e62e28615065a0cac1278079109a1f5c1248d9f03ee0fdc2a487250e3a32543398d151c0a087c0b8844c80f30b5c2e2866f0fa20c841248d9f064a1ca434e83470013002403c466f85ae171412285491bda20a419283211b3e07dc62187290cde1a745c280091a6937b62a482450a6617141fb85f90e4a1c7439486731a2a1a746f68e0506420d1a702c16b02d2112c289821e9bdb11442268513043e05c469a4da18ac217d46948e19026616bc6d04db59552213237ec84310a607dc1d786fc8c6738443194d27986205ac6824cc38312070a646c55f1d7d2efe2e28b8f971e367a5dec0d101d52eee015802f08092ee6134832b1c523afa5dac32b15512ece34e816b068d2e3e394869d06423a5a59dc491167507f613581fc8adb172429a856d193d159e1ae85c9091e0ebc29a8d670d721b1464f856707790bde0fd82f68dfb124437e46bb8d76223a5c3cd15196232da5c1c26d004d2dce0b4834696a306fc1654b4f8bd206fc1674b4d8ac60f5a10bc66b042d143e34784510a1e1c4259ec4f513d52c4e2a486730d861b945898d06967717643884b13834e37b2288c5f30dba1b8c3888d430a220be2583c5e10e412bf60b7834480a7014c44088a311ee12d618981f909690cbe2b0832f191912d61fb8135075e12d464d466f82ee05ac337821e876f0edc2b74ad1804604ea567c51d0b112ade0cb8904953701b4033824c9533030c04a4a9787d61622029c0530c4a245252ecbc116e605d459d462383da0932029c0530c4d184e55d8b3f02f22f52308c0db00a1138e2718b6102e22a6a271c16f02da2b8a232c465179a2cf40bc8ab888cb138c5ad817115310eee5ba8bcd02ea2cf2180cafd162605e45444009867a002454b405380a6364c19685610602118c6464301865a07fc708856105ce382c180846b1a4e188c63481410bc62f1c37a816f16b10c061968d2911c22e3c23b846104e22f1c085816716b1014e309805308d6053c69340538c2604dc099824f08ca0bfc18086150c220cac23d848308fe05240a68a97176a330c5df8bbd160e29742008bb91e7e2eec204805307762adc5d98e0b11ee084c14d8dcf0b52173c21888d6956f01447218db3156d2a5e5688a9700a2040c61a806702e236cc5674a97969a2a5c7218db295a30cf4621816f02e22d3c568810300ce36ca55bccc3167605e455b4a979c0a05bc0b88a9695a7069c37244658c261194554c5e50e43118c78a4465849e36d42318c4b08ca1bd40b78b508c27184c2358d288c272e1c30a832b1c46184c12785f709061c845c18e0b1c66098c5b9899d19860c2c0bb81750a3e2adc59d87171c9a019c0b280f102051c8619585f705ce098c185851f0a522aa45b98cc302ee05d455b872116752aa6554816902ce05ac5a9872115a52aa65c4816f02e22cac55487218e423912721c06900ce0bb2719c33d00f138c60c187169c470c94705824f05ce120c5c1cb831765382e41b82d710ad2e1e1278b8708c6312c0b58db49c0b30d4569805102da2d4a5a6cc3502de2d32701c1ff061101e603c8c4297072e0c0b58c3491c30cb44704dcf8b920d746e78c3187ee0ebc22846c198c230c419f8bc68adb1b042b64dd18b421ba26e7cea1094919be337834693d707b4176499b863a20e2318c1971205038619480e081cb19cc29b854903ee1b14072899b02e227aa28ac1770a2a18c410f4dcd82d205ac10f89eb1c1536f66e783069b6b120c5db4da188a20eb42964d9790720b5c42c40df863a037a6cac5630471364609381049b1b07bc12a4809849209044044d8987ee11426c2c0cb04a935d620e8ceb08753556224812702620b226a5c537042d340e176829c99db1bdc262471f88ba1c7a674c45b0c111a0e6bb83f908ae36d439742ab83560aac10e86730d05338626b856c99af07fc66a4ccd8cfe0424090829a999703e422c8b70999311846d04cc58bae32646588cf50a1a33b20fec1fd0372064265ac5d7108d03de2a480f6995706f40c84c45806a018c019806105da0a5a620c31d048207dc6c24c3f862a07ec6bd8d3d19d930f618a85fb0e3a32c42eb8ced0a1a0fc2345c45b026a182c304850d0a1616643454c3b8a9a136407b46758bf619d436b4c2f84d20c2a1f8cdbd19e90fbe1f783f086330c6469e8e22982b125c7184bf98bee3812133c53304cd132629984c880a702c4029428782520a1a58cc11d1cad) (ReplayFast.packedGroup 6 0x189c22f84fd11460fdc3fe85cf0b8216a42d1835d19a210f4759843109e616c464544fd89ae136471389088763090c3fe84fd1b961c9438e8d67193223f46a2854b0a8e227448383b1193d23f612184fd10ee1ff46e5871d1932396446f48778baa308a27ec5c10486230466e88470a8e1ff429c8889075e347434188bd115a1116688855b0b9e16a42d1845f1d660df422286a109f921462a3860a8e4304d418a86008487090c43b88c4848721dc4448243116917b667f8d9884870ebc2e08d990e4a1c7439486c31a2a1a7447688ad0486157c46087fd0a7217042d585a90b46118c39085ed08a2167c6528869065a0cac3f48eb710a117b646085ed026604d443488e10c2a1fa412781f50a9209146e68d3491db11646a4487780123a4c1214515842617ea121c7fd091e244446389150a6217b443b888311f222941d78ce5026618540fa81ff0ace203436f85490486145468248d5993e358c2fd4877922a1ff418a8d7b0e3a0b6447c4851987622f23fec5cf0ffa240c74a88ba8ffb173c48085c110a21ff4281854f1a8a23b2428c5cf11aa21dc5a88b7310a123562e78b5110a224042e08315170a1ff446a872f0c5a37ca46ac71f1a32235468888fc9be7173c6f988ba9d13175c5544b518b9e168c45d8b510c063a225a8c5cf1206175c2e788bb113235ac47647f78fee367a27ec4d509a236dc0db84fc851b0ca4070828d16a13a5e2ad8eb699cb30c46728caa96a316ac2d18b509d2b180c0048e938b46342a6f9cdf312013a3605d80a09d13002468549018b9e2402577c4d91201082610483be89cb2bbc2724e839a0a18bc39a8d449d0334147508d2c9cff00246734d3f8a8e34fa73ec39b06fd39ee063825499ff33fc3eb4e7981b639c6041813a9cdb117c35e4e6b874e3cda733caf902da2dc2732c60b1cbf1c4c3974e598a8e35121bac37507b10d6e05e835b0225395e62d8b1b0802313a077c11901a203ba72acc9f06ba1aea6ebc43d0802375a714c4551c5136860aa848c8ddb18bc6d044c5898a1bb2711c3af0d8906660e681989c2b12547114b078bee2c1a403c543100d34b62e48e14995717146cc4c9f8b92327a29ec26b1955128e29e84a287bb0b541ee4cc788c234b217cc3f705f1187e23085e30c36331c30f4e4b844e29b26dccdb9077d13a627484b89b7718946dd4dd7877a0f842464dbb88c23a920fdc68d03f60bca652c3151b7617f2288c5e70a21201e2a888068db7393454c83b507b51a2e36d8ca50d15195e22e88ce81df375c0774199830e195c0cc451186fa10ea287c0b70c690be612f85f1026a144428782f89c87037408544c98a8e1322372c06b0dc938f629985f899db02fc38b46cd99da1b3266ec54704cd0be666e82f89c6707e418d8df31a7a0bca714c5e706fa3acc781843a8a23097c09a85109c47125c2798a468cdf17a43374e178e221b742254adf82e22b7a25bc543096d38060dc82ca9be70c6c70f4b8384d62e0a6f6c0bf1b65377e30386669b6b153c1f84daf806a00cc14f47f7905a1fda6d4c37d0bce156c6db4d6b9ad633a26d0c7271b3132be6578d049ad71cbc684845b1a09357e2748e269a570fdc694c13508b638942264cf383da377264acd091c01312629b8cf29847115c6df46eb88ae1baa5dfc54f19e92ee62f48d6a970b15046be4b73864a038259dcae702e22f5a583c5571a552b4e6408c7908022c921f8c54106420fc2554c45b1b7d29b60f0824c90e305dc573480789d216223fbc3211bbd1f6618982f285c70cb46d440f384c203cc171829a84431a7411047d7848215242b7476d806e00d425e43b189ae389a10bc3f7100d03f602b802680a715046cf824103ee085c39240098012189447c8053076203f23b4c5eb14d91bf6120880c81fb002431288a50012189407e88f88def049469c40fd8012189444180fd00a6002431285c50a7e17e438e8d15186204cc489880d1a4e3252372c06909f103f600486250dca014c19088a5001218946cb80090c4a23e402985c501fa17f2372c0090c4a220c0048625114a014c2e280090c4a1b942fe871d1a2a0c941318dbd026630c447c46e58642014a280c3150bda097c2ee850085ef0c5417b466f8ab61342319c5c50bda0fd459d461584c636ba270c3930c71137e0fb8eaa868b116443840fd8e521a7438e8d151a4e0d12004c62700a6002407e83150b8a17f438e82d911e5131669e8d9e87630c542e282f785ee17f207ec0530012118c1d880fd065e171418a85330bf61ca434e871d19621c943fc867304410ec607e884d0b8a0c5429985fb0e3a32c437642f78e3a0b666588d15062a32da152c045008e1352110c2450a920bdc5b98e3c81fb171418a853301ef17ec03ccb870e390026029807910fa2ed42e28d9f0e521a743918321001223cc2e285ed07ee2c1c42a89071be6096441a8e11064a335c10188050392308a004c32110aa18541968805049e090469a834305ae20d4192800881cb09043fb407980a601e43b4876d10e60394583887b155220f472085450b8a14cc2fc87250d86341c26f84e101fa09242f683f70e4637cc2ed87290d3a1c7468a86f7068e2e3c08d817f1a4e0a9431c84c50d7e3c8a072c5c50a6601e443985f90e521a7438e8d150e4a1b0c33587690eda17b430a82d9107a0cbc3ec824501ee))) (q (ReplayFast.packedGroup 6 0x54c14e8371064d27060bd85290b761254031824b03de0cdc0a8830b0c2a054c566882f10761f542e1859a917b267c28c84831af11f163e4874d06422fd23e0c9db1376083c493466783ae076c4dc4317910a2adc18b44dd8132267c24a849b11be1d6c56389b305bb148428c85870916162210fc4970932108c1bf40cb82a20c3204cc911092e242c51a88df117a245406585bb0b4e026414c89bd063e20e204cc0cb0b76169c67f88bd019626ec51a87c50f82136c26e823f0f863bd44cf8565064a20e416e8151122620342a68c4103ee199c6b7821f013235441f589c0917b032c2dd85a7032633f445e8cec99fb064c06585bb0b4e33f467fc32702c20a7267ec1930b76169c14c8ced832e20e251ac99f0f5b135c28c85210f59032e26b899f0a42146406587ad996a161a065ccb50196267c26b85190a42161446f89c7093e28ac1cf8af48197267c26b85190a4232d42c28495092e23fc0658a35098227641598a1e819712543d687ab019607b42d785bb0b6a125c2d383991a9e110c6ce89de99d30544185459d8b5e16ec24b849b059a19942ce4ccd8a26356a18bc3171379267e157899f196b00244634ca592ba10044f149a5934a0aba645c9c713e2083c49b4c3b938e280413d896a984707946484b85892a125c035806909ed2d4600488c8933f385424b899e9627050c18549f7958e26ca4d2c497148e267e48884d91215244624a8902920f15a44f849018b5e16ec1158229059523ce77c89a1133e0cec4ce48df892a126c34948c194020cf44da48bd864a0a6244ec4590c0921f606d8ef6906b108c1eb482d93ee27841a089a488e3156c1be8470900b0e9c3de46dd818e188a347c3a51a990d4e28b8352809f0e8c0274681862a17fa319c05900ba112230fc39b1de1182e5f784c117bd170601a8f2c88c307dc6a0443b8086011c21d441b8b6635d2178c0d31bed0ae602382b8855f243c15788c111e6116c72f860a855f2444178887d055e20144808e0e855f118446f891105e221f45da885501f237ec479845907f217c446086330b82241c44e84911a0a106c36e88350d020abc30f463392220bc443e8bb510aa23040d585c1120d187e0d584bf04c603dc46f80f905460864479845908c622f444e861f199a2d2c65f8de30531187e1878605121d118648885e30abe1184460441b84b2173416b841a85e3244417888550bca240468542f19222118c488890f062a20b447981351bce1a3c12f82a305e2371430f890711be18cc46049018c0620b247ec0a11b6637ba45ecb650dea04240858e351736019c00d8bd9014222a60b48ae88c17182c36b86091a32153c42a85d5120e201468888de905b002446047fd87320dfa3f3c1bd08e11f661fb8dc084a702f412947bd892e125427c450d8a1a1c72395c1f906361cac3de85951cb91ef667a85910e551ee629985fa8eb707ac0cf45518aa2125c2a18ced100d1d5e137820306191b8607b829f053607a46ee46cd96c605b457346c5841e247a174c3f908ae175417446bb80fa009a30dc1f90fb100ce07b803500660a722e7c0f700c600d401980611a0517060048ea28b37367c4168d348a2702f41148a6c88c31184004861a8a1b3264691450388b6117445444e58aaa0f5a1dfc37907ad0d5667d86d6842f151c2a787e68413346447741f58a26082207bc1f50b82140c1aa81f5077e03dc10b886908b6351428584d4851b346443d421786aa0efc22d8216848714441be8dc70d42040468f421783ea0efc69d8355048615943fe85c11c4233a46a286d70a1a142c10b84d50fd20a3445e44d5993a18bc7154217996a1d6c3ab821710850d561df80f710e607d43fe85cf064a090c1f5855503ea16a41aa87f903fe038430a884d1a321c7c36b88ef1c522332229ce2711dd0d563ca85a90b462efc2a78d231a32182c2ea884d11de11544668dc71d6614441be83b50766111c080835509a90efe22988f90ffa07d429c85c10bf2114c0fa88c707ee1f143e087fd0a72090c2b285c10e4a1c8c6b386b90d560c8445283af06ba23546968405077a0efc20181d902320e4c0588d5081ef114c3fe81f50a72170418a84e501ee23e2272c1f5062a1ff429c85c11afa139434587f889fb182c304850d0b3513960fa87fd062a14e42e08c3d09ca1a2c42644e583ea0c54272868b116913960fa87fd062a14e42e08d1b09ca0b4468884d711aa225443b889089cb1a2c477445388a6090a0fac24303ea2454229c5a3088b189468544138c4a34c20fac2430b821ff42b287b90f7a23140fa88f708b6085c451440587ee0d742024217875e0fdc29d835d0bde123c7408d05042e1b7c36e8d670d721b143558c9f077e0ef42a5840503b20e4c058811909c907d646281f50a1a144c47b83f703f207dc440880b064a1854070813310ae116c370845287630d7435d8d2c84cf1b3420942438762090c27e845d119a23cc2a387fd11fa14e42e082671a3a213422288ee91fb0ec447b46cb8e3a326430544fd876223dc12184fd0a8e1ff430585cf8e5e18b46e544fd876223ca268c5471cc90ec612185a30762231448783f70a8e13f447285d508ae35dc39987310d861b2c2e789090ab61344589880a89a3173c484855b0b46341c26b82d109a233f442b45cf9d5e1ff227ec7fd0762243c12188c50c06) (q (ReplayFast.packedGroup 6 0x2572029c57f01e900660298859196a014c00c805711be0c5c2dd85a7140227646cb82a7053a0bc44bf4057892e126c0f081c48033014c02b8a3502a20cd400c821b064a20e210dc21b04e6087418b80531b2e189c3d689fe843b148428c85871349086e1398cdb062e125416b86311375054629085290472016450e405780ae00640a88325092a1ffc18b849b034608743ea415180ae203c24a87ff0b8613143ed40f5970a363202cc497093607940e240198032280c18b89f500b203d40a88bf507410546029831702a227d402c874d074105462dd89f5092e169c0a840f580a60cd202cc043008a240200cc317092a086c199801700b200643a880f512b50cce10d831d0e9a0c4c1d08816843716ec294805704360c2c02984970b4e0c5c14c8cbf0a420c4c3ed88df1ab9086e2d383170b76052414d415185320a6c65f82f11201015e24b849b00a608640e480570666273c0d5890d092e014c24d82190392015c19989cf092a06ac47f8c3f11a9015e10d815111be015c0d58497092a23fc2dd852906160c5c1928833043b0b5c0cb89ba80af16ec294815106160c3c10d823f092e126c029821903920c5c24a89cb05ae0c94419882f107607dc2a6821d00ae19c20a8c4970936014c10c81c9100a086402984970e7e06ac3d881508437086418b8053120a244419c882d13c23b0c10d89469223014c10c85290b760ce41864905892e126c029821903922012480c971054e273246ac87b03561f6a18bc31700a639cc57a48058672273a3e2c28915211ed61c7839514491d7e4df8efd13a11b1624b849b1d8d121649589310802246218bccb5090a1b1418b80530a4214642c389eb02520dc446344858d8a0c5c02985210a3204c43af81310a421464242475f93d6161a242c9eb090a162239fc75f0f6a06ac39f46c58936125472d86270d891eae0f68d848dfb2bec4ac46c5862e291c51589c7093e24421d1cca513d10e8629485bb19d10c5e24b805303e2125471c84f885c30ea40a942dd8a4214642c3858b145e0a2e0f8880482a707bc3de40998426281202bc62d1af5014e0a98b5100a60264523405382a6015c029899f092a125c0f884f9062e0ea41458ee702be0dc4464428b83e22014290851916a2162a0a9c0530132267c1708495092e0b740f8880505160c8437e85210a32054a16ec5210a320b740f68a9685bb0a2c16e4317892a125c0f886c485c30b8404c8cb5148d0b8602b816300a6267c0f885210b76125428c849b0b4e3b24402829f0d26054e65a858a80af014c24a849b00ae0c5c170819f00a6015c18b82e10132125424b815305160e8427c880507461eac44288a706261f064948a05077228223d5c495092e0c844de8929041e277437ecee714210e8649a89c50426283a0a9c0530132054c23d84970b4e0e844aa8a468743125424b83a11cc6291a0a9c4dd02a51b161d184f889bb125424c836682a732d402b831700a60b8404c8153100a291a0a9ca3d126e28ac0a98371948625aa18bc05301322a447648327062e0b761908a0e80af014c04c805700d6125424b8e471cc624d403484950936067c4e28213064a283a02bce0d00ae014c04c899f0c461bf429084950a32125c24d89ef124a07c4611875b09f20e741d183a9005202b44e489b907020e9c4f289e313d200f40e6858b13ce0d3408e863500120ee46d3405780ae244c07081470282014c04c8495092e26cc48f895903e213e41d183a9074e26a457d89ab02a70ee444640fd923e2674107899880af014c29485bb00ae0c2c09b813901fa054c311891f134208444ce4153826e04e407e8053133e16ec2d386dd09ba0b741b88cc081fb126c24c805f01f9015e029899f0a5216ec19286c502820c3415a84dd00be015c0a946c580a60c9404c8ec91365054e2d785b90b7616d42d381531b1e02ec26ec6231bf20b721b8c495092e00d40a8805d1cc5023e4c2898706822602029c3710f56137447980990b7612542d388d5053a1b14047814b061e0c9c48987c100a62414334880e80a7329c2e3872500a6359c25187fe8f8320bc41d87d50b86014a362c4dd0b76169c1b887ab11aa0a74479830f092a125c19387c10d8a26744dc895d04f620b4417883310760bfc1948d7b0f8a1f5439281690a9a19cc23048d582c223ca362c3410d8a266245ec1e503851f164c18985041e24723d5c3710132267c3d587c5136615fc4da47c58f8a0cf44ff857f14011eae26e8ef50b5e16ec2d387ab064e00cc14e814701e20574046890119991eae3d583710132125424b88bd1382093403584f911a927060f788d5932a26cc0b58a4708d6291245ecef50b5e16ec17f81510596017c53647ab861e3bd404c8529092a0ca44898e1102a21f243a687ab0efe171c29c88d50f190dc626e8497093622f41b881e10386270455b814112252ade2dd85a7064e054c14e49c1933e22f41b8849b0b3a3c7426e80990a5216ec2d382991d520c5c19087c5941e15fc5084317892a0c5c41d4371917a031c26e8ef50132267c2d785bb0596270412685a709ba16ec4cf88bd0b5e0b2c04c8ef50b3a048c4e083710532031c1518219120203843e2807307de2adc563c3210626221255bc3811daa283c4de89f5139a251450483a9005a075c0c381ad0156282c31e811f0c550dc606385bb0b4e) (ReplayFast.packedGroup 6 0x127c02680a3092a125c025894f1a5e103c1b688d30f1e1abc260863f127e0d8402b81e10802167403981291271012e053893b0002127c00b804b0146125424b821f127e1c3426086b50f42197c22181b11285087e022805708861672029c5af0b72014c1e2821f08f210d210fc0a7002e086c000818712a2126c24a8693127a127c1cc821f129e254400083810802057c49c4381892a125c1f58ecd1171086e0a6801700f60f2c10d80a302d6262c150c22b0141086e00b80a30435061e1d38186843702841158a18802f02cc10d82a1016a279c00b816f079627b200bc96f002e0f2c4c2816b13d90cce05680811bd23c9a18bc3851a4901f605e807c8017002c31a42db81a218ea000c4dd00010a8605980ad12490a2e01f803d13a508f605a894c847729044be8a32843b162415741af892e3b2c67c41a78a42125428c849709e6054c2c54187892a125c2c08cce82af0adc36240e7948e241c51e40c78f12031c204840d12e9031e516841112ed02660918e2c802f010c06d80e6800300044b1816102be281400b892a80b316bc2dc8043008e10da029c49709321ff200bc2130422005a000c00100a627e40ed81d7002f278c46f89be8003000402989f9022e005c4b980cf013203ac0d380588133014c4fc8495093609cc04c4059819e00ec511805313f2045c01584970932191c32686511a4a0e0476e838514420dfc20380fb05460a9c02c89d0802f014c4fc81170086005c32680c7137e09ec38780eb131e0334073892b0426053c50240e78936126401886ba818f014c4fc8117002e193407385bb0b4e031c139829b01d603440a7898e802f00040d38016829707841148c90802f00ac0008a23002e014c4fc81171a4a1acc1f28039129200f44e882490a26278a00bc38107220e1400b8a248003014c4fc848b135208740a580011291052e515873f142904fe115824e8003122c4d4800102d2263a063c4950936068a04cc27b034626fa000c13f1256031c4df80010131031e24a849b0346014c2dd80e70b4e0a6c000c001018d04fe000813f1351000602989f9092e126c1a08a2b142a278c2c1866513a2000410c824e818f05044d4407d845636ca029c05313c6031c4d4833f00fa2814495814b1c9a263c0b48948818f014c4f1807d02b224aa03ec4950936083c72d89be80a7014c495807d1352237c0d789be80fb08ec4a48a15030e05a44b98611131d014e11d894900a6052c4c7815702d226a2029c49b092a1a4c4df823b03da031c029864901ce148429485bb0b4e281414f827f153201f44c780d101d6045408689a912e61b74150823c847707b471b8a14835f056c04c41a78666288a029c053018f1b141598a1480a727440d38973021a06bc015803d018e18d4029823b125602bc05689e319e626a211dc03113a2069c4b9810d035e00ac01e80c70c6a039c2dc85bb142a061c4f180b3015226a44a4804100f604fc77040c792e60e0411d828b018e28a211dc495092e0c5a0d3c1a705b6278a0d3c053024a14a4290823f071208ec084847513a2073c01e802b092a125c23b89a9022a069a23bc12500a614a4290823f071208ec084847513a2073c01e802b0b5e117c23b8a25194604641e486350722288a23bc45f0a42149c243883488eb16bc05b80b3144626a41e583c9090e328a1c4c389014602bc054892b1c7625221c4c9d1039e285402989d1007a00ac24a84970712069e31a8381034d0e262948119144a3c0c198861505cd0c5e7318edc85b704944f5805380a60ad450a41af839e074c4f1874d1451069e16d8e631451014e15189d1007a194c01585af0b7625cc169810d019e03ec0c389e3039e06bc5138053034e25240b689a880a7069c4d480b30c6a0f2c51183d300a506be2038497093210342088a251cfa28820d3c47308ea289451183910a1d061e0f681871c6e25220c3c16d02f226a451384771455000651580010236047c4d48489144900062c38001034e074446f803d137e3b7c0c38daa8003000415182a705e225ca0d3c495092e0e04515831709b625cc5148edd018f0e2451083c50792289c0bc894880a70e145104001800226a446f80c7054e25cc4b189bf04f6061c08b8edb03a2069c01e85871456136c31a862b0cb218f43af81af00a628a426084d91442196c1cc839b14462c64512465b892e12641bf821f080e0dbc51244db892a125c1c082db062e28a216dc3810f6a0e2400bc21f1441000646f80c7054e25cc4b189bf04f6061c08b8edb03a2069c01e87ad001e005c066812301d6191c326863d0cb606bc3af85870002349404584db1451031e4b1811703a226fc0c3827b035a18f434382de8003031c2c382db00011d3624a84971dce28aa000ca2303a200f416f86870d1218f40d68001030e34944df8edd070a00d40f38bf314410b6e06381d1007a0a9c16d87ad12e6003c00b80cd01a6258c76d80eb0c9a34941c08d571db9161e2c389e30ea22524055874d14451eb615182a71bb225ca3a6c74d1352122e2458a2a8ea31d344d48a150a3208ac71b824f03de120c60f474d814e02d450a8a2b1292288c39fc22b0ce3160c1274631845638ea2c3c0b3015e0cec4d4892b02ae2812199c0b1125639340558948862f07bc2bf84f6843b0d044f1421b814e02cc4a0415189b20aba07ac95f0682))))) (q (q (q (ReplayFast.packedGroup 6 0x104636587b8881314fc2f642f9807e0be2202c5f10fb10ffe2de841a83eb14140fa43f18b9210121eec53b1ca90ec629d83b0875b14ec6e74007821a001a1d3c0d11dd900561cd8014854302f415042f786520bda175c1cd05d503ce07b80f2872f03dc6ed41a181ee06821b6c0f71d210a6607b8298853f03dc14f429b81ee0a6a195c0f70ba1015e01d8056850f16942d385a90b460a1a18fc5e71d2d0a162f8856681273bac000400f801a0ea40f78d58800f033c075400387720a1432180930006001c007431981ee336218bc2b71b610be605a831680c30ee403042f38a1a3662065c00d0a52032a177cc5117be0d04637429d9a0a3a8464f429581ee0a72141c41f1bc9095e07b82b505cd087e0068e6a801700a4005421b871600bc05a811b0c69022e006808b0b0213d20fdc5d311dd03e62e288b480c7171c6874061815a3c9a01bc02b0052294a01ac53709bd00ce5ed834118d50056211829500460dfa008c5c51b4a3622007c02f07720e2c34b400d85f2003c3b5801103ee09043dd8321001a35ec3d2400d801a1c743948cb10d3a0bcc1a1825705aa00ca008c011006a00dc00680f71cde150c12087bb0642150400787670a920db4383862d0bfd004601a8037001a39bc2a182410f760c842a08011002a13142fd87550e52098434e8aed0065005601a8037001a39bc2a18deb0f75004601a8037001a03dc25d84d704821eec190854906da3ae4383859503f5003e10f800d8436003c00887b70f92003439d8745048a0c7c2ae871d0e52345434e877f068e1e34693879a80231eec00782af001a1ce43a2855d0e3a32c438084cb01f22ed43b5400f8e8a086c3e18035006e003c00a806300c20bbc3dd82830f5e004400681c30e721e9429c86850eb20cac18c876a865717941958d688507003439c831f05061e946bd87250cd63102007c00d00c60184177873909ae003c33487a4801f003439c8061001e004401a803700c6150c14184bd03861ebc2d185ab09861d641678dbb02090e266238a73042630021c0c5cb1c390db601a80370eda12ec2978ce086c309fc13d8a7484371eec3c3877b06c232ac38e8c99043621421b0c3610f0d0a0e2a1828286c30abc17c8dd50e4a1c746b38c99177e34643d785d50f22389c6af877b09ae327c3d242f9801a1ce2141c035006e13a2032c5c50a7e3694682403186ba00c202fc5471a0d00c66538d63194100562a184b8801b018402f806300ca003400a8360801b00343dd87870b8a367c394869d0e4619dc19085410bde0184031875905da175c61e876b07e20be4283874501f2096414183430e2208fc1ff803086c31eec3c385c51b3e1c7468a877b1a0a1e5210fc325043d00c60188035006e300c53b820f18650d3601d8da285f3098c2e742f7922609a468881bf0bd21c52148c5330bfd09560bb81731685094e56081751529087e10f8c44820f2e9413f8bc481f31d1416b8758801b00343e1401382362c7a006c01301f2003c006813a81f3004c12982550ec21c0c3a98061001e3324083878101f23ac43c242558e061dac3ac8cc90f2217743dd85c505f21e52129c0090f0d004e3c387bb0f860a4400980091a19004e187832d04a6158400984630c41004e099806300c2158419681ff00be004c032879507ee387c38e8d151c36114422a83ad1c3215642f18cbd06fe36541eb858304a90a463e180090c39094e2f2826901c20cb4030800f00c60c9417782cd0d62041211ec5c919a106c61ae8ca0802b06c40398455065e0054148879508b61e3422d8455065e1f242e2823d12260bdc3b8423d9c1a04ea118c5331a39087e07b82611b5d086e22d87948363115419787c708b61e5a02bc1b116d6015c2a1821f04362db401e8b4b0362015c2a184ff168e0d3452c83b90eee083c24f8b530af22dba10dc03d169606c402b854309fe2d1c1a68a590afa083c5a9405780722a7c5b5821b069a29645b5823116de015c3bc823d06d908c61b0834d14b208c40d88039153e00f45a581e509522d1c107825316a50db61a68a5916d61de41dc869116d10d861a68a59007a2d2c5b584ff06c22d1c5b780570f461de424f823d0e8e2da21b0c1e5073a133427b434d80722a7c1188ee2847b0e641cb8b6d07722da2118c039153e00f45a5823516c9087e2d88b6884370f245b641b180722a7c0d8809d00722a7c0d880b914b202f45a9803d1696086c32a820f168d086e01c8a9f036202ec5a180bd16a600f45a58b6505660d045ad41b180722a7c5b5897b12f206c41ea871680af015c2b48b52836300e454f803d16962dac4bd8979046208ba02bc565007a2d2c01c8a9f0452078412940538bca342a025c53b0941005e05680a7009624bc48b801712360f2c0b78932802f02b40258017125e061c49a80a7122e052c49183c9125a130402b804110fa014a02bc001092a125c01a879f093e2482029c0ad0096247402580ad014e245c49783cb02d624ca025c0b50096005c11e80a30c62285a025c21b00a6148429383df08de00c410d849b002e125434980a7127a014c0258043129600040c38951093e013405185bb0b4e253c1f38057127e07840ab8073128604841ee893880af00041a6849f0e1a1abc32c863f1dfa0d84139840119be24e2025c0a712960f9c053893b00020d3400b818712a2) (q (ReplayFast.packedGroup 6 0x380c47e476d872e19640f944f1980e083c53e44ef89e213bc039418b83161a4a1e1c3c30afa15d4097476b8a3a148c2c4476980f63b8c0dc80268ecf0cfc19e8c348ec300f401c8aca8ea71d4c318c63116611d7e0ba8b40820f09cc08387599532007464b42bd81ba0af4085468d8d1a2f4a3aac0ad014e29223a9c16716c90da605680a714a105b65748b6502da2f621b3c5c719b901c61b4836700e23c1a3a8c5c70b8a20923a6c0f71d311d1e2e285c30b8e20821abc39f07320d5a2f9c48f0be6096c6e88ca08e8b36dc678473f862621aa39dc54b0e571504395472d8e5a0daa346c6c106762eda062c0c500fd087e346862d043d1ce65938c6904f6304238cc51d0a46162a38ac5210a32069c2c24711826234e204ac0c501290226324865901b60222059c0b3015a29c21d2c3a9074a1632386c001126626bc4b3899314720cce1dc83328e13116c37d47078082011c1ec41bd837a009a380c49d1c911bee38984d50e5e142c6a246d98aaa2b3c1eb4643893e0662309c8a9173508b629986d88447088c116852c8a4f05dc55e44b995d62d9c0b98b9c84ab11445a6425384aa094c293816f0c850e6e37d89a6852f0a5c1cd8e66859b12e416640038162000a208c5470821138e2718612863f003418f4013822a004a12ac13304a91676134859c876f14d41db40fb821a03ea144c1e90511032e2dd80ca81df00ac077400b815a002a37dca1b02d62632019c03318991b76295819108a116c679085b119651a1e3438c688d9b1b3405a80b318a91b365e080b717c51b1661783388d7702d40538af08d53029c0568a4c84cb079c13281a48c7f18fc5be8b4502ea2fc231fc6a902ce05ac5b845699dd222621cdc17102de2a8214bcb4517e205e4561413f852e11ec2318dc50aca3cac09f863d1b0904fe09f839a852f11e414b423384661c5a14bc46308f60a5c6498de4852f11ec2318dc50aca18fc23d847d08c618f40298f61052e15a435ac14f03591abe1d780108d532ce40b78ba28c7718ec52e46978d9a2f5a260c4c118bd1a462d385bb0b7211d2260cc190982314a2f7c1d1184d06b60d685ee8b4b16945c5429797ce2f0a132c29b04ca0a5a0f9c1f3053518f6038863c8d1f01ac03384488c7f0ea427d863d80da11222b4c63d0c7e15a431dc63b02de059c5c441c585820712343cc4b06822f6206fc3210622037c43c4107820e2c145848277161519e63438679164209ec60546818d022c3a343c67904f209dc58b468595de2422340cbc904f62ea233ccc05163a09fc6314649803a1922334c45107ad196e015802d0052295232cc01f15a118fe31f816702d62dba31fcb3702de2e821cdc3d9073618fa329c92513ba084c4dc4649804204ea31ec63d02ce05ac5b6464382e22a4a31fc55f07670f6c1ec83b306fd18f65cf816f166518ee595816b16a518c60b3816f173518ae5ad816b1659022604480268c43297c52d4107820e09e413d8ba68c3b2f0c56a816d16a916965e1816716a9066e0f9802703360a7a009c5870025168e2d285a28abb01042ae45ef9786311c19e8c3686db0db42f780b10156292a2f7ca61014a2afa1b6c0ad016a029c527430186020db4542816f151d17b60c0818300e517760ba8c5c835b08fc0d645b796ba2e4c0b98adc835b361c19f833b17a106160c281ac81f7033c07d436d82e205b4580435f846a195216dc96702d6255a10dc649043502061b68102800b045404082db0c9a0014354835e8b5b16dc2d683a9073a10c22e8c2c10205173e5e68bc106762f522d5cc21039e30da2d2c1d303ba2eb22d1cbb103a22f3a270c1dd09c1167e11481e1038112a613484a88b3b09c41ff425584a609540b3816b153d094e2ce825504a516765518b2902f22dea20dc1d703b63002001c38b00050e261c48a69083513162318f2a843f0c6c262412d826a34546588de11935032609680c9043d165e1ca81dd06dd161e08c811d023e2c2227fc01b014112be25784fe8b033a3c75e425582d209522b3ca79077231c22b0cb91160609ec5bf455d817a01ca2acc4af1d3d0fb6021804505910f9e1f683e700e515262e485cd105d14e612f81f90e11130e26183808a4f2cd40b68ab2846708cc1e1852c84cb09940cf407980f21a02288cb710cfe31ca287c3eb0919064e0c982d5053114361ae8d9b1a590ede2a381f904920c4c30384dd0b2e1c141db44ab8bae0c5412f8cc509561c74340428985120672283c50b0a0e385a282c45b089913de130829889d3079c14c42f58b3e0bd226fc8e51016344442b44dd83f2151c1248ddf1a951296247827f04ea37442524471875e3aec6cc4221862a0882121c1df198501fe03f8094836f06dc2768bb8801b389c23881e5037a0df42f4855b054a090c21885110202049c228800d07bd088629985ff0e4a1c7439486731962088226dc5f11c45136618a8cf50e5e1a3431684c58bfa165438c44bb805200bc1d785351b7212ea261c6791ace328225dc3f717750036006868e874300341d042b9801a0ae2121c00d048512e60068b82895300343b443ef801a0fba0f9c00d03e5110e00684428943003460a4499801a2fe2245c00d1c7d11de0068d8a88eb00346c7408d801a0232237c00d0df511460068d1e886f00345f94027801a009a039c00d00e5106e53f820f181d) (ReplayFast.packedGroup 6 0xc4c26e401999f634cc2c883af0b321bb422540178b961292005c5090a0d00162ec82668007172428640018002011c02185af0b72000c21d8633018d000e000805b008e010c02e849508d6119c234871500b21dd411d80930f5100060018001000a061c23f8519183e125424b8a11148e0c84342400382c20014000847f030e000c28c8c1e800b0004002847f090205841454005800211fc24082dd000711e423f801880030014290800308f6000424a8519092e002c1708585148e28f449b8093077215a2005c005000611ec23e828b0f8628ba002c15f000611ec290851902c6001424a849b0d2616ec14f82e10b0a1c440d74005800611ec0b1847d0515000e29085bb0a32000c241815b02aa0e8400c8585000a0a6c3484003802e000c0a481610f1e00bc00585bb11be0a64294400b80020d642d785bb1dae04a40f68d3913d61ed4078808d029638dc2ae8d6d05a60eac060800b01de1bf2005c7b500020d6424a87c10e7e127c3bb800a805f125424b8ee7091a00bc73688c10f7100be0a9806b092e12547738ed301e2188c046822b143d005e00181610f1e05242948017005e3b5c479402f8a3214842c4865301fa0cfc3a040178a3216bc29085b90b76125424b849b09e61d6c2c5829908d6398c1ce84310d7a1ee431d833f135e26040ba896c80071e3c00183a1002e00041ac85bb005e0a6c46f87b112b6282c3e0896108022062017c78f00060e8400b8005005e11ac00085af0b7216ec2da84970b4e1de446f86f71da60b9c3d8849f086a277c1518a0b12c2281c2678970805f148428c8585003300041ac83711da2385200bc5bb092a126c00b829b03460daa00bc5190a4200142c481e901be1d02002c5bb092a126c3ad829f1d91000e00288df029e1edc3c780010b76125424b849b011e11ac7738045052a039c3128019064e032c332838f002e000c0d340178002125401e89d70f4e26da001c0170f6e055c000802f00aa18d416d86b70c8203d40018401146e01844c840038f6e055c386800308ba10fa07ac00106b224c42428935057e249a073c8df0b760a542d78627049e38641934045892e1254002878f029e023c773846b11be1edc00080451ada039c07a81a793561ef448f40f5943203be0b5898a81cf07b42d785b90b7616d42d38e451c6e11d2047c8df0a4216ec28c808f052a039c2c281ae81cf237c0d3839d0435023e46f87b7039900160a7878f0a421464073846b05121f143c181570716199c00285bb052a28fc0774005811e1e0c0ab800106b203d43dd83a313ce24941dc80048513039c290851909360a243e3858901fa189c301800900023b4451d8969126a0ccc4ca47c7892a125c731839d1db11f162c486270c06125424b89f700123b3a3e1c7c519151e3e0b1815f029a1f0c2dd849509361a4c14f83a11c9a1ec43c747c382c6057c0a683a10b76125424d8e4d0f1e037c3d8875b03d20a6a3c7c9a1131205a44a241cd808a00041ac837103991d060008359092a125c3e0849f141e15a62b488968007000451b8003126107360008a3d126e073400140e78a42125428c84970b1613cc07382ae818f031c3ba46fd9266084c4e1449f800226f424f8a0e871f0e3c0ee81d313950e3e4ff81d113ad002e0008a0f125226241c7800a8d231ec4508436b8ca61ec43c7428b86d626d210dc28b000226d451e89c712d6265c50081d704361c3a145c69102960a2a077c9ad12b2260437e874101dd1ef637e80028f771e0c0ab800106b2023c1a0895f13fa27ec20080048f1f24a410789bc86d727c419f8a1083d300041ac8519093607a41b54783802e26ac05b899c8eeb000424a87750f060d743c745298a5216ec1858cdf0f621ee64d0898902ce25c23d8c3211ca107364e381cd13b11cfe4d0811d1415037e2dd829f092a0c84727873f01be0cfc37e46678f62199c0ea89ba8d2300fc01c894a8717125424d875a82af00041c5838d146d01162d785b5008a052c0ab86908f6f259477946fd80020d6437e47b593322684109891e8f63199c4ed405b80ba016c3de47af83ca0b3a2a9c5530f591dee35187ac87a30f442aa83cb025e162a2d5c77b0b551eb62c68e770b151e8e2f582ce85730ae421a41af9c2a30ec0d7479b8a3e35ca2f7c55506a6162a266c1dd0bdd108626688bc822f175c2104111822e044457f45d384920aba245c433008e122a2c3c79b104510862e98852882f108420b402d805600b4582434d819e0d32009c0130b0e1e8a3d2c03b16911e8e5e5811702362c42156c5d7055a34823d0c03d00722b220f5c1eb033918863108a528f3f2c8c13d8c0c8f370b5c423479585ae212226dc009116d1246248854d09b51e462ea87908cd317644854471826611c2269c0090fd90dee1f38668837b17a433784d306f606f23c8c5d710911e36004888c8f1320a416b884c8f0f1b0c3eb478584c20a52342c685121d0dde27583768ecf175443747318b8a21a2202c7310e5e325420245cf83c23612206cc8116c61034641437786ee19ba137c1ff0499080e3b385ce8323080c13781908f0329941dc8c088a471474291858489e313c461c477f96ee05d459f47538ea62f623b3c76718ca0d0462143ed8ebe2de2166c3ed05991dee0e881db18311d1e3a38d9e8ef316ec46f829e86c3295c1b08a648ee3))) (q (ReplayFast.packedGroup 6 0xcdc3478555071e35541ac86491b660f641a98421183d06ee1ad8557071e06ec224826d04d604ac22883db1c9a39c40b2435b829e0dac19341bb8aae18f4347838b06ce0e3c2218b4f037638dc1ad438f8752148c30f43678aae18f41b3436b84c20e2c1b582528717049c4a9844909ca0ea4291436b8aae18f4022822b06cf16341d287ad1eb22d3a1adc2291aa90d6619b8045011a13fc6c843558d1e254c6c884ff07b10cce2aa83da85e703bc179813f055e119c6e2863d0d1e11e46f28d0104620ccc68b824486670cc41158253029e0cbe19084e285e703bc233863d1ec2379431f829705b205240a780830eda365c3c485870f222aa216ccc7317a205bc5ae4245866618fa118c3a50aa504a6094845b08ba232a110c14f04a506ee2aa83b281e3150c277858481df0064077862507d60d6a077c0ef122a03bc46280ef10ae03bc0dd822108b60fdc0788e130266230c226422188b60fdc2eb8dc90dae0d6440e41bb81de23da0cdc451077e009a078c3f70bae372434a886281df03bc46380ef01e2006400488a51ac2115428740f191f203be07780f1108e222422d835481e303bc7448245108503be00c80f9112a213429f85d705e6347470387f911de11541f5845d119a03c4689837d00b30ff40dd805881bf1f743fa80310f9d006606f88f701be006430180ef033622cc00480528337180c029846b065e3234004886704421f92077c2af01be006430180ef001222d2077c0df0032339c07c88b5112a03bc70788cd07ea21cc280884c81df118c24683e108121fe206fc01901be2314301800900a60abc46286031cfe228c46286030012066c70788e508b234143718d4301dd066e231848d07c2239429a84591a0a1b7c36187d7101503be440853910ad037e00c80df08d603bc64682af0c060024299819a81df0abc00c80df0c060024444853301de066e03c886881df006406f82310bc61ac43f482d901ee03bc19282630342170c24c83fd07f622ec0a4813903350b664118587099508c63018009030d085e1928396830f222445683a311d9037e00c82af19ce037c0c385c5042e38f438e82d910c1085e6728d61026a116443741879112061c22c88ac830f0ebc299872110d1037e06f85c5030e38f4392871d0d86345410b84591121085e2998c9d0a16118c24683e10ba615ba0c3c5c508c6345c24683e11ac2116420487f081bf22242318d17091a0f84456853311da1b7c3c387e88033006447b8627055e061c00c854701be08c42c885c509b2219a06fc0f91c7a1c7464c87250d8614cc2a380df1a7e085a118ce3d0e3a326439286c30a66151c69f885108aa085e24683e10ad6135c11884531199061e00c88f882a7156c6e38eb306fa1f9c1fe84508033189c00c40ef864a0e2a00cc153030e006410b83af01de0fdc1b38d2910fd0d9e22d80cb86ce341200cc01901960fdc22d8d2909a2217a065c0cb110d09161d7845b09a9085e4318d2b111503be435813508b603ba065c85d026a032a00cc45b00320aba0c3c153030e232445384b51109061e0c388a110ca14cc03c4187830e339409a8882830f223429f807910d9054e1d581531c1a061c10b888b113e1f841fb845b0a8e091471087330e5e19cc68485051c0a093c5e1421788b6085c44387df0a9e399210bc45b0642039a0c3ce0d030e116c10b43678c5e1cd44284217855e151c74185350a8e0ebc1b5838f0fd6351412287330d8615bc1f08d70830f383422d8d61042e33ec6a241538756061c22d8367108a222c44f86d707ee054c3978e131a1204cc282436786ce36fc2eb84d110a90d9e1b388871c2604cc06541878756116c1d583c3030e21546fe8d6a8787231400c8cfb0dae21521d5c8a50786383446383ab122a3394127880902d62f0a1e1c8a5122a0eac463853f08aa0ebc6728cab026605ac392863f17da1ae41788dd716290eae4638d6112290e8e31787270dcd0e8622d8e64830f341400c862f0e6a061a1c7c503115e0064455438b81ee098c0d0849907e611c20a9c3f70a8e1344422815310390d9e4458819110e0d9c41f43718b8e0c8c44e40e584920392005c5cd04b20fdc0058cae86d7085c341435b88c612321acc25908090cce6d9829685c304d4300400180020f4216ec0011c610b6e0008416857f00041e140c58002031214ac0010e990226000808884470004111429180023cc2119c00104650a36000858080ff000403f412f800204ba145c00106b50a260008b06822700040894237800208da0d0c001034108be000822e84cf00047604255800210ba11dc0011d1d086e0008cac83d3000438b41cd800210520d7c0010a59069e00085be830f151c306885682c3040424540df88aa124c66e8e3d0e3a32647108d3b109a037c3fc415f9c7a1c7464c8d3f1199055e2e288c682a7175c12c84050c1901e618a80788297147c292858481df389422740c7818e03ba094c8f508b2238a07ece1f1c5e222207ac4ab051903c675988ee81df23a422c88fa811f1824710808e81cf151c365829081bf0bdc47740cb88b608b2063c45b0cad030600488b081271dfc0b5816f165d01163a980450c620fb2047c5d50fe10236046808f0a4e2de2047c16b02e22aba046c61317b101863ca882680bb01043b4405b8b9617ca02cc70704a901160b5875e805f) (q (ReplayFast.packedGroup 6 0xbac098843285d7117c00640b3849e001a006c37d001902be0598bc1015e298a0d9c48308f60062020c0410365064e0208192833701040cd40f1808203c200cc041003103be02080ee8003010400040c98082032216bc0410db907ce02081f2859f01042f6400f8082003a045c04101150b1602084a8858701041f742b180821282152c04109310a1e020847685070104237407380821142013c041004d011e0208072808705bc55e4041850e0a0c02384810082010c129428385060a1e23480468507050c0238041008611fc14b427f8baa1baa122c1f70921011e1228041008e11541ec42458f7e1e2c3cb8d610ef908ee77e8e6105d5017e303870500bd046e15a8eb51b62046c19a422d97b62e740b58c8882a70eec315816f02ce2e42006c5e70ab6344c71382a503ca0ea4223800d07ce01cc37c83d7017a147473a400d801a389c1d48d1303ca179c2ad82a5088e37fc1f3807307ae0f64027851d013a0c7c32a85a9097900367138d1303ca179c2ad82a50d4200341fe844706f504c67138d1303ca04c407f83e702a5085616b812c83a715ec0d741b388f603ba096c837105210e4409831503a620e409a81b3025a1c7465c870a836706cc22c8ce7104d06ce10a82af047620dc40d822d102620a422d8cfb036508ee3128838842b159410a8626845b20dc18a822c842b180c10a422d90521a2c10ac0091045074e2a08321037a0c8438e8c9908b61a2c0d98812838b1c7c397862d037b018c2fd41b38dae388469d88110fa20bdc41841a782ea2d7a0c2cb8d02ea2d5a0a3cbd1172605ac639413b8ba6001a092cb6102ce2f5208dc5e30475045629f86ae821f036c6ec41098aca39ea037c52309c9009630881ac800f00945aa800717861204236847d028605640aa815b18ae317462d8b8b14e62c6c623807502323134037864d0c9e191435b8f3b189e3cfc1618c5280df2ef41d3827f186e3bbc6004025804a050c5c5846d0bb900965e18007822a04240bd80250b4a001c06a814700671a9c1c4400782f600942d2861d00de2d540b78c5d0796315c01981a70076043c58d811b1a4a1934003814f063a311a08dc02516aa2c6c067811514e604240bd861d02de31742d283cb18ae00cc0d38c4d021e053c09d8c5f024a046c37f41258276317c58d80cf14e60494075811b8c9a046c1c483b905ca313a09dc1d903a604ec6004125988e2c6c13f8c01024a317c0e9813b9832049e159835e824b311c58d827f180209cc7ae85591cad046e35983e2822b00940bd814d0b490426012817b0d6a1692037c02b00522c6c0a28a7280670e141e98c52804b009462e816b1716313406d8051024d009608a8025084e10b40198b8b008605ec4f98469003203bc2c6814f01fe0a5479481ac80670454012842b18a610b42138407021227cc0b48ad5189a0144037803316360bc414a8cde806705a456a8c5b021e00cc09d406f986e072c2d581dd083606240e282350582317c2638db6806702d40158387007e0dba012c02518ae0f2c0848105024a0612012c109020a049408581150236007c0128185016a049435e8b1b0056019c036810f02f602841e98c8f00de0714019406f98a600fc647821918b60e44036806f054630642d586370e36197c2b281b309f6130208dcc4d022a316c1c880b5021204140928c370d7a2c6c015806700da042c1518043021e0b0460c85ab007a18dc692865f0c9a046c0c2cad502d22e2c093c17b0d69046e58d810f023600740418b8b0e1e2ef460082730339046e050802704320612084c1150086043c0bd80230036033406980db16362e2c015816915aa31340d383cb07a6315c629803f08be19fc08d8109058216ac00c85650e35046e58d8c5b00de019c05082350b563c6c1b18e56822b043c4f98127022a046c6268c371e3e3c2420f82831e0a2e2c01080d3058a0b0414a8169163616ac56a802b07960f4c62b8c5305f219343878c010c7a06720d3c0b502770f2c62b411b989a045462e816b1716036c62e817115aa05ac5c5808302f606b417f813a822b313433f8611083e2e2c0b58c5c821f27cc08e811b021e045462d8c3716aa2c6c17880d30d7a0aec15882870832069a056c0ad014a2b0208fc11f0b2d06ee3c08c0a8187030c756419399ce04fc077415f86460e02098c0431b0504b6658813505ea04b2094c66f008e06f2073c6c50611023e394869d0e4a19ac10a81930685000617980530001022639888611afe21ba000c2f30002006423384790d1e023c0448e0d06a60abc0738133045a03e40af40e797e22e8c644816701ce0cf4288408f8d1e023c1aa8244811f383404780fd88ba116c466408f8252055c71e871d1a2a32c40478315196e23e2047c34510e902265f882451e2e36445d184ff02d22be2000c13100020c8422a80fd0e3a3264047815711f2239c30288a4800304c41798e0d0aaa11541ac800106421a5c5098ae717ae03f40b4871d173232646588089037614bc16740019c82115450980fd00021c742978c99196206ec16743599c1a115418780fd0e3a326465881bb06a71504167c2cf00f223e2167c86d10ea358443241bb8c1213f43b341318a1e0bcc233847903763834134863d0d1e15541aa838f089204c412687190b1a1554272877b0f5a1d242f482ce837711e423382f30376) (ReplayFast.packedGroup 6 0xf642198e8b01dd062e2b88577035d01ae0c6806b04c60fac3cd830b0b1a1c6407b85f702920a6c7ac81cd05b61392035c06b04c6058407b818d02920c2c137868f1b760b146de40c384c6058405e8e3704de3352035c263053e01ac18581ff01860592035c263053e0a6c0b083eb01ee063c66a8cd7153609340c5806b0d460bb412182c51aaa03ea0c7c2630536184403e80cd052d06361f580fa830b0814013417583c6077c14c416183da13a20a2c3911aa1049e1358e0082332d740ba8b92821b061463240fb819a1232076c01b004217ac0b040eb86ee06dc16740e9864a038e190802481b317ac15240d18c4a06ca066c463019e033448a40cf88da11ac06740cd88da11ac06680cf88be0002066c8f708da11ac22f8001019a175447240cd88be11b42358001019a033c6b588ae819f033422a83f91b86351a066c45f08da11ac00088a2819321dc44440bf9c561bec31788891a8e14fc2c985991c0d02de19387b1004902d60298330813315540f440918a7e0ebc170407580a6064a020c483008100367138d1303ca0df400684330582156c1ef82350382179c65180671dfd01c62de85b305720ffa02dcc75034e2e5201ac1fd05e900ce16d83d6804b00945b1803300ea2f5c05a805a80670264640803518fa0e1c0198b25016e00945b1810d005601d45eb816717321a5c63b807d000e01c41a682a301dd01d6048846d004a03645b14035816e00cc04c80e9013232040128b6300662c94067810d142612b40768391071a0e541c380750c8e31fc63c8c8518fa129c32883c701f60a8c01a8c29054e31dc63380bf01921a5a05bc099190200945b18033164a033c01d840d081e31f405b80cd1e36038a066c02516c600cc59280cf021a02dc076864f0d6e02647a58c80816f0264640802516c6103c63e803301d1026623e8bd7004a2d8c0b78467190501c60e781db03aa30a46338127181d00ce0aa802516c62f5c038802517ae03540a2869718ee01f400383410066319a038c1671731016e0b78c82804b016c5eb807119062cec0b58c77173201f4012405b82aa2c9423e8c81090231fc1c880711906016c2038143173203442568ad302b229fc05880990d7e0f940bb8c7715ce0924119822b188d02662408c7f08fa32041c88f3f18fa00fc08c802b02461a7c325863906962ef4066836304e63b4a02dc48101322e640388c8310e231dc75e801b1c6a11f46408c7f07221af45928119005619fc16082a100b630a4003803d016e09246a8405b98ce07440ed81dd03ae30a46238c8500b6303a074cf3f15a501c6236807081af1af40c682f080e3117c06b80eb18fa0f4c0758c7d032a32040748bd708be02d40c786bd00e106560758c7d1e3e2e645eb816907a62b9a075cbd701d63c7c5cc819518ce05a47848ae718ee006c1508341000d065622f80d681d7117c35e8c81070e2f5c01f845f016a01c406bc67f18ed01c65928c81032a2b4c03880cd98ce075c06b407199022c940ca8ad318ce00ac5eb811d1a4a18dc344864d0cc631dc15e829b019a34dc03882e5093a321400c84e6819b03ac16f80cd0546042a0cacbd70056319c1a08c47023a354c63381d103ae30a460781891e3a31da06bc0d7181d063614a8cde81d30e44071c3c518fd03660ba8c8281af319c0e881dd185212bc64240b5816a029c63f83cb15cd02460a18b9880eb0e1c1c68c7d06a231e202dc18900ea016c633838318ed01d618c81e71426034c06a80d9052608a411384b880b70b5400d802303e63b12025c0db062d00d61a883c7094e035c0c683c1035d00662b28018802f08a41124003914a00d446383f7002e06542e5835d032e00c40d883b11d02000c378802901221b241918ac7110a1f2c12d805b0986102c2cb4035914a231c0ca85cb0062065c0d8831d075a1bcc099866d0cf63104140880f1226216a00bc8a5118e0a7422c88c7032a072c2f883f707ba0a7411e85cb075e012c0588391193e1ba468a8c310de21b241f8832306ba03a403a86f30cda12ec24784410daa1b3c35b86ad02ea065c00b80350352168412c825d01c60dcc1a786290f261ecc39e8d110eb9038e64f86e90a62038a0d4cc9f08821b5437485310dde177c071c54501c6081c2b640178d5a19f4298820b002e09d413c80e30bbe0dcc154834f007a18a40d4805483b3117c1758eb28397231c45283f7075e0f7414e81950b96012c64f86f1047a0e4436481cb0da60c8c0fa41cb81623d4a0cac49d103e1d3c3a58825075e0d742a483f703b20f7464f823d009602c437486f1087a0e4468a86c918620fc41918bbd0c9a1acc69281cb032a06941f281cb0aca091c00c8e7b17fe3a745fe41d9903e0c7c41283f7093a15241ae81d90d8e1b7c1f88403064630c41ca8bbd0c9e1adc0fac45908810766412853b06ba0ebc6b386b91a5a0ef40ec839303ea20941ae853b0d72223c1d783bd0162359c696849d0a921d2c3a782851aa220ec19186ab0e461452191c3f706ba0fc408c8402863f2094682862f0e4e372c41d42f988da119c077408990e60be44408459080e022217cccc910dd08ce2b2823285ef0bc40b242b18a7a0ac217ac28705290aee14383568523098407b86bd05220aec14d42958bd60a52179c5650e0608ce12480b2817f02fc119405f8a8e017a098c37d08be)))) (q (q (ReplayFast.packedGroup 6 0x93c2bd848c803f012c02b803d003e0124615401f8176028400f801b01260612024c04b02e6015c6f8804882e702f453640db807e321a049c2691bb1020e025803d007e3a1c04183c9079a30b463d80db02e60c1c04985b30e8905ce01f803d185a015c1608ee30caa2a0c1098c1281b708d470140838096015c04180bb00c202bc4898dd904e236f2041c04b007a020c04f8e03046a0a845d78c25067e305a041c05700963b8c0418c8d012602bc15a80bd0405020e17b80568097015c73c8143009601f430882ff0405012e0b980571cf2012c1ea814f0106036c182819b1c5a1bd403380e11b65012e02b8143007a00fc616804b002e0bba0b9c057028600f401f83c91bda30b4114823500961a1a0afc341182d05062b38c6c827f0c9409dc12d027e216412c8d97122a1d4419085fd02761c8c33b815f120605042a18289025a21646cb891506421d442fe87230cee0a04394869d05ce0d0c11f820f196a1c647868a7a828324545c782ae827f04fc706880c827f23e448a8751064217f42cd871d1a2a231c69388a48277245440687510fed049e7698d7907d60a0c38880fa824b056c000411b864a0092045c2570235014e068805280d701ac0458e1282430fa41ba41198e3e0242080c0bd045207840988f00816b01cc06880b480b30fac02c40e59a7a1b9a06ccca7025902a62b280a88123036406880e510de2394048884904be0402048c2f30bca0abc6988455119a039443788e5062a024444841019c6622b2072c06101b3239c47280fd119a1bec456407581a201d206bc1f11bb9018606b85e30bca0184077813f055e01cc2f285e301a2186403080ef1bca0cb42f0806b00020b9c705815308ca01f46f68db300d208c2030c06107d6050c0c1806100e60cb406885b302021e6c128814a80c3050c03985e50bc638d419686190c2e034403085b30bea03640728459174605cc57c82dd0a3e04060ad830a81b32dc422c80e4815306cc06c406b864a01aa039c0d10989018605485e50bc601cc030832501a2038c2f188e480e717942f085e300e6212c46e87f301a209040d58007153632ec4f58c2080e717942f085e31092236c3f8824103ee01ca054c5e50bc616cc19682e311c20c940a082e700c2178c2f286f518d6183c05440f386520b9a02cc0590319035e0688d0a817315940d98ce6811f023c70f88b480e701cc2ca87f68047008c00d8101059902ce08c8c7280df01bc157409384d20c1a043cd930165010e0bc804280f7024c0928b9680e715342ed82aa806b0114046839b033203cc0b280d302421af4669822d0366035c66f85bd00e600d409382cb09ee0a1c0ba819f0a8608da01ac557056e0a3c01a80870402074c11c40738d7a035c214847f00e6145c28e83d680e7034c0d98cdf01ae16f40908cd3013202f4039828f027501ce05e8069059613dc0c481c30aa2067a02ecee3036a02e402381b90cc201ec082805d00e60aec0cd40f39c9a023201ac0f3006a0a420ccc08d008a0bc40cbce4d02c9022606884631a2e02220cac12d04b638ca0c9c79119ed01660ec8d1306fa117c02c413b89e204ec537820d14cd04ee109821117f50366127813a809b098c07b81550286036402640958d1a1b0404a8341187106163ab8185061905be2b281b282a313846fa413d9cc61ebc27c40e5849e0394003410f8012034446340ad815a11ac00340ad815a043c09e800702a22d440aec8c5114623942ea8d6a82a332d405fc45b017d04f608780ad000e136c47b811d81f2233422e85d51c122252087c007021e0fac20380ad0aca120c23d80ef0262047409e845b0f1a2d440ab8d990e4a2d443c6853f090611ec077800900f222fc4368e0d048a134a09ec48308f603bc09884db11ee03e42a085f90e3a3264104411d978231543668c59072204741f286bf0da21102087c1b3000d02be2fb80af067209a4185851f0a4a14ac0f483da815f0c243b885250a560f6a056c0d1000d02a65ac8bc702de31a2051c10f1e0603ba04ac2d5061e0cf4346408b864a04f4026407f80fe2aac5c8817116e901fe03f8ab902d62b6a03fc16902ee2f32026c2630dc1005600a81930d9a02b40cb8ee280933a143434015809200545d780af158202a42e78bc0809302b40d38bc1015206545604015815e2b040548bc1002a19c45f84015815e2b040548bc1015a26c400a857d1e1a088c5ec40158ac6012400a8219015e2b040548bc1015a01341cf807e809b02bc56080a9178202b402480150432013403fcbdd084a02b40458bef17560574321404d815e26c40568049002a086405185b1093a01fc2598bab02ba0662024c0af158202a45e089b1015a158c024857d018901260578ac101521eac5e04015897e022c30583c1073208640578ac101522f040568bef009201344d88095003e08041bf8267080e1eac5e68151084a2eac0ae81a91dfa0a8c153865d16861adc00a844117d106a65d5815d0475025604a80ac815f0654056c1a9015e298c0568197049d06a60578a6301622f8c0d3c58317e1022e0458bc1015e02a47268ac0832b01ec04a415d97562f3413b8d8102ba2f52045c08b0d9a064c0ca819784562f620cacbe30162298c36681ef19de1b342bf8bf083271aec5f180ab1581063e56d8a8f04f62b120c6c45f0262344c1be82eb1b52) (q (ReplayFast.packedGroup 6 0x3a6c1a3834318921e6403b817d02fe0542008c051122a09240308071012a2454190853311f20ebc03c85ff10da1ca40328bb30021025619280e280c301840b780b680c30184190816f0109018603088c900c200244cd808581b20092038c051114a228c042889500e21cbc389888880e301c404a8891010a34ec02c889a812b225406488a2810b116c44a40719112228c2a385c500e20e8422e8891114614cc1908d1d0992224c098884080e3228c2e281b880db0c740364069816603cc3d88e5301ce04e409b82251b6637b403480ef020605bc042833900e204a40b980bb034a0ac2042c0b301ce36cc72382250f6203cc042809480e302cc07980970642266c40189091a321ccc339832108c201c2081c0b301ce36cc72382250f6203cc04281ac81df02cc0738db31c8e08943d880f3010a0c0c04a40e781663b8c3d880f3010a394c07381650a3e149429580cd025e07a466f80ad1c8e0cec0a940859d863a3404280e6816702cc3d880e1032a0b9c0798103026e03bc02082f919d60b62092c1a303d6027410e410381c236f4138810181de0be4675815281671ec4070819505ce03cc0a18dbd04e2376424182f9016503ce03087b081af024c0d440d1807a1e9205cc36501e102a619c82250085022622d884e80a30144039407581761b940f4405181720144054808906360344029c1250049014647b855f01a2014403a846300a6024471a8ccb10ad01ce030807302aa035c039818102be034423681b30286056c08185b30dc227ac71a80f281af01cc0af80d108da06cc240814302b6040c2d980830dc238d406b80f38f62065408640d5820203cc023407388c6057c068810301de37940b6807301aa39c414b407381a2040c077816d02be3794039825302560cc41158191089105b60af80d1020603bc6f28dc500e605d41298331045618f40b6417582be034408180ef1bca05d42d98dc500e6053c31e8f6105360654232807d02db024c0d74043808605b202ec0fd08b20172081c5e5020506fe11580bd015f0184057404380862a740b88b4082c3058408441b9864210420dbc27918d1038e0b780e282ef2b6c13c8a8e81b302dc1198e0d0492001c04d8dad016e0184119830f032a31ac1a1822b1ba61a6c34c8add172618b464c817701b2214448a41b58a7e17ea0cac215036a161c7058061032a20f20dac7891b2e161c3848e0a824f049c157405980b20aba090c121055d06ce22282ae80d701ac15740878aca021a0c5c18b055d03ae07582ae81330264157414b82960aba078c0f1055d06c61c582ae835f08c415741ab89ca0aba0d4c333055d019e03382ae834f17bc15741a18f360aba0cfc523055d067615f82ae83371dac15741998e320aba0c8c3a5055d063636c82ae83132ee41574185896e0aba0bcc6f9055d05d620982ae82e7201c157415f9b760aba09ac289055d04ce2b28b3c82470b0c157410b9af20aba082cc1b055d040e69882ae820313b415740f389d60aba06fc57f055d036e2be82ae81a715ec15740c18af20aba05dc577055d02d62ba82ae814315cc157409f8aaa0aba04ec543055d026e2b284f481270fac157408b84960aba041c58d055d01c618e87d280db0c8441540678aaa0e3a02ec0d10181015e2ea866880a303446634005800a1d82025c10300e1012606f87fa807f04cc152403b97a62b7c63a40278002031a011c5d5012100862ea884a803f007c271400391a2000c46c401f88ca09e4180401d84c60a62006c273016d001601e801d000a0034615822b182e007c01e89d500ae0d040458c1c803f00f4002801d00962e045d7801f0042056c612402186421e6200fc03d026a1dbc0ad83211849003601e80051856007419b801d0169001602b8005046a0032002c01d0096015c01082b7058e3c5401186bd004e1e1400281bf0092007a002c0570d7a00143ce874f00a21dca002c03b007a00fc02e887b0ec61d942a583f9000901765cd8739026a1d0a00fc05700461af401082b7004e1e1400e804b003e3b8c1938164803f015c01082b7003d014609a8560804f015c0118021058e0adc0c481df004e014404e81bf1d8a03dc3438057007e048c146851b14621704396405180ae00840118027056e1a1c024c0bb09fe3af2013c1df017a08a4126402380ae036c1e483d500420adc163802301fe01740808131004e066c04f824318962a041078c10804f015c01082b702023a2c3434021807e321c02b80271d6a38d408580210b3e1a1a013c3cf0792371c65f80270042167c763868702b631d4625820d1821009e1e783c91b8e015c6ec8317020601b40e3801f84521a1a00ec04b00ae0074489809f03fe007c11a8757061a09c4721802706f2167200fc01d03fe158c04f804b1226015c01e803f185a0f2400f8757061a09c40cd8e42803f00740ff803d0096020c1158c1702b62ebc30a803d01e60d0460e401d8106015c00f800d02b60122006c2c100a2028400e801b076a0724006810a80a30b040348067038200842e8404980ae007c771808305fa17dc01e803f185a29ac1ea83c9045e01240348067017a026c60b8e45007a00fc61682fb00ae014401080d30126083c5fb4093842e0672028c5f719a604140cd842904aa06440d084b10349012601e8baf00ae00fc61680a1003601447348c1d02be) (ReplayFast.packedGroup 6 0x108c000841f08f2013200bc2730ded003e0038019002e003c00582731a72391c0c0801f0566188c08283270f620334271401f819a010a00cc017001e07b471b800b04e6144c00c83270f62033402d81431ce231d413682d30bd6006e013805d01fa019200cc0bd0c4638340054017802e000400c8011019a094a00cc01700020044066814f065e022200bc00f04e6000c7238ed3002e36cc003800b00020b4404180cd1c1a11ec0c686591ce203b41bf4017800e0004001808304e6027c10e8089013a005c00d80ac802f0004005827312260c9c3d88011019a01ea007c007001e002c000827300e2005c05680cd0032053c0a4814d0006020c0448069013e063410e8f3f013a007c070801a803f001c00182730c9204941b0820f037500660038001001e005c00880ad001609cc066804500320c9c19480030106022400ec09f043a027400dc01b017e043a00dc8b50482012200cc06900f5005e003800b000209cc06680170036120423e848302b605640aa80190cf2196c0348513021a0d84088879f099a034405881448037001c05e801b008a3594115819d01320c9c04780d3004603ea00dc007017a01ec01a8d650456067405787b0802f01f400b82c8801f003c2408483000e00040cf80cd01ad006613980070302060c0f380470172338a008c0070902120c041400f819a017c1298149003d002e003800304e6065417380010082020c0a5800b18d6001c0a1815b03060604066806f00e606fc00e808b0b6e09c40258e428017001c000800304e601040a58083019a0654173800b016e040403f815300360374150830c8017001c13980410006000404180cd032a0b9c0a781490146007c02880b300fa3182001c0070125000603880010112171c001800b05d2043a005c2730002022429f800a8007001c0008407011214fc049809f09ae000c07d8181030603c406a8057001e019407e85c704e60c840de858f0e4a152c6b384a311d5003e00083710111002e03283210389000e0008407004500060008003005201c400780211096233c01488af00f2002a007c00708be09cc000800300e201b4049809f05ce0654027800f00320502007c0950051000e03880070a7e171c00082730122016419081bd0e3a3264001807701ea34744294003810e045c68c860908b623ba000c007012609cc00080df03de024422f800301f60ea4223855d07b2254c14b4003800e037c060812708be07bc049809f0302060c167800f01e210dc2d6812101da36840ad81ab083a0a2c114826505ad0006003809300220004001817300e23834044827300c6366438e8c990a7e043c1398063006238845df845b03f500c668e88008007001c19582731d3e09a42fb809f00060ed4048845f00b2086c1fe828705ae07f43a4807502f1000e003832b017602242fb813503160b14038800301fa00c2000c00704d2024c04f84d7021606840cc8071013a0004019845f00b20cac05483d6806701e40614001800e09a40498001003a03ea000c007013a09a4049809f000211cc07583d7065602a401140018bee001c049809f019e00041958032802309cc00880b6818722bc46b829d119d02a6003839d0bd6027428d825502790046003809100b20044087827300c601c429f8d1d017e23ba018c7470e3a3264710871f0fc61f3401887ee8137056c0a7822c80ef019c03b825f01ca186a047ce4b00e6188c13487a2811301c447b802908b6026c3978d09011d0046440802f0f6200a40178011062200a434588f680db00bc0ca80290186116c0448079105601b40548d2104b21cdc156869d15f9030e47b809b0e5e3424038808f9a0a2312017c02f011e23da054c0070052152c02c88f0811f00bc014845b011e026c3978d091a0a01c204dc0290dae026a047c8c5005f043c05f800700ca0c84017884d0a8203e468e8675018623ba017c261064200bc2a080a916e61fe412081f7011d02a600380a900c9031e02c80908187016407e402f821e030c192830f0d1600ba061c00700ca0c94054c8730e76087c477872f00b2046204dc0291a76182471089090baa137a010c5d70041025622d88f680a30144054402780a2009a043c0510275000e0288002810b014409f406b80a201aa040c05102ad01e602880c680af014402b407780a22162039c051067101be028833480cf0144441406580a223e2030c051118d017e0ad8220804711ec066800700e6024c02f81b10002009c01188b5115e23245b88bf102ce09fa02fc63d090e122423982cf000e019a026c47b00dd008e03880290046024447b84571b9100a60038073122900760ad8b128033027c72686db034d004640a868b1055001e032804d0492017c014801102de021c003806101360c3c07089eb03261cdc34e801d0031019602f802902de021c030830f0166013402f816f010e00a4030830f01c2379401482630492001c061816105f20a5a026c24900ca0c74026830f00be00a42fb816f010e001c070809b026604b407b82630102030c0e68161052d0136032831d061e013200ec17b02120d240f3801d1c1501360148019009a04b2032c02902de018608d808480bf00a4190816f01d20212014c011005221cc22d8071017e032c435402f8e1221a2014c547049214dc395805f0c0e00bc1db831303f21a6438280290d16))) (q (ReplayFast.packedGroup 4 0x1fc01383271c1a00145608a8904fa021422d809503f636d43fc4005800e008c0138163019a01fc009800104e6006c57b8af3151e063c1b48005072a0774015870119c5006e00d816b080e2a1c55a8ab10eaa2a9c015803d023d009e066807f04e605940188759020e05ac55282771559008e066814f029a00c400d84070046009c55c82791511009e0a6814f004e00b2011ca8b15ae008c55d403182ee2b8a016c14f15ae0c84044402780460cf45454023800200ac13c86a915c22b943d0811e804309cc66f80cd002e0084046814f00762a3413c8ad88043033400f85f71cf20e6a00fc00704e6337c005819d01f6034c05081131c1a39e41938196802b003c00b827319be033404b8015011a053c01d801f161a09e45e3401f82e206dc5934015819a09cc00a85f71ca60c9c4d181711419005600380010016003c160818900e209cc66f80cd0032005c00a801f02e205a404485c70a7e366438e8d15195201940fd8e06803f001c01c80970026000413985a300062fac010875919c600dc02a86a507b20f9479f8be117ca007c0c24021800e00e40168d510d010056003809704e6337c0668017001602ac05380a5002a006c07f80210eb2079c091836c8043001c340862101b602d4062401f800e0e54724849d065500660078023000e) (q (ReplayFast.packedGroup 3 0x3dc004808900e217ac1908065010206d438e8b8700c2019c08a8325007d0006000812c800b0004002800701120c84012800b00d6065417380cd02b6053c0a3400b80de033404d4009801223dc004811d00c90026004815d005100261908187017e00240294005805e04b2001c71d1932001c0328d1d0e3e031c4774001800e002c00080050006020c04480ad04e60072005c00700020014001808308d6066c007827319be00440058e0d064e035c73c8196800b0014003800b02b6050c24080010906052c617800c800b003c00b800b04e6006466f801500420b040028d65003d001600380010016062406682730046) (ReplayFast.packedGroup 0 0x1120c84038853f000202fc2ff80f900050006002800104c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22093 : (runProg 6 (evenMask 217) (s22093,get4 s22093 0) p22093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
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
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h60 h64 h78 h86 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u78 Z2378 78) 110) 112)
  have u102 := (R u112 (R u110 (R u78 Z2389 78) 110) 112)
  have u126 := (R u112 (R u110 (R u78 Z2390 78) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s22093 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5304 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u117 Z1065 117),(R Z6530 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2151,(R Z7511 u64 64),Z2151,Z2151⟩,(R Z3183 u46 46)⟩,⟨⟨(R u65 Z208 65),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1310,(R Z6853 u31 31),Z1310,Z1310⟩,⟨(R u112 (R u110 Z2495 110) 112),(R Z7762 u64 64),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,Z3575⟩,⟨⟨Z535,(R (R (R Z5860 u60 60) u124 124) u126 126),Z535,Z535⟩,⟨Z1485,Z7050,Z1485,Z1485⟩,(R u53 Z2722 53),Z3809⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z6234,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨Z1818,Z7329,Z1818,Z1818⟩,Z2904,(R Z4554 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5376 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1154 u31 31),Z6602,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2223,(R Z7587 u64 64),Z2223,Z2223⟩,Z3261⟩,⟨⟨(R Z328 u79 79),(R Z5704 u102 102),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1340,(R Z6916 u64 64),Z1340,Z1340⟩,Z2581,Z3629⟩,⟨⟨(R u68 Z574 68),Z5974,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z7131,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,(R u117 Z2742 117),Z3875⟩,⟨⟨Z914,Z6310,Z914,Z914⟩,⟨(R u68 Z1859 68),Z7395,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z2929 57),Z4676⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5446 u102 102) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 (R u22 Z1184 22) 32),Z6682,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨(R (R Z2267 u48 48) u60 60),Z7647,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3373⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5783 u60 60) u106 106) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1384,Z6943,Z1384,Z1384⟩,Z2623,Z3692⟩,⟨⟨(R u78 Z681 78),Z6054,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u32 Z1623 32),(R Z7193 u31 31),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u53 (R u22 Z2762 22) 53),(R Z4275 u106 106)⟩,⟨⟨Z964,Z6378,Z964,Z964⟩,⟨(R u103 Z2004 103),Z7431,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2946,(R (R Z4725 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5529 u60 60) u102 102) u124 124),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u121 Z1265 121),Z6787,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2433 112),(R Z7688 u31 31),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3503⟩,⟨⟨(R u65 Z430 65),(R Z5812 u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1422,Z6996,Z1422,Z1422⟩,Z2673,Z3739⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z6130,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1736,Z7254,Z1736,Z1736⟩,(R u117 Z2847 117),(R Z4382 u106 106)⟩,⟨⟨(R u68 Z1002 68),(R Z6458 u31 31),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2030,Z7474,Z2030,Z2030⟩,(R u121 Z3036 121),(R (R Z5256 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5309,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u22 Z1082 22),Z6546,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2194,Z7523,Z2194,Z2194⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u65 Z218 65),(R (R (R (R Z5669 u60 60) u102 102) u106 106) u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1325,Z6886,Z1325,Z1325⟩,⟨(R u112 Z2499 112),(R (R Z7795 u31 31) u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3585⟩,⟨⟨(R Z544 u79 79),(R (R (R Z5866 u60 60) u124 124) u126 126),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1497,Z7071,Z1497,Z1497⟩,(R u53 Z2727 53),Z3829⟩,⟨⟨(R u65 Z840 65),Z6254,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),Z7340,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2908,(R (R (R Z4579 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5394 u60 60) u109 109) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1161,Z6622,Z1161,Z1161⟩,⟨Z2230,(R Z7596 u64 64),Z2230,Z2230⟩,Z3317⟩,⟨⟨(R u4 Z340 4),(R (R Z5753 u106 106) u109 109),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1362 u31 31),Z6920,(R Z1362 u31 31),(R Z1362 u31 31)⟩,Z2599,Z3637⟩,⟨⟨(R u68 Z586 68),Z5990,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1590,Z7173,Z1590,Z1590⟩,(R u117 Z2748 117),Z3879⟩,⟨⟨Z919,Z6318,Z919,Z919⟩,⟨(R u68 Z1864 68),Z7405,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u121 Z2933 121),(R (R Z4684 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5478 u60 60) u124 124),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z6715,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7655 u31 31),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3413⟩,⟨⟨(R u68 Z378 68),(R (R Z5788 u106 106) u126 126),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1388,Z6961,Z1388,Z1388⟩,Z2647,Z3713⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z6070,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z7217,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u53 Z2810 53),(R (R Z4304 u60 60) u124 124)⟩,⟨⟨Z969,Z6402,Z969,Z969⟩,⟨(R u103 Z2010 103),Z7438,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z2954 57),(R Z4730 u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5548 u60 60) u106 106) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1274 121),(R Z6805 u64 64),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 (R u110 Z2482 110) 112),(R Z7702 u31 31),(R u112 (R u110 Z2482 110) 112),(R u112 (R u110 Z2482 110) 112)⟩,Z3530⟩,⟨⟨Z450,(R Z5816 u126 126),Z450,Z450⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z7006 u31 31),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,Z2693,Z3775⟩,⟨⟨(R u15 Z707 15),Z6162,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1764 u102 102) u106 106),Z7269,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,Z2878,(R (R Z4409 u60 60) u124 124)⟩,⟨⟨(R u68 Z1010 68),Z6474,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2062 103),Z7480,(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z3040 121),(R (R (R Z5274 u60 60) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5324 u60 60) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1090 22),(R Z6566 u64 64),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2207,(R Z7536 u31 31),Z2207,Z2207⟩,Z3244⟩,⟨⟨(R u22 Z244 22),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u22 Z244 22),(R u22 Z244 22)⟩,⟨Z1329,(R Z6900 u64 64),Z1329,Z1329⟩,(R u57 (R u53 Z2518 53) 57),Z3594⟩,⟨⟨(R u4 Z554 4),(R (R Z5870 u60 60) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1501 32),Z7077,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u53 Z2732 53),Z3837⟩,⟨⟨Z859,Z6274,Z859,Z859⟩,⟨(R u4 Z1836 4),Z7350,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2914 57),(R (R Z4610 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5409 u60 60) u124 124),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1167,Z6644,Z1167,Z1167⟩,⟨Z2236,(R Z7634 u31 31),Z2236,Z2236⟩,Z3339⟩,⟨⟨(R u4 Z347 4),(R Z5760 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1370,Z6927,Z1370,Z1370⟩,Z2604,Z3645⟩,⟨⟨(R u68 Z592 68),Z6010,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z7179 u31 31),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u53 Z2754 53),Z3883⟩,⟨⟨Z941,Z6340,Z941,Z941⟩,⟨(R u53 Z1891 53),Z7421,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u121 Z2937 121),Z4706⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5496 u60 60) u124 124),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1232 u86 86) u96 96),Z6728,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2320 u46 46),Z7670,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3422⟩,⟨⟨(R u1 Z392 1),(R Z5795 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,Z6972,Z1392,Z1392⟩,Z2660,Z3727⟩,⟨⟨(R u78 Z689 78),Z6094,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1689 65),(R Z7229 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2833 117),Z4312⟩,⟨⟨(R u4 Z978 4),Z6418,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u103 Z2018 103),(R Z7443 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z5205 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5558,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1280 121),Z6826,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2486 112),Z7720,(R u112 Z2486 112),(R u112 Z2486 112)⟩,Z3538⟩,⟨⟨(R u78 Z472 78),(R (R Z5830 u109 109) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,Z7024,Z1447,Z1447⟩,Z2705,Z3782⟩,⟨⟨(R u15 Z714 15),Z6194,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1789,(R Z7291 u64 64),Z1789,Z1789⟩,Z2890,Z4418⟩,⟨⟨(R u68 Z1016 68),(R Z6490 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u112 Z2076 112),(R Z7487 u64 64),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z5282 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5353 u102 102) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z6590 u31 31),Z1129,Z1129⟩,⟨Z2219,(R Z7577 u64 64),Z2219,Z2219⟩,Z3256⟩,⟨⟨(R u15 Z289 15),(R (R (R Z5695 u60 60) u102 102) u124 124),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1336,Z6906,Z1336,Z1336⟩,(R u121 (R u117 Z2550 117) 121),Z3614⟩,⟨⟨(R u4 Z561 4),Z5958,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1507,Z7108,Z1507,Z1507⟩,(R u117 Z2738 117),Z3866⟩,⟨⟨Z888,Z6294,Z888,Z888⟩,⟨(R u68 Z1851 68),(R Z7361 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2921 57),(R (R Z4643 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5416 u60 60) u124 124),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1177,Z6662,Z1177,Z1177⟩,⟨Z2240,(R Z7643 u31 31),Z2240,Z2240⟩,Z3353⟩,⟨⟨(R u68 Z361 68),(R Z5775 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1376,Z6935,Z1376,Z1376⟩,Z2609,Z3675⟩,⟨⟨(R u78 Z633 78),Z6030,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z7187 u64 64),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R u53 Z2758 53),(R (R Z4242 u60 60) u124 124)⟩,⟨⟨Z954,Z6354,Z954,Z954⟩,⟨Z1937,Z7426,Z1937,Z1937⟩,(R u121 Z2942 121),(R (R (R Z4721 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5507 u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u57 Z1239 57),Z6761,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u15 Z2414 15),Z7679,(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3489⟩,⟨⟨(R u65 Z422 65),Z5806,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1399 32),(R Z6983 u31 31),(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2667,Z3733⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z6110,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1712,(R Z7239 u31 31),Z1712,Z1712⟩,(R u117 Z2843 117),(R (R Z4358 u60 60) u124 124)⟩,⟨⟨(R u4 Z986 4),(R Z6446 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z2025 103),(R Z7458 u31 31),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u57 Z3013 57),(R (R Z5232 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5575 u126 126),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1300,Z6836,Z1300,Z1300⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z7747 u64 64),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,Z3568⟩,⟨⟨(R u15 Z512 15),(R (R (R Z5836 u60 60) u109 109) u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1473 u31 31),(R Z7035 u64 64),(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R Z2716 u124 124),Z3792⟩,⟨⟨(R u15 Z723 15),Z6222,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 Z1802 103),(R Z7298 u31 31),(R u103 Z1802 103),(R u103 Z1802 103)⟩,Z2898,(R Z4499 u102 102)⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),Z6502,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨(R u57 Z2095 57),Z7502,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3179 u46 46) u64 64),(R (R (R Z5289 u60 60) u109 109) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5305 u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1067 117),(R Z6534 u31 31),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2157 u46 46),Z7514,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3211⟩,⟨⟨(R u65 Z212 65),(R (R Z5585 u60 60) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1311,Z6866,Z1311,Z1311⟩,⟨(R u112 (R u110 Z2496 110) 112),(R Z7767 u64 64),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,Z3577⟩,⟨⟨(R Z540 u79 79),(R (R Z5861 u60 60) u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1487,Z7065,Z1487,Z1487⟩,(R u53 Z2724 53),Z3823⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z6238,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u4 Z1822 4),Z7332,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2905,(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5379 u60 60) u106 106) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1157,Z6606,Z1157,Z1157⟩,⟨Z2224,(R Z7588 u31 31),Z2224,Z2224⟩,Z3263⟩,⟨⟨Z334,(R (R (R (R Z5705 u60 60) u102 102) u124 124) u126 126),Z334,Z334⟩,⟨Z1341,Z6917,Z1341,Z1341⟩,Z2582,Z3632⟩,⟨⟨(R u68 Z577 68),Z5978,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u22 Z1518 22),Z7132,(R u22 Z1518 22),(R u22 Z1518 22)⟩,(R u117 Z2744 117),Z3876⟩,⟨⟨(R Z915 u86 86),Z6312,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1860 68),(R Z7396 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2930 121),Z4679⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5451 u60 60) u102 102) u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u22 Z1186 22),(R Z6686 u64 64),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R (R Z2268 u48 48) u60 60),Z7649,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3375⟩,⟨⟨(R u68 Z372 68),(R Z5785 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1385,(R Z6945 u64 64),Z1385,Z1385⟩,Z2635,Z3696⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z6058,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z7199,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u117 Z2780 117),(R Z4283 u109 109)⟩,⟨⟨Z966,Z6390,Z966,Z966⟩,⟨(R u103 Z2007 103),(R Z7433 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u57 Z2951 57),(R (R Z4726 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5530 u102 102) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u121 Z1268 121),Z6790,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R u103 Z2435 103) 112),Z7691,(R u112 (R u103 Z2435 103) 112),(R u112 (R u103 Z2435 103) 112)⟩,Z3505⟩,⟨⟨(R u65 Z431 65),Z5813,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1423,Z6998,Z1423,Z1423⟩,(R Z2690 u60 60),Z3741⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z6138,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z7256 u64 64),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u117 (R u103 Z2848 103) 117),Z4387⟩,⟨⟨(R u68 Z1004 68),Z6462,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2052 u39 39) u48 48),Z7476,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u121 Z3037 121),(R Z5268 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1084 22),Z6550,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2195,Z7525,Z2195,Z2195⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z5670 u102 102) u106 106) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1326,Z6891,Z1326,Z1326⟩,⟨(R u112 Z2500 112),(R Z7817 u64 64),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3589⟩,⟨⟨(R Z545 u79 79),(R (R Z5867 u60 60) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1498,Z7072,Z1498,Z1498⟩,(R u53 Z2728 53),Z3830⟩,⟨⟨(R u65 Z843 65),(R Z6258 u31 31),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),(R Z7342 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2909,(R (R (R Z4580 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5395 u109 109) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1163,(R Z6626 u64 64),Z1163,Z1163⟩,⟨Z2233,(R Z7602 u31 31),Z2233,Z2233⟩,Z3319⟩,⟨⟨(R u4 Z341 4),(R Z5757 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1363 u31 31),Z6921,(R Z1363 u31 31),(R Z1363 u31 31)⟩,Z2600,Z3641⟩,⟨⟨(R u68 Z587 68),Z5998,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1592,Z7176,Z1592,Z1592⟩,(R u117 Z2751 117),Z3880⟩,⟨⟨Z935,Z6326,Z935,Z935⟩,⟨Z1865,Z7408,Z1865,Z1865⟩,(R u121 Z2934 121),Z4690⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5479 u126 126),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1215,Z6716,Z1215,Z1215⟩,⟨(R Z2316 u46 46),(R Z7657 u31 31),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3415⟩,⟨⟨(R u68 Z379 68),(R Z5792 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1389,Z6968,Z1389,Z1389⟩,Z2648,Z3719⟩,⟨⟨(R u78 Z686 78),Z6074,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1659,Z7224,Z1659,Z1659⟩,(R u53 Z2817 53),Z4309⟩,⟨⟨Z970,Z6406,Z970,Z970⟩,⟨(R u103 Z2012 103),Z7439,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u57 Z2955 57),(R Z4731 u126 126)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5549 u106 106) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1276 121),Z6815,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 (R u110 Z2483 110) 112),(R (R Z7704 u31 31) u64 64),(R u112 (R u110 Z2483 110) 112),(R u112 (R u110 Z2483 110) 112)⟩,Z3531⟩,⟨⟨(R Z461 u14 14),(R Z5823 u109 109),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1444 u124 124),(R (R Z7008 u31 31) u64 64),(R Z1444 u124 124),(R Z1444 u124 124)⟩,Z2698,Z3776⟩,⟨⟨(R u15 Z709 15),(R Z6166 u64 64),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1765,Z7275,Z1765,Z1765⟩,(R Z2880 u64 64),(R (R Z4410 u60 60) u124 124)⟩,⟨⟨(R u68 Z1012 68),Z6481,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u112 (R u103 Z2064 103) 112),Z7481,(R u112 (R u103 Z2064 103) 112),(R u112 (R u103 Z2064 103) 112)⟩,(R u121 Z3041 121),(R (R Z5275 u106 106) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5337 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1093 22),(R Z6568 u64 64),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2215,Z7549,Z2215,Z2215⟩,Z3246⟩,⟨⟨(R Z250 u14 14),(R (R Z5682 u102 102) u109 109),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1330,Z6901,Z1330,Z1330⟩,(R u57 (R u53 Z2524 53) 57),Z3595⟩,⟨⟨(R u4 Z555 4),(R Z5871 u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z7079,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,(R u53 Z2735 53),Z3854⟩,⟨⟨Z864,Z6282,Z864,Z864⟩,⟨(R u4 Z1837 4),(R Z7352 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2917 57),Z4619⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5411,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1169,Z6646,Z1169,Z1169⟩,⟨Z2237,Z7635,Z2237,Z2237⟩,Z3341⟩,⟨⟨(R u4 Z351 4),(R (R Z5764 u106 106) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1372,Z6929,Z1372,Z1372⟩,Z2605,Z3647⟩,⟨⟨Z599,Z6018,Z599,Z599⟩,⟨(R Z1601 u96 96),Z7182,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u53 Z2755 53),Z3884⟩,⟨⟨Z942,Z6342,Z942,Z942⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7423,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u121 Z2938 121),Z4707⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5500 u60 60) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1233 u96 96),Z6733,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2321,(R Z7672 u64 64),Z2321,Z2321⟩,Z3424⟩,⟨⟨(R u65 Z415 65),Z5802,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,Z6979,Z1393,Z1393⟩,Z2661,Z3729⟩,⟨⟨(R u78 Z690 78),(R Z6098 u64 64),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1692 65),Z7235,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2834 117),(R Z4330 u106 106)⟩,⟨⟨(R u4 Z980 4),Z6422,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z2021 103),(R Z7444 u31 31),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z3010 57),(R Z5206 u126 126)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5563 u60 60) u109 109) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1288,(R Z6828 u64 64),Z1288,Z1288⟩,⟨(R u112 Z2487 112),(R Z7731 u64 64),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3540⟩,⟨⟨(R u78 Z478 78),(R (R (R Z5832 u60 60) u109 109) u124 124),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1469 u31 31),Z7028,(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R Z2713 u124 124),Z3783⟩,⟨⟨(R u15 Z716 15),Z6202,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1790 u39 39),Z7295,(R Z1790 u39 39),(R Z1790 u39 39)⟩,Z2894,Z4419⟩,⟨⟨Z1018,(R Z6492 u64 64),Z1018,Z1018⟩,⟨Z2083,(R Z7488 u64 64),Z2083,Z2083⟩,(R u57 (R u53 Z3123 53) 57),(R Z5283 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5360 u60 60) u102 102) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,(R Z6592 u31 31),Z1135,Z1135⟩,⟨Z2220,Z7580,Z2220,Z2220⟩,Z3258⟩,⟨⟨(R u103 Z311 103),(R (R (R Z5699 u60 60) u102 102) u124 124),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1337,Z6907,Z1337,Z1337⟩,(R u121 (R u117 Z2551 117) 121),Z3615⟩,⟨⟨(R u4 Z563 4),Z5962,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u22 Z1509 22),(R Z7117 u64 64),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u117 Z2739 117),Z3868⟩,⟨⟨Z899,Z6301,Z899,Z899⟩,⟨(R u68 Z1853 68),(R Z7367 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2922 57),(R Z4646 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5417 u126 126),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1178,Z6666,Z1178,Z1178⟩,⟨Z2241,Z7644,Z2241,Z2241⟩,Z3355⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5776 u60 60) u106 106) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1377,Z6936,Z1377,Z1377⟩,Z2610,Z3677⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z6034,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1617 32),Z7190,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u53 Z2759 53),Z4250⟩,⟨⟨Z956,Z6358,Z956,Z956⟩,⟨Z1940,Z7427,Z1940,Z1940⟩,(R u121 Z2943 121),(R (R (R Z4722 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5508 u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u57 Z1242 57),Z6779,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u15 Z2417 15),(R Z7681 u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3493⟩,⟨⟨(R u65 Z424 65),(R (R Z5808 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1400 32),Z6989,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2669,Z3735⟩,⟨⟨(R u110 (R u78 Z694 78) 110),Z6114,(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1724,Z7245,Z1724,Z1724⟩,(R u117 (R u103 Z2844 103) 117),(R (R Z4359 u60 60) u124 124)⟩,⟨⟨(R u4 Z987 4),Z6450,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2027 103),(R (R Z7460 u31 31) u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 Z3014 57),Z5234⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5578 u60 60) u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1302,(R Z6838 u64 64),Z1302,Z1302⟩,⟨(R u112 (R u110 Z2492 110) 112),Z7751,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,Z3570⟩,⟨⟨Z517,(R (R Z5837 u109 109) u126 126),Z517,Z517⟩,⟨Z1474,(R Z7036 u64 64),Z1474,Z1474⟩,(R Z2717 u124 124),Z3799⟩,⟨⟨Z758,Z6224,Z758,Z758⟩,⟨(R u103 Z1803 103),Z7304,(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2900,(R (R (R Z4502 u60 60) u102 102) u124 124)⟩,⟨⟨(R u53 Z1038 53),Z6510,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2123 121),(R Z7503 u31 31),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3180 u64 64),(R (R Z5290 u109 109) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5307 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1069 117),Z6538,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2161 u46 46),Z7516,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z213 65),(R Z5586 u126 126),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1316,Z6884,Z1316,Z1316⟩,⟨(R u112 Z2497 112),(R Z7768 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3579⟩,⟨⟨(R Z541 u79 79),(R Z5862 u126 126),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1495,Z7068,Z1495,Z1495⟩,(R u53 Z2725 53),Z3826⟩,⟨⟨Z811,Z6246,Z811,Z811⟩,⟨(R u4 Z1825 4),Z7333,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2906,(R (R Z4558 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5381 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1158,Z6610,Z1158,Z1158⟩,⟨Z2225,Z7594,Z2225,Z2225⟩,(R u112 Z3298 112)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z5706 u60 60) u102 102) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1343,Z6918,Z1343,Z1343⟩,Z2585,Z3633⟩,⟨⟨(R u68 Z580 68),Z5982,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u78 Z1532 78),(R Z7136 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u117 Z2745 117),Z3877⟩,⟨⟨(R Z916 u86 86),(R Z6314 u31 31),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1862 68),Z7400,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2931 121),(R (R Z4682 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5452 u102 102) u126 126),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1191 32),Z6702,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u112 Z2273 112),Z7650,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3376⟩,⟨⟨(R u68 Z373 68),(R (R (R (R Z5786 u60 60) u106 106) u124 124) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1386,Z6956,Z1386,Z1386⟩,Z2639,Z3710⟩,⟨⟨(R u78 Z683 78),Z6062,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z7201 u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,(R u53 Z2807 53),(R (R Z4302 u60 60) u124 124)⟩,⟨⟨Z967,Z6394,Z967,Z967⟩,⟨(R u103 Z2008 103),Z7434,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u57 Z2952 57),(R (R Z4727 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5531 u102 102),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u121 Z1270 121),Z6796,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2444 103),Z7694,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3506⟩,⟨⟨Z436,(R (R (R Z5814 u60 60) u124 124) u126 126),Z436,Z436⟩,⟨(R Z1441 u96 96),Z6999,(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R Z2691 u60 60),Z3756⟩,⟨⟨(R u78 Z699 78),Z6150,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1762 u106 106),(R Z7262 u31 31),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2859,(R Z4391 u109 109)⟩,⟨⟨(R u68 Z1006 68),Z6466,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2055 u39 39) u48 48),Z7477,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R u121 Z3038 121),(R (R Z5269 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5311 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1087 22),Z6560,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2196,Z7526,Z2196,Z2196⟩,(R Z3237 u31 31)⟩,⟨⟨Z225,(R (R Z5671 u102 102) u106 106),Z225,Z225⟩,⟨Z1327,(R Z6892 u31 31),Z1327,Z1327⟩,(R u112 Z2505 112),Z3591⟩,⟨⟨(R u4 Z548 4),(R Z5868 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,(R Z7073 u31 31),Z1499,Z1499⟩,(R u53 Z2729 53),Z3833⟩,⟨⟨(R u65 Z849 65),(R Z6260 u31 31),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1833 4),Z7343,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2910,(R Z4586 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5405 u60 60) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1164,Z6634,Z1164,Z1164⟩,⟨Z2234,Z7615,Z2234,Z2234⟩,Z3331⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5758 u60 60) u106 106) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1364 u31 31),Z6922,(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2601,Z3642⟩,⟨⟨(R u68 Z589 68),Z6002,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1594,Z7177,Z1594,Z1594⟩,(R u117 Z2752 117),Z3881⟩,⟨⟨Z938,Z6330,Z938,Z938⟩,⟨Z1871,Z7412,Z1871,Z1871⟩,(R u121 Z2935 121),Z4692⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z5485 u60 60) u109 109) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6721,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2318 u46 46),(R (R Z7659 u31 31) u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3417⟩,⟨⟨Z387,(R (R (R Z5793 u60 60) u109 109) u124 124),Z387,Z387⟩,⟨Z1390,(R Z6970 u64 64),Z1390,Z1390⟩,Z2649,Z3721⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z6078,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u1 Z1663 1),Z7227,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2819 53),Z4310⟩,⟨⟨(R u4 Z973 4),Z6410,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2013 103),Z7441,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u57 Z2956 57),Z5199⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5550 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1277 121),Z6819,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u110 Z2484 110) 112),Z7709,(R u112 (R u110 Z2484 110) 112),(R u112 (R u110 Z2484 110) 112)⟩,Z3534⟩,⟨⟨(R Z462 u14 14),(R (R (R Z5825 u60 60) u109 109) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z7015 u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2699,Z3778⟩,⟨⟨(R u15 Z710 15),Z6174,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1787 u39 39),Z7280,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R Z2881 u64 64),(R (R Z4411 u60 60) u124 124)⟩,⟨⟨(R u68 Z1013 68),Z6482,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u112 (R u103 Z2065 103) 112),(R Z7482 u64 64),(R u112 (R u103 Z2065 103) 112),(R u112 (R u103 Z2065 103) 112)⟩,(R u57 (R u53 Z3110 53) 57),(R Z5276 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5338 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1098 22),(R Z6570 u31 31),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2216,Z7568,Z2216,Z2216⟩,Z3247⟩,⟨⟨(R (R Z277 u86 86) u102 102),(R (R (R (R Z5684 u60 60) u102 102) u109 109) u124 124),(R (R Z277 u86 86) u102 102),(R (R Z277 u86 86) u102 102)⟩,⟨Z1334,Z6902,Z1334,Z1334⟩,(R u121 (R u117 Z2538 117) 121),Z3596⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5872 u60 60) u124 124) u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1504 32),(R Z7081 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u53 Z2736 53),Z3856⟩,⟨⟨(R u22 Z877 22),Z6286,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u4 Z1838 4),(R Z7353 u31 31),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2918 57),(R (R (R Z4638 u60 60) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5412 u60 60) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1172,(R Z6650 u64 64),Z1172,Z1172⟩,⟨Z2238,Z7640,Z2238,Z2238⟩,Z3351⟩,⟨⟨(R u4 Z352 4),(R (R (R (R Z5765 u60 60) u106 106) u109 109) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1373,Z6930,Z1373,Z1373⟩,Z2606,Z3649⟩,⟨⟨(R u15 Z615 15),Z6022,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z7185,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u53 Z2756 53),Z3885⟩,⟨⟨Z948,(R Z6346 u64 64),Z948,Z948⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7424,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u121 Z2939 121),Z4708⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5503 u60 60) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1234 u86 86) u96 96),Z6734,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2401,Z7675,Z2401,Z2401⟩,Z3427⟩,⟨⟨(R u65 Z418 65),(R (R Z5804 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R Z6981 u64 64),Z1394,Z1394⟩,Z2665,Z3730⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z6100 u64 64),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u65 Z1700 65),(R Z7237 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 (R u103 Z2835 103) 117),Z4354⟩,⟨⟨(R u4 Z982 4),Z6440,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z2022 103),Z7450,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u57 Z3011 57),Z5207⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5565 u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1294,Z6829,Z1294,Z1294⟩,⟨(R u112 Z2489 112),(R Z7738 u31 31),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3543⟩,⟨⟨(R Z490 u106 106),(R Z5834 u109 109),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1470 u31 31),(R Z7030 u64 64),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R Z2714 u124 124),Z3784⟩,⟨⟨(R u15 Z718 15),Z6206,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u103 Z1796 103),Z7296,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2895,(R Z4480 u102 102)⟩,⟨⟨Z1023,Z6494,Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z7490,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 (R u117 Z3142 117) 121),(R Z5286 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5361 u102 102) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1151 u31 31),(R Z6594 u31 31),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2221,Z7585,Z2221,Z2221⟩,Z3259⟩,⟨⟨(R u103 Z317 103),(R (R (R Z5702 u60 60) u102 102) u124 124),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1338,(R Z6908 u31 31),Z1338,Z1338⟩,Z2560,Z3619⟩,⟨⟨(R u4 Z564 4),Z5966,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u22 Z1511 22) 32),Z7122,(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,(R u117 Z2740 117),Z3873⟩,⟨⟨(R Z911 u86 86),Z6302,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u68 Z1854 68),(R (R Z7369 u31 31) u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u57 Z2927 57),(R Z4647 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5428 u60 60) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1181,(R Z6670 u64 64),Z1181,Z1181⟩,⟨Z2242,Z7645,Z2242,Z2242⟩,Z3357⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5780 u60 60) u106 106) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1379,(R Z6937 u31 31),Z1379,Z1379⟩,Z2611,Z3690⟩,⟨⟨(R u78 Z679 78),Z6046,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1618 32),Z7191,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u53 (R u22 Z2760 22) 53),Z4251⟩,⟨⟨Z958,Z6362,Z958,Z958⟩,⟨(R Z1945 u46 46),Z7428,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u121 Z2944 121),(R (R (R Z4723 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5522 u102 102) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u57 Z1244 57),Z6781,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u15 Z2420 15),(R Z7686 u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3496⟩,⟨⟨(R u65 Z427 65),(R Z5809 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1406 32),(R Z6991 u64 64),(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2670,Z3737⟩,⟨⟨(R u78 Z695 78),Z6122,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1729,(R Z7247 u64 64),Z1729,Z1729⟩,(R u117 Z2845 117),Z4367⟩,⟨⟨(R u4 Z990 4),Z6454,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2028 103),Z7465,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u57 Z3015 57),(R (R Z5250 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5581 u60 60) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1304,(R Z6839 u31 31),Z1304,Z1304⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z7753 u64 64),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,Z3572⟩,⟨⟨Z522,(R (R Z5854 u60 60) u124 124),Z522,Z522⟩,⟨Z1475,Z7038,Z1475,Z1475⟩,(R Z2718 u124 124),Z3801⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z6226,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u103 Z1808 103),(R Z7306 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2901,(R (R (R Z4504 u60 60) u102 102) u124 124)⟩,⟨⟨(R u117 Z1062 117),Z6514,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2125 121),Z7504,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3181 u46 46) u64 64),(R (R Z5300 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5308 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u22 Z1079 22),Z6542,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2189,(R Z7522 u31 31),Z2189,Z2189⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u65 Z214 65),(R (R Z5668 u102 102) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1317,Z6885,Z1317,Z1317⟩,⟨(R u112 Z2498 112),(R Z7779 u31 31),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3581⟩,⟨⟨Z543,(R (R Z5863 u60 60) u124 124),Z543,Z543⟩,⟨Z1496,Z7070,Z1496,Z1496⟩,(R u53 Z2726 53),Z3827⟩,⟨⟨(R u1 Z814 1),Z6250,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),(R Z7334 u31 31),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2907,(R (R (R Z4578 u60 60) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5387 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1160,Z6618,Z1160,Z1160⟩,⟨Z2228,Z7595,Z2228,Z2228⟩,(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨⟨(R u4 Z339 4),(R (R Z5707 u102 102) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,Z6919,Z1349,Z1349⟩,Z2598,Z3635⟩,⟨⟨(R u68 Z581 68),Z5986,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z7142 u31 31),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,(R u117 Z2747 117),Z3878⟩,⟨⟨Z917,(R Z6316 u31 31),Z917,Z917⟩,⟨(R u68 Z1863 68),Z7401,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2932 121),(R (R Z4683 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5470 u60 60) u106 106) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u22 Z1195 22),(R Z6710 u64 64),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u112 Z2275 112),(R Z7651 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3412⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5787 u60 60) u106 106) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1387,(R Z6958 u64 64),Z1387,Z1387⟩,Z2646,Z3712⟩,⟨⟨(R u78 Z684 78),(R Z6066 u31 31),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z7212,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,(R u53 Z2808 53),(R (R Z4303 u60 60) u124 124)⟩,⟨⟨Z968,(R Z6398 u64 64),Z968,Z968⟩,⟨(R u103 Z2009 103),(R Z7435 u31 31),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u57 Z2953 57),(R (R Z4728 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5543 u106 106) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1271 121),(R Z6797 u31 31),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 (R u110 Z2481 110) 112),(R Z7696 u64 64),(R u112 (R u110 Z2481 110) 112),(R u112 (R u110 Z2481 110) 112)⟩,Z3527⟩,⟨⟨Z440,(R (R Z5815 u60 60) u124 124),Z440,Z440⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z7000 u64 64),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,(R Z2692 u60 60),Z3763⟩,⟨⟨(R u15 Z706 15),Z6158,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z7264 u31 31) u64 64),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,Z2865,Z4406⟩,⟨⟨(R u68 Z1008 68),Z6470,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u112 (R u103 Z2061 103) 112),(R Z7478 u64 64),(R u112 (R u103 Z2061 103) 112),(R u112 (R u103 Z2061 103) 112)⟩,(R u121 Z3039 121),(R Z5273 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5312 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1088 22),Z6562,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2198,(R Z7530 u64 64),Z2198,Z2198⟩,Z3243⟩,⟨⟨Z228,(R Z5676 u102 102),Z228,Z228⟩,⟨Z1328,Z6898,Z1328,Z1328⟩,(R u57 (R u53 Z2512 53) 57),Z3593⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5869 u60 60) u124 124) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,Z7076,Z1500,Z1500⟩,(R u53 Z2731 53),Z3835⟩,⟨⟨(R u65 Z851 65),Z6262,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1834 4),(R Z7344 u31 31),(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2911,Z4600⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5407,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1165,Z6642,Z1165,Z1165⟩,⟨Z2235,Z7633,Z2235,Z2235⟩,Z3337⟩,⟨⟨(R u4 Z346 4),(R (R Z5759 u106 106) u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1367 u31 31),(R Z6923 u31 31),(R Z1367 u31 31),(R Z1367 u31 31)⟩,Z2602,Z3644⟩,⟨⟨(R u68 Z590 68),Z6006,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1597,Z7178,Z1597,Z1597⟩,Z2753,Z3882⟩,⟨⟨Z940,Z6338,Z940,Z940⟩,⟨(R u53 Z1879 53),Z7420,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2936 121),(R (R Z4698 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5486 u109 109) u126 126),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R (R Z1230 u86 86) u96 96),Z6725,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R Z2319 u46 46),(R Z7666 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3420⟩,⟨⟨(R u1 Z389 1),(R (R Z5794 u109 109) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,Z6971,Z1391,Z1391⟩,Z2659,Z3725⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z6082,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1680,Z7228,Z1680,Z1680⟩,(R u53 Z2821 53),Z4311⟩,⟨⟨(R u4 Z976 4),(R Z6414 u31 31),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2016 103),Z7442,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u121 Z2981 121),(R Z5200 u109 109)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5556 u60 60) u124 124),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1279 121),(R Z6820 u31 31),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2485 112),Z7715,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3536⟩,⟨⟨Z464,(R (R (R Z5829 u60 60) u109 109) u124 124),Z464,Z464⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7021 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2704,Z3780⟩,⟨⟨(R u15 Z712 15),Z6186,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1788 u39 39),Z7290,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2883 u64 64),(R Z4415 u126 126)⟩,⟨⟨(R u68 Z1015 68),Z6486,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u112 Z2073 112),Z7486,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u57 (R u53 Z3116 53) 57),Z5279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1100 22),(R Z6578 u31 31),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2217,Z7575,Z2217,Z2217⟩,Z3255⟩,⟨⟨Z281,(R Z5694 u102 102),Z281,Z281⟩,⟨Z1335,Z6905,Z1335,Z1335⟩,(R u121 (R u117 Z2544 117) 121),Z3613⟩,⟨⟨(R u4 Z560 4),Z5954,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u22 Z1505 22),Z7089,(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R u117 Z2737 117),Z3861⟩,⟨⟨(R u22 Z882 22),(R Z6290 u64 64),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u68 Z1848 68),Z7359,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2920 57),(R (R (R Z4640 u60 60) u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5415 u60 60) u124 124) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1174,Z6654,Z1174,Z1174⟩,⟨Z2239,(R Z7642 u64 64),Z2239,Z2239⟩,Z3352⟩,⟨⟨(R u4 Z353 4),(R (R Z5767 u106 106) u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1375,Z6934,Z1375,Z1375⟩,Z2607,Z3651⟩,⟨⟨(R u78 Z631 78),(R Z6026 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7186,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 (R u22 Z2757 22) 53),Z3886⟩,⟨⟨Z952,Z6350,Z952,Z952⟩,⟨Z1928,(R Z7425 u31 31),Z1928,Z1928⟩,(R u121 Z2940 121),Z4718⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1235,Z6738,Z1235,Z1235⟩,⟨Z2413,(R Z7677 u64 64),Z2413,Z2413⟩,Z3488⟩,⟨⟨(R u65 Z421 65),(R Z5805 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1395 32),Z6982,(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2666,Z3732⟩,⟨⟨(R u78 Z692 78),Z6106,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1706,Z7238,Z1706,Z1706⟩,(R u117 Z2836 117),(R (R Z4357 u60 60) u124 124)⟩,⟨⟨(R u4 Z984 4),Z6442,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u103 Z2024 103),(R Z7452 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 Z3012 57),(R (R Z5219 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R (R Z5574 u60 60) u124 124),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1299,Z6831,Z1299,Z1299⟩,⟨(R u112 Z2490 112),(R (R Z7740 u31 31) u64 64),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3566⟩,⟨⟨Z493,(R (R (R (R Z5835 u60 60) u109 109) u124 124) u126 126),Z493,Z493⟩,⟨(R Z1471 u31 31),Z7034,(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2715,Z3789⟩,⟨⟨(R u15 Z720 15),Z6214,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z1797 103),Z7297,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2896,(R Z4491 u102 102)⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),(R Z6498 u31 31),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u57 Z2089 57),Z7498,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 (R u117 Z3149 117) 121),(R Z5288 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5362 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1153 u31 31),(R (R Z6598 u31 31) u64 64),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2222,Z7586,Z2222,Z2222⟩,Z3260⟩,⟨⟨(R u103 Z323 103),(R (R Z5703 u102 102) u126 126),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1339,Z6914,Z1339,Z1339⟩,Z2576,Z3620⟩,⟨⟨(R u4 Z566 4),Z5970,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1513 32),Z7123,(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u117 Z2741 117),Z3874⟩,⟨⟨(R Z913 u86 86),Z6306,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1857 68),Z7385,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z2928 57),Z4674⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5444 u102 102) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1182,Z6678,Z1182,Z1182⟩,⟨(R Z2264 u48 48),Z7646,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3359⟩,⟨⟨(R u68 Z367 68),(R Z5782 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1381,Z6940,Z1381,Z1381⟩,Z2613,Z3691⟩,⟨⟨(R u78 Z680 78),Z6050,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1620 32),Z7192,(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u53 Z2761 53),Z4252⟩,⟨⟨Z961,Z6370,Z961,Z961⟩,⟨(R Z1949 u46 46),Z7429,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2945 121),(R (R (R Z4724 u60 60) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5528 u102 102),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u57 Z1248 57),Z6782,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 (R u103 Z2432 103) 112),(R Z7687 u64 64),(R u112 (R u103 Z2432 103) 112),(R u112 (R u103 Z2432 103) 112)⟩,Z3498⟩,⟨⟨(R u65 Z428 65),(R (R Z5811 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1418 u60 60),(R Z6992 u31 31),(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2672,Z3738⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z6126,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1734,(R Z7248 u31 31),Z1734,Z1734⟩,(R u117 (R u103 Z2846 103) 117),Z4368⟩,⟨⟨(R u68 Z999 68),Z6456,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2029 103),Z7471,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z3024 u60 60),(R Z5254 u102 102)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5582 u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1305,(R Z6847 u64 64),Z1305,Z1305⟩,⟨(R u112 (R u110 Z2494 110) 112),(R Z7758 u64 64),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,Z3574⟩,⟨⟨Z529,Z5856,Z529,Z529⟩,⟨Z1476,Z7043,Z1476,Z1476⟩,(R u53 Z2721 53),Z3806⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z6230 u64 64),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1815,Z7317,Z1815,Z1815⟩,Z2903,(R Z4510 u102 102)⟩,⟨⟨(R u117 Z1064 117),Z6526,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2145,Z7510,Z2145,Z2145⟩,(R (R Z3182 u46 46) u64 64),Z5302⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22093 ok22093)
