import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s35260 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 8560226080294565445652) (lf 90117)) (node (lf 88521357615247) (lf 837756397210255390) (lf 140752388063326) (lf 88521357615247)) (node (lf 5436416069) (lf 1026922977944174650) (lf 5436416069) (lf 5436416069)) (node (lf 9224444023323630321834) (lf 140752723771472) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646745) (lf 126450682658823) (lf 8191291199919214952470) (lf 1646745)) (node (lf 7046766629) (lf 963872580610506796) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 9372026978707803340900) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 6494001588452941152268) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 139647037456438) (lf 846777895753285664) (lf 14027071633)) (node (lf 1080961229026295952) (lf 927837186790375470) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798001593970114710) (lf 1130491477466808342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106334) (lf 1153006176531857422) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10805780629) (lf 131950321729626) (lf 8560118003799113007142) (lf 10805780629)) (node (lf 483375) (lf 1026922976333217846) (lf 483375) (lf 483375)) (node (lf 1062977070778040516) (lf 1130512369261789222) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3350935) (lf 7674521155976508391444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3441023) (lf 6051252714582900473878) (lf 1204359)) (node (lf 270367) (lf 8486430102297896402974) (lf 1153040265822011472) (lf 270367)) (node (lf 8560262142083443769540) (lf 1080981565829988428) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8523751535) (lf 6493893502061884063756) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624369291) (lf 95666437718062) (lf 1153009475872096282) (lf 13624369291)) (node (lf 3154485291) (lf 113258019799084) (lf 3154485291) (lf 3154485291)) (node (lf 131955422724240) (lf 1022413881831981068) (lf 131955422724240) (lf 131955422724240)) (node (lf 1126035161941164210) (lf 8560117989505461846028) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12013756563) (lf 1080966172666970119) (lf 1153029267484344352) (lf 12013756563)) (node (lf 1482805) (lf 9371981913024715604014) (lf 1482805) (lf 1482805)) (node (lf 104576584825607806998102042) (lf 124807187480602) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293449) (lf 7969732108252646506510) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 1080990363466727526) (lf 882808892869345328) (lf 12550627475)) (node (lf 8523276335) (lf 1144027563506122806) (lf 8523276335) (lf 8523276335)) (node (lf 135805189808295) (lf 1022431476434206768) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 6789122476433113088020) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1220741) (lf 837756401169678366) (lf 8191093041535610290198) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 9371981904228622581790) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124497688531386380) (lf 9371909873022863589454) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114718415) (lf 1153002877862707212) (lf 17114718415) (lf 17114718415))) (node (node (lf 81605370723245044522893318) (lf 1144009971924451374) (lf 7674728324857902694426) (lf 81605370723245044522893318)) (node (lf 1433647) (lf 131949717749804) (lf 1433647) (lf 1433647)) (node (lf 1777861) (lf 1022407284896333838) (lf 1777861) (lf 1777861)) (node (lf 16577781975) (lf 5534689832924518449166) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 131950321729612) (lf 6789194542823244169252) (lf 1237015)) (node (lf 846777897163571364) (lf 9371783757939645825076) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 140202699579599) (lf 1022424878290599968) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277077) (lf 1153018271159943182) (lf 3277077) (lf 3277077))) (node (node (lf 12684894357) (lf 963857187447603230) (lf 8560226095687728234544) (lf 12684894357)) (node (lf 55530505183301) (lf 1080990361923141686) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175145191) (lf 124807724630084) (lf 16175145191) (lf 16175145191)) (node (lf 3473755) (lf 1153011674492731412) (lf 3473755) (lf 3473755)))) (node (node (node (lf 335897) (lf 95666571690028) (lf 1153018271696814102) (lf 335897)) (node (lf 88859811120685952419553286) (lf 927840484519739436) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912858267791) (lf 9371972927815693402198) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057856689) (lf 6493974566855176880140) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473615) (lf 113254932594695) (lf 6494001599448057430048) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 1035923578652377134) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610110881943) (lf 1022413882368851988) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056315) (lf 6493929531958414721038) (lf 2056315) (lf 2056315))) (node (node (lf 963857191810515078) (lf 1080977167783411719) (lf 7674737337554715590692) (lf 963857191810515078)) (node (lf 11511025036863824265240) (lf 9371909858729212428340) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 193519952724000) (lf 1022418281489170468) (lf 193519952724000) (lf 193519952724000)) (node (lf 3260709) (lf 8191291195521168441358) (lf 3260709) (lf 3260709))) (node (node (lf 2214846487) (lf 810734797969588254) (lf 1153035866164822072) (lf 2214846487)) (node (lf 127007486189767) (lf 8486430117691059191866) (lf 127007486189767) (lf 127007486189767)) (node (lf 614443) (lf 1044959921273897028) (lf 614443) (lf 614443)) (node (lf 3260777) (lf 7969822183543728963604) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 1153043560330412052) (lf 155659)) (node (lf 122606352326799) (lf 8486340030305348829214) (lf 7969930296323065118788) (lf 122606352326799)) (node (lf 7047094345) (lf 9371981919621785370682) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 1044959922616074328) (lf 7584194637) (lf 7584194637))) (node (node (lf 1006739467) (lf 131950455947308) (lf 8560262110191096102934) (lf 1006739467)) (node (lf 11342766245) (lf 102262903357484) (lf 11342766245) (lf 11342766245)) (node (lf 5436465169) (lf 1144040757646032998) (lf 5436465169) (lf 5436465169)) (node (lf 679987) (lf 846773496364531724) (lf 679987) (lf 679987))) (node (node (lf 1543675923) (lf 102263641702458) (lf 8560118000500578123808) (lf 1543675923)) (node (lf 1466419) (lf 927837189072076846) (lf 1466419) (lf 1466419)) (node (lf 1549287205854838808) (lf 1022413882503069718) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17249067249) (lf 6789122473134578204686) (lf 17249067249) (lf 17249067249))) (node (node (lf 14563942553) (lf 139646903238746) (lf 1153030367398641702) (lf 14563942553)) (node (lf 450591) (lf 1144016568389681206) (lf 450591) (lf 450591)) (node (lf 1062975421309026468) (lf 1022439172344627238) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3424579) (lf 5903651739295679725588) (lf 3424579) (lf 3424579)))) (node (node (node (lf 1335435) (lf 8925921287) (lf 846764700942467094) (lf 1335435)) (node (lf 10805829777) (lf 963857187716382750) (lf 1153049062854688862) (lf 10805829777)) (node (lf 6107537483) (lf 131948912263244) (lf 6107537483) (lf 6107537483)) (node (lf 7449927759) (lf 5534689831825006821388) (lf 7449927759) (lf 7449927759))) (node (node (lf 42334217707533) (lf 963865986829303854) (lf 1153012774407028762) (lf 42334217707533)) (node (lf 3154468875) (lf 1080981565829988396) (lf 3154468875) (lf 3154468875)) (node (lf 6107586627) (lf 1022424876948422668) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 140750105968652) (lf 2023543) (lf 2023543))) (node (node (lf 10182836929063844724740) (lf 102262903357447) (lf 7969930276531855818784) (lf 10182836929063844724740)) (node (lf 64324987297813) (lf 837768490630168628) (lf 64324987297813) (lf 64324987297813)) (node (lf 8523604059) (lf 1022431474957811738) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 846767998940528654) (lf 3244301) (lf 3244301))) (node (node (lf 837756402512576650) (lf 131950321827952) (lf 999902483181191216) (lf 837756402512576650)) (node (lf 401441) (lf 1080981565829988406) (lf 401441) (lf 401441)) (node (lf 9076843046387410583718) (lf 1044959919931719728) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359055) (lf 7674566191972782178324) (lf 3359055) (lf 3359055)))) (node (node (node (lf 122887) (lf 927828393717252126) (lf 846767999477399574) (lf 122887)) (node (lf 125906229469349) (lf 810743593928343596) (lf 125906229469349) (lf 125906229469349)) (node (lf 52232238784583) (lf 1144027563506221134) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129454063665) (lf 6493929530858903093260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 96217938911371) (lf 927840488345157684) (lf 8560262112390119358490) (lf 96217938911371)) (node (lf 26941189316623) (lf 6862999539014284247086) (lf 26941189316623) (lf 26941189316623)) (node (lf 118761350267028) (lf 1022418280012775438) (lf 118761350267028) (lf 118761350267028)) (node (lf 16577798361) (lf 6789068429939049660430) (lf 16577798361) (lf 16577798361))) (node (node (lf 84023517438318590189256710) (lf 8926494796) (lf 1153018272636338212) (lf 84023517438318590189256710)) (node (lf 846777897163456660) (lf 1026919677798481972) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 139652943757518) (lf 1022431475360464928) (lf 139652943757518) (lf 139652943757518)) (node (lf 3211543) (lf 8560117990604973473806) (lf 3211543) (lf 3211543))) (node (node (lf 1548449) (lf 1080950779504066590) (lf 1153040263674527792) (lf 1548449)) (node (lf 11953940561512800755716) (lf 1144046255204073526) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16175145189) (lf 124809066807384) (lf 16175145189) (lf 16175145189)) (node (lf 3375457) (lf 846773496901402644) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1187975) (lf 8926101548) (lf 8560117995003019984918) (lf 1187975)) (node (lf 783718705347707014) (lf 98964368425004) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 113813078204559) (lf 1144031961553010774) (lf 113813078204559) (lf 113813078204559)) (node (lf 141303419314385) (lf 7674566187574735667212) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5435957261) (lf 8926216246) (lf 7674593220167616217120) (lf 5435957261)) (node (lf 1450033) (lf 837765193303277614) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 1022424877485293588) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007675) (lf 7305586271203111387150) (lf 1007675) (lf 1007675))) (node (node (lf 3825410071) (lf 1144027563506122757) (lf 1153035864822644772) (lf 3825410071)) (node (lf 1531963) (lf 1144013269855060020) (lf 1531963) (lf 1531963)) (node (lf 1892579) (lf 936838889090973732) (lf 1892579) (lf 1892579)) (node (lf 3309863) (lf 8560262105793049591822) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 810734802667208734) (lf 1044942878306795588) (lf 6375612447)) (node (lf 127008023044291) (lf 963872580879171642) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056429) (lf 1022435875957178438) (lf 2056429) (lf 2056429)) (node (lf 3391851) (lf 936852086518841364) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 6493947550754970746902) (lf 548883)) (node (lf 122606218043535) (lf 927828389892030494) (lf 8191291226307494019142) (lf 122606218043535)) (node (lf 14564270279) (lf 963883575726948428) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 1130531064717836382) (lf 7315693613) (lf 7315693613))) (node (node (lf 5033385995) (lf 139646903238700) (lf 6125039693076896153626) (lf 5033385995)) (node (lf 11879653541) (lf 6040420396) (lf 11879653541) (lf 11879653541)) (node (lf 7583965201) (lf 1022398488668962828) (lf 7583965201) (lf 7583965201)) (node (lf 2023635) (lf 7969786150348663422988) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 963872583899070522) (lf 972880884343177248) (lf 1812127763)) (node (lf 3557187603) (lf 9371909855430677545006) (lf 3557187603) (lf 3557187603)) (node (lf 14564384969) (lf 1022431474689376278) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 7674566188674247294990) (lf 3416479) (lf 3416479))) (node (node (lf 50031738740763) (lf 1080989263820882020) (lf 1153043561538371622) (lf 50031738740763)) (node (lf 1040415) (lf 126450682921014) (lf 1040415) (lf 1040415)) (node (lf 108203214782563847118798886) (lf 140754334040102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260741) (lf 846761402273316884) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597603) (lf 139646903238663) (lf 7969714098252183502870) (lf 1597603)) (node (lf 11476967587) (lf 1080950779504443422) (lf 11476967587) (lf 11476967587)) (node (lf 13893198019) (lf 1144039658134208588) (lf 13893198019) (lf 13893198019)) (node (lf 7449731119) (lf 6493920523659648335884) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174300680324) (lf 1035923580733145134) (lf 7969786158045244817434) (lf 79174300680324)) (node (lf 12550758563) (lf 131948912263212) (lf 12550758563) (lf 12550758563)) (node (lf 1728659) (lf 1022439170599796748) (lf 1728659) (lf 1728659)) (node (lf 7986798679) (lf 7969930265536739541004) (lf 7986798679) (lf 7986798679))) (node (node (lf 1243022086067363844) (lf 113258623778892) (lf 8560262115688654241824) (lf 1243022086067363844)) (node (lf 103916265447603) (lf 1026919677798301748) (lf 103916265447603) (lf 103916265447603)) (node (lf 6376054815) (lf 140754333941786) (lf 6376054815) (lf 6376054815)) (node (lf 3162383) (lf 6789194530728616263694) (lf 3162383) (lf 3162383))) (node (node (lf 1319067) (lf 1144046255808168048) (lf 7969876242132420296752) (lf 1319067)) (node (lf 4765294659) (lf 126450683035702) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 1022424879901212728) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424599) (lf 1153009475469443092) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1171591) (lf 1035914784774340638) (lf 1153012774138593302) (lf 1171591)) (node (lf 1026919682161262724) (lf 927837185984806956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 100949364644900102929465414) (lf 1035941172315209806) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488242360368) (lf 8191029985643268849676) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6420178585566483398790) (lf 1026919680147488820) (lf 6125057710773940551712) (lf 6420178585566483398790)) (node (lf 97318524510375) (lf 810743598760230958) (lf 97318524510375) (lf 97318524510375)) (node (lf 48934106488855) (lf 936826794463068174) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248886969) (lf 7969660050658608447502) (lf 17248886969) (lf 17248886969))) (node (node (lf 87421443301523) (lf 139647037456460) (lf 1153022670682914852) (lf 87421443301523)) (node (lf 31339772698647) (lf 8412643138097551884340) (lf 31339772698647) (lf 31339772698647)) (node (lf 1144036915261587614) (lf 1022439171941974048) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3326231) (lf 972880883135217678) (lf 3326231) (lf 3326231))) (node (node (lf 1548429) (lf 783713200205316126) (lf 1044938479991849016) (lf 1548429)) (node (lf 1026930679425286276) (lf 102260621803578) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145129) (lf 127558584074344) (lf 16175145129) (lf 16175145129)) (node (lf 3490145) (lf 7969786154746709934100) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1187973) (lf 117656670355500) (lf 1044938477710147606) (lf 1187973)) (node (lf 1035923583015338118) (lf 117653515976748) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532684431) (lf 1080990361923141722) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464107210014928) (lf 1153009474932572172) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9731956877) (lf 125351036895239) (lf 6789194540624220913696) (lf 9731956877)) (node (lf 3288703017) (lf 8486340039101441851438) (lf 3288703017) (lf 3288703017)) (node (lf 122609976533143) (lf 1130517865612050452) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436586065756268) (lf 1153003977508569102) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893717) (lf 1080981565829988357) (lf 6789194543922755797030) (lf 5972893717)) (node (lf 1126003273486450858) (lf 1035926878664048692) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 57731139018789) (lf 1044959919126413348) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522861) (lf 5682272796012252938260) (lf 3522861) (lf 3522861))) (node (node (lf 2080595983) (lf 927828389891850270) (lf 972891881338503248) (lf 2080595983)) (node (lf 8486466154191170060422) (lf 9371909862027747311674) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056431) (lf 140752723689542) (lf 2056431) (lf 2056431)) (node (lf 3375473) (lf 140750106034196) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3539325) (lf 7969687076654419230742) (lf 1204357)) (node (lf 999887088878043278) (lf 1144001175227039774) (lf 1153043563685855302) (lf 999887088878043278)) (node (lf 15638012101) (lf 113258019799116) (lf 15638012101) (lf 15638012101)) (node (lf 16175177957) (lf 140754334580840) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403045515) (lf 95666437537838) (lf 7305631313796454940698) (lf 10403045515)) (node (lf 15637815465) (lf 963883575726948396) (lf 15637815465) (lf 15637815465)) (node (lf 114912791167120) (lf 1130491476795719692) (lf 114912791167120) (lf 114912791167120)) (node (lf 2056371) (lf 846777894411108364) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 1035930177802911802) (lf 7305793446681575456800) (lf 14161191059)) (node (lf 12148170899) (lf 1144009971320176686) (lf 12148170899) (lf 12148170899)) (node (lf 12765696389844703002698) (lf 1130525562327777302) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178761) (lf 1153009475066789902) (lf 3178761) (lf 3178761))) (node (node (lf 10404369013426299748362) (lf 1144039658604183652) (lf 7674674293757002055728) (lf 10404369013426299748362)) (node (lf 3959808031) (lf 1026933971449659446) (lf 3959808031) (lf 3959808031)) (node (lf 135805324288199) (lf 138001327194160) (lf 135805324288199) (lf 135805324288199)) (node (lf 3211591) (lf 8559982885914686996500) (lf 3211591) (lf 3211591)))) (node (node (node (lf 172037) (lf 783713205506916382) (lf 6789140491931134230550) (lf 172037)) (node (lf 12013887651) (lf 1026907584781385758) (lf 12013887651) (lf 12013887651)) (node (lf 42336231399437) (lf 963883575995449422) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194287) (lf 7305577262904345001996) (lf 16175194287) (lf 16175194287))) (node (node (lf 81604190059559036492267526) (lf 1080959577141149742) (lf 8560117997202043240474) (lf 81604190059559036492267526)) (node (lf 59926403915789) (lf 125352647884844) (lf 59926403915789) (lf 59926403915789)) (node (lf 14564352197) (lf 140754333827084) (lf 14564352197) (lf 14564352197)) (node (lf 2023655) (lf 8560262104693537964044) (lf 2023655) (lf 2023655))) (node (node (lf 12147957909) (lf 9060433996) (lf 1153049058693939232) (lf 12147957909)) (node (lf 103916265447589) (lf 837768491838160948) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232909938767) (lf 1022418281220735008) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 7674638246268285353998) (lf 3326223) (lf 3326223))) (node (node (lf 12684845197) (lf 86865042833438) (lf 7969885249331675054128) (lf 12684845197)) (node (lf 13624729795) (lf 1035953265466703926) (lf 13624729795) (lf 13624729795)) (node (lf 13282160193960348811304) (lf 1130525564609478712) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3342681) (lf 7231862348601457147924) (lf 3342681) (lf 3342681)))) (node (node (node (lf 598023) (lf 1080950781048127518) (lf 7674638250666331865110) (lf 598023)) (node (lf 56628540203047) (lf 95665833492524) (lf 56628540203047) (lf 56628540203047)) (node (lf 100949364644899552838074382) (lf 1080981565830021206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419363505) (lf 6493947545257412608012) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7600842271574514024582) (lf 1144013270325116980) (lf 7674584212968361459744) (lf 7600842271574514024582)) (node (lf 96218744414351) (lf 927837185984872494) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038389123694614) (lf 140752723230734) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753999036600) (lf 5682272792713718054926) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 711652314142883974) (lf 113258623877198) (lf 1044938478649671716) (lf 711652314142883974)) (node (lf 3825655861) (lf 9371873829932193398836) (lf 3825655861) (lf 3825655861)) (node (lf 5973352481) (lf 140752723378208) (lf 5973352481) (lf 5973352481)) (node (lf 3277083) (lf 7674737325460087685134) (lf 3277083) (lf 3277083))) (node (node (lf 18144022454287) (lf 783713202621235230) (lf 7674737348549831868472) (lf 18144022454287)) (node (lf 98531217785703672605851654) (lf 102262903504954) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 909411) (lf 1022431477776384068) (lf 909411) (lf 909411)) (node (lf 3457381) (lf 846777894947979284) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253521) (lf 9060433964) (lf 8560172038198548529174) (lf 1253521)) (node (lf 3825541159) (lf 131948911968300) (lf 3825541159) (lf 3825541159)) (node (lf 8781587041621250719886) (lf 139646433460314) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9445818464106941382832) (lf 7674584201973245181964) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805715085) (lf 131950455947318) (lf 7969786161343779700768) (lf 10805715085)) (node (lf 132503030849705) (lf 927837185985052718) (lf 132503030849705) (lf 132503030849705)) (node (lf 8191327264458147414166) (lf 1044959918052671508) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089087) (lf 6789095451536813932558) (lf 2089087) (lf 2089087))) (node (node (lf 10268893333) (lf 117656670666838) (lf 8560081975002093977638) (lf 10268893333)) (node (lf 1126002723126591642) (lf 102259682132022) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307766132933) (lf 1022418281623388198) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359031) (lf 6493929535256949604372) (lf 3359031) (lf 3359031))) (node (node (lf 52228882882575) (lf 1035914782559354910) (lf 999917877149286488) (lf 52228882882575)) (node (lf 4899528773) (lf 102262903619642) (lf 4899528773) (lf 4899528773)) (node (lf 1859755) (lf 999913473130086480) (lf 1859755) (lf 1859755)) (node (lf 3482023) (lf 8191246162823429537812) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 90119) (lf 3539315) (lf 1153035863748902932) (lf 90119)) (node (lf 122606352326811) (lf 7600896314765679738910) (lf 140753059151976) (lf 122606352326811)) (node (lf 5973286981) (lf 9371972912422530613306) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 140754334384208) (lf 1941613) (lf 1941613))) (node (node (lf 1646761) (lf 131948911886341) (lf 8560226081394077073430) (lf 1646761)) (node (lf 3825606697) (lf 102260621656108) (lf 3825606697) (lf 3825606697)) (node (lf 5436465229) (lf 1144039658134405220) (lf 5436465229) (lf 5436465229)) (node (lf 974947) (lf 6789149493632830849036) (lf 974947) (lf 974947))) (node (node (lf 14027202705) (lf 102259682131973) (lf 7231952427191074488352) (lf 14027202705)) (node (lf 131953275027600) (lf 8412643134799017001006) (lf 131953275027600) (lf 131953275027600)) (node (lf 1777753) (lf 1022407285433204758) (lf 1777753) (lf 1777753)) (node (lf 1153061709118619886) (lf 6051252710184853962766) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12416393365) (lf 131950455947354) (lf 936852087726800934) (lf 12416393365)) (node (lf 483359) (lf 1035930175722176566) (lf 483359) (lf 483359)) (node (lf 1062977070778040484) (lf 936839988602601510) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408193) (lf 7969669061156398088212) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3473791) (lf 6125039690877872898070) (lf 1335431)) (node (lf 270361) (lf 8855364983772758523934) (lf 1153043564356943952) (lf 270361)) (node (lf 1663051) (lf 117656066375756) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 6789041407241773760524) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 927837189676056622) (lf 6493992588950267789338) (lf 7453250302387237781643)) (node (lf 3959791659) (lf 1144027563506122796) (lf 3959791659) (lf 3959791659)) (node (lf 1728595) (lf 1022418279878557708) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 1153022669072302092) (lf 8389566565) (lf 8389566565))) (node (node (lf 14161240211) (lf 1080966174210916410) (lf 7969885240535582031904) (lf 14161240211)) (node (lf 31339638579237) (lf 1080959576402952238) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826911) (lf 138001327013914) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 8560027918612425900046) (lf 3326217) (lf 3326217))) (node (node (lf 12550627467) (lf 126452763689062) (lf 891816092124102704) (lf 12550627467)) (node (lf 8523276319) (lf 117653784674358) (lf 8523276319) (lf 8523276319)) (node (lf 9076870068535266394310) (lf 936845487771353136) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440973) (lf 846764700808249364) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1351813) (lf 86870344695838) (lf 8560027923010472411158) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 1080950780309930014) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249124496039062568972) (lf 1026933971449757774) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718383) (lf 5682272791614206427148) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938927759) (lf 98964972421172) (lf 1153029267081691162) (lf 96217938927759)) (node (lf 26941189349415) (lf 1144046255204073516) (lf 26941189349415) (lf 26941189349415)) (node (lf 1777813) (lf 1022408384407977998) (lf 1777813) (lf 1777813)) (node (lf 17249001705) (lf 5682263785514463297550) (lf 17249001705) (lf 17249001705))) (node (node (lf 47832447000599) (lf 131948912148487) (lf 846773497975144484) (lf 47832447000599)) (node (lf 846777897163571348) (lf 927840484519936052) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 122609976598687) (lf 1130511269347491872) (lf 122609976598687) (lf 122609976598687)) (node (lf 3293461) (lf 7231952417295469838350) (lf 3293461) (lf 3293461))) (node (node (lf 1319061) (lf 86867458752542) (lf 1153035865627951152) (lf 1319061)) (node (lf 11953832472922519257092) (lf 126452159529014) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404841) (lf 138001864163396) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490139) (lf 6494001592850987663380) (lf 3490139) (lf 3490139)))) (node (node (node (lf 598041) (lf 98964972404780) (lf 846777895082197014) (lf 598041)) (node (lf 96218610196643) (lf 98962086723628) (lf 96218610196643) (lf 96218610196643)) (node (lf 131406606508239) (lf 9371981935014948159574) (lf 131406606508239) (lf 131406606508239)) (node (lf 141303419347153) (lf 6789122472035066576908) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5435957263) (lf 113258757996598) (lf 6789149504627947126816) (lf 5435957263)) (node (lf 1071953480082866318) (lf 1080959575597170734) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 135804250415303) (lf 1022418280415428628) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024123) (lf 6789077437138304417806) (lf 1024123) (lf 1024123))) (node (node (lf 1253401) (lf 1080977169327194190) (lf 7969885242734605287460) (lf 1253401)) (node (lf 12416622761) (lf 1026919677798596660) (lf 12416622761) (lf 12416622761)) (node (lf 827491) (lf 124807187562532) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 8560226076996030562318) (lf 3309861) (lf 3309861))) (node (node (lf 52229017165847) (lf 810734799445983262) (lf 1153043562746331192) (lf 52229017165847)) (node (lf 127008023060679) (lf 8855364999165921312826) (lf 127008023060679) (lf 127008023060679)) (node (lf 109412288176133264657432618) (lf 140752723673156) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3309929) (lf 8560117993903508357140) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 1153049057888632852) (lf 286731)) (node (lf 87421577519247) (lf 8855274911780210950174) (lf 1153035866970128452) (lf 87421577519247)) (node (lf 7047159881) (lf 1080966173472718906) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 140752723837016) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812045835) (lf 8926494764) (lf 1153040261929697302) (lf 1812045835)) (node (lf 11879653543) (lf 1144016568389681196) (lf 11879653543) (lf 11879653543)) (node (lf 62127843418185) (lf 1144046255204171888) (lf 62127843418185) (lf 62127843418185)) (node (lf 111830139851395718072385586) (lf 7231916387398939181068) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111379) (lf 927843783054671879) (lf 1153022670414479392) (lf 1812111379)) (node (lf 3691421747) (lf 9371873826633658515502) (lf 3691421747) (lf 3691421747)) (node (lf 14564384969) (lf 138001326981142) (lf 14564384969) (lf 14564384969)) (node (lf 17249059056) (lf 846764700405596174) (lf 17249059056) (lf 17249059056))) (node (node (lf 14564139161) (lf 139647037456474) (lf 1153035864956862502) (lf 14564139161)) (node (lf 1040439) (lf 113254932774966) (lf 1040439) (lf 1040439)) (node (lf 1892455) (lf 1130525563401519142) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 6125012668180596998164) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 113258623778823) (lf 7231844335302459260950) (lf 1597579)) (node (lf 88521290481808) (lf 8855401012569777553438) (lf 88521290481808) (lf 88521290481808)) (node (lf 6107553867) (lf 8322236492) (lf 6107553867) (lf 6107553867)) (node (lf 7449927727) (lf 5682263784414951669772) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652990688889487364) (lf 95666437832750) (lf 6789194537325686030362) (lf 9887652990688889487364)) (node (lf 11745452195) (lf 117656066375724) (lf 11745452195) (lf 11745452195)) (node (lf 6107586579) (lf 1022425976460066828) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 1153029266142167052) (lf 8523800679) (lf 8523800679))) (node (node (lf 1243006692703223812) (lf 102263642095674) (lf 8191291205416773091360) (lf 1243006692703223812)) (node (lf 11363716797751741530148) (lf 927840484519755828) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6376087583) (lf 1022435873004388378) (lf 6376087583) (lf 6376087583)) (node (lf 3260685) (lf 7674593210272011567118) (lf 3260685) (lf 3260685))) (node (node (lf 10805797013) (lf 131950456045680) (lf 1044938479454978096) (lf 10805797013)) (node (lf 3825606689) (lf 117656066375734) (lf 3825606689) (lf 3825606689)) (node (lf 9076870067985174806694) (lf 140752723509296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408207) (lf 7969714097152671875092) (lf 3408207) (lf 3408207)))) (node (node (node (lf 188423) (lf 963857190602063902) (lf 7305658333195195957270) (lf 188423)) (node (lf 810740302977712260) (lf 95661135872044) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 44535523106831) (lf 8486529207877977800782) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 6789077436038792790028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113810124955787) (lf 98964972716084) (lf 1153040262198132762) (lf 113810124955787)) (node (lf 3288719375) (lf 810743596478529582) (lf 3288719375) (lf 3288719375)) (node (lf 1761367) (lf 124807187382286) (lf 1761367) (lf 1761367)) (node (lf 16577798329) (lf 846758103335731214) (lf 16577798329) (lf 16577798329))) (node (node (lf 84023517546404981246148614) (lf 8322121735) (lf 7305739405685070168100) (lf 84023517546404981246148614)) (node (lf 3825655859) (lf 1080962874132234292) (lf 3825655859) (lf 3825655859)) (node (lf 122609909481630) (lf 1130517866417356832) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227927) (lf 1153022669206519822) (lf 3227927) (lf 3227927))) (node (node (lf 12684796045) (lf 86869740453918) (lf 1153043562209460272) (lf 12684796045)) (node (lf 13490495683) (lf 139646433460278) (lf 13490495683) (lf 13490495683)) (node (lf 15638241481) (lf 138003206340696) (lf 15638241481) (lf 15638241481)) (node (lf 3408225) (lf 7231916391796985692180) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253511) (lf 5100634119) (lf 1153022669743390742) (lf 1253511)) (node (lf 8486285992611741450374) (lf 1144013269854748716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609439694991) (lf 1080989262411497562) (lf 122609439694991) (lf 122609439694991)) (node (lf 141303419314353) (lf 7969714092754625363980) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3288604689) (lf 9060433974) (lf 8191102054232423186464) (lf 3288604689)) (node (lf 3288719405) (lf 7600896323561772761134) (lf 3288719405) (lf 3288719405)) (node (lf 122609976631447) (lf 1130511268542185492) (lf 122609976631447) (lf 122609976631447)) (node (lf 2089211) (lf 7674521152677973508110) (lf 2089211) (lf 2089211))) (node (node (lf 5972893719) (lf 1144027564110495822) (lf 8560262117887677497380) (lf 5972893719)) (node (lf 103916399648939) (lf 8855464075059188760628) (lf 103916399648939) (lf 103916399648939)) (node (lf 1859779) (lf 1022431475628900388) (lf 1859779) (lf 1859779)) (node (lf 3326247) (lf 1153040261392826382) (lf 3326247) (lf 3326247))) (node (node (lf 17044242358287) (lf 9371756724247253647390) (lf 140750643232836) (lf 17044242358287)) (node (lf 127008023109831) (lf 8486466146488078221370) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941707) (lf 1022439174492110918) (lf 1941707) (lf 1941707)) (node (lf 3441003) (lf 972880883537870868) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3441021) (lf 6789095455934860443670) (lf 548899)) (node (lf 720663361889681550) (lf 963857187447865374) (lf 8560226107782356140102) (lf 720663361889681550)) (node (lf 15638012103) (lf 113255738097740) (lf 15638012103) (lf 15638012103)) (node (lf 8389501005) (lf 140752723886174) (lf 8389501005) (lf 8389501005))) (node (node (lf 9597722763) (lf 139646432804871) (lf 6493974574551758274586) (lf 9597722763)) (node (lf 12416524453) (lf 131948912148524) (lf 12416524453) (lf 12416524453)) (node (lf 132505178595529) (lf 1022399588180606988) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023603) (lf 8191147079233580695564) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 102263507599418) (lf 999902482107449376) (lf 10134659219)) (node (lf 3959873587) (lf 1035923578652672046) (lf 3959873587) (lf 3959873587)) (node (lf 14564384921) (lf 1130517865746268182) (lf 14564384921) (lf 14564384921)) (node (lf 3514795) (lf 7969714093854136991758) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707987) (lf 1080989262411497479) (lf 846777896827027504) (lf 50031738707987)) (node (lf 3959873583) (lf 131948912148534) (lf 3959873583) (lf 3959873583)) (node (lf 108203214782563297027211302) (lf 1022418282294476848) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3293509) (lf 7231817312605183361044) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 86864371630085) (lf 8191075027137100775446) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 86869740830750) (lf 12013838499) (lf 12013838499)) (node (lf 13893197963) (lf 131949717749836) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 6789068428839538032652) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 1035923580867362862) (lf 8560081968405024210970) (lf 1171471)) (node (lf 12550758539) (lf 8322236460) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 1130525561656688652) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 8191291194421656813580) (lf 7986798647) (lf 7986798647))) (node (node (lf 12147925139) (lf 113258757996620) (lf 1153040262600785952) (lf 12147925139)) (node (lf 101716973740197) (lf 1035926877187260468) (lf 101716973740197) (lf 101716973740197)) (node (lf 8523604047) (lf 1022407286104293408) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 846773496498749454) (lf 3211535) (lf 3211535))) (node (node (lf 10403094669) (lf 139646903238780) (lf 8560172052492199690288) (lf 10403094669)) (node (lf 97322144410151951708749891) (lf 131948912263222) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129454227529) (lf 1022425979412856888) (lf 62129454227529) (lf 62129454227529)) (node (lf 3178841) (lf 6493992585651732906004) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1237127) (lf 1080950779503951877) (lf 6789194535126662774806) (lf 1237127)) (node (lf 1026919682362613892) (lf 963865983540641836) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 100948774286038799349235726) (lf 1080977168588996686) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312604388730732592) (lf 8559964867118130970636) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7600770206283894702214) (lf 1035926879268028468) (lf 6493992592248802672672) (lf 7600770206283894702214)) (node (lf 97318524510351) (lf 9371756733043346669614) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232641372183) (lf 1022431474152505358) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248755897) (lf 8191020979543525720078) (lf 17248755897) (lf 17248755897))) (node (node (lf 118207768879251) (lf 963883578881130574) (lf 882808892064038948) (lf 118207768879251)) (node (lf 3691307031) (lf 8486430114392524308532) (lf 3691307031) (lf 3691307031)) (node (lf 6376071249) (lf 1130525562998865952) (lf 6376071249) (lf 6376071249)) (node (lf 3162395) (lf 140750105985038) (lf 3162395) (lf 3162395))) (node (node (lf 846764701211852940) (lf 6862972508620426952734) (lf 140750106329144) (lf 846764701211852940)) (node (lf 1630279) (lf 1026922976333365306) (lf 1630279) (lf 1630279)) (node (lf 8855486620552901755048) (lf 17181728956) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3514795) (lf 8191147083631627206676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 117653515894791) (lf 140750106050582) (lf 1253509)) (node (lf 1384489) (lf 6040240172) (lf 1384489) (lf 1384489)) (node (lf 131406606491791) (lf 1144040757645852762) (lf 131406606491791) (lf 131406606491791)) (node (lf 9445818464107210014896) (lf 6789140486433576091660) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805715087) (lf 126452897726518) (lf 846773497706709024) (lf 10805715087)) (node (lf 7583703085) (lf 8855274920576303972398) (lf 7583703085) (lf 7583703085)) (node (lf 135804653068439) (lf 1022435872601735188) (lf 135804653068439) (lf 135804653068439)) (node (lf 208915598884980) (lf 5903651735997144842254) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 3825475609) (lf 1080981567239487574) (lf 846773498109362214) (lf 3825475609)) (node (lf 1126003273486450842) (lf 9371981916323250487348) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 107598678076773038304280644) (lf 140752723410980) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3424565) (lf 5903633724897170210836) (lf 3424565) (lf 3424565))) (node (node (lf 52228882915343) (lf 963857187447685150) (lf 999913479102775376) (lf 52228882915343)) (node (lf 8486466157489772093574) (lf 1026922976333479994) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958091) (lf 140754334302278) (lf 1958091) (lf 1958091)) (node (lf 3408241) (lf 7674728321559367811092) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 8191048005539336503318) (lf 1335429)) (node (lf 999887088878010510) (lf 7896134291938117009438) (lf 1153049061244076102) (lf 999887088878010510)) (node (lf 14564335817) (lf 117653784674380) (lf 14564335817) (lf 14564335817)) (node (lf 16108069092) (lf 5534662810227242549260) (lf 16108069092) (lf 16108069092))) (node (node (lf 11476787339) (lf 95666571755566) (lf 7674566195271317061658) (lf 11476787339)) (node (lf 15637881001) (lf 113255738097708) (lf 15637881001) (lf 15637881001)) (node (lf 1080978823360086160) (lf 1022407284762116108) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1859795) (lf 7231952416195958210572) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1035930177937129530) (lf 7674728328156437577760) (lf 10403111059)) (node (lf 12550824099) (lf 9371972905825460846638) (lf 12550824099) (lf 12550824099)) (node (lf 12765696389844703002650) (lf 1044959918186889238) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211529) (lf 6493992582353198022670) (lf 3211529) (lf 3211529))) (node (node (lf 10671579283) (lf 1144039658134208519) (lf 8191183127821809025072) (lf 10671579283)) (node (lf 8523309103) (lf 1035941170838618166) (lf 8523309103) (lf 8523309103)) (node (lf 135805324288167) (lf 1022424879364341808) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 1153006176934510612) (lf 3260743) (lf 3260743)))) (node (node (node (lf 303109) (lf 783713205641134110) (lf 846766899965755414) (lf 303109)) (node (lf 1351717) (lf 9371972897029367824414) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 8412679181188222074958) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 7674512144379207122956) (lf 17114718439) (lf 17114718439))) (node (node (lf 81605370651179753903570950) (lf 95666438111278) (lf 1153022670011826202) (lf 81605370651179753903570950)) (node (lf 11068532859376786292772) (lf 1144039658134208556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14564352149) (lf 1022398488803180558) (lf 14564352149) (lf 14564352149)) (node (lf 2023639) (lf 1153040261258608652) (lf 2023639) (lf 2023639))) (node (node (lf 1253525) (lf 125353251864652) (lf 6789149506826970382372) (lf 1253525)) (node (lf 103916265447573) (lf 7600896326860307644468) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825364451415) (lf 1130504672277626912) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178773) (lf 7969786151448175050766) (lf 3178773) (lf 3178773))) (node (node (lf 1269901) (lf 837756396002181150) (lf 1153030368069730352) (lf 1269901)) (node (lf 14161600707) (lf 1080989262411497526) (lf 14161600707) (lf 14161600707)) (node (lf 13282160193960214593576) (lf 1044959920468590648) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3359067) (lf 7305649324896429572116) (lf 3359067) (lf 3359067)))) (node (node (node (lf 204817) (lf 86870345089054) (lf 7969786155846221561878) (lf 204817)) (node (lf 88858040197222780681601030) (lf 1144009971319816236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912858300615) (lf 117656066408534) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191877809) (lf 6789095450437302304780) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187857) (lf 102263507337270) (lf 8191093047033168429088) (lf 1187857)) (node (lf 131403384938639) (lf 963865983540707374) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110882003) (lf 140754333843470) (lf 122610110882003) (lf 122610110882003)) (node (lf 140753998905528) (lf 5903633721598635327502) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 7895918115861830975622) (lf 113258758094926) (lf 140750106165284) (lf 7895918115861830975622)) (node (lf 31339772813353) (lf 963869282344288308) (lf 31339772813353) (lf 31339772813353)) (node (lf 193520355442768) (lf 140754333990944) (lf 193520355442768) (lf 193520355442768)) (node (lf 3178789) (lf 7969885230639977381902) (lf 3178789) (lf 3178789))) (node (node (lf 2214846491) (lf 8855220868584682405918) (lf 1153030368606601272) (lf 2214846491)) (node (lf 98531217821732469624815622) (lf 1144016568389828666) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 1022435875822960708) (lf 909387) (lf 909387)) (node (lf 3424615) (lf 7231952420594004721684) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1384593) (lf 125353251864620) (lf 7674737329858134196246) (lf 1384593)) (node (lf 7046766631) (lf 8321941548) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125297806) (lf 1035953266943115364) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9445818463007429755056) (lf 7969732107153134878732) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11879456909) (lf 8926494774) (lf 8191147090228696973344) (lf 11879456909)) (node (lf 132503030849681) (lf 963865983540887598) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798002144061571222) (lf 140752723279892) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14093884496544902529118) (lf 7305604285601620901902) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805780631) (lf 117656804884566) (lf 1153018272770555942) (lf 10805780631)) (node (lf 12685107381) (lf 927843783054671926) (lf 12685107381) (lf 12685107381)) (node (lf 130307766132901) (lf 124807187578918) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178809) (lf 6789077440436839301140) (lf 3178809) (lf 3178809))) (node (node (lf 6375596055) (lf 1080950779504148510) (lf 1044953873423073368) (lf 6375596055)) (node (lf 5436416071) (lf 1144016568389943354) (lf 5436416071) (lf 5436416071)) (node (lf 2056395) (lf 1022439175163199568) (lf 2056395) (lf 2056395)) (node (lf 3506545) (lf 1153030366190682132) (lf 3506545) (lf 3506545)))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 8560262109091584475156) (lf 286727)) (node (lf 88521357582479) (lf 7896044219945569435678) (lf 7674737355146901635140) (lf 88521357582479)) (node (lf 7047028805) (lf 8855473085556978401338) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 1022439175700070488) (lf 7584194661) (lf 7584194661))) (node (node (lf 7379454317793767374980) (lf 131950321729580) (lf 1153035863883120662) (lf 7379454317793767374980)) (node (lf 7046832169) (lf 1026922976333217836) (lf 7046832169) (lf 7046832169)) (node (lf 62127843434573) (lf 1080990362728530022) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 7674593209172499939340) (lf 974931) (lf 974931))) (node (node (lf 7674638256168252850316) (lf 102263507484730) (lf 7674674284960909033504) (lf 7674638256168252850316)) (node (lf 1080961229026295952) (lf 8486430111093989425198) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973401673) (lf 1022408384944848918) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118619870) (lf 6125039686479826386958) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 14563877013) (lf 8926494810) (lf 140750106181670) (lf 14563877013)) (node (lf 1040443) (lf 1080966172666970166) (lf 1040443) (lf 1040443)) (node (lf 8707908163813707907236) (lf 1022431475763118118) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522881) (lf 8559964871516177481748) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3506559) (lf 6493974572352735019030) (lf 1597575)) (node (lf 270353) (lf 927828392979054622) (lf 1153049061915164752) (lf 270353)) (node (lf 5302231115) (lf 1144031961552699468) (lf 5302231115) (lf 5302231115)) (node (lf 7584210991) (lf 7674485122781442850828) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 927837189810274350) (lf 6494001596149522546714) (lf 1155085)) (node (lf 3154468899) (lf 117653784674348) (lf 3154468899) (lf 3154468899)) (node (lf 6107619411) (lf 124807187365900) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 936852085981970444) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 102262903357445) (lf 8191246169420499304480) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 9372026949020989390894) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376087639) (lf 1022424877887946778) (lf 6376087639) (lf 6376087639)) (node (lf 3178765) (lf 1153011674090078222) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 126452897906790) (lf 936852088397889584) (lf 102815008776339)) (node (lf 466993) (lf 1026938369496236086) (lf 466993) (lf 466993)) (node (lf 9076870068535266394278) (lf 1022439173015715888) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 7231844334202947633172) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1613957) (lf 86866519113735) (lf 6494001593950499291158) (lf 1613957)) (node (lf 88255274414891845003001860) (lf 9372026940224896368670) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531337228) (lf 1080977167783510094) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040714415) (lf 5903633720499123699724) (lf 16040714415) (lf 16040714415))) (node (node (lf 113810124972175) (lf 98965106638900) (lf 8560226083593100328986) (lf 113810124972175)) (node (lf 26941189349391) (lf 139646433460268) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564237461) (lf 1130494775464869902) (lf 14564237461) (lf 14564237461)) (node (lf 17249001689) (lf 5903624714399380570126) (lf 17249001689) (lf 17249001689))) (node (node (lf 47832447049751) (lf 131950455947340) (lf 7674638258362913259556) (lf 47832447049751)) (node (lf 828761849185206420) (lf 963869282075770932) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 140202699579551) (lf 1022425977802244128) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326229) (lf 7674674275065304383502) (lf 3326229) (lf 3326229))) (node (node (lf 12684894349) (lf 1026907583170314270) (lf 8191327243009885143088) (lf 12684894349)) (node (lf 97926681079912863791333380) (lf 1144040757645852726) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257865) (lf 124808529936464) (lf 15638257865) (lf 15638257865)) (node (lf 3539291) (lf 846767999343181844) (lf 3539291) (lf 3539291)))) (node (node (node (lf 598057) (lf 8925921324) (lf 7231952421693516349462) (lf 598057)) (node (lf 127005338443943) (lf 1026919677798285356) (lf 127005338443943) (lf 127005338443943)) (node (lf 122609573945487) (lf 1080981566635507798) (lf 122609573945487) (lf 122609573945487)) (node (lf 141303419347121) (lf 846764700271378444) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 2214731789) (lf 117656670355510) (lf 846768000148488224) (lf 2214731789)) (node (lf 1071953480082833550) (lf 95665833558062) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 119311441649815) (lf 124807187431444) (lf 119311441649815) (lf 119311441649815)) (node (lf 1040507) (lf 846759202847375374) (lf 1040507) (lf 1040507))) (node (node (lf 1677910037) (lf 113258624155726) (lf 7969930278730879074340) (lf 1677910037)) (node (lf 12416622745) (lf 1080962874132348980) (lf 12416622745) (lf 12416622745)) (node (lf 843875) (lf 1022424878559035428) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 1153035863346249742) (lf 3162407) (lf 3162407))) (node (node (lf 2214846479) (lf 7600869293167915466782) (lf 936856487249707076) (lf 2214846479)) (node (lf 118211393151171) (lf 927843786141843514) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958125) (lf 140754334285892) (lf 1958125) (lf 1958125)) (node (lf 3342697) (lf 1153022669609173012) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 548875) (lf 3375485) (lf 5903651740395191353366) (lf 548875)) (node (lf 122606218076311) (lf 837756400431480862) (lf 8560262135479863541828) (lf 122606218076311)) (node (lf 13490512069) (lf 9372026955618059157562) (lf 13490512069) (lf 13490512069)) (node (lf 8389501029) (lf 140754334449752) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812062219) (lf 9060712492) (lf 8560289131788860375062) (lf 1812062219)) (node (lf 12416524455) (lf 113254932774956) (lf 12416524455) (lf 12416524455)) (node (lf 7583965261) (lf 124805308178464) (lf 7583965261) (lf 7583965261)) (node (lf 2056439) (lf 7305703363693911605260) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 927843786880041018) (lf 882808891795603488) (lf 3422724115)) (node (lf 3959857203) (lf 963865983809404974) (lf 3959857203) (lf 3959857203)) (node (lf 1777879) (lf 1022424877619511318) (lf 1777879) (lf 1777879)) (node (lf 3162371) (lf 7231844330904412749838) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576596) (lf 1035953267547095140) (lf 8560262118987189125158) (lf 7969822190145161576596)) (node (lf 385055) (lf 117653516156982) (lf 385055) (lf 385055)) (node (lf 57731273252903) (lf 1044959919260631078) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 6493947549655459119124) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 131950455947269) (lf 7305631311597431685142) (lf 1335443)) (node (lf 2617548835) (lf 963857189998084126) (lf 2617548835) (lf 2617548835)) (node (lf 6107521091) (lf 139646433181772) (lf 6107521091) (lf 6107521091)) (node (lf 8523735119) (lf 5903624713299868942348) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797105876965343236) (lf 95666572050478) (lf 846773497304055834) (lf 9887797105876965343236)) (node (lf 12550791339) (lf 1144031961552699436) (lf 12550791339) (lf 12550791339)) (node (lf 1761491) (lf 1022431474018287628) (lf 1761491) (lf 1761491)) (node (lf 8523800663) (lf 7674737324360576057356) (lf 8523800663) (lf 8523800663))) (node (node (lf 10182836929063844724740) (lf 1144016568860000314) (lf 8560226086891635212320) (lf 10182836929063844724740)) (node (lf 11363716797751741530132) (lf 963869282075590708) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6376054863) (lf 1130525562596212762) (lf 6376054863) (lf 6376054863)) (node (lf 3293453) (lf 8191102044336818536462) (lf 3293453) (lf 3293453))) (node (node (lf 10805797005) (lf 1144046255673950320) (lf 140750106263600) (lf 10805797005)) (node (lf 175925618933792) (lf 1144031961552699446) (lf 175925618933792) (lf 175925618933792)) (node (lf 1908841) (lf 140754334122032) (lf 1908841) (lf 1908841)) (node (lf 3440975) (lf 8191075026037589147668) (lf 3440975) (lf 3440975)))) (node (node (node (lf 319495) (lf 86870344810526) (lf 7674593214670058078230) (lf 319495)) (node (lf 1026913085091496068) (lf 837765192095219756) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 52232238784527) (lf 9371972923417646891086) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992432) (lf 7231799293808627335180) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 113811198697611) (lf 1026919680013271092) (lf 1153043560733065242) (lf 113811198697611)) (node (lf 3154468879) (lf 8412526041208705155118) (lf 3154468879) (lf 3154468879)) (node (lf 52232775721031) (lf 1022424877082640398) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577667257) (lf 7231790287708884205582) (lf 16577667257) (lf 16577667257))) (node (node (lf 84023517546408279848181766) (lf 9060712524) (lf 7674674287159932289060) (lf 84023517546408279848181766)) (node (lf 3825655847) (lf 98964368621620) (lf 3825655847) (lf 3825655847)) (node (lf 139652943757470) (lf 1022435873407041568) (lf 139652943757470) (lf 139652943757470)) (node (lf 3277079) (lf 882808890587643918) (lf 3277079) (lf 3277079))) (node (node (lf 1220749) (lf 1144001175226777630) (lf 1153049059767681072) (lf 1220749)) (node (lf 15369543875) (lf 927843783054819386) (lf 15369543875) (lf 15369543875)) (node (lf 15638241449) (lf 124809469460574) (lf 15638241449) (lf 15638241449)) (node (lf 3440993) (lf 7305703368091958116372) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1384583) (lf 9060319276) (lf 936852086653059094) (lf 1384583)) (node (lf 1035920284480454790) (lf 5100716076) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131406606491847) (lf 125352647884890) (lf 131406606491847) (lf 131406606491847)) (node (lf 132506789224625) (lf 8191075021639542636556) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436088337) (lf 125351036895237) (lf 8560036935707285307424) (lf 5436088337)) (node (lf 62125695688749) (lf 7896044228741662457902) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 1022425976996937748) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056379) (lf 8191029986742780477454) (lf 2056379) (lf 2056379))) (node (node (lf 2214797333) (lf 117656804606038) (lf 1153040262869221412) (lf 2214797333)) (node (lf 103916399648923) (lf 1026919679409291316) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859747) (lf 1022435873675477028) (lf 1859747) (lf 1859747)) (node (lf 3440941) (lf 1153043559927758862) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 837756396002263070) (lf 936857586761334854) (lf 2080595991)) (node (lf 7896134315035445444742) (lf 8855401027962940342330) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941675) (lf 1130525565549002822) (lf 1941675) (lf 1941675)) (node (lf 3457387) (lf 999902481302142996) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 7305604289999667413014) (lf 77978150488493595035746308)) (node (lf 8191075032088930599054) (lf 1080950779504328734) (lf 1153035867104346182) (lf 8191075032088930599054)) (node (lf 14027399365) (lf 1026933971449659468) (lf 14027399365) (lf 14027399365)) (node (lf 8389500973) (lf 140754334498910) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476770955) (lf 139647037456428) (lf 6789122479731647971354) (lf 11476770955)) (node (lf 15637749925) (lf 8322121772) (lf 15637749925) (lf 15637749925)) (node (lf 132505178595473) (lf 1022401787203895308) (lf 132505178595473) (lf 132505178595473)) (node (lf 2056419) (lf 8560081960708442816524) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 102263641817146) (lf 1044938478381236256) (lf 10403094675)) (node (lf 12550840499) (lf 1080959575597465646) (lf 12550840499) (lf 12550840499)) (node (lf 1777865) (lf 1022435872735952918) (lf 1777865) (lf 1777865)) (node (lf 3547567) (lf 8191075022739054264334) (lf 3547567) (lf 3547567))) (node (node (lf 10404224882845061103626) (lf 125353252061284) (lf 7231952435987167510576) (lf 10404224882845061103626)) (node (lf 3959873567) (lf 8322121782) (lf 3959873567) (lf 3959873567)) (node (lf 131407277777095) (lf 103365904982064) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342661) (lf 7305604288900155785236) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 86870344433694) (lf 8560009908611962896406) (lf 1089541)) (node (lf 11476983971) (lf 1144001175227154462) (lf 11476983971) (lf 11476983971)) (node (lf 113263322349706) (lf 1144046255204073548) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114734831) (lf 846758103201513484) (lf 17114734831) (lf 17114734831))) (node (node (lf 43432789811215) (lf 1080959577006932014) (lf 1153018271965249562) (lf 43432789811215)) (node (lf 837765199679471754) (lf 139646433181740) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134419) (lf 1044959917515800588) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 8560226075896518934540) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220755) (lf 117656670355532) (lf 8560289137286418513952) (lf 1220755)) (node (lf 101716973740181) (lf 98964368441396) (lf 101716973740181) (lf 101716973740181)) (node (lf 6375989279) (lf 1022408385615937568) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 7231916388498450808846) (lf 3244303) (lf 3244303))) (node (node (lf 12684845205) (lf 139647037456508) (lf 1153029268558086192) (lf 12684845205)) (node (lf 13356277955) (lf 8322236470) (lf 13356277955) (lf 13356277955)) (node (lf 62129454227497) (lf 1022431476971077688) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211609) (lf 6789140490831622602772) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1368199) (lf 1080950780913909790) (lf 846773497035620374) (lf 1368199)) (node (lf 1368103) (lf 95663551791148) (lf 1368103) (lf 1368103)) (node (lf 100949364581849158054887438) (lf 1026938369496268886) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 141303419363561) (lf 5903651734897633214476) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7600842263877932630150) (lf 1035926879402246196) (lf 6789140497428692369440) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 837765192095285294) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215151174) (lf 1130525561790906382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15638143161) (lf 8559955861018387841038) (lf 15638143161) (lf 15638143161))) (node (node (lf 118208171548823) (lf 963883579015348302) (lf 936852087592583204) (lf 118208171548823)) (node (lf 93696104703966975552176150) (lf 8855364995867386429492) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6376071201) (lf 1044959918857977888) (lf 6376071201) (lf 6376071201)) (node (lf 3195163) (lf 7674728318260832927758) (lf 3195163) (lf 3195163))) (node (node (lf 1302559) (lf 7600842271570151194654) (lf 7674728341350577111096) (lf 1302559)) (node (lf 56630687948871) (lf 1035930175722324026) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 17181925564) (lf 909421) (lf 909421)) (node (lf 3391845) (lf 8560081965106489327636) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384581) (lf 117656804573228) (lf 7674728322658879438870) (lf 1384581)) (node (lf 2751782949) (lf 125351036895276) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297862) (lf 131949717749850) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8892402629997261095088) (lf 846766899294666764) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456911) (lf 131950321729590) (lf 7231916398394055458848) (lf 11879456911)) (node (lf 7583703081) (lf 837765196524503086) (lf 7583703081) (lf 7583703081)) (node (lf 135804116066455) (lf 1022439171136667668) (lf 135804116066455) (lf 135804116066455)) (node (lf 208915598884972) (lf 6125012664882062114830) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 5972959257) (lf 1080981565829988359) (lf 7674638259462424887334) (lf 5972959257)) (node (lf 1126003273486385306) (lf 1080962874937835572) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 107598678076773038304280612) (lf 140754334023716) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473717) (lf 6051207677487115059220) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 86867458834462) (lf 1044949475376562256) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 1035930175722438714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958059) (lf 1022435876628267088) (lf 1958059) (lf 1958059)) (node (lf 3441009) (lf 1153029266679037972) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 8559982887014198624278) (lf 1597573)) (node (lf 999886538786652302) (lf 927828390697353246) (lf 8191327260602071187536) (lf 999886538786652302)) (node (lf 15638077641) (lf 1026938369496236108) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 5903597691702104670220) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 837765197128482862) (lf 8191075029336124031002) (lf 13624270987)) (node (lf 8560118009301034123428) (lf 1026933971449659436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131955422773392) (lf 1022408384273760268) (lf 131955422773392) (lf 131955422773392)) (node (lf 1859763) (lf 7305739392490930634764) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1080966172666970117) (lf 8191237162221244547104) (lf 12013723795)) (node (lf 12550824083) (lf 8855473078959908634670) (lf 12550824083) (lf 12550824083)) (node (lf 12765696389844702937114) (lf 140754333909014) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3227913) (lf 6789140487533087719438) (lf 3227913) (lf 3227913))) (node (node (lf 10671579275) (lf 1144039658738401380) (lf 8560118009296671146032) (lf 10671579275)) (node (lf 8523309087) (lf 1080977167783411766) (lf 8523309087) (lf 8523309087)) (node (lf 128108608413863) (lf 1022425978875985968) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342663) (lf 6051252713483388846100) (lf 3342663) (lf 3342663)))) (node (node (node (lf 565253) (lf 810734803405406238) (lf 7231862349700968775702) (lf 565253)) (node (lf 29140078338083) (lf 8855473070163815612446) (lf 29140078338083) (lf 29140078338083)) (node (lf 12249124497688531386436) (lf 8855401038958056620110) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040911055) (lf 7969660049559096819724) (lf 16040911055) (lf 16040911055))) (node (node (lf 81605370723237347941498886) (lf 95666572329006) (lf 936852086921494554) (lf 81605370723237347941498886)) (node (lf 11068532859376786292748) (lf 1080990361923141676) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1728709) (lf 1022399588314824718) (lf 1728709) (lf 1728709)) (node (lf 17114783975) (lf 1153043559793541132) (lf 17114783975) (lf 17114783975))) (node (node (lf 12147957909) (lf 125351037075463) (lf 7674593222366639472676) (lf 12147957909)) (node (lf 101716973625493) (lf 837768492777685044) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451407) (lf 124807187529760) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 8191147080333092323342) (lf 3195157) (lf 3195157))) (node (node (lf 1548443) (lf 86866519228446) (lf 7969930285327948841008) (lf 1548443)) (node (lf 8338874188302428700867) (lf 125352647884854) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 132506789404901) (lf 140752723574840) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391835) (lf 7674584206371291693076) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335889) (lf 86870479306782) (lf 8191147084731138834454) (lf 335889)) (node (lf 88859811084653856798556166) (lf 98959670804524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300559) (lf 1144031961552732246) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419347177) (lf 1153006176397639692) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1140973581) (lf 102263641554998) (lf 8560027928508030550048) (lf 1140973581)) (node (lf 792729753094504590) (lf 95663551856686) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122610110881991) (lf 1022405086275698708) (lf 122610110881991) (lf 122610110881991)) (node (lf 135255501242552) (lf 6051207674188580175886) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 963853893275631750) (lf 1035941173053407310) (lf 7674728330355460833316) (lf 963853893275631750)) (node (lf 3825655849) (lf 8412679166894570913844) (lf 3825655849) (lf 3825655849)) (node (lf 193520355442720) (lf 1022408385884373028) (lf 193520355442720) (lf 193520355442720)) (node (lf 3195173) (lf 1153030365788028942) (lf 3195173) (lf 3195173))) (node (node (lf 52229017165851) (lf 783713204902936606) (lf 8191291218610912624696) (lf 52229017165851)) (node (lf 98531217821735768226848774) (lf 7896134307331279798330) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909355) (lf 1022439174357893188) (lf 909355) (lf 909355)) (node (lf 3457383) (lf 7305739396888977145876) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646737) (lf 125351036813319) (lf 7969885235038023893014) (lf 1646737)) (node (lf 3288670245) (lf 139646432886828) (lf 3288670245) (lf 3288670245)) (node (lf 8781650092566125265038) (lf 9371981942711529554020) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 8560027917512914272268) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 9060712502) (lf 8560081971703559094304) (lf 14026940557)) (node (lf 97318457376912) (lf 1144009971320061998) (lf 97318457376912) (lf 97318457376912)) (node (lf 9076770979996205891734) (lf 140754333892628) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358953183) (lf 7674539167076483022862) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12416393367) (lf 1144031962022789206) (lf 846777896155938854) (lf 12416393367)) (node (lf 12685099188) (lf 963872580610506806) (lf 12685099188) (lf 12685099188)) (node (lf 128108474179749) (lf 1022424878693253158) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211577) (lf 846759203250028564) (lf 3211577) (lf 3211577))) (node (node (lf 6375596047) (lf 86869740535838) (lf 140751985410136) (lf 6375596047)) (node (lf 5973286983) (lf 8486529196882861523002) (lf 5973286983) (lf 5973286983)) (node (lf 2056363) (lf 1130525566220091472) (lf 2056363) (lf 2056363)) (node (lf 3359091) (lf 7969930269934786052116) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 548871) (lf 3449251) (lf 1153040261795479572) (lf 548871)) (node (lf 122606352326807) (lf 837756398149779486) (lf 8560181070686570725444) (lf 122606352326807)) (node (lf 5973352521) (lf 1035930177198932026) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 1130525566756962392) (lf 8389533805) (lf 8389533805))) (node (node (lf 1138699) (lf 131948911886343) (lf 8191327228716233981974) (lf 1138699)) (node (lf 7046897705) (lf 1035930175722176556) (lf 7046897705) (lf 7046897705)) (node (lf 7583965263) (lf 9372026979807314968678) (lf 7583965263) (lf 7583965263)) (node (lf 811091) (lf 6789194529629104635916) (lf 811091) (lf 811091))) (node (node (lf 1204243) (lf 102259682131975) (lf 8191183119025716002848) (lf 1204243)) (node (lf 131953274978448) (lf 8855364992568851546158) (lf 131953274978448) (lf 131953274978448)) (node (lf 5973401625) (lf 1130494776001740822) (lf 5973401625) (lf 5973401625)) (node (lf 1148555360443678942) (lf 6493974567954688507918) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416458905) (lf 9060712538) (lf 7969885243834116915238) (lf 12416458905)) (node (lf 450607) (lf 102262903357494) (lf 450607) (lf 450607)) (node (lf 1044961022799544484) (lf 1022435873809694758) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3547567) (lf 1153003977911222292) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 86870344318983) (lf 6789122477532624715798) (lf 1204363)) (node (lf 10805829785) (lf 9371873817837565493278) (lf 1153043564893814872) (lf 10805829785)) (node (lf 5167996995) (lf 125351037190220) (lf 5167996995) (lf 5167996995)) (node (lf 8523735143) (lf 1152999579327774732) (lf 8523735143) (lf 8523735143))) (node (node (lf 42334217674763) (lf 963865986695086126) (lf 6789149501329412243482) (lf 42334217674763)) (node (lf 3959808043) (lf 1026938369496236076) (lf 3959808043) (lf 3959808043)) (node (lf 5839151171) (lf 138001326899212) (lf 5839151171) (lf 5839151171)) (node (lf 7852564533) (lf 999902480765272076) (lf 7852564533) (lf 7852564533))) (node (node (lf 1220629) (lf 102263507877946) (lf 8560181050895361425440) (lf 1220629)) (node (lf 31339638464533) (lf 1144009971320455214) (lf 31339638464533) (lf 31339638464533)) (node (lf 6376087631) (lf 1022425977399590938) (lf 6376087631) (lf 6376087631)) (node (lf 3195149) (lf 6494001589552452780046) (lf 3195149) (lf 3195149))) (node (node (lf 102815008776331) (lf 1144040758250029158) (lf 972880885416919088) (lf 102815008776331)) (node (lf 466977) (lf 1035945568885194806) (lf 466977) (lf 466977)) (node (lf 8781695141208057757862) (lf 1130525564072607792) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 7305631310497920057364) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1105927) (lf 86870478913566) (lf 6789149499130388987926) (lf 1105927)) (node (lf 125906229436579) (lf 1144001175227432990) (lf 125906229436579) (lf 125906229436579)) (node (lf 1695823) (lf 113258019897422) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 6051207673089068548108) (lf 1974385) (lf 1974385))) (node (node (lf 113811198713999) (lf 98964972601396) (lf 1153035864151556122) (lf 113811198713999)) (node (lf 3288719399) (lf 810743594062610478) (lf 3288719399) (lf 3288719399)) (node (lf 1613973) (lf 1022413881966198798) (lf 1613973) (lf 1613973)) (node (lf 17249001657) (lf 6493920524759159963662) (lf 17249001657) (lf 17249001657))) (node (node (lf 84022336846697872777953286) (lf 8322121733) (lf 8560081973902582349860) (lf 84022336846697872777953286)) (node (lf 846776247694688404) (lf 98962086920244) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 140202699514015) (lf 1130512368859136032) (lf 140202699514015) (lf 140202699514015)) (node (lf 3162391) (lf 7969822180245194080270) (lf 3162391) (lf 3162391))) (node (node (lf 1319053) (lf 1035914782559272990) (lf 8560262124484747264048) (lf 1319053)) (node (lf 11953940559313576148996) (lf 131949717749814) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257833) (lf 138002669469776) (lf 15638257833) (lf 15638257833)) (node (lf 3318163) (lf 6789194534027151147028) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869320014184452) (lf 102263641554988) (lf 7674674279463350894614) (lf 79791760605869320014184452)) (node (lf 127005338427555) (lf 1080962874132037676) (lf 127005338427555) (lf 127005338427555)) (node (lf 122609439695047) (lf 9372026971011221946454) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507057660081) (lf 7231844329804901122060) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473613) (lf 117656804573238) (lf 7305658338692754096160) (lf 3288473613)) (node (lf 1071952929991475342) (lf 1144009971319881774) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415255) (lf 138001326964756) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007707) (lf 7231799294908138962958) (lf 1007707) (lf 1007707))) (node (node (lf 2214797335) (lf 113258758373454) (lf 8560226089090658467876) (lf 2214797335)) (node (lf 101716906541208) (lf 98964368736308) (lf 101716906541208) (lf 101716906541208)) (node (lf 1876195) (lf 1022425978070679588) (lf 1876195) (lf 1876195)) (node (lf 3227943) (lf 8191327224318187470862) (lf 3227943) (lf 3227943))) (node (node (lf 52229017165839) (lf 8855247890182446678046) (lf 999906882033008708) (lf 52229017165839)) (node (lf 127007486173379) (lf 9371873833230728282170) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941731) (lf 1022431477910601798) (lf 1941731) (lf 1941731)) (node (lf 3359083) (lf 882808890990297108) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3391869) (lf 6051225692985136201750) (lf 286739)) (node (lf 122606218076303) (lf 9371783745845017919518) (lf 1153043563551637572) (lf 122606218076303)) (node (lf 14027399367) (lf 1144016568390221882) (lf 14027399367) (lf 14027399367)) (node (lf 7315693645) (lf 1044959923018727518) (lf 7315693645) (lf 7315693645))) (node (node (lf 2885902347) (lf 139646432804869) (lf 1153043560464629782) (lf 2885902347)) (node (lf 15637749927) (lf 117653516156972) (lf 15637749927) (lf 15637749927)) (node (lf 7583965257) (lf 1022395190134030348) (lf 7583965257) (lf 7583965257)) (node (lf 2023651) (lf 7674638245168773726220) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 963872583764852794) (lf 936852087324147744) (lf 5570207763)) (node (lf 3557187619) (lf 8855401021365870575662) (lf 3557187619) (lf 3557187619)) (node (lf 14564384921) (lf 1022425977131155478) (lf 14564384921) (lf 14564384921)) (node (lf 3260675) (lf 7305631307199385174030) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1035953267681312868) (lf 1153040263003439142) (lf 1269787)) (node (lf 1040431) (lf 125351037075510) (lf 1040431) (lf 1040431)) (node (lf 108203214782563847118798918) (lf 140752723427366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 6789095454835348815892) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 131950321729543) (lf 7674566193072293806102) (lf 1597587)) (node (lf 11208532131) (lf 9371909846634584522782) (lf 11208532131) (lf 11208532131)) (node (lf 6107521035) (lf 125352647884876) (lf 6107521035) (lf 6107521035)) (node (lf 8523735087) (lf 6051198665889813790732) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731940491) (lf 1026916381478387758) (lf 7674638252865355120666) (lf 9731940491)) (node (lf 11745452171) (lf 125351037190188) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 1022435872064864268) (lf 1728707) (lf 1728707)) (node (lf 8523800631) (lf 7969885229540465754124) (lf 8523800631) (lf 8523800631))) (node (node (lf 1243022085866012676) (lf 1144016568994218042) (lf 1153035864554209312) (lf 1243022085866012676)) (node (lf 11363716797751741415444) (lf 98962086740020) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8523604055) (lf 140752723329050) (lf 8523604055) (lf 8523604055)) (node (lf 3326221) (lf 1153012773601722382) (lf 3326221) (lf 3326221))) (node (node (lf 12684894363) (lf 1144046255204073479) (lf 7674728336952530599984) (lf 12684894363)) (node (lf 1597507) (lf 125351037190198) (lf 1597507) (lf 1597507)) (node (lf 62129454243941) (lf 124807187726392) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457359) (lf 8560009907512451268628) (lf 3457359) (lf 3457359)))) (node (node (node (lf 581639) (lf 86870479028254) (lf 8191102048734865047574) (lf 581639)) (node (lf 8412526037914533249156) (lf 95662612267052) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 52232104501263) (lf 8855473096552094679118) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577312605488510795824) (lf 7674521151578461880332) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113811198828687) (lf 1026919677798285319) (lf 1153049058291286042) (lf 113811198828687)) (node (lf 3154436111) (lf 8855247898978539700270) (lf 3154436111) (lf 3154436111)) (node (lf 52232775720983) (lf 1022425976594284558) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248887001) (lf 7674512145478718750734) (lf 17248887001) (lf 17248887001))) (node (node (lf 84023517546408279781031942) (lf 139646903238732) (lf 8560118002699601379364) (lf 84023517546408279781031942)) (node (lf 3825655831) (lf 1144013269854945332) (lf 3825655831) (lf 3825655831)) (node (lf 139652943691934) (lf 1130522264463933472) (lf 139652943691934) (lf 139652943691934)) (node (lf 3293463) (lf 936852086116188174) (lf 3293463) (lf 3293463))) (node (node (lf 1548437) (lf 6641611579735509680158) (lf 936852088934760504) (lf 1548437)) (node (lf 15369576645) (lf 963872580610654266) (lf 15369576645) (lf 15369576645)) (node (lf 16175145161) (lf 138003608993886) (lf 16175145161) (lf 16175145161)) (node (lf 3473761) (lf 7674638249566820237332) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646727) (lf 113258757996588) (lf 999902481436360726) (lf 1646727)) (node (lf 1035923583082487942) (lf 113254932594732) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 122609439662223) (lf 1144039658134208602) (lf 122609439662223) (lf 122609439662223)) (node (lf 141303419117745) (lf 8560009903114404757516) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5436219409) (lf 125353251864630) (lf 1153012774809681952) (lf 5436219409)) (node (lf 7583703087) (lf 837765194242801710) (lf 7583703087) (lf 7583703087)) (node (lf 135804653068487) (lf 1022431474555158548) (lf 135804653068487) (lf 135804653068487)) (node (lf 1711436586065756268) (lf 8559964868217642598414) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410069) (lf 1035945571099918422) (lf 1153049058962374692) (lf 3825410069)) (node (lf 102816351084699) (lf 9371972909123995729972) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 1130525563267301412) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1153049057485979662) (lf 3457325) (lf 3457325))) (node (node (lf 52228882915351) (lf 86866519310366) (lf 140750777450566) (lf 52228882915351)) (node (lf 8486430125394151096454) (lf 963872583160873018) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958115) (lf 1044959921408114758) (lf 1958115) (lf 1958115)) (node (lf 3285391) (lf 1044938477575929876) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3506557) (lf 7674539171474529533974) (lf 1138821)) (node (lf 999887088878043286) (lf 86869740716062) (lf 8191327255104513048646) (lf 999887088878043286)) (node (lf 14564270277) (lf 1080977167783411788) (lf 14564270277) (lf 14564270277)) (node (lf 7315497005) (lf 140753059471464) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624254603) (lf 810743599364210734) (lf 846764701210902554) (lf 13624254603)) (node (lf 12416589993) (lf 139646433067052) (lf 12416589993) (lf 12416589993)) (node (lf 131955422773448) (lf 1022405085738827788) (lf 131955422773448) (lf 131955422773448)) (node (lf 2056403) (lf 1153018271025725452) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 1026922978548154426) (lf 140750106132512) (lf 12013707411)) (node (lf 12148170915) (lf 95665833852974) (lf 12148170915) (lf 12148170915)) (node (lf 1777817) (lf 1022439171270885398) (lf 1777817) (lf 1777817)) (node (lf 3383707) (lf 8560009904213916385294) (lf 3383707) (lf 3383707))) (node (node (lf 10404368998033136959498) (lf 1144039658134208517) (lf 7305739412282139934768) (lf 10404368998033136959498)) (node (lf 8523309111) (lf 139646433067062) (lf 8523309111) (lf 8523309111)) (node (lf 131407277777063) (lf 124807187660848) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162439) (lf 7674539170375017906196) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106501) (lf 86864371630087) (lf 1153009475603660822) (lf 106501)) (node (lf 12013854883) (lf 8486529181489698734110) (lf 12013854883) (lf 12013854883)) (node (lf 44535388921869) (lf 139646433460300) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194319) (lf 7231790286609372577804) (lf 16175194319) (lf 16175194319))) (node (node (lf 43433863667727) (lf 1080959575597105159) (lf 7674674281662374150170) (lf 43433863667727)) (node (lf 26941055082509) (lf 1080989262411497516) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777875) (lf 140752723214348) (lf 1777875) (lf 1777875)) (node (lf 2089207) (lf 1153035863212032012) (lf 2089207) (lf 2089207))) (node (node (lf 12147925139) (lf 8926216268) (lf 1153043561135718432) (lf 12147925139)) (node (lf 103915996995749) (lf 1144013269854765108) (lf 103915996995749) (lf 103915996995749)) (node (lf 8523603999) (lf 1022413883174158368) (lf 8523603999) (lf 8523603999)) (node (lf 3260687) (lf 7305703364793423233038) (lf 3260687) (lf 3260687))) (node (node (lf 1269909) (lf 783713199668428830) (lf 7674737344151785357360) (lf 1269909)) (node (lf 13624713411) (lf 139646433181750) (lf 13624713411) (lf 13624713411)) (node (lf 13282128667113555558440) (lf 1130517868027969592) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277145) (lf 846766899831537684) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1630343) (lf 1080950779503951879) (lf 7231916392896497319958) (lf 1630343)) (node (lf 56628540153895) (lf 1026916379263352876) (lf 56628540153895) (lf 56628540153895)) (node (lf 100949364644900102929465358) (lf 1035945568885227606) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363537) (lf 6125012663782550487052) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7600842271574581174406) (lf 98964972994612) (lf 846766900636844064) (lf 7600842271574581174406)) (node (lf 131403519221903) (lf 95662612332590) (lf 131403519221903) (lf 131403519221903)) (node (lf 103367511432038939215151126) (lf 1044959917650018318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999036632) (lf 1153002877996924942) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 118208171532435) (lf 113255738097669) (lf 999902482375884836) (lf 118208171532435)) (node (lf 1515577) (lf 927840487606960180) (lf 1515577) (lf 1515577)) (node (lf 6376005665) (lf 1130531060557086752) (lf 6376005665) (lf 6376005665)) (node (lf 3244315) (lf 1153029266276384782) (lf 3244315) (lf 3244315))) (node (node (lf 18144022454295) (lf 7895990176750040891422) (lf 8560172056890246201400) (lf 18144022454295)) (node (lf 98530627489893313900199942) (lf 1080966172667117626) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 1022425980218163268) (lf 893003) (lf 893003)) (node (lf 3424613) (lf 1153018271562596372) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646725) (lf 8926216236) (lf 8191237156723686408214) (lf 1646725)) (node (lf 3288670247) (lf 126450682740780) (lf 3288670247) (lf 3288670247)) (node (lf 8191291231262545068174) (lf 1144046255204073562) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107209818288) (lf 7231862344203410636812) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14026940559) (lf 131948911968263) (lf 7674638256163890004000) (lf 14026940559)) (node (lf 7583703057) (lf 9371783754641110941742) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061571270) (lf 1130525562193559572) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436586065756268) (lf 6493947546356924235790) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5973155865) (lf 1080981567373705302) (lf 7969786164642314584102) (lf 5973155865)) (node (lf 9224218816401005428890) (lf 1144013269855338548) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 107598678076771388835266596) (lf 1022413883576811558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522869) (lf 6124994653782087483412) (lf 3522869) (lf 3522869))) (node (node (lf 2080563215) (lf 1026907583170396190) (lf 140751448539216) (lf 2080563215)) (node (lf 1646665) (lf 1080966172667232314) (lf 1646665) (lf 1646665)) (node (lf 1859787) (lf 1130522267685158992) (lf 1859787) (lf 1859787)) (node (lf 3457393) (lf 7674737328758622568468) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1153006177068728342) (lf 1138823)) (node (lf 1318945) (lf 8412643126002923978782) (lf 8560262142076933308496) (lf 1318945)) (node (lf 15638143177) (lf 1035945568885194828) (lf 15638143177) (lf 15638143177)) (node (lf 7584211047) (lf 6124958620587021942796) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 837765197262700590) (lf 8560009910810986151962) (lf 11476885643)) (node (lf 1400875) (lf 1080977167783411756) (lf 1400875) (lf 1400875)) (node (lf 1080978823360086160) (lf 792710506875322380) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1728691) (lf 7674674273965792755724) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1080966174076698682) (lf 8560172043696106668064) (lf 14161207443)) (node (lf 837768498751226002) (lf 1035923580129165358) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12765696388194831515674) (lf 1022405086678351898) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 7674584203072756809742) (lf 3260681) (lf 3260681))) (node (node (lf 12550660251) (lf 1080990361923141639) (lf 1153022671488221232) (lf 12550660251)) (node (lf 3691372575) (lf 113258019799094) (lf 3691372575) (lf 3691372575)) (node (lf 131407143297191) (lf 936845486160740400) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 6493974571253223391252) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1155205) (lf 86870478733342) (lf 7674584207470803320854) (lf 1155205)) (node (lf 55528894341157) (lf 1035914784036143134) (lf 55528894341157) (lf 55528894341157)) (node (lf 12248998395249496195084) (lf 963883578277150798) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16040911023) (lf 8559955859918876213260) (lf 16040911023) (lf 16040911023))) (node (node (lf 81605370723245044590043142) (lf 1144009971790233646) (lf 140750106083354) (lf 81605370723245044590043142)) (node (lf 11068532857727317475340) (lf 126452159529004) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728661) (lf 1022405085873045518) (lf 1728661) (lf 1728661)) (node (lf 17114783959) (lf 1153049057351761932) (lf 17114783959) (lf 17114783959))) (node (node (lf 1482901) (lf 126452763508812) (lf 7969741127546529169444) (lf 1482901)) (node (lf 103915996881045) (lf 837768495059386420) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364418639) (lf 138001327063072) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 8560081961807954444302) (lf 3227925) (lf 3227925))) (node (node (lf 10805747853) (lf 927828389891768350) (lf 8191291214212866113584) (lf 10805747853)) (node (lf 1613893) (lf 1144039658134208566) (lf 1613893) (lf 1613893)) (node (lf 15638257893) (lf 140754334187576) (lf 15638257893) (lf 15638257893)) (node (lf 3440987) (lf 8560027921910960783380) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598033) (lf 95666437472300) (lf 8560081966206000955414) (lf 598033)) (node (lf 88859811120682653817520134) (lf 98961147199532) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 122609573945543) (lf 8486529212276024311894) (lf 122609573945543) (lf 122609573945543)) (node (lf 132507057856721) (lf 6051252709085342334988) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214731791) (lf 8926101558) (lf 1153011675298037792) (lf 2214731791)) (node (lf 1071953480082866342) (lf 1026916379263418414) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 135804653084887) (lf 1130491477332590612) (lf 135804653084887) (lf 135804653084887)) (node (lf 140753059381432) (lf 6124994650483552600078) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 963857191877664902) (lf 1080977169192976462) (lf 1153029267752779812) (lf 963857191877664902)) (node (lf 3825639465) (lf 8855401024664405458996) (lf 3825639465) (lf 3825639465)) (node (lf 193520355377184) (lf 1022413883442593828) (lf 193520355377184) (lf 193520355377184)) (node (lf 3227941) (lf 7969930266636251168782) (lf 3227941) (lf 3227941))) (node (node (lf 18144022421519) (lf 9371729702649489375262) (lf 8560226100085774745656) (lf 18144022421519)) (node (lf 118211393167559) (lf 927843783860142138) (lf 118211393167559) (lf 118211393167559)) (node (lf 811083) (lf 1130525565414785092) (lf 811083) (lf 811083)) (node (lf 3228009) (lf 7674674278363839266836) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1384601) (lf 126452763508780) (lf 8191246163922941165590) (lf 1384601)) (node (lf 3825541157) (lf 102259682132012) (lf 3825541157) (lf 3825541157)) (node (lf 8781650092016033906830) (lf 1080989263216902244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 1153011673955860492) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 139646903238710) (lf 1153018272367902752) (lf 11879587985)) (node (lf 131953275027624) (lf 7896134300734210031662) (lf 131953275027624) (lf 131953275027624)) (node (lf 9076798002144061472918) (lf 1022405086409916438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304358887647) (lf 8191048001141289992206) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14563877015) (lf 1144031962157006934) (lf 7674674288259443916838) (lf 14563877015)) (node (lf 483383) (lf 102260621656118) (lf 483383) (lf 483383)) (node (lf 130307497435301) (lf 1022425978204897318) (lf 130307497435301) (lf 130307497435301)) (node (lf 3309881) (lf 7231799298206673846292) (lf 3309881) (lf 3309881))) (node (node (lf 88521357615255) (lf 1144001175226859550) (lf 1044957171957956702) (lf 88521357615255)) (node (lf 7047028807) (lf 8855464078357723643962) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 1044959922079203408) (lf 1663147) (lf 1663147)) (node (lf 3391859) (lf 8191291198819703324692) (lf 3391859) (lf 3391859)))))))
set_option maxRecDepth 524288 in
private def p35260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c8e9918dd4a6430df46ea4e19831224ae07f808491fb24ac1cb88fc98031e0c98e85f10ce619c46008043008a38646ba85711bc93006081868d0db20a5c600808524de17c434a868d0b4a015c37586ed26424c9648d8385134d4c8670c8d910b1a37ca98ec68d0be2173c338931b88361b5a986c10101091e0e3c18dd498031a3436b818b0db11e0e600868d0f061b6498685f11b7e4c74990867726364c8e701868d0db217042e785d10db61bac2fd85f10aae385428684c30a924c8c042926700a211e2991c6990bf617c4376806901ea11e41be83f1068a00c412653218cda0eac6d6531f8a52315298ec68d0f062f4e28b86da922f1d7438d4783922e17042e7930d0dda1e0c5e98dad0cda4c6c1be8365067235d413a8d9124de0bec9294bd384ee09f46c88d75067204623c1c9170daa173c986878317a630060e48d5a97a736b40758e0d02ea073c67e80391c1a1a5c264804507a20ed46f981bd009e0ff4698806702161c7e38f812b0fde1d023c1d30d122e19b436a8e0d1c060ba41ab8c010dc22f4c30986f5101e20443c1855907592f4e37586ed17a60e14618531b9c06011401f8de5197210ec49d4917a61a1a342f886730ce21b5c081841b0316245a98cc32106cd245e375829726261bb417e9319070a245a98cc5fd0be249bc042931780a20b9a98ac049006e022406e80b9048a1cd43afc8050ebd4c4e4cc899d01094c36376930d06f94c4607b808498031bac64186ed070a3002987c18b01094c3634a868d0b921b6419c8582a61718e4171530984fa0902983c6eb0c861c0a982c6eb0d7a18ec381524d8abe49343dd530381fe08aa974d2e90e051ec640387b08fd3188c24285e30fd21142980c18b052e040c04247dd8ff21f7297fc3eb0b454bf625285250a314bee37481910a56147297cc1030942020c18352f790221f2a97ac80d0f5320743d4529d8aca4a72979c6ab0c4e1bea978c0f501a54bbe1ea858ea5db1064042475390121d4a945d28b00cd1fa63f488110f551dfe3e3877ea5d7129426b52e98d260dc2973c6210df54b963f685e2a5c718d438052e18c720b7a96fc6bf0e011c46388880ea5bb121432752a98dce10a430992a8a5b70ab430052d98dda0ab432187070d260de296bc0cf08f54b5637682ad0c860dc434987068fa320743dd47bd8442157a38bd24d0f511bde371881b103e1c5c388880d0f7a1bda389c7130fa14b4e08d8160a5a3188435786faa58f185496386faa59f12bc2588032a59b1bb43834303818a0bf217fc30300f60bfa27fc7bb0e2e1fc4327426384c60b9a27cc4ff0d2213e2965c433086200ca2c9c5650b254b262b4863d07d61b042d552c7a5221bd2962c28f0512160a961c5690ada09aa3f3c7170fce178a960c5e3101a20743f347c38e261f0a95fc613257b14f4372849d0dde203438b87bb10361e1224ec53d085618b4372867d0d021bec24e8518a57720443de449d893a1ef295cc2f30c994ade94f8820a56b15ac2b680328a7f1ab429f86fa8f4b1fe43d252b3834a069c01952b18c9a4abe40788110fe54ab625684fca55710a437292a9903e1c443de881b0e2e203437786810a314a9e179864ea52b1bb494a52a5846e09c2951c0cf25430ab41715291a522206a94fc8070fb548de91b85e2a53b0f542c9529b81f60c1294cc5e30f821fe43f646fb8dca1bea94bc51908821eec40e879ea52b067c1bc52938f764a4640e880ca51f09a431f826ca51b0154134863f24b54a2e3f7871ea5130ed41f7411980860a24117824e822f046408b86a0a50f0c541b844df8d261a7c27b44db89b6137c3505285a50a43c414390fca50b0a0c1429108a5074a0c898840922514a0e205840722594a060208183010949fe2ce841324d949f62b4859f0c0149ee117824ca4f349dc88f84012259446688c912707f2447a88cc3ff080a4462233c46707720fb293bc409080a446a93ac467245d000600680010785434686890ed04ea4372868c27b05024342939c277050a43b2936c05524d949c6142828121a549be02a828d010949b6136803107e113be27784e90d4149ae207845f093d49a633484a0a4cf015c2098084a4cb44e4931c649225d49862b486eb0d7a1a8292fc34706cd1d76405875ca4ab015492a525b8512496a92ec1870455496e02a822f04d9496689686d1225d495e02a828d24ab09b400d8084a4a70154145826e8f2f20243cb46f78a36147434085d70ded494620e8084a49f191423f5243a486156a926c81d0f911276388881e892f125c03e849ca497120c2128440a4930f9401952478906157a91ec5630d4e184491e523f862a0d1a51ecabd147a321291ac5670b01321e3a588050e6928f630a8c87147a1c5c40686e50de928f664387bb103628f42948c70947b321c91f8c71147a48d460247858dca18b421586fb0d0a146238ac7150f09491620b86d6a48748cc3e452418d4a1854378523f8d5e2f0291ec23f0aed48ee241855aa4731b943dd87bd0e2e1c44406881f0dde175437d4a3d8dda1b9437d8a3d0bb618bc28e8b1d031e0ab41bc523790221fa291ac397178148ce40e881aa463185437a4c4f827e0d0a51ecbc10d5e0c6c4d086fb07460e8430e862d147a2c7462782ad019e0b9c171828b04d948be1dc83f4a45b14b421283d508a148ae03c807f060d) (ReplayFast.packedGroup 6 0x4dd637193749ff3010c7fc47eb8c321faa961c05525854e5e9548b928e1b1c3400a539581a2026c9c9c09d0c0104a603381290e7a1c6a854d0a921de076479753919ede0764867538fa71e0bbc1798a58a71f2c8c1758ac087770fc42b583bb0d414e363508125270d4e2e2fc82b305621a84259c4b3096a00ca9c4d11723ee15648fe53878bf217dc05192b4a65f45cc8c9835120a9452e88b91d3075646b289dc359265e08fc8a5858d22754e1607b845d26fd116e22d938387720fba9c0c68f0dad4dfe04e80d2a6fb014402a82e0a6f71b9c3748bf8a6f3172436b53778c2208fc15d53758dce1b9463c52ff8d7618dc2b485c125fd4dae9b5937380ae13e29b8c4250906115a922d1e3075644da2c0d2450b014dbe35d850d0db54db63178627163d4dae35d84f909f60eec1f75369895a13229b3c4330196028a9b2c17f02fa1b6a9b1c69326af1b5c36c935583160d9a9a9c4bd0d413eb686d8fad064e441a7fcc06d0046093a769cfff1da6112c7fc52f78c6e173c24986708b23159431586b30b21203e97b880e8b2309642c851518d461834378c6e30de124b62b493528f7724b43dd838b070a236a496c7bb030a206c496837f11fd1eee9a693550f761f649ab838b11851f6635b93068f770c8403980750f760df41b393628eeb1dd43b7c7f90edd1eee9aa8185055a1eec3498371037a0de23ddd355008a1fac98387bb13320e2c47747bba6aa4c1c039832100ea0d9c3dd91510db2183437186a50de220543fc87d90ac616b42ba823f071621928a8c073064201d41b39150a6c701040219361a2b63fc419391d2a2a3010c47f889106b208fc8a8535f844235629aecce51ac60c9c6d7535b8c6e19ca9abc04100864d2c46c5355a6ae4d529acc75303294d5e1c7838b11314d560c2881b11fe0e1c45f46f38dc61bca9a9c5c10d7224da9a8c5c1269f18cc3395349894a14ec28d47af8ff21eba9a0c38511394cf629d86faa65f08fc9a449a3847e4cba4cac31f0d411eee02287eb132a268c44587bb0b5a06149a088fb2692235c99e837f124d4d36020804326970c541bd8346a69318442b186a706160d642ba934586561f643fc8774a6831eec02287eb132a268c445823f11ae23ec31c8041008606149a283450d264d029a2c8fb0d964d061c5870313654cf6156837b250d4cbe35385630c220bac150857505761f5e3eb88070ed9268e45d818513454c8e2fa8676a6431a7c26449a3871e268c35b89b2a63b08fc6b14d9184ea36326c0d33d00cd3006169837893470e3c3f689b2926f18cc2d247bb830a1eec4d9881b8d6e1fb631a87028f771fb44b286370ce212043dd86910d521ae435d89a312f2189c29786fb103620743e488718082011426485030ab51eee3f689650c6e19c424086d70a1a25e44388503129226143728429094a14643dd881d0f92156a438c52913091fb622387ed0c7219c4038807709311fb61c788ba8fd7159c3f547db8fb6201c3d647eb8b9216023c1c07100ea0bf22f1c221226d06160c285e3007e011437587831b02253a3c1c03f008a1bb46c086e1870a24122f1c783030a300498e866d0b8216b42b186eb0dc21a5c34686ed126e183c43889851366249c4d1888b08520a8c35586270bc61fac3f688070ff21f6c3e0858f07a610a4038849925fa4bec4bc885b0a8621fe28684f690e3010402286eb0dc21a5c35184c90a1a3644448887710fe21c421485290d5648e497e4d91807e010c49f4d758ff21f6249fcdad1aea0adc65c4937929e24fc4a48869126e1aac3138529258d36067018de5087632e238ec8050e3a019a0c2c68d263a30042e885f11b0219dc3c1932f1b224d042d6856f0dc21a646ad93450daa4c8c04281850dde4c8248bc067122e0902377c6a30c1a158c1a2823b0dde15d29a3c7d7100e204a990c6ed26414c8e03c9322a68b380c34693411ab61564706534382fa02129a0ce1912561b6a3d9c7b30e8f20243a34df38fba1f026dfc6eb268524ae0c3892a9b2317c430685fb00a2015c23c8d910daa36fc6f993408fff20443ff868a9be7380c6f9844b19b54d0634b805300ae1a3427e89551c1a13446f94dbf80a634726c8c5fb00a217c402b847900a61bac9a08d1d1b220d446df4d9180aa36429a0c8eb11c64af44804d818f064cbc60085d10b5a4c743368d8126824d1434686db0d4618342b186e10d2e4a0426483bf0ae61bbe3eb880710261bba38fc71f00cd4d167068dad0d2e1a342fe85f100a6014402a80571a3a336c6c882e11be613f416484d111511cf6405873ca6834c743c18c01265e360433685ad01b603f408080f726814d0e2a493371bd94d06351860d0ac61b846d68e0d1ab632e466d8175006e022402486ef102a1fe43ec85750ae609f415b8403267f019c055933d8e4e1c6a6c0c66d0daa36040808dbf267e36b26c0c6d50cda174499e4cc580aa01440298cc51a0e36046c584d3089e255299ecdbf1b5a4cf40428189267f0eac6ad533d8be201442fe805505c2014c6df8dad1a3a336c6c883510592226a99dc10902914cde375933726731494293852918814cde375933598724cce62e852d189130e6297853318714cc60bf8158a65f1bac3769327265b303c995c37f17954ca63538801900e2004345473190121cc2993c38507162e1a393c80b0e4d)) (q (ReplayFast.packedGroup 6 0x18b424193ef26e14fce39e8718a7e3191430053ef83ca157a9f6c3150d414ee6407855c947b148c9dc854d0a9e2ecc5c98bc70a1a1aec2568bc92552184c9798a3d07d618f42d184fd178216b45dd86a3273a20546ba8573077e13249e5c13b27954f6e35186f0a7734ee45e340d9813603629dcd3db0a824ee45d453eb85624fa615992cea7732ecc5c993b927414f6e4fd82210a462e7453c87e1102e1c4c2af848317252f0635c93da832327ec5e0819127d20e445e453e98d7a18ec38053e78c2a1bc291cd2390a32175c2ed939f8de24a4437d44e98b7e1b620c8cbc109d22ecc982854d095a2f0436083eb13f64e7c286936f0dda13f45c2817d0322056408d8d30a7cb48cc28c85db0df54f8e2d686d6a73f1ae42b483eb095a4dbc286939ea7c316b41e985a2a7b716fc2d185a90bca18fc96293db04d14f7e119824aa7bb186c30053db845e160a9ecc3b507d94f5e9ce848326134c2440b53d38c761af4208841f0b4513a65ce854f09d2152a9e2c4ad0d414bee147826889d32ecc21593c5178e2f044fd93d309d21af437585690dae1b6c35085ad0b8e16fc5dd860d0d461bc440a880d1aea1f442b992fb077e2e14264831527ab060c1b353d3978218ec35e86eb0a4615a42d185bf1776183435186f1101a1f4428c84a3273e4dba9e2cbc10c761af426e85a30daa4dba9cfc6a109fa04749e3539b8f0e0f229cbd2bb0a312f065d993c513f64e6c9cf8bc1198a2f249cb92f2a78b27ec9cd939f27894f461e1878100cd4f3e20884130dad16062e58580a79b026406853cb822605629e4c11b278f05f40ac5397a72e2f1a9e2cb93173a125c2419222a7770a6c2e9539fa7762f242918bc125e62f1c40f8711273d4f0e35b93c18c821c0a9ddd3bb13f54efe1bd8376a77b17d41ba53bb8fb20e3457153b98f86205c9cf53b7a4564ed614b8366a7671c6c3b4825aa0fb07dc83e53b185c60b94155826c89ab13549d7c7b10f7d4eb613d871ca7570ab41b853a981320362922d245239504f609e8342a74f04240a587470e1d4bc604c92f0a74b026406953a38a061b7a9d0c4290fc94e5e9cd9396a73f1f8453c539d8c261bc2402c48310094e6e29185370a6214d45e48ba925be2e729ccc61325fa4e5694986f0a6931ebc3e052df8c824b7a99dc1d90abd4c26389855aa5fb1294977c4290a314ba678c81e11de14b96110855ca58f0a4412952ab8532174a94bc42b0a3148c608d8158a45b10a428e4cc58d6e300632087008f5b1eb43d884d488ef17cc23b492b876a0fc2377c6e30ddd1fa621287e8903b1b9c94b48118dc64b1a405c051272916062b3858090131ac497748078dd64ba23c2c607255514f629e8784900b18a4916480380ae33123fec6ed18011fe6025933a8fef0a5c49547ef8dca4d223f2c6e725f91f8e01d93088fc31b8c91842638556098a3efc0fb060d15ce2b185728b1f15942c742438076090a122c03b0489090601d8240878b00f41e243c3807a0f0a1e3c03d078d02ae01b80aa815b00dc056414b8096052a0a4c04b0291053e025814e829b012c0a641478096051a096c039025902e602480b8817b012405e40bb809202ea060c049018102fe02480be84bb013412e425f809a097a12dc04d04b504c601c8130879300f41e44261809a0982097c039025d04ae01c812a87b3013c1ec43db809e0f6a1ebc04f07ad0f7602783dc8f4320443d047d590221f52390c81d0e411de640e8778802b1fbc00a47918fde1e423b0c7ef0ec11cae3f7872a8fa71fbc3f047378fde1cda3cdc7ef0f351e3e40287de8f0f20143c74767900a1d9a3a5c8050e951cfe402873e8eef1e1c3bb47718f0e1dc23d3c7d30f4d1f1e3fc92e48f2b1fe43fb43b3900e0eca3b9c8070ee51e063c087948f731e043f2479d8f021ee23c6c7810f391e263e387e28ed31f1c3b447638f8e1d8a3b2c80b0f191d5640587548e1b2024386472390121d92345c8030d151c863fe868a87671e241d940678e46019a38dc72100cd1c6638d80668e1f1c6403340158e1e005237ac6e30de91476373851c8a431b9c29045198dce146228dc6e70a35147e373851e8aeb158c2ba45778ac615da9c1c0572705116e02b845aa6ff01449bf533180a64cc240dc6eb10351fb637587eca5e3014497849378ad224da971c6eb25c54b7e37592dea54b0154952528d85124a32947c055251d4b162b392c4a513015c94452a38c8a4a8a969c05325a514fe316853ea50f1bb4943527580ae49d2233c05708cd49ee144927aa4ff0a3c93f426980aa09a2135c05504d509b602a826c84e3015413843f180ae0fc21fac05707e90fbe02b83ee87db015c1f643f380ae0fca917c057245d1c1637587048e071bac38147018dd61c02383c6eb0e0d09be02a826e849b010c12643798dda0de21dec56b0779035602880d481b3014406c45ab8ad216aa0adc05302b50576029815c82c3014c0b0415f80a6057a06bc05101ad034602880d081a7014406940b1807e02c20acc05302b1160e2b385828b0f159c2c345a98ad216a22d3c5690b4d16962b485a48b4715a42d1424b8086092a129c04304a5093e021824e84a3010c12843d1808a0f421b8c6ed06e10dce376837286eb1bb41ba43778dda0dda920c6e3248116162b385848b13159c2c4538580a24e129bdc6e326f5) (ReplayFast.packedGroup 6 0x1e2438d55618ad215ac26e83f09c17382c70085591ab1557e20a83d099f335c467c83271b75557620a9556aab736ec1d58da8aab335842b88db0aaaf03f4250555581fa12629e7c68f279d554e149824eaaa335646de83ab1b55553e6f58e0509a2345aaa6c29b06cd552e040807f0ba5552620e866d0206127aaa3c52f17d149b6025926d1de155162f285ed05c553de284879b0f6d49b666d8cd9009e01347ae8f2f24da16742d086d70db21394a7b53a3846e0c7a936c04d1e5e013c7ae8cdb19b24e8c136802d046e13b4936815ca92f05fca4b53a3809e3d74041807f27463dac27283f1005e05729d1c04d1e5e0a3414793a2aa8712b4258815caa831e443db44f582ba00bca7985a107e113b627684f50d4149b6040807f24d954fe146826caa7b08bc125553b859e45ca2d4c28b053216a21b8c31b05620dc2a9cc5ab25f6168aa9bc589052a48d2753cea722ae0adc8d455358d8e1a82a99c0f3279954c6333865b0c0154be0298051043916e62dc87890e85546e1498252a6a324b49a8952f0516546aa97c6330b8219c2a96c5690d824f12345c6ad094a48e233dc23f0d1519e633d85e50cf120262b28808a5271bc49499296aa5719042a392cca677121c21586230c0e1bc440a880d102e1ebc3e8871308ae4cec28e5529a1ee0e9488255278a620884a92c1452065548e1f586c109ed4cf6356933caa4316b4325551f8b5e187c95c551d85220bf2972c52b25c9546e08182fc85770bcc15d52b98c164ae2345d47306161a2aa8cc29504a5545e20c83d0aa2b16fc36e5421a8424a5a3d3c7a70ff5544e31086092a231234325550f845e09a29f4c69f29d64fa41bb550d8afa13223eac7d50fe5542e20e849eaa130624a83c10104551e1631085290f0a1beaa82c31902660d0aa81c6910db9540624b84a101ee11faa7fc11d023e53f636486a0a9f700b4013815328b553a6031806506c253a409654f9859e096aa7bc17d0d9a53d60ae94f3823e047435054f187ae1ce63c68738a9df537c38754ed821204b2a04d4090ba553ae18d82b106ed53a63bf8742a9cf0fe41d8812b298e0f0aa72c0e5006e05b409887410e564a2c00180aca9c70d4c2c6825ea9c3163412e83dd0f1a1daaa6fc7470e46051c12d81d505820342271c59909c60fc2a6ec0e5006e012c084871e8ea3061c07992ec88fb1e343a8447788ee11f2a6dc04f009641faa6cc63b0e0d535e1c78381070e2e22a53c559244d1d6ea53875a8e5f0f0c3c0872ea9ab1adc36b54d382061282a1dc07f287553460a3800f04b5533e14c86d8a8ff149ca3f54cd85e602aaa65c487091a2be2a64c41307e5531e3c0874495ff2bfc292852d16012bfe586852715fd53163238496a987020c03d849ea637107498d54c182364cc2a5fd0ff297b07248d654bb8c8e0bfaa5cc3ff0e3952de0418304a96b181c35286f0a96709fc01d804b02d24a2aa58c171021213440a554af80b601741b054ad8d721a8225cc4b90d4152ae0b2810903f204aca4f80baa9530b9c18054a78e460972a52c0f128dd528e04380bca94304aca4fc73f0e6952762be83d0a93704843504763821204aa396c06300be019412087630e861cb4a4cc12d001202aaa4ac06300be002c0079494a92f13940ae54958156524ea1e812aa923042c095548f88be13c41f6548d8ff2522e3a494898e7a04aaa3ec08928f9521e3938732a90b04b4a288148a90701e424c5481811202f2a3ec0bb28fa1ccaa3fc111032e05243a58756a8fb1c9c056547b811602ac0cb87530e4951e604980f101a54926259945b09ee055c92454778522093aa27d2cb289d51d6149824ca8e70c2c1ac832aa8e3077c0b3946502221cd43a58148a5db01149764ceb807200f46754d07809a012c683546f812602c28fcd1f923e2155c888546da59e1322a35cdcf0aa6371aa34c111028d519e07080df21ed519604680baa8c703b40718f06a363101c20091b09f7300e401e803b1f7151862038dfea8bf37a46c3858d1c11517638d87890b75516e25984fa92571034495531fa63e3182a2cc26d05c1515e0bd815ea8ab03cc06b5453825a514639e8748a89f18f4300544d8ee60cb2a25c483184151261938e62a88f1f845585445855a507aa21c281251551061b983750d2617d4381543f815650f63958740a87701e41825439855a0de2a1bd28b286d1ece3d98508a86f1edc28454358c261bd2a19c11b02b550561569415275550c635b8702a85f2f8c2418bd6a8370754a0d542d8a064f8aa15c63d0d820fac2d15429847e1a9c2ba5427847e0caaa03c613280d2ade3068615156d50963218706a847184ca10c7c3102e1bd2a0fc37b250d50765a5848316a9500e1bd9402a8370e240c854198d024e72a0bc63b0b5550560de8378a8270db43505411a59618022efc5df0a31503e1bc940d837a0dc2a05c6b70e09502635c85aaa80f185454954058aca1acc4005403862a0dcaa00c13f0991135e26b93a0a75f0acc1ba44d7a75e135a9ffc16125a604741b947218e4220329fec71d0e694bae0a286b525d54fee0bf815e873f0e7c1ca8af28d171ddc34553f9851a09ba403c643055a201a9fac181099127ee03c84a0832306444fd870a947b0c541a149fb93f628f435b93f4a77b4ef438353f782f605629fac38d0e0e190c57153ef8a6e))) (q (q (ReplayFast.packedGroup 6 0x95ea8691ab0502450c0168273049609cc016950d235609ec8b9826d0502450c0108019004e4b3c03081071b2e36641908319026e57fca9692611f92168409691a30e76095c2a8c4f5234d095e3a3963520aa0194030810704ae572422381d50a6a15448d4550d804200640168027259e09cc6cb8d99026a3f24b2491a32c8645cc13a91432a1a1b2caff550d8daa54341275649ac6a415436a91a709a21b548d3806500c2591e08387b58a1252243da564589a214222cdc59b04d9590e2ce826cac83104c1f8563f88de034ab1ec12b1f9158ee3a48765078d58e6190812cac6b09ccb1c919302fa58d41b3563984e600b46cb8d9904f20a1c8b991ab2c7a09b2b1ad635023e365c6cc963b22e609d4b1c9142ac7758ec8d596351b2e3664b1ec59b29e558eeb1a811f1b2e366414082872286464cb1cc6b92bfd58d6139802d2c6a46ac13d9632ac6b365c6cc963529e558de0698f32ac6b044c08e86cb0685095e13987470f2e041c01684d102960f742c582572c6709b48b9563183be076482a811b215958be0c480f3041208aab16c1ad215958ae074843b0159589e0ff8158ac47022c056561d8d7e1504ae8561587f60f5ab08c29b010913d627a81892c2242b4b0a90552c3a588c0f596271e6558a60c4962781e608aab11d61d09ea588c06d810101e603e48d28f331d12589ca3e8447089a152c8d456278876589626091a0ac47587427a9621831208aab0fc77f0e9d563e0b2948b2b1d587627a81d52c2242b4b0a90550222070c0e38fc91d120594045812b0e761d1c3a9958f2c370dfc0ca561589ea5854b0cc1c71d11585e1468366ac2b13d40c48d971b3213048d0961503aa08a4103820523523cccb0b91a5083657f4250815d0c6e00bca79961329fe57d433985eb08fd585e06e843b089a51f2b0ac18902bd58460d884f4a86707fca195607840608aaaecc08901ba02eaa73c18902020754115546f8b92186433944f589ea130c7e444f5a1e613d4aec91a903aa581c26091a10a96076c85695e728de41548d281df08ca3ccaa37c1bb2bce3a2482a843b03be0424a738f3308de468a27ad0f32c0e130c2608fc9234251bcb0891a5080213d436991ac89eb464cb0a914b09ea585c38f82870d9e46aab0bc1070212057482a44f59b2e3664027804d0096468c8b99055082213d2b0ac17f031641548c9804b02121c7c095873b0e8e0d74ac75611a1e651bc2618fc90982468425b96072c2a584482a804b021204ac39d87472b1e04ac39e80391b2e3664b0b86d50da646ac202871f04e60a048a186cd0d4257fc9b15617a326452c1ae86cf0e3210148d55615a1e651bc26091a109863f2425b96071b2e3664017810702561cec39887472c2a46a4afb91a3009e0fe438f96172b1e4154a7996130d9a452ab0bc2731b2e36641ae919303160d9c18c86cd0d415856017841b1b2e36648d6961320aa1fe429684d323460fb42308f332bba02ec856808903763a22b09c6c529e551be06d80e501be3a24a378f32ac2305fc0ae560782c6581a40dc7091035583e36a86cf2295583620883ecac17111c23091a30762134c1eb5609852a499aaecc1d503ba078caec560782da059c7e4905502260572aecd0552bb242b2b02c73f0261562e06f873503b2562ca3254b9809e52e2b01c01900420212b00c017003e0212affc3330d41579e10695e6abfb106cafdc101093157e61db83d0abef106c22f84dd07d957d635d86b907e149a620e9268abe70ccc12755f183c655c2af7c3b512560fb4af6c63d0b4957ae0b69490abd3025404b8600abcf1384aec55e5889a079c05d55e3859e02e2af0c2892a79577e22580baabbb07aca32471f80721c7aaedc03902e2101c38f55d982fe50caaebc4ad0a01575601f80f90109574e20d84a0aba3190438355cf8a82509296fc54125bd11a623484710c010b5e16982d70c01573639d812aab970834a1955c989a20522ae3c0fd012e02c2ae2c10b2b870c9c09655c1882616749c155bf809a0ffc2c6871b0ed2097aadec03b02d6012c2059442a6ff11ac9bf55bb87e60fd403e802b01a956e623783ecab6f09d41168244ab6b11bc9d255b3895a143426455b182ca04240f7948cab5f026c16980d4ab5b103423793d8a4a3040c92855ab85aa09ac01480d4ab5300f4201928aab4f023405c4e99874e3a62ad2cd97075636baad1c099256934ae69585591a5152a602880692951568606f8cd2ab3f19246a4559d82e23532acdc1652b1f04240a34dd98f2a1f026c8cdd91bc210046ff4d71ab1e36446b84241801e0902679c17502da33caaccc7410255565e0729595811602aaa3bc5670ada51daac9c20905cd56466e285591b91563e140827b1ab9563601e803b1ac9376620484051bb1245e1168916ab17111caaa5587ab0e1c62ac4c0e501da32b2a4cc71d0e321ca439e9498ab0f1cf409855858e8204b2ac1c33d2aa556066ff85591c1155fe04980d49aef35dc6d482771b1935de142827b1aed55862089560aafb55f46fa85551bf555f62ac85571c0955ee679855919dd55e63a68148a77719b49dd557781ba4a2aaa9c5670ada554aabac46107dd55ce2b88d40aae3059c0a4556f809e012c687556d82fa1a3c34d85690ad613f427d845f07dd55ae062847aaad31194a3c55678a4a5596252851aaac7) (ReplayFast.packedGroup 6 0x95c083804b0e3d365626e8d94a6ab43cc2378d958aae46a2287c4a7234610441d980270042006401795f70a1e03dc230808501a605fc0cd82168a1f3f241d990f3094e468c2088395016a46ac01080191e66365404290f31e66037cb1880491f92104428790ad21e6037c0248fc90072095c0e984c12b164684202871c8a1f062c0bf90550822095c083802f1b2e3664090850f0e3e563c1f88405265e46842d084b89b2b36646cb8d9520aa03f4744808901be00bcafb91a90822041ca55844707da132ca4595f09b2b1044017872f823e0474a4e44a7872a02d48d58fc904ae041c02783ff0e5e469420d84a720aa05fca869602894f3f241d990f30e5e469420d8395020e008400c802d0f46129c06d964b010a051c0c5874923261cf40968321064e092c8a144a7876643cc39791a50f463f2405a91ab07fe013c1ca803904ae129a3d1c1d5004e078cb1891a91e66119407b80d28e5f02d48d583ff009e0ecc87983951f92095c08380ed0e3d13beb0991ac894f1c3c3a38107028e013c12b80b523560ffc1ca8fc900724a2c3a08107025a0c841ac935523250ece1ca80b523563f241d991a5094e415402596590812095c083871e89db022cb1544a7805e365c6cc811f023a129c8d184112939129e05a91ab076646942048189072a3f2412b81070042006402784a72342105ca868084894f013c08d90ad081200e412b81c71d12109e04580e91b0258aa1cacfc902ca05c40b79055234e0e548c943b3883659321cacd971b320ae636694f2833310ec397962a816b3f2401080b5033205b40b890f32962469a0ccc0b5004206648d394b12c1d066615c91a1083202d4b278fc904ae041c01781992bb64694aae85c907a106660cc80b485733f24083812b0e8202d4b2782572b52066611281c721e502d67e48d971b3202d40b281712caa415205ace891f92041c0108019005e04ac05a80db00be039407480dd21e64694799841d2c9a02148d3817b0572468c230952d03310ae682a8745049f1e74b224199804e008400c802f08c20fb4069820929f502d674481071f9204ac3a0872b0e761d4c3a3964f016a450c01c8257004e008400c802d005e36546cb8d990e3e0fdc12796372bb6100c1fe91a523464b3c27694f30d42415409090ad2c86022c8b980ab045a0ae400a8427087a1e8c1d984a7095205240a58395033113b66cb8d990d2616641f883ef09da13bc223846120aa46a47998089295558de7e4964f020e095c38f812b0e761d1c8d3962507ee00bc6cb8d9907f210048d191a509c65934a7990f320aa1b54b1b565787ee15bc1e0963b87a24682127d64f020e04ac3a0872b1b2e3664056800d011602248568f330236048c09090550d42093ca7e91a6849f041c12b871f07ee04ac01c802f2bb6093c8d291a308c254b62cc83eea963107ca96424f87fa52c205acfc9016a4154b2b964f2c7643cc0bd824f04ae041c01080190e3e036c042841d234a59660749618acaf365c6cc81712cab53fc8d3564f805a593ab29c04f0e3d58ee7e4816d049e095c0838027005a58ecb27871f01ca59460588e88ac9f013c02691a32c8645cab1fcf332c7e46a2b1dcfc9049e58ec8d2964f0ab2469ab27c0b520aa365c6cc94feac77036c0b68257020e03dca85cf3300921c7a127c0b520aa047408f802f1b2e36641fb950b2346093c8d08403234e527627294ad07e102d67e48d971b3202d48d1824f234252740b28403234e0064083802f08024694afb91a908265934879964f24ce522cb1d564f83c610048d2805f02ca03dc07e8f331d120224a4487330e9202ec29695f0ac9b06240809602ac770624879818b2c6f104c0a08107005e58dc8d484dd07e256e42ce8f33265e58c40a356378282078caf88147099649fc997549d805a5274125550d81b61c7aa4ecfc9016a468c0b2804b0072095c013801906420c64a7683430e824a2c06d92670162061c74480e521e551b60138021003200b4a36424f804e008400c802d0afa4b3c12783190686166e36586a0816b3f24017950b0b36469c05a91a10ecb1064a4e40b589a20594025803904ae041c013802d076252c4a768321049e15bc1e3878b0eca1e5c3a380b50e3152c6268804b04ae041c013873b0e821e5c3a3928b016b0f5cae480db088e02d40ea96368b37542c2cd8fc9005a107ca5891a12c9658eca86824eac97008400c80db010a062cb24c34f232558ee2b783b102ca012c01c82572c73019c3c083c6aa170ff41fc91a7296246822cdcfc902ca012c01c82570b36469c20f94b123420ec4a8584d3235258ec03387812c7215bc1e35639805a58e4127563b8042006406d8085031243cc07280ed01be3a248d28f3308ca5552a85c3b1083e012c12b8107004200640a5874d0f364a2c1eb80db088e02140c490f301da4694a858669235958e67e4859b2a1a469ab1ac47d07b5543618c8027004200640168d971b324b3ca7e54b1805a15f412783190daa0d0a2cdc165020e00b4a5887490e7a166c8d0857d2c72093a2cdd4b10e921cf40b2963529da15bc190824e84af095c8c98287235609e48b98273005a365c6cc950d0b36045a643cc87028d58d61d8963b296154b60c495d4aa1b095ca868319068554360168257232609fc8a1827922e609cc127826d04ae464c14385bf2355)) (q (ReplayFast.packedGroup 6 0x154692b8f33003201ec01384f501a6111c8d5858d0aa20f72a3fd2571e66009c00c807b09ea034416080d3088e095c149829b228646ac11694e089eb02d482a821102ae08148d490f309ea15548d35257816a4154a3f948901be43cc10391a9089e495aa44c1d5016a415408d90ad011a013c08b81131f9200e412b871d0e6a578aa3fd257088e02d482a811b215a013c08b81131f9200e400c825728e243ccb1880df0e3a1cd4a3f547180324d5603f807b0455495e0278117016a41540898fc90072046c856801904ae15441ee858d23560a5414d914323261e8c94587412b891e8e00c807b004e0374b284551816a415408b81131f92041c15cd4890f31045e05a905502263f246cb8d9902e205bc8d382b9232502d66cb8d99016a05940b4816b1f92464c08b91a68a1f0d84b0f81468243558c2db40b5816a132c090855082a30fb4af683f08247048ca4d4121816a132c00c8083005e134426791a323520fb423683f12b723ccc0a890ad0a1e0484146829b2bea1692287d631036243ca0a7c089029d048605a84cf235213448d1802f0032020c26583ed08be469420382570096143c0a890ad022a3f2401c928b0e9a048409183f10282041c6cb8d99028e4cbc2d086a082a302d426791a909a2468c01780190106132c1f6845f234a101cadc8f33088e143c025814104ae041c0f594650e6a1d2c38e81470076450c1498289265d02d605a919302d20544879801900fe01ec083822b03aa05243a4873d038658f20a7c0dd015902d600c828d22e60a4c8a1822d053646ac05a808304ae00bc1a9814f0e9e1da412f94e329f2162c8d195751e65053e083814b029e05940f68fc9022a42b205ad1a5016a05940b4816b1f92464c8d38d991b2e045a05ac0b5026a3f2226ec3b12c2902d60a890f3003201ec0418257020e00bc05a84dd01d2038c7448f3328f255fc0ea820104120b040a490ad23521d3c3a4874d0ed21cf43cd925722e60d4c130825b0b16004c1f791a30892585226ec04b0f461d243a6873d0072095c26e928a8f4702d40a890f3003201ec01387f903aa034c79981eb036242b226ec019020e10249aa40b58072012c00c8257020e13743d180b525161d24204873d26ab46ac14a829b2286570c8c947a382a243cc0748e892c5a07b43d1525780320a3414491932b8a450a3d1c107291913760839598816b041c0a587f9088e00e405a90ad024604843d140b58096006403d8257004e02d48d183fb26aa13723d1c12702a243cc0a081b1024913760a083dd0b1613748b9932f0b1a0a6c8d544dd80fe01ec04192572c9105460258257005e059c26e90ad0246048408a8fc900721e8c8d280ed02a24a2c3a681e10ff11e8e26e90ad022a3f240b381070f46522cab844dd820e075cab887490e9a1cf43cd84dd1e6651c48d295f700be583cb0595cd2341583e00c807b01061262b05c4652c1646a2afbd471234a012c0b3810703ae55c43a684dd1e661d2439e80190106095c01795cd234200f494583f9080a468c8d5846107de170ca6155cd898e57ac7e454718096059c08381d72ae21d3412b80ed0ab2469cb1293fd807a100494544dd81be51c4223810703ae55c43a68737003201ec041802f09c646a4a3f91a307da13748d3855927f951fe03d8083072a4ff624c91a49b2b0ec41fc83c289c7023406f816703ae51fca384019826a00621d9c41101090e5604695de82a30fdc20483fb235605448d14153811600dc076816703ae012c38787470ea6586c0a341519b2e366420391a709c61a8208bc6cd022d02d60ea81ef03d658fa00cc257020e008400c8fc9016a46ac1ca83b3234e102c9fe815302a205ec6ca91a5020202142079653234553ee0f895de9b2b4ff40a8817b02a602d48d583b3234e102c1ca8fc904ae041c01080190e3e04ac027804900061d048d18f330e5603cc042840d234258acb0c41518766469c87981510ab246920a8d3fd0236074c7e493fd02a602d48d583b3234e102c1ca8257020e009c010801901fa1c7c027804923463ccc2078461010a054406944a781da037c07291a51e6654b4744415382a6468c06d93fd016a46ac1d991a708160e547e4810700420064253808502f643cc07680df01ca1ed48d28f331d121334a9691a8894f129c0408153234602d48d583b3234e102c1ca8fc9020e00b420a91a1076257343cb94fb1b2a0f6aa7dc0271f920e541d991a7016a46ac20593fd023642b40a991a3076253ec74480db099a46a4a968f3301be562e8799569840e08aaa96c2112ad153ee06d80e501ba52448798f330e7608140698797088e11941eb84cd2351129e8d280ed01d25864879415381b64ff401394fb02a6055cb01840f07be469406984a6a9f70ecc8d3802f29f643cc2ac80df234a3ccc207846107d953ee01793fd296246a406d83b3234e05ecb01840f0aa64692a58c4f10a1d4ff605a91ab0766469c20583951f92095c083802f20aa012c38f93fd0996133c26891a92346143e287840f234a03b407480e321e63a24799949d88de0824a3c53fd88161ed29aac78d00cd36562c5858d2c65143e1f6845f2b724694253c0e31e650ece05a91ab0a1e469420483b321e603b425391a308220e547e4803904ae00bc6ca83ed088e527482a811b215a4d5479980492c624ff4a32549d81da) (q (ReplayFast.packedGroup 6 0x5ab637996ab8eee2062b54c19f28055a9e3868724878b15c41e256a5976e0e1c58c53bf862a4efab51c6b30b1d5a8634986dcad3f10943e3569d8c621f1ab4dc35906595a6602a80570b555a5e041826aad2b272417589daad272ac41758b14ad230c54a1c568f845e09aab46d453028d5a062b29680932b00bc0188994ad1712146cc56898fba2022b43c6290fcd5a161d59114ad071dbc15e56818d622002b3fc63b0d7a1692b3ec6090c0a30bab3cd679141a0e044ee567b824606a2b3cc383071a2bd2b3bc07f00f20bf2b3ac0fb016159ce30b87c6ace30a5c17e566f9e1a07e4815566d876e10d2b35c2ef15c94b7631192dcacd30ab41ba56678d7613ea09ed3c7027a0562b2cc5bf164b1ae42d24ac3964a5964561412188120482b32cbcb070e2c9ab31c05707d200cab30c28d04d5547e14895368fab18142d7951f0faa50a29d2c2df05ba19149d2565f85320c1a592c2f305d62c92b2ec05300a2086ab2dc103060d59661778a5aacaf4b141365655833e0dd2b29d653070e0e244ee565393fa0e3457256518c160af2b27c3a71f3d54de07a8306a72f1624a9b824aa5af191496b533da67a129429d9397103d59363f387f0ac9705f40ad5647855a4a1ab22c11302b515d630686a30ae91cbe312872eac8753ac126563f85d60a849bb47718ee22062a27c569289d49262a192488f6b05c43da450f82d2143aadfc27b2b7d52a603694a8a95b15a4a5654218a4e5082a70c3ff29c14e2e376938a8777015c1dd47e98c121fa240ec429103955061fe9540990f181c643472f8c0e1cba172c1eb05c953ee07194fa82a704440a955478a52551aa6ec16729b94cee29a933aac6718ecb19556382de558a986c053261957160b795c4872b038c1ca55df81c6577aaf2c0e32bc957be20695eeab9305acae455ab81ea56aab16c16d025551f606e947c8ea30a6c3a856258d7a58b2a36c0fb2c4904de09b946cabe70a4caf955cf8d7e573aadac20f2b6920263148808a91f103ca47548181ba5202b1ec2910499519e0719466a8c703bca3154078c0e501a55bc607156d1fe60b287f8ac770a5c3ef550f8512543a936c04924d955fe078957ea9b31af4a6c53d9881a4f6222dc40f08b506162f48184a51b08bc9465289881a4a2293dc04324f558de32280cf05cd58ce35e9538a9370c64a4d52e38d6e4b8ab18c229044e0212b16c54529b14c3e14b930eac4b0a44183561f8522092aaa0c16b076213441e395410a115866207845f07e5583e041808104d200b6016815cac17012c0b5871cabef48d4126424384f615c41168242ab5f03d406a95af272557b635c85a2ab9b003405e55c3855e0b6c9c955b981ee119410793a4ab3318dc33a958f8bd611eaac5c64508f155d601e87870e3a001c1e1549581ea4f32396d4950e59558e1938130aa170764ad354e381fa02c2928c29924a152c6050809f0c0152be08084a0a9370c5c019548d80620932a44c103093151fe232947181ee12629f6c613085210f2986c17b26191fb635f87eca5c71c2497152578dda4fb290ec31706324b2a90bc1a303424ad27b3c2d701ea202a6ccc4250879321e17993e70f474abc327472f85de19322ccc6910db513d620783ee85cb57740888c8685bb0b942fa82dc89df159430f87e6894f4ad41da86a1063600ca12bc0f32749047e7b3921d0896485a08bc1092b1d03060b28762816b13c40ad40199b2e366405a9055003213bc8d3401980320ff427a91a28033047c08b80b520aa044c7e4801900fe01ec12b81070182468c02784cd23521c7c253958a8183045c05a905502263f2412b81070182542c01780190106047c26583ed08c256e48d285532351030600c811f099602d482a807f0182469407680e321e63ccc102815e818300bc00c8083023e132c1f680b520aa0fc42c5811702263f2408e8257020e00b42308f330b3246ac060829302561d041a187d304a215bc2db40c1823e00bc05a9055296246a42cc811b215a07cc04680190106132c1f68447022e044c7e4810722861cbc1469193064e04b439d87430e621dfc0608387295d1cbe00c8083005e047c26595f502a1166601780b520aa0064041811f09960fc46cb8d990b3253ca2a8c6190b05047e05a90550aa2469c0898fc9023e468c27a81172c8d154608f91a3016a415400c8083005e365c6cc872e89eb02d482a811d0032020c0178d971b3213d48d5840b080a469c8d095f5097113d601780b520aa017c08b81131f92046c856801900f6041c013828f052a0a6c8b9914323260c9c09687410e561d84adb96572c46594208fc0b520aa047408f8d971b3213d41fe83ff234e53f48d544f5816a41540898fc9003215448b9828d23260a248a1804f022e00e408d90ad023a01fc12b8d971b32571439d87410e8a1e5c945879d24ae46a4a3883d7076246843d18f3309ea14240af91a709ce12e2a38c01900f6009c223844f1e6613d40695257816a41540898fc9022e00642a891730512450c1469193023642b4ae280b520aa044c7e4803904ae013c08b87412516129c879820728e11546a3f9193022e02d482a81131f92046c85680190aa20a548a195c50032154414a9143016a41540898fc928fe464c19392571e6601ec01384f501a6111c041802f0e761d043cb876107ae56dc1d8856f2c75) (ReplayFast.packedGroup 6 0x43fa8b4d1c322d20adc75b558f8bca563abcec2eb05e622d2bcdd44d0de15e6628686d6af2f0cec1b357958b9e174404257939eca113c90a5791a44648642258f6caf1f149c241972fa8325cbabc6d2f30f09506695d871128324bba35ec63b0d7a5a62181d2d706055e2e208841b08e9449689a858d22495e262e095ecac13010cb0457878822525c272802f07d93a167428e9f051a09a2bc2c52f0a523162bc1c96312be00ca1d9c057076537ce21587e51be64a72bc0c17d2b955a7637394210d0e5a72ae6c0670e3a1e3439a95cd07b11166215974326921162bbfc0d1279a4ebabbec40f07e14a76358929ca7b710cc065847ea68f03d418252c18ac618349609150a4d34d1c2bb444581fa49a221fc4450bae10fa307c60f27b55dee14a824c85630c6c1588378aef341cc0ef8f52a53b18a494e57778b261f6c22c5775808601041a2576f833e4efa999d33926655da617989b6aecb14942968c46922f013448b56cd8c1a120cbbb568988260fbaa44c671291219caa29d4530abd54e68da85712291312607a82d52d99095e10082568a6b14d46245453901e45429f2d3e50abe03ac07282bca7cb03bc07482bca72b1f449f25379854248da9acc08104554cee084816528a54c0638987bca55f4abc9ce52478a8e3002603c4872d693016b4487c097fb0f9ca9c4bf5a6b21cea5f0c42b2edd2f5631a86b70b012a1e20883f09413088429a92468f0b1e145fa491b838613223e7c6130d0a19f49ca92ee8f0b5d945ea8785141214ac3e78709180e30141109769091a5dd248cc6a526751f3e48c8c0517aa2a1c2468785141214ac11082f30abe1f3c3e5879525764b749d08be092331adc5ea8919123618d42c08bfd2ef2301a2c0c6190b9251bc9bc85810ce24c0436c57798c261e1450482210a561a8cbbb939909062f82bbbc6a30de25dd6407855eacf752c4b3d577381fe0c1abb8d43d01814abe95796b4ac2302640d44beb883a58425f0cbeb25be2f82bb7c62d26795d8e2a38cc498130bcc96e4b838a5e1ab49734785980e1e1440697688f0b2f543c28beb0fa24e845fa4af18a724e623c2cc0717aa1e14604854525c62bc23c2c785257e2fd23c2cb83180e5d8c6028af118121abc5ea878517e95d8e5f085432ec64b8c604423984720c7abb6c7110de95dae256850d09f52bc65788bd4aec31a043784af1980a5adc57882ef2ec21824246864f0fe61c4460397698fc22a1abb0d761180a18843128c092d6e2bc2bb0d76115e218bc60497678a8a4b8abb2cc092ec70e2c5c1576197065adc1c58c08aebf11d423c80cf0a995d6ebad8b7aaebb0a2c11a82d104d15d6ea158b7caeb31adc383491784ea245aa68c74b0ece5342babc08901715d560af81590d7653caba9c417008a014407a930eaea30c741bc574f82e2042c09456d1855a5b42ba6c19f28715d2e14582e6802b00543ac8194ae930ab4b2a56ffa48208fcb7f8812ae8f03a4aed574586f604fc51e53f1855a4fc2ba1c4a50a724a5aba0d68710195cfe2ba9347a68e4542b9ec403080e4fb2b64c1090e3d091613a8244ad0f1b9cb4352db8dda4b6ab3ec405078953ee04694fa8d1714a434545938d56164aaf9c6bf2d9150a6303967c8c231844a14475180a21d42a77c2332be51e9e02694ee894f015c25344418f4e10a422053458c2250a411f9344ae7705b438f5739813a59b2b9bc41b09315af635e96bcae6b08d413857338726276ab98c0cf249d36662418d98ae5f1f2c2ad572d8c46121c325572b8c3e192a26fc6eb0d7e1a8428084df02fe53cc0ac54858212521296ec60925b95ca60608ff0ae4f4d1c3785725876a0f42b91c0c502095c8631b8478ae3f1a1c977571d890e193ab8dc48d0c12193ab8cc6210c955c5e3048a94ae2b18b4b3954118c6e5042b4fc6132d3d5c4e2a19522982b121c2468c14968712345a141459466051462d570b8c8a5c2ab88d28909f95c3e205871cae1b4a24264475b8a524bba122c22d0eb60912b85c0cf05c148ee299923a8b4f18cc2d3570987a61142b83c19d01920862b82c19b02ae085ab81c17902b95b8e31996e2ae0317cc17056ff8ee60caab7ec3750bea5b12b7dc6070de15be62b2862b25315bde14b92808e43158c3909150adeb014c0288212a89b513440956f3884a4f8632593e108a15bc603d80c32761177e409880d10021f442ef56efa9e60582b76c2dd051e4ec2b75c17d02b95b8e30c96e2add3107424c5673884a59cab73c60505da50a43ebc7d726ed5b96067864525ae17fc17156e38b7a19ca3f3c631084a1f9ab4ec42b2d395b8638187050c82152ab6fc6192469164e3138592ab570a2cad556dd81e6034ab6dc2330d415b6635f86a0adaf0cdc350564582f25912b6ac3eb0d8218f4a9c56d3819e0b72953c60b254d5b4606480a28437086c10b809901a94b6e31c92daad9f104c27c56cd85160bf2b43c56508565a1ab65c6eb0c864b6aa5bc07d296d5b262a28704ad8f48047a981f920e55b1635f854525995a3608481652d195afeb5f8a70ad87151cae856c1acc654e2b5fc9b92d6e292ab5ec63b0b455ade35f86432d6d5aee3ca87cead73151ca6c56b585de5ad2b5bc5450e0d5ad6312864ead6701140218588ad631afc27b56af81e6202a27fc2ef0c4a13fab41c61527ce0bac15096831029))))) (q (q (q (ReplayFast.packedGroup 6 0x15860209726826704cc2b085751516277c67c8389141e2f144f54d6180a201541734cf98bde17e42b4925b28ee0b7a545c56119f204cc1bf8b4106b22a2a67cc5f90d3a4a522bac3870ac104ce2b0838702664acc4ef432d8a1a1b72099c5ef0bf215a4099925b0ae904ce196869d068a5dd42b085ef0bf233e402a97a705c604541bc813299f30cb434e83452eea15842f785f905be0b9c02881150ffa04ce09992b50192283e1c4837f141d2a2e545856718060cb42b682511ac22d025e2c5f90d3a0de42b0832d07122f14a308895139a22449dd4bc58ace266498b8a3a8aeb5eac16f45619b5217bc2fc85612f4e5eb457382e70ad22f1447f89010ace2efc196868f14fa5eac36e857519f2384c1d382211af255644ff9637251133e62b38bbf065a1a7467c4e13af5617e434e8e13068a55b2709d7ab0d3a045426287fd2f7e55ca2bacda90aea2f2a6d4c567177e2f2c306856105d215a45e285ad1b5219ac5e4861f1c2536a62f785f90ac25e9cbd68ae705ce24042b38bbf065a1a7453e97ab1b7a35cc6e983a7047e356459b97bf068a04541bc4561979617bc2f396ad0ad22f142b38bbf065a36a42d78bc90cea12043479151102e1c4c36e85032f66364c1d38560af670cb4b568da90d1e1b742818567177e15a42f79151102e1c4c2f38bc50b5e2f2433a8481075215826d4cdbb074a36a2b56c5ef0bf25ab416f8ae72f5b23fc48085f90d3a535c1c68379277627fa98ec66b2cbd33e61a0931c8aeb159c5df8dd122a220546ba85750476073c2b38bbf065a1a7467c86ef166d4c7698e8b36af4f15a42b6828b04d94c5ebd380550bde17e498b97a78d3a5e9abcbc131009e0ffc9f94115808215b42b58099022a00cab2fd7b32cbd5ab62b4856d1a370a3c1364d059a0a346c2c68d0ea8c30d646b0c23f1ac1517e040808306cd2bc63518af09acf359c6f34d279a4e3512676c5670ad60f42196c5670ad60cb46768e0b882e0f42676ce0b27020cb42b3856b19da49a620683d0a4bf497c20584091be9497ea308e0899db1c2c676925f052e159c196856b07a202041b38569178a17e41bf941f0f09497e1968e0b0bde179caa9867499db51d4705945f19da1c2c93494751c1637c419685ef0d3a179caa986751ace0a5cbcb8081098e497c0e496acaf2f01143fb96ad8ab2349aaa9c5670ad6557a6b3cdff0b1a3612693cd350b1a3552676c32d0ace15ac676808307a133b619685670ad60f446f88d67007651d46bf804d1c1637bc2058d71065a1a74040841506ce379c19084c724be33b40e881bd1956349c074974ea4d30cb42b3856b00de0f426f8c2931bb715b42b3824c9b1f18344cec6a324d10cb66f8832d06770ce4aa9432d9be20d5c2b3899d177e363c093833b16de0c2c64186a52d5a0cb2640c4050816376a4cecdf1133a385c6408df1133a385c9afc69b2f75385e0c19796933b385ca3a8d5d2f5a4c4c2c68569178a382c2f3899d0bde0a5c33983570d36322430686a30da60d8c2648b73024e4d7abd6c5ef0bce382c4ce82970cea01d403680831be215a42b58d8f07de1184bd654758ad215b4a9f53139bae15c46b34c819c16179c4ce85ef0ce65eac3388103052e1a3c98d85672f8e062c64093129be3385c2fc869d0ace363cac181b706ee37046b18571177e0dfc6014d8faf8e267470585ef0bce1b4c6c7841b0ce1363e0c58e17133a382c2f785e70ad215b42b586d30ce219cc14b810304da580cb0087bb00660ecc4d38d8f0b1a37c270bce0b1c2e1b4ca3a57a7a77650e2a3ace0b1ba21a6cbd3499d8ada159ca3a870b13394f3e14b965aa6bf0c2cbcd4c819c2e378c2b88d72933b32042b4856d052e09b470585f70ace15ac70b8de31ae6363c2b8938118fa2efc0c582590b1a4d7c58d8df114764f3c4ce83ef2ac24b5ab44d5731aa9320670585671c2e378c6b98dab0ae232041798abaa77706940d392b4a66717e434e97b89c275edc3264e0baf961b4436a85690ada0a6c13685ef0bf2159c16f82e701ea384c92e8e0b083a4eea709c5ef0bf20b7c347869b2c6e5a24aa48e0b2b2613dc9998e12af971b5414d97cd06ce5f3cbe589df95ce0e244ef57cfa5665f3ca6b52b38bf21a742b6856b117e2b9c460837f15ee4acc1bc57cf8bf20a6c36a97cd2ede0d9abe6c69b0ace15ac040818307a21322be5c5f9283e535abe4cd6b193610ec6b257c78d361322be2cca51b8210ec6e257c3992e34dc15b8d32af830a3c13557bf8d3a0df40e083449b671a3c36e86690db535e66bc858d1b655ef62b4856b09ca0fc26aecd5d0ae235f2ab6c37d242f485c1bc535f83aa4c0c9af499d8ace26744cc8103052e1a3c34e86950ad2103c989930f2ada0eeabddc6d309911dc69f387712c7d5ee690b8376aae755cc6995727837e06ac9c35591ab2234f22b9d7270ae55ede3f9871122a15ed603b806f0d1e1a6c34e8695038606c49c657b38ace15a4bd8c07d00f6174ab44c5690ad65a22aadd55b1aa95ebe2928c6eaf5b06d409a81cb270d5696ad28d3caf57159c2b6963cab3f3554acf8d36af5304fc1a24775861a1a9c151823f26ee1dd419557a7839e1322ad1c11b2b455e9620f85d2af47106c24f56e785425b9abd0c5ed0bea19ca988cfd705963b5a95bc41b2621164e97992b70b255e7e86f8e71056e) (ReplayFast.packedGroup 6 0xefc989858d1ab934562b4856b09e9343e04980db0161043e20e810e99430ec41eb45758aea52946504cf38cd2127a677c0e52bd6018ea1e96228013018c260800896070fec945401187fe4a2a004c0631b52314400480111c1209eca3a8d86821b159c2b68d772c7a35c2008c009002209ec0319553021a2c0c2ac8d84960751d4628478d8ace15b41268d5e8023018caa995810219002658180632aa6497c08685692afa33bc6578009125613c42638d1529ba55ea004cc5106ae33bc6878b03195e018caa9925f1a7237a408680632aa655f46fa80ed0ace15ac1e884c7010233ccabd871900ce537469a87270f1a1c7c68a8d2b00120044ae580ad0996120cb0a4cef821a018caa98b031bea03b4628925f0ace15ac2638cf32af60f442068d391a6a06ec6954b03821a0894086855918a2018caa9925f160634e40ba8d410072019c3ce8cef0a11350608680632aa6131cabd4d0f807200ec01b8d0f192134e6a3a8cca99df132c086817500c6554c6f3804f099a13446fd8d1102fa572c6948d35098e33ba581cb0300c534d6085871e9a3f159c2b48d1e9a670a6c9764d1f9b66174a687cc9b2b06328a676c1d90729328607580e51941332e027804d1afd32b613992c31ae130e607695a08f4f09c414e410d8f4e018caa984c1021a347c0d881c7038633b40408083081a497c0798051008a1a3c2f785f90ada15ac6a0822b0066081410480c926ce55bc3838d0f258630e46c48cad1bf6381468b8e0f19ea09ec1a9803701d205c49d3410d8f4e04340e48cca9a3f36a403147a780c6043465f85670ad6545caa984c70f4d32361c287848f4f35546a4840919ba529464b80e91b361e9c0b781711a725d4c6a647a7991a34cc0968d35045a01346aa82810076011438c873d0f4e524468f47a7825a34d407a80510ada15ac04c95a3006633fc08383530f4d366e6a494a5192e03a466e8d550812323469982810076014402285ef0bce567c33a97c3110e366cad18c4b19fd366e4438c9719ba347caca87290e3a1304ace4c8d9be232326bcc69b0d3a081410081249a83014434d869d045616bc102812487b34c3c36c410d80c604341ec80631b3615a422392891a8235e405985670ad6071c1e897b500fa0204ab44d9baaa6018a6b6c397026533e60b294848b5f33e411543d98ad2111c9448d4508960f62086c0630ace15ac08685af24d235122d7c0630ace15acaaf85ae99f3066c67c45af80c6159c2b595170386071c05985af01c6012402285670ad60f440378083082e06c40e48d6d270d363e39580aa9607159c2b592688b5f159c2b592691bcd0436031810d1b52554c2fb83d30bde02cc23c85f90ad216bcbd38d671b0a0b9c1678b048b5f37fc05985ef0bf2159c2f385690cea368417182cb16062c142d78b06991b1304628c68f0db907fe0bd81ff2a0d312e0b296c897a749745e9822a821f159c2b4810e87b3554c6a4410f8cda4aaa086cd9b00c612042fb83d30bde02cc23c8da90ace15a42b6856b07a2020c086810f189504362b3856b00c612042fb83d30bde02cc23c8d9b07a2020c2638cdd098236a46aa8d4d191a038c02485690ada0434628810f84da349a086c17100720fec35191511b1e204c14095db00ce0044087810d0f1a0f64b4096149b53159c2b595169b37018c2fb80b301c6012402285f90ace15b42b581c7098206c40e481c301460f440378083083200cc6b6c1070ace15a42b6824d19ca366c6b695db04da35c26cdcdc91ba20a04aed4d7d85021c7a656ccaf195a154c6584c3982661a3c34d85692512140499c8c389af337ec2258dea8ae71a8c30685729a1f553c6bc84cd099e343a6bccde909a634526b2c17b28653506226844f1bcd33a6a4380aa80c7018c67481cf1b81349633794d29a1b084427e411580a20452654c5690ad65df2096c28b05aa4b0a031cd0d024e1a7403183452f56366c1d28db080c7018c6bc8d4080c734346d8816f025a018cbd38d7c825b37846b28da91a4a042c6868db102de375c09687410e56366c7098ca9056e37726f0c5670ada09426eec08b01ce02aa6ebcd0d1b62159c2b6832704a235926d4cd79036235026bccd0d074e36c2686cde3024e4d7a666c10b1af132060ef97568ef708141154561809a09ec38c4063869a5eac2b08c811bc23594116827906ae1a3c2b4856b00c6020c36e946126060d840ea877b0e8e1c8c12f858d1bae0fc4bde84cb029a3432031c0ff00c60b0417e4c8186ae1a3c0c486dc8ac303fc03182c10532378c335830480c755b4031816302e605a46a08d0d00a6044c98b856080c74acc1a6806304f25eac0268d652b1a08b49d9406384f2159c2b483f71bc6320468683511b523204686806300be0fdc6f08d9107fe040c3378dd7093e49ac22384611bba33340fc80bf29a21cd2640c5670ad20fdc6408da91bc132061fb8c8107fe5ef46eb556daf560d34674816f04f23594116832704b61c8c3bd8360825304240945461864251dca308d64a56709e49598d65045a55b4391834d04b555b61d38d410ef64acc6b2805b04f20d341b094619b820c9c0e08ce8a77719bc17f5317840a4c0a959d7ab1b3603ac0738d411952384e0e28dc09b530a6433585d29af305b40964cf9833a4ad25e2c38b15a92a2e35386a5157115d606f80eb198d)) (q (ReplayFast.packedGroup 6 0x15c4238972520ed164e14784130b3a174a289c049294a3bb2238c40f081a420421d907685b3013482782d924b641040248eed05aa417423882b71ca20744837447185b2034c2f2888108e25d644494471809a013c2c942d9809a413c0248eed05aa417406994db0b3a423416c861924f652948208e51056e21f42b88423a0ee0ee6206972485b3536c026904f0b3a42340248eed29b20b5482e82d90c920b6e84080f70f250b6647b838b135d034e0248eed009a413ca6d8d191a2e034c03e80f501ee42041dc82d905b6030c06386012b824e0c846867529b2114c0c889af0746215a1dcc0491dda034c07b908101e2394407a905d00f6013482794db04de543c2cf859d2082423433a82b708a6221a069c0491dda013482794db1a32345c06983b908d208d4211826888a7254c324905c8847536c026904f084616748468d1900923bb406983b90b4211c423090810516417433a8649116e23dc1d095d1135d108ea6d804d209e034c68c80491dda0ee468b973508d10ee606a802b0052026c04e927d2d2e0fba069c0491dda013482794db008e346468b82d905aa0b6cae1846920ba180406984232b820ee4846898d105e19d4240840f08b60fb42d0826504ce53642298831010a516cb3181892e09114ea6d845311c220ac1cb966316fa242a229c049008e013c229862d0f5e208c37d86af10520214289945a905f536c1dc8423008e20bc4b08a37133e48bc13394d911ee00cc4d7839712422df60d2831d2871267e024804d009e0f8cb5b899f135e18a4bbb4a37905e0ee4023938307da1684132826729b20214a2d966311ee26bc0c48397042e0694490498d80923bb4a6d86470c921e4c84049538c8e013482780491dda1e6616a828b268d1e4e207846109351c0601b80492aed16be0f895a688fb0c9c7f74303845a350202dc05b022a0c0c0e88d3c8607071c02dc11500120efc34d847d01ce016c181891b1a6d0c0e2d7830300b6043c4c793808b5f0c0c087805b18a113ee6c683511b750c0e02d847d01ce0374074811501b600241df869b1a9234446698da1025a361427d8db506a24fd46fa8d110d1e17bc34d85f90d3a08ac1048201060513ee0968d851bea344434785ef0d3617e434e8187045608241008353060737ec27d870706f2133c5be83850265016e23e80e701ba03a408a80db0bee16bc6a48cd31b42062438087932ac2016c14b83030455016e347869d0f261a542b484110776132c23e80e90b5e1c040738da101ba334c0968d851a2236d41a880e9022a35240c480dd19a6016c06d868f04560754100814d2d8634a43a481330222022c3aa838503291e4e380847d01ba03a42d78cd3022a35240c480e71b4217bc2fb847504124c0a380c5af08fa03a40738da101ba334c0968d85022a35240c48d1101b61a3c2f7869b0ad21e4c20f84111bfe359c3cc822b04120d4c3698dfb0a021c0499c8bb08f3311f407480e71b420374669812d1b0a344400483bf0ace15a46da835117722e442b897ab2f911e4e0968d8500a2062468880090ace15a42b583ef0f264c3c0428db505220a641a88d6b1bfe359c2b88bb88f27379c688868f0bde1a6c2fc801701aa034cac994251bf6140409984d30a66254a2d7c7932bfa00242d7847d01ce03746638d151b3a0ec4684805f088e11946d284d307ae1e6439e80c1098633822d7c47d01ba036c3c9898d1a2a043c66b841b00ae32a465e8c3919925e9c6618351146e0624347869b0d3a1a542d781c3271928de0048567008628dc4774c398996062402d80db052e4a041158cbb03aa4c64a42498daf4e263461c4c5f80120efc2b88d5d2ab20d446814c39821e1a3c36c866f2ba526360c4822b052e106c61c866f131930e62f785f70bf2127c18295932e6126364c68cd8946f15c4660498d8bce01443dd930e8f27106c23e80e701ba045406d8cbf1a6e1e4c232849f0cde35623c9cd15022a043c0968d271aaa351467f8009077e1a3c34d85670ad2354428084d318be5eacab9457580120efcbe3447d822a325c0e48ca4822b017c00480e501be15d43c99589191e043c0968cb5193a345465583b10b1a28dc6498115192a04440eb898d18720f6c23e95709873345465584d1098632ba4c6c79301ca28dc649805f2b12037c6478575025a32740878cb51a2a32ac2c68115192a075c4c680090762014406d869d0ad2324461c84d1195e106c98797ab19460d1464d832706a22cca08ac0091a2a32ac1d881152b72324465881e309a630e6b1a87f8946f03943c985752b12043c65a80df191e04b464e8d15195616344c680512b4628da4c6c0090ace15a4021898d0ae2326a51bc0e50f2632542ba80df191e04b464e9589021e32d468a8cab0b1a002434785ef0bf21a742b385692f56326c2b8837903b61e1451b82110e0e35b45dc47938f26343c61c4d4180b6017406d835329bd1e4e3c98575021e1a3c62886d7131f19bc9e7479381be343c6a08ccf001215d40878cd70ada159cb1e8cc10ae200fc06d856908361e4c65e97a7198616344c7930f19920d445dc47938836002406f8d0f1a82333c1d88575021e335c2b685672c7a33042b8803f00be036c029817f010a0a2c661858d1a9a1e4c1e34d4d80be01743c485b69a8315d406f8d0f081e555c3378cd89a2b118468a4d2b8012) (q (ReplayFast.packedGroup 6 0xd62729497005e0fc200ec34f2b35006e01e843b08024f4200bc0170b3e006c44e837f1131006e00b8381070e236a00bd34d002e252400b8035126200744a0859f1142181c21c94b5102a1e546034017806a167c00b88a3003a257c31289650c2610e4a5a82ef102a1e54246864e802f005c2cf801d116a188c21c88bb0d4a1214643885e802f01142418071003a167c03a830100ee00d424d801701aa10e401f804105da024415b801b1c49010630b82a100e200742cf8075060218c42128077006a126c21c80410086368c7e791451b3e0ca491b96730fe6205432786f11351011600e8885008a222a00dc59f008200fc00d80431c7639e4747832705923a12048c01d135210e435286e30c6201c403b80350936005c2cf80d5008635a478f939d102a0b34b4f40458c1210e437186a50de212143048631084a01c403b801d006a126c02280170b3e035400d8075102a20343d787950c9e192c2d6809108aa33441e987e72d7a0b0c1358f2a81231214304859f003601d416282c90fce09a46c14035806a01161cd801d135a26cc2cf88bf087252d440a87950e5e16b402180450122161c4cc40918736167c45f89b3296a20543b7963f112100d62c28035003a20d2039c1e503ee409201ac59f006a22ec1c388fa806b10e42c294b510321c5435b859f00e201d400e83050c8201cc02080432eb25874b618523045600d47cf90d3064e0eb201ac439296a205c389880d0fa220543ca876f0d4a00742cf82211072212c4268625094a4bf43f2851b0bc2024421680348b0b1adc00e859f116a0e0448f838d2a56215221cc59f112e0e1c461401d8b0a007446b86e30b3e225c1cd88d9008a1fac38485c1119a1eec46986a30cc218ac463886305420bacb4192c1087246d22c2c01d0b0a167c44b839b11b21c243c1886305d647322c2c39b003a23642cf8897008601142d68585119a1c243c1886305d654e22c2c043008a1612432c089267d007602280412b660e6c2cf80730036007403a807704d20d9c49683f110d221941c388fe90cb01d438486b726ae16b402287eb10ca268c1c388ee90cb0e1c432486980ea167c00d8269125a01143f58043115e2264458913b10bd20d62cf979d05de217a370c6a7284d11f623e91d08b13096494e439b871e0e6a1d0d6050e510e6e1cd859f11750e6e2cf839b11420e8446f439b873618842c48b830b3e010402295b3114e0e844724589891a181c2cf8043008a208c40f87950e22192c327860f0b5a161c45782ed10f50e6e2cf839b116a18bc3708041008a56cc43e8972873716241cd88870dc2167c0208045116e22ac41a8868916f22dc1d08864916f0e6c44388b7074223ba45bc2a10c5e1b843729151258220546ba83a12d0610e491e88c28737167c9a69341269a0e6c1d088da910f1a8c352888690d356cc45347718d5a14bc9cf46338c665e22370c8690ee20104021934b0dc11dc64a088c70b12167c3528771115e4f9c11f88130ee651cc44c47718d4a16243b8893a910f16244664881a5ce216e94896fa90871ae42e093569057188495c459f90b6210c02280412b66167c02188ef11f623942c387eb0b5a237c47a882b0c422e0c41187952a2121f6418898090ef012c62548718d72170436b485b90b6210c8a888fa90d70ab4b1b485b9086011402095b3101a1f4447288df274223a2421c38b0b3d161630c8584906b14ec9cc483188524cf22c4c043008a18642c4459f8b3e253c2cf89890b3e26cc2cf8045008256cc4be882fa8464e823c3c5632651167e32186b70b3e5b0ca12881b0f0d20a692693a08f0f011402095b30f0e25e44c28965135225249d087c10f2a302444547878f0e25644c0882f119620a4474837f122520be24386230d4a321c43b47878a46011402095b30f0d20ae301860d0c0e5acc4c84829855a01c403a831528720c1c10782e2904f1294a1047878f0e24c449a89410faf12943e6c60728411e1e30984290dea203440b87d10e264bf428c897309461e1a2cfc7d70a46167c4268045008256cc425885b0b3e1f343f088348f9b167c3e647d78b3e011402095b310962134971885510b6149430386f50f9b20343e892fd10851e4e30386f48f0f123443841f383e607ac819465f9e2a07bc76d45a18876053a2cfc59f0b421adca128523008a0104a0a869f0992140c110865f071223ea32fc65f071223a232fc55d0f9a1f2c3d8941925d6237a2d0c045008256cc1c488e48b3f011402095b30fb21c241c1890f124e247c30389130dea20343e893a11209144e140840529b911c62989524806b209c3038071006a011403a8835060e0bcc15d92b927ca321cb288281081202b439487870e3a59f411190f488a712348e1442381120374674975685b71f5c30842d980aa01442ff85f305cd034e06994db05b2186421182db2102013482780d305b2186493d90410a26394421d886b127a0adc2b8905d0cc2423216dc04d209e034c16c861924f641042898e5129b6103c333865f2e4a41748469077056e15c443e42d980923bb4a6d82db05b24234229859e85b311c42898e5105b2034c0248eed009a413c14785790af641dc820843b10d60adc9a3905c8b3f144c7288943087641dc26090870ab241bc0e4903288e3144c728804d209e536c93d85932082423422989931286) (ReplayFast.packedGroup 6 0xc3c36e8357064614bc97983110df618745d885a30b4a0f4c08c84d9064a15340ea81171fce3fbc2b88fb6864b455c1928fec8623454440692330a5e4bcc30686a50e420c2c46388130f621dcc0e881c9037a0c4419787710c3a2ec42d183d309b2045c0ea81ed03c2153484e4323961a2fa2188c311047e0c942bb85711f4a38dc1918f928aef38fc7cc8faf064703940ed947a861f1c84188830f22a220546ba85770b5a5cfc2b98611064a0c8c41081d1039206f455885c12c8220ac7fd8e411f623e6c02783b101ca565404596a690571b443348fa11fc215647ef48219fe21b447ec47ff8fd616fc493470d885a12b4251870d0cfa1abc3568b8d273a20343e8875b17451fbe29487ce8e1b10b438687ef070a0e2c1c78b7f06f6591c56e47ef897a128c2949395118e203435187e1071629d43f58a788e1b10b438685290c0e128c9ca87c9901a1bd2386c42d096e1a4438684ad0d3e2e0c9738b0d070a551a386c6210c0e191c41187950e161b5c2d6864b091a20ac548442d895a128c62d87ff1856308c6368c9d0f861fbc0c787e5085e10b46468821097a1fac61786ad272a1f244a6870d169a2e543c5837f17b11e2e1bd895e8e1b063c4a68947129630ac9ba84bd095a128c3c3830f061a0c443868bd9002a1e2c4af81d525ca088416481c90a9a4472636c4a3095a1a4425b8c5b0ffe30ac61186ad272a1fc461986210e161b5c2d692b91529316e297852918b51ffe2518691095a12dc3ff8c6d25de1f0c4128ca125a22e0c5d54ca187162f1a636cc5b18ea1ab4304848d25ce208c3ca97190b5a249e38586d68fff128c2569375193a1f0c3ad8c5b191a207c25e87eb18da12b462d86ad130e128c5da87ff06fe2d9c5fc89612ede249c5194c9d895a20946468c9b87162eaa646c6ad0df64bcc30e869f19364db4a0a8c8c99371a4434f9699264e2584a074b0d961a28a41d18ba2961b067ca1c838f1619325619c824a99270adcacb43e3851600fc92983e32c1d32461a0831704d1323e06e9594989700dc073928a987303ccada4c0981d2588a603c1f108452faeb0e96c302b5001600280132c712f5608881eb032d2e462b386a09607081cb2244e98d7213a251bc40f08c251c2507c5c12eb526ce144968e842b08a410a4883892a55aa2f0d5e90161110e14c828b126d10fe20e84a0857f00dc01d803d0c261bd440a87a50ede110c2f082bf087e220a4d7c5c90ce126b6a9086d6887f00dc01e843e8aef00ec01e860d0aed126e20a849a93530a4c1b345778d4615da21fc48d087d268e08881ed0329267e1a8968c9333039c13b8d811bb91eb635883d50c5214e421584a50f5a114200bc017256d264e00b97949323005cb1843b3802e0eca4c6c01717a9262600b9410930b005cb604981802e4c324bec017243925e600b949a92e7005c98744a7802e129a4b2c01724a1258600b93ea92bf005c9f44959802e513a4a9c0172491253e00b938a9293005c9c64943802e38623fbc0170fed250600b92ca927b005c967493b802e4ad249ac01724dd24c600b92668067005c0194085802e0212493c3a3176923de15b88f6886b3aa415b915a8143028421a491f802e4ccc92b49178dd65b62489c19f2df9243e13793f9051e1b7a3ffc5630d4e0c2c3ff490b8d361a4434b96ee920b4ba40fb81e5206d23fe0b4814691f7184c95748bf809e22fa2c0c5812a1d116629c845891ef00ec48b48f58d4a5bfa390c6a30e4120d6027883487d7150c1f548ef8dda4fc2474c41d1a3d23961c58a0e91c3069cb6848df82ca53b246dc3f9194101d62198074806b104401a48d981be542a46bc0dd2ead034e02580d291a70804a9947218dc61c822efc6e70bbd1b9637297148577182c15d48cd80aa52a2465c27b29c1231e294923891871824b45401b802e107c14c8e18801b10ecaba8729015a000c006801a917f03b458148bb81fa59d4ae38307012a54c221cc43b087122de0fc81650212134c3dd9578916b22d489b81fd1e3122d60f481e51ed922c688b83a723a522be35d93c49157005c2fc9216914f1b04b4c48a38a9a228602b80530d761434956489d80d2007c05848998bca17ac23c489783ca07dc817489189a2047a445d07f08964202443c1e503c23bb2442c06b00d208aa43fd3a1269220122c0c0170c72496c35c858124f511ce239846b0c0121f604680df03ba1cec398875328ca21ee293819690d313849fd48638d8e53ca42fc0f324b921560be815902be13cca79484d909a3ac41fe8eac909b0fec2038eae8b87170c9a7484b8a66149c51a4839802e2faa41ac3ff05851f6e0eb81488f771cdc3cd80bb001a0f5a3c1c1092b911816302860717791cbe1d883f9078d167e1468183066a0d9a2c7c401007a03b40b987188b0b081c0ac451b806e03743874501895a1aec43f44b38b1e1f6c22843eb802e191436083eb0b565cc49ed8267259612cc0ab850088ab106c692443981ca588a1ecc4010812481a1e1c039006e38b21cdc6230f2a1ebc24296f286531aecbcc42db8d4e0a8c16d83a526890c061d483a522150b2620183c2858b05f4baa42c38076510a066c319068d02460bd811b2c4d01de0b5814880eb0abc06680a280e30ab416f4045802e021498794ce8087005c081925107b1010630c85c90b0500fe00b80532685)))) (q (q (ReplayFast.packedGroup 6 0xa1c1419178999309ec14390e2998743b413c9108998310040448198997f531c39744eb89d6242a65ec04908960fecae64cbb851609a265ad3af006532c61e6803283e707c40ed81ed1db5077632f81f303ae0774776465f996207cc32f4cb19de640340fc909c995f022c0448ef299575dc40554c9d9d3e3d148ee91d923aa32747ef4ca3a0f6419c7c09075009e0fe4650c16f0e3d32761fc88b6992348148608f5503d61e0a646c1eb022d22de22788b6900301ec1b347c7a2d21f1a226d791089a11247ae47c7a3863adc7b28801218d10d621a91ac8d0f1ba415386252c9a5ad233fc61505421b8c21586310cfe1f1c3e08815252e1a049f3467f8d0e19fc9494c89890e188c215845125ea5bea636c3cd0b0d318e20a84a08dcb14cc31686130546204437a86830dca205226ac4a509aa5d0a62ec0cf0c8a4ec24c6c709131920e60c381011071142e256850b0991316e373848d0852193c3f992bb2e3e48da00bc051002d22de06e88b698af1054a694c558462092a617c287007205bca5c409f8132027c1714c2b80725262613c57d291a1d9260fc41d19e530762be927a9837046cb254bfb821257c21f6c3ed27b212bc2644ba389a22e0e08487b496b7543c1478c9083e707640f94b4d9dee424c0ef901084db08dc13647bf87761efc1f84b3d856e108a189c16f02e63dca186c30d06262cda586c483153d2c1658285290a5e2a92582cab50a4a2ab22ccc59909912b2e1098217019e152255dc559218d2ae607a8084956f039c07580e11cd208247124aafa0063ec42ac9006954f2a9c71d80ed1c592a9e07480e51f511106304848d0882544a54ec055051e0212119c23304a12a1631286230c3e2c1253ac5290a5e2d6a532cb690a4a2d8252bd4a7244528be2b8832294530b548c249fb8d765daa4e2d42f135b12342438bcc92bf42d48638649219d252e8aa82b71d49251e06795448a6f251c29b85310a5631724a3c947146a149451749478a5e14a4514492783f6407a415c6bb1055231e7b288d71d6d216e2ab8555244120aeb6786d6904317b42f28d60901f00f401d80371ced20061658c068fff14dc299852f14351fbe99c93348f7f00bc018831e8f63149c55147218a6614a429b8a1c8e1b2e241858b408a33175c34085188d570c5c126432386462aec1c58a7486470c8c52b86ab071a2712355caaf15721aac54296a914ca2a2c379880d0fa21c842a28547154e5d0c54e4323955e1c8453a8323154e15141c489c4864729d435a84a50e42148c3558a8515725114532830b15160c8a355caaf0f622a9c3868ab90e122adc39084a528422a742a386aa8f631c842a286aa8e1b1c343ec8a568f0f157c40786f48e431adca128a570e1b0e1c53a46ab870627122ecd2892d6116961df80088aef01e41b342db861a0b6a0d2c31d034a0dca28fd1cf069a460a26ccfd9069a3f1225fc609091a194a1e5c3cb0a2a1322238c01304bd10b604089fa872f07440e48e71224210ec8974311852a0a6c1a2413d913219da08cc119062204f4996432f8d464e62188c119062204f4197882f17b60e4e1bf8b96865f04f408c832597f60dfc5db43238bbe1bca187c609091a5caa09ec311061e046425b84bd095a12c4348869f09460c944da8c3712c20c8c63c93a10f821e543df8bcb26ea0cbc5bb837b2ede04f4523854d2a4d0cbe185878719061ffc3f58c8919161c2c246861f0c1226b2192c1190d3e0c945db838707122c64ba68a34864b0c4408c869f064a5d344178b97070e2bf2192c3250622046450c93a10f86205c3f089cc864b0c442928119097a12b40ea82210a9a242c192832308e244dc5cb870b27321fac3518bbe864b0754034806b120208ac2384323839206c44af4311823212b45d68119095a3174612842912fe31a41879375096e12f4251831116c20c8c40687d10a3e063c3c5837f17e10c8e25687e115590c4630984ad0d22128c352830b06224ce41918c63280a204c378432386160c8431e872118c216fcb2c86dd0b0e0a34a9e431186161a942ef939c861f0464256830f184a317463487cf061e12b408c84a30962309462e8c690852184c33e8523267214ac51783111622033c378880d0fa2147c0c7821d84320874113815c86230c3c25681190d3e2eb44bf839317e2258494a430f8d6a04645e581190d6a2edc29287cf172d0466256842d0e1a046418786ad168a1fbc5ad430f823210b438684bd095a1a7c1878b5b168e14bc1888b6322a2203491986fb0c5e2b2ca0a838516790c4630987eb16ca2e0cbb6881e861f128c216870d023214a446386a3061e128c9ca880d097a2d243f5879316950c3e251842d0a524e544069434823310b49ba84b7097a12b4348869f0946046418786ab0d5a0c4429487cf183e1ffc60e431198ae1ffc62a430f8d4a231c187852f06220c8c9ce8813101a48cc37d85d910020c2c5d987eb175d0c8e61387eb18510c4642d8b82861f1a944638c1b273a20343e88323072e0c3a08cc42d0d4a12b434f84a322a22034919811917060c444638721061a0c8a188c4a3095a10b48a8880d0fa248cc08c8b830d5e0c3e1878ba2823310b438684b7097a12b425784bf0d221a7c25181190d5e1ab45d19151101a1f44187c75b171904668a8880d2466204c3d8856f0d4a231c390830b061a) (ReplayFast.packedGroup 6 0x10b414283210e161bac35b86dd0a1a130425b95d300f603dc68080391a125b5c683858719d605b4098873d05e60c8c2d988770e3201247714d098ada179c34e95f70689341e37588829a03338c7198fdb2dae3ed42c38cf78ae20adc1914cf194ca33c2679c5252e5d33c61d491008023013c0084ceba2062fec8134c2b881604c461587410006363a653c0eb01ce398a532c1c50c9204fc190864714ca05bc09887410e56329c0d881c70392313c34f85fb05e63a946ee90bc99cf19248fb4ca794ca0eac0e282850c92191c6538d4924c6352c38586b70dba130425b82f724ee1a8443b83190a1e40ba653ca6502de0c8409887410e560eac0e286471932329c0de8ce71ce2428407382f32b29339e0b7832102621d0439582850c8e1c2c35b86dd0dd61304ae982f305ee03dc66a8caf0155335636e8c97185e32ceb09850e994f191c64c8a650756071462795050d26191c24b844702de0c84098873b0e620a1436e850f0982574c17782f7185e03dca408f0a993304fc0e8868d0d3e313a617ce451cce2fee202887694eb046c0ae4a6587560714324813f0c8e29940e48c4f0d3e3fa42fdc1010bf5299614286490c8e3ea47d88cdf19ba1c2c35b86dd0a2a130425b95d32aae3e9435080db01ee38b41e1840506323b14287804901123dcc0b4871912df1c9ca6645fb8942318c2fd49578e161adc36e85170a1a07540af81db1ee1056eb09815a9007541462786930a1d071609f8321038a200c4ab91091fc605b409887410e560bcc0de90b91bba074475049579006071409f895705e60eac7d780c10e821cac0de909f1bba0744737496983d6569a4abc1c505d2191caad83ab206a355c89c870b0d6e1b7428b850d1107584c0ae4803a3a20714b42477b8e7a163a346d5572aba17ee20d84c88a1f1b7428b850d02b9137e26f847f02c2125c81a908d1dde5794841436186a20d820e2c13f038a0e947f141c586420e940e244dda93e04ba224c17b01e61dea0e2c2f305ee47440e281af1d4242e4aca810b049f1ca439f812e83033ebc43b903481a7093c06981810aaa155c2248df68303034c1278dfd19ee15642618e0681a7093c0698d09030213746fe85590da6381a26ec5550aae1b4c6fb4181849e034c68486eb0bf617c40c084dd0aae4cdc29b847b25ae03146e381d1037a155c2aa8df7024e1a6437681d31a220bf41be829106891376127816d1bfa15647038dcf03a206f46598d2d0216524c21c84c11bbd06061278181099613746fe85591c0e139468c8dcf021205b40de8d2d29161f6a26ec4cb02da15542ab8df709ca344c5fd81092915093e0c080d31a12352c67988030a1e093a221ca7514c9093e6a98d4b0bf617c4346824f1a02139499b86cf08f6130493c8d43001a529464c424f8d1a352c12784010885093e43b84c319bd08063fc9451018106060c080d31a1208041278d4a8893130c678424f8da60e9c6db4201830217ec2f884750dd608043f784cb01a634242ab8d470892093c287868d09ba200e3698d3b02de337c0e78d3e8d1b1b3c3698d57050e34ea26ec4490aae1372287c0e91932074469f44dd87f6013c387879709ba110e2608d42849f1bac4ab852912d108060c080d31a12354c6fe8ded009e0fec3698db902e61b3c708828701da130c2608cf71bbe34d40068d2d037632ca0c0c5fb0be211d406986970d1a13dc99b8d531bfa156470340d38d2e1a342fd85f11a1e345c10080d300de01f4040808307ee246c20692ed08ea36fc2d19337009e381c70881b1038e070c6968cb319ee042c07481710e3e0a0413d8d6f24b6362a069cd171a3a080422186eb0d2e17ec2f885e90e1619d42e085d101a614dc3f78475110624ac9fa893081a73474375870b0be2345c10084430bd219d42e885c10da2343c34b85fb1c0e369c6dc840701de0a0c0bb850f02f606040698d1919ee132401c892b00ce11d41278dbe8a1f369c6dc828301de17ec2f8850f010a57540798cb308f6335401b808907e601243878dbf0e62112c16580bc8a1f01440108069045606c410e44438dd61a342fd85f101fe1c2c33586dd030e24d43fb892d00a6014402b847b1b7e4cdc4018e071c2234642c684d112dd080668e818904024c0c6884201840234743698db90d9e38440ea81891a2e343c2fd85f1088635941028d2d08f6335404680e302ba5e1c0898ded19ee30bcaef44439a3a080468c84430212044467b81ab1a59110e3698db90d9e384414386ed069e143c190837d1b9d08060c48d1d1a2e343c375868d0bf617c429b87ef08ea11ec96b978b00ae03cc1008205010a329c3858d11088624aa653c2730dd61a343858d110886494c68381c3038e07246758ca719ce370c6858d2302ca109a68ecd0f1a2e1bac2fd85f11c2a154c29b87ef1c1a11d423d978b0312130c260805701e608041028cfd1bca33ac0428d311a3a09cc0258165084e071c65c4c2f985e1cd268bc1c928d614346e54d15869e143a688c6eb0be217a438586cf0ce914d629585349a1f07246e34d099c06356c2ab8e14884f10042134d0388020ec40cc4cff82265c0a679cd530aa6353a39cc44b072a1ce446d4cd981d21c3c38e87310e52576424180ac99af01340248f0499a7013c02690e699a33344669828504ee4602669ccd122e209ec8ce4cd184f2)) (q (ReplayFast.packedGroup 6 0x339c0e281bd0c8e025c90185d982fa04fc38586eb0bb2074c19886b711ee05749e285a52b6523de09b85a529e522be8008559200917660be8a75023612b4b0e815928020834b1285d8812f000c04b81d119ce480a04bc003038a04fc32388f70c920a140e8809710c640bc94188af1f51218e4318fe8812f1c2c375809691ef000c0e2813f0c8e074438586eb167a025e029817d11ee12b435f9401077e002448b94f32bfe05642a296b1081a0ed41dc89790b0602bc04b80930bca24d423d967f25112cf604a89b725060bd40c049b7a3ea15648fd48f782fa057418c8137077e002440748af85ee21da432c039050a03ac0b6979690c70a1407591f10f1641b2285c20f2c2109ae02a826a812b03ac077912c800702540e48002878704c446f81712115090609888df02e24222001c50b027e071404a80030da60f0c7d8833905d20c844319139050a3c6486f8e712f3e038404480ab0e521cfc3af8241025d0f0e323800308360f0c07b84a087870f0c190816d02621d0439580390a1603ac0e28095298a000c3698339037a1304432828524da4a2c20290c31d56324c8af47b785e60c8a1e1c50b0786071404a94c50006062c3698447067204fc3db80eb1f0e3f0476b8e4103be022415b8ce88a17074404a43c381d6071404a94c500061b4c2238339027e0c841e188630a1600e40b681310e761d0439881bd09822194142926d251610147ab8eab21860764aec486582da04c439d873101d6111c457486383161ede1b180168a1703ac223850b0f6e13042c38ff51f8233dc720450b85d2579c7e08ed71c8222d49888b3c8787014c0c5841b01fa093e1b18084800753140e28095067204fc19081d10a16036c07b824f07520f0c4318d0f1a3204c4142873b0e821cc40de8d17000632bc678840b1cd5218e1e18f731f3a3eac7168faf1d8a012c14082b7081605ac432424f8a1603dc06d80790c8e04fc04a81d1038a0cc419c832110c600e447b81bd136e093c142926d214244cc205974e849f427c86e8e6f1e2e042c15b824f191d23de43180390a1603dc06d80790c8e04fc04a81d1298a111c0e2833106720c840b681310e821cac0de89b711ee0a14936928b08163aec8b68c93219523de190816d02621cec39888afa7220bbc05f8f6e90c7142c03c81c5012a0cc409f88f71f62337c66e88af10c6057247bc50b01ee036c03c8647027e02540e894c5088e07141988339037a1edc47b89b7936e04dcad9815c936f554c40748f7850a3e6c72090071f8249b401b8c9302ea102c6c0480f8e161b1c37593528f6f3e6471f8fbf1daa324c0ec948728c9142e323809503a2071419c83210a16347420787b7101e343c68c81310e820bdc689480f8f6e531409f8d1d082a132408c86410c8e02540e283390d220744407850b11ee0c840b681310e8203ac20783f7136e0a1400888772516012477449b7881e5af41fb80830c821c1c32082e90a8e4ec465347b7838a025419c8d1d082a161c09f81d10f6e3e747168faf19ee3e923dbcd1d081e04fc20a84c9023253143208647012a071419c858728521a440de81d1101e0fdc041850b088e12043db88f788ca1c1a3dbcd012d7a0c844db82852eb2191c07582e90a464ec49fc938f0dea205c389855b11ee012cb05928b0e521edc28484d11f2a38e46498fba91ef38a47ba88f71eed347632384a09a3339bc073872c8a1704fc0be84a1082a04dc285815c936f03ac7c28e3f1f7e3b544db82b703be33a667495d89a2f111c689845f0cbe02ec7898edb2b7a3c0a0a5c10902951cb686e90351cde09f415b872d10ed344e6878039050a0044891878b2059342e1658422812b04fc3238497012a04042fd81190d220714b61925c94cb012453287350e621c7428d803d1c6d2996a3295d91c5502560e280950da6299260dc6911802046204ac09514cb0ea488b478b881621da2d1c0891955118e0f381df211909ae4bc8033045e0d1a04ac647092e0254532870a812b04fc04a81d30c8e125c174832108ca118c22f8c1b0f1601bc04183f7082a132409b86910232168c2a3891f0052027c13583a90786334c9398fa319e3343c09887412516312c0708e1c8f17191c0e2813f012a074c60d849708be118c23284470642128403480db0f160a1438586eb0a8e1bf4678891f010e0ea41e18fa31a1e04c4685874100223c3a687c17102ca40c2685c1310e761d0439e8731002202ec024907d08161c62680c16702ea3e0a48fc91f035133c60178123026e159c1e8491f86e224f448f4c1b885a125cae5961d0e151e2e06d807b05d21c2cb5e85470a824ec460d93f907521e2a4dbced5011238fa3c5d2732262449c1fe8180812b191c24b813f0d1a04643209557081e5af434f8347037601bc3c580fd05d2496c05894a52b8e025423f82e10a8e0bcc17789b707062932653c2f305de0bd417b89b704420602430c2f305de2182532c6412eb1071609f8647038a19245328ca70392313c34f85fb239d329e53281c50c9204fc1908647194e47846da8db71fbe44140b681310e821cac8e781bd03a21c2c85b8e9f0d6e1b7464984b72dae4532653ca65038a0a1409f83210c8e326424b8ca7088e33c40de8d0122163f9475190bb02da00e4666873b0e821cc439580112b2e476c1768a3729023d2a680cca70c8e) (q (ReplayFast.packedGroup 6 0x4c441a874084833f0c7d98e311d8e0904116827526291b2e07280df1c41194eb278fc68ca307cc5a645cb9fae418474b8cab01123d022ccd0ab216242947c690af20223964026827902125d1a234c6530baa1942120cfc3059e3b1a052d19f074e43fa001c0a508d2000c36a86cb053609042d6813f0c8e07242cc938f10c21d4426495b30d3e04641a393c104765cfc3db85cb13221c123a8c647048211a42cc80a50362071c0e4800305360ba409f84bd0ea2309c2fd84350f8e1234673459988d2000c36a86cb048204fc2cc84c910db4c1c08c4599814a06c40e381c908d2000c36a86cb06ca0a6c12082e9027e191c6d48419097a1d4461385fb068e033434c85991142264416284fd076a110403a89788b330574983841910da16fca8b83b90b321bba49fc2f305de2952436c92b0c8e21b45e9854d020211dc377486d925608a463192552da61bba382c54b0e090296052800308d21b2c12085ad0c8e21b49c786070dea4f0440a87952e5a33a2436c0a508d2000c3658241260d029608c80a48ddf15243f78cdc888310641da83b90b7e0fba052c00308d21b2c36a94011b5202943759353066209049e08647092e4e22052c00308d21b54a00893f0dde2284120846900061b2c36a94011b5221b41df813f053616b41748c27068e02940e984351a2615cc19185bf079a09b468b40a588d20d94001829b0daa500420c88a1010a0efc2d680a5015e25e41e682f3064615cc54a8ab308822b12377c24108d2000c36586d5280236a443686470dde24fa66ed2192012423c913922307f62e8a49fc3bf19b921b6174813f06420ce419881d1037a4d4c67e8d5b197224fc69880eb199a022ca1f46ef8daa500414d83bf0b5a0ba409f8c27068e1bbc0e984351a2615cc19185bf079a09b44368d1792f2026416e4d1394f60e2c56246ef827e309c1a382e90d1a5294377826d05b91bbe20c85bf0c7e0ee4afc84790a921fbc1d4913688d311a40e486ee99e30bcc6734ce985e60bbc5284ce785de293a66fc48d090e2a32377c2410601031e06381048b571784af4806912f111a637785ab04824dbc6278469000604fc1a482950d26107c43089912dc2153429b92008b5709046278693260e16aa43ac2f31fe23aa483985a31ea516ae120936f0b5619142a487ef240116ae120800308d204fc1a4841f052a0ba46278693062e16ac377887517a603ccb764875932201449d846ef84821b0e174914a8b570a542df824c8b331a4c31f969907ce25f4baf44698482000c09f86db0b321a4c1a28311184d090600186d104810cdea5889788483000c3678240861f15e430d42418482000c3238b3d0dd621d419b86c30b4a12b4187938f05e60bbc5278a55105e294a187c24110ea0cdc59e86eb0006191c09f86c30b4a12b425884af0d360a542d682e90c86329c179886d0b56093419182310dde0b842348a9515662afc555830f1bb24e822d5c57b048e30ac01944698b8a16fc2d5861b08d20fb2653d27b0b7e496a43ad745000616b409f83450d3e50041df8cdd10ea17346534cdd8c8e4e3c30386f5102a1e9417982ef149e295424693ec90eb04fc1a2869f000650041df8b3d0dd65d142d6864310ea329e17983230ae62a241bf8a7a911b42540f0901290f33b0c7c481df1ee121d634e82e90b7e15e41e6826d185625e445082f310db21d4436888d105e21e2615c2af27260b8259ec6470e152ade0e9818d03520834a1249b7815e25e20e2c6cf0389090600186cf0006071609f80958692313c34f8295184e5002001c2e9027e0c840e28003136e02544af8b3d048219248018eb70216039c09787410e56339caca833922d109061908ebf2016039c085812f0e821cacaca82b722de0ce49014095812a000c0e2813f0c8e09043248b3d0392324c369906d1fd247c4060874102120594025828508161ed443b8c4b099e036c7598ab724b90bd630d85e0848302540e289b7027e0c843238c2b01de2cf40e486d319263fbc12087410e56329c83882f510ed1696a0085a50d41324e38586eb0d6e0d8c3698187192623dca00815902ba08a41038c8f0a01329e203848b1d7230248644c93830e550a647c057081a0212615c9b70006071409f8321218a4004085812f0e821cac59e8eb501ce56548fa82b70672459a59ec1c7012926de0d88095800602541d49264915f07cc77e81df202d218e136925b068d1cb600587e2812f0a4c1a34095812a1b4c0e2409580060714174813f0642025c59e809524ca1cb419c81bd12be323c324828520063adc842922108165372396d2652406192414290032442102c6154095967a025c00181c5027e0c8443181d306720cc44579283136e02543968fae915f191c19080eb115e19241428ca702da04c43a0872b192621dc205925f080a203c9044c939c9e40fc6499016994f0a140758f971c763ff47c08fbd006e102cb058729192522be45782410e821cac65385591d724324649916a994f431475a8c9322cd218e59e8097000604fc0de8863250644544dbc649050a40bc7348fa901ce21da431c9b70c92218a615c0eb10ee41b259ec09700060714174813f0642191c2ec926501d62cf40e9895f0672323c324828520063adc910916902da30aa647cebf201633343a0872b192645ba59ec0030c8e071404b85d9037a) (ReplayFast.packedGroup 6 0x136c76a45a1890e1234a3e41998a1e0b040cc816d02621cec3988e990742168443c8f631e8a3d5477588b5850e2fea43cc1d52902077c0f384470a9642022d0c16d02621cec39888d71e9d0e860b68131072e05b409887410f22123c24683c91e99066693c8d1f03320e841cb912d205e366c88243a1818204c41899026872f1cec3a087310e56360ca4041999cde398c1438cd4800b191c04e95370fbe0bfc09f837b037a001436981bd0582130409f88790da606f426083210332042c097873b0e821cc439587c7072d066685085a102da0e82002c6472a6e1f7c17f82c109820014367819910f33e6c7d890031c823b5c7fa88d9290e10e20ccc6cf05820c840cc816d02621cec3a087310e561f1e2d088d91eca3d5c21c8e268b43431c72e8f010b42430a0ccc6cf064239c48859121225e4284045816f074258aa002c647060e036ca9b87df05fe0b0491584c1096e34240cc80050ea33ec47f2900b1fea400c720870582e6136e14384050019001626084b70642191c385850d0d8a1bac68382132dae119c68e800510f2075c4ab40059f72136c2468fdf1f7a3fcc7679001050e38ec2b88405000a4c5226dca0106fe27ba233cfa924f23e847b98e2d1f5e3e94181c1691b1906666848647060e036ca9b87df05fe0b04190819903ba0d1418181d508ce42a493d88b5246a17a4b6b84db0d6e1532233d26d0072119c0b69391026209ec3a0928b081210149054467a4f239c48859121225e05bc13c800c872f39c41cb8c09225d0c0e18190a1021604bc39d87312b4e3c62181c16d02621cec3a087310e56231c24380bf1eae389c21c8f0083bb1a4c36c41999a12191c18380db00d201f4a9b87df24560bfc190870b0a1a1b143758d070c861a84b6b8319062e161c30d819905a209b4300870708ce5af20ccc64705fe1b14160819921a2077416bc1f303ca078476c41dda1a2191c385967f03ba0fcc2238ca283bb018409887410e561cec398870511b235bc3a89623022e12341ae8f44813b04fc14c82970f8e1a4c36c864709820a6414885870c3604fc3e3831706321a7434986991f72362c0de807b03a20a2c14b827300da020c17f83210e16143c286967f0c86066416b9759013a25f4917937f03aa077455383031a3a0e9c7ef8e331fb6123c00641dd83ba05b409887410e56267c1d38c9d195e588c24691df00224762657cea100223a7264ec0e509223a7a4cfc3a72026429c446c353022d0c0e7c48fa11ee6044468a41dda232334c0ee810b025e1cec446902721c643541818876911b05bc38f849121d2267c81741dda01a42444cf90948333191c17f870b2cfe3ee4160821303ba0fcc0a88447075e223464e8d61195e35b404583a71fbe3f6c24781989adb0e9c7194caf9f5249e466b8fa11ee63b147168caf02d233626b0cf8f074e3e22446cd5d194607cc44683a724f221dc8064ca39aba328c085812f0e761cc43a380bf1a3e350c6b78cbd891a33ba651cd611ada40341d39012993b07cc43c41dd8c8e0bfc0ee854b1282562a0eec64705fe0b0423b8c9d03ba32f46b48fa91ffe3e047678ff709a6138a64ecc9d0cbf088432f4c9d88ee35746b48705021604bc651873b10ee045c64e873124f20d4446c8f2a9b871c2c6e0c6b72d8536fe7188e911c922e8c7464dbba14642cc80895bd216136e639580ad091a47048a290592b7a46f26dbcd870e821cac05680e91b6b466482c899f22e936ce6d9922507fe48526d9c40907f6486a6d8cf391e7e35147704da79c623a5c7248e810da6267c7434bd3a38241648de8bd3236d368e06e80e91e71366e14388769afb03740248d8f1afa1d046c2806100ca470416191449b1f0304098817120b5137672c8e211c623a3c746810b011a1374aef4d8d850e00326c5c291052e0d226c4cd871afa3c9c770899f1e6135f63a0803701ba36146be4d87818204c40b790529b0b1cec3a087310e5657646c1c485029d36061b186dc9aff35dc7184d7da0b205946a64d779c423a547478e4901c635126b5d5a7290e12340a74cbd9c563dc47cb8f8f1d863e647ca8f8b006e35ac0b4858d197935be70f8e23133e386a382cd611ada4074809900f202a05bc3824d6d91be1cec39888d71dea267c77c4d619ac2390a6b5c0dd01d23bf26b0ce57133e396a6afcd5f01ca03b47474d5f9cc203a487b46cb8d963c1c06e8e609abb35746b08d5e9ad312342438a109acf225c7884d6181d2038c70e4d5f9cd203747884d5d81ca03b406f8e249aaf0e9c8cc4d55a1423c640f5903683bb077443c4d4f874e465a6a6d1c1002246da6a5c1d5298135267a08e9720c2037c04481df0176111c24b4d47a1ee43f48128d45881221da6a1cf45003a3baa6a0c0bf11ae121c1d38e9e9a770e9c7ef4d279a4e036c69d9025250a43c40848877069e53a269dc22102da04c439d87470e6234a4acd83a71e623a1c698c38711ad34b61d3919c9a530e9c8294d27ac02127cb6181a89a4b04242048d7c9a473d940ef90849a3f00e47848f111db63c5c0b7804b11be0a1c20493f29a3b05cc0b38f7a9a33519ca318f389a2f43e47838e611f3e409487e92710816037443b4ce7a4b240bcade90d899bb3d7c46b8eb097a7102c5d14b4d83ca078476047c785220a5c1a24097827e025c62747519dba3bbc41a8ee88e0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1adc36e8299060e036c17f86430582597c9159537037a1bac09f8bfb2eb2001447b88458dd65d542a2815c800b0c841098453026200142ac884503e6078480c484582621cec398873d007212342478d41108a27bc38c835d1e8d001639d8747000a0e5c7228e551572398a5fdc1d128da0d2255cc1ed00390336066812304761e3245acd371f3e43f4aff92711a8d22be7cf90e121fa09ec6a3477f81d203b47384705915e07cc44b8ef28b973ea47168fa519823b12229c16f02da059481343039992330a002cef31db63c240f9801c8003191c00286d30002106c25080f701b6534c09f84b70bf610b434680030a1a1b3418181d314ea36b46d585cb2bfe10d2181c647000a1b4c000841b29a612dc00183311b5a36ac35040058c8e000420d84a1064204fc00184c1096e17eca6980db01ee0014181842d0d1a143438281bd2a0a05742298d871fad114e323873b0e62114a382c5ad0c8e106c25080f729a61204281832121fe3d0423490b50ff61c4c2ad8fd7021621f466644539a9243fa181d1cd21fe467c8da8fd724da0a1c0b6803d080a561a002d7450836128407b80db00f6125c22394d3027e12dc2fd842d0d1a1304190870b0d9e1434362800503a6541453a8fc90836349a002c6eb0d8a0c840de8d091a0e5b5c00286510606361c7ea8f9f1f8e3f2c68e8ec7050e101453243038e761d0439895d91dc23cfc7988f1b1e6a1014a5940059d0e38c474a8e8b116a3922000c3030daa114c18186d3000a06c40e384c1000604fc1908fd71d2e257c085812f0e821cac3c8800123850c0e00281c90006114c18191ac8b1f3de47c681eb1d8d0c0e22980050392313c18b86932a0a5d140e384c1000604fc367850d0a2a143c55c86cf06421c141d98349049a15bc18143b39f9e47048d79199116a4162181c3210d9e1c141d98fd51c623f1c7e58f7908120c0a1d9c64706421b3c382870b069206246c387410f221dfc1d980f317f6328ca8782c1072e163c1438f3e994705bc6c3873d19a2328c8d54bfb9d2a0a1c6bb43b3831208ac1d9808503aa014402a8da719a23622382c18901b608ac04281d50e0a01546d34ab98c8e1b3c385834903120c8403d8273051208ac0ea8da70e0a2ae46da8fce95732ae47ea8fc71f963de4204816900192ae60ea81890642191c6c38d850b1e0824ae894250e87532c1c089c48e0b03a48d24453800a072409f8647074303fc6c58306813b014455c4005813a1b5404e86d3000a1304001813f06420e848e18fd721fe05b409887410f221cac74b8001a39a46d4204843b000258aa1d0cfd7037652944af810b025e1cec39891c31a32257c87f8f41090e0764a32409d800a000c09f809d0d9e3f5c00280030982027436783a1027e0c84229816d02621d043958705189e0d2418b8295049a470c2b7816d02621d043c886cf1d2e1d0c8da477f9d0e46543a1c40108760f22382c6cf037a470c26dd0b51d2e10e48da44538d9e43fa1d0c003018f07448d6409dae8a00142608003027e02746af819908a605b406381d32a0a0e8474b91cd2386467c26d91b48743357c0cc84530742142c8d483a70aae46621d0cd5f020a0e82063c13f00061304002809d1abe066422984b7037a031a229cfcf1faa38c47e387051f95031e0cc83210c8e05b409887410e56114c0638e9712be022c8e1962b2369031e0288321033205b409887430efe357c3858d110a1a1454362851717f634240428d070d42031c6688caf233241641b09174818f0c5c0638268995f0c5c190816d02621d0c3bf873d1abe031c1348ca320be45e41b0919c994700e420488770ac24112063c0c70c86030c2a5870697f7145c286827317f636848e091af1a0e101464ec87720b12fee13985170a2a1434190816d02621d0401c88bf17f615ac2b483f11b392fee1398d071a52351469644538332357c08283a11d2e257c2298cee8743191c385850d0a2a145c1d0827319a2267e02a808487430c840b681310e821cac39e83a10b1e053c380848b12af470420291ae90071cec398839711b242ba2c7ccc71a0e36c21d0ce871d1e388474580490b1d06666af90f721ea49e48788f9f250a255c730409d800a000c0e891ad027e000c260800503a206eca5290f3189e0c5c34e86930d320d24323870b1006143428a85170426027403d95f70bca17b47e48d1905c6543c6688db11a5242b49978c8c816335a48d2409da94a34641908647016200acb008273051209240a8861b0bc2190432986510072361c0b68d691a9a1d02002c1990daa191c0cc809d0fbe04fc00281d3060e54dc1d0899f027e1b4c7f8499f864205b40988741133e1cec39886470da60bfc160922b0a1a29d47a9839710f321e446b499f81b61b343698cb9098212dc09f899f068e5eac350499f866649b47558ebf1d6e39fc14093fc8743066400286d3222d0666323809d0fbe04fc00281d3060e036ca9b82ff058213041908c4f2a0a0d2434c8693062e09342b781990d9e3fc4463816d02621cec39883a11d51231e8858e71225e3c640b78751872e04c20ccc2c103321d44936899f02da04c439d873d0e622fec1d0c3a1118e352c6914bfb9d463adc7558ebf050e163a4cfd2792272442c7389121225e0a1c4abc16f00190666286850f0332119c68e8e35169a3fa42d08ec91d9a) (ReplayFast.packedGroup 6 0x1bac350831903760aac109884504310aae1df8009097a191c38586eb0d6e1a840008005000634640e881c506c60d9415586d1037604fcbaa830f11690aae02b82aa861f19441df80090dd61a8427e830f0a9635a48de90af1e7241648d484cf09c50c3e37583bf0012190423c8899076e16aa155cc8f076a26da0e2c1c50db909d602b83b5077225e40198247068d016642d8a56800b001414b86472ee6001414b86472a6e001432393cf0c8e0bfc18782ab04ea01640028001027e0c8416083bb08721324348886c887312f46d4859a8777356c65c8cfd02da336c3a88e02861f0164000813f0776191c17f8275027e0014187833903a6016421c811b02fa0ca40ae4439827e0014187833900b20a5c00083290dae1adc35c886312561bbcac586450bfe0b9a187c059000a000409f830f0777132419bc6910dad0c3e14b8647060e01f4915830f06521b5c0ae86b70d7200bc49583d10b0622643f78549244e488c2ac9136861f0a5c323830700fa0bfc19486d70d6e1ae449586ef2b1622642c195f8855709d402c8005000204fc32386990d261a7434f8331062e50040e986d706ca0bfc1558053058a29d4106819d0a02254c22042ab8c8e0a5c34c86930d3a4c1c183830f00d20aac22083b50c8a0cda155c69f0d2613f4377897d2b1509d60028297017b191c3ef4059800a0a5c32393cf2a6e191c09f82750b66001402c83390e161bac36380010b4a12c41b284ad02ba12f436880bd055604fc7f585591fd10aae6ae92831c5a3ea47628fab1f5e3dcc7d2808902d6054621d962b001a1ca42da939a817b191c17f8647027e09d42d98d5d000a016419c870b0dd61b1c00085a509620d94256815d097a12bc368829706420b0421c816d02621cec39882ab060e01f40a883ed04d6111c04380bd1ea215647a742ab85560eea21cc2ab0582357425684b1095e0c8468781310e761d04398872b07760c1c03e815107da10e4135844729463c4221cc15107da09ac2238087017a3874b158f0c8777190cb5e886305cd0aae2f682ab2bed0166323813f04ea16cc38586eb000a1b1c00085a509620d94256815d097a12bc368829706420d1c7dc8587037a0bfc18395372cb6186c160807d00d2036c1dd80590872118c7fe90011f023ef47fb8ff30ae2550221cc5cb1f4a0ec47d340598fa605b4098873b0e62016421c8879050216d481f916522ba55048b04879a18a23647b144398e821cac2ac8cc10502483486484391d7101660b681310e761d1c398874109be231c02c884d195e56a443c8c911dcd0eee1dd815107da099cbae89588fa74a0c68781310e761cc44b48ca310ee122c3b0c0491db516ce0e8946d068d09d60028647052e54dc09f8001000a191c198869f2802315c14b87df0bb209d47d18fe9027e00043238005052e1f7c231c5591c7a3b447c181df0b4109d6323827505fd0e86323874284eb191c00282970e161b44000869f28021f7c62b8d5d0bb20ccc19886c7027e0c84160846307725af427e8863074205b4098873b0e6216cc13a8bfb1ec6420c6408eb484eb15645a68cc104ea46322d9c16d02621cec39880390ec2137c46385b3109a21e47b144df8e82156445f8f5b072e3aba231c6470e160b0400282970da2000434f94010fbe315c6ae85d9066204fc0e9833306321a7436383210ade0f342c183070bda01a44bc8087033a118c26f88630b16309c0b681310e761d14398879d0fa601946618caf0a12132c9ec8447017a3d8c1408f1e99871564660828123f5330673d83971e411f4e0b681310e761cc43e988c7195e102c8fa4caf9ebe079466e47d382da04c43a087d30ab2123c2db88772111309e6ae92831a1e04c43a087d3184e328c67391289947328c1408e6f072e3c5a651ce5f072e3c0a613c5b70301137e32182e688c717ac32182c11aba0c8432396bd09fa2264431854b074205b4098873b0e621d84032846317f6137c90f8ba324252fee140827b2279118e6b48559169a118c7b44b4d850209ec89f476182da04c439d87310e8200e43b088c7109a21e47b180111eb1231e43b848b00923baa3b0c7610ab222fc8c395b722c50e8694190d119ae343c24540058c8e04fc00281c907411f1e32096c32cf5122e01c9586800b191c97c8001000a122c627877f8d261b6a245c001000a191c09f8bfb064206f42459537189209cc14c877f1f620e9c7f2477f8efe1f1c1d391e08f8f1234247855929ca3aea3bfc039225e44cc87790a125061dfc026974e8917191c17f82c10642122c863912f1eca400c6668705a93e2362245c48b1f623b5c7cd81d9195d122e9368d5d0c8e0bfc16083210072231c0b681310e761d04398872b0f8e122c94582730db61b7c3498c270689122e203848b1ed6053c75d4005800204fc323870b0d6e1b740028c4f06921a7ca0084190afa307495583b9282d001609f80050e0a34ec7d447058002191c38586b70dba001414c830701b60bfc321965f245654dc0de86eb027e2fec1908ca30582114c098873b0e621d1c4b487051a82350a4b4d09b1e2225a481740058002191c38586b70dba0a6418380db05fe190cb2f922b2a6e06f4375813f17f600145a68ca391ee2114bac4b4d8582328c5a68caf074e3b22657c5a10ab238f2651cec51f1238b47b981eb1ad5001600086470e16)) (q (ReplayFast.packedGroup 6 0x1fca0a2c6471d223a3c64f8d771d2a39647458407138a0e542a985b52b4e51941e482a70fd102b60018005013e07240568f32826f01746d18d7e8163027c0e48005000602c2056c36306ca027c0e4813f0362071c002800100060c84a0085a5066602c41148c8f1afa137204ac13f0d6e025436e409f826e02b4323809f092e111c21680050002000c09f8321028a046434691c91b5a3f5c6d58f411d2e05c4098873b0e6257640ea9754828b111c19092df239243fc7eb8f4102e204c439d8731031a079c0ec81452395063606f940b28ca0516ae590b4826f02b4323809f092e111c0028001000604fc1908145026d058e0ef8116828b02b4323809f027e1a34aab8691263504de87f8fd71e82418474b83c303be1cec057c7312bb102b6323809f085a000409f80af099204dc256815d000204fc05784c9095e04dc323809f092e111c00280030642058c368818d0d9602b410d81d3028a01cc0f08ee0828b3f2419080391b1e05b439d87410e7a1cc4172826b034606740a242e585ca3cec79a8f3f1e4e100c2b042e5809257647488e8b1d023a5413d95a884370c8409f86cb015a06f419c86510446086c6c78fd11f963b1c7ea8fb308060a04532421b8e761d043988dbb28ca3cec7708f351e7e3c6c02584030585063624b813f09920464320869b0d2e0744aab80fd081e178430d91a1234e41548d1856f2a81058e3238001027e02bc26481190d3e027c24b84470902001400183212a06326462785ad037a11a405686510ff61c4c32084812eb234a4329852308be33e42ad84d11a9d02be04f80af0c8e125c21680010e161bac35b88f717d502be323809f18c6036caa9955d097a125c22380050002000c09f83210e161bac35b86a124ae0c6405781d302c605140398f32828b05147e487350e7e363a0b1cdc3092d05160d4808701763cca057c647013e125c3858145064204fc0018001000a111caae8c6301b602b4aa984bd0dd61adc3508069090206f41988651042602bcb5041458d6e1504bb540af8b5a11a43f987110f424aec1df80af1c623e347638d011ef251f41728609087a50d42148144815f0c846c7873b0e621d1c05794290dea28b451993a1142d02be1e685bf12f2590404380bb1e763b843c18f36815b39847cf8f071b1e1cec39880732bb1027e0008003000a0ad4000813f0436132408c84ad095e1a7c09b8003000a0c8405686d106c60d940ae8163068e02bc0e9818d04d6543c946809e831b3464457830f236206347188fcb1f8634047ea827b001906366c7816d0e82156479d91c722ee3a4413d8700815f0d1c0ae832103761944109818d04d6496c05796012d7a0f84058418d9a3222bc0c6830fa37a3f3c8e09175081605c413d88c6831b0eec2a58447031a15647e8418d9b1e1cec2ac87311e7642c4aee905a82c702b4000821b026e04fc26484ad06ca05743688003000a346419081d1037a0ce468b8223020a46f47e791452382102c14088c6820b15642468fd1216233bc74840ad800204fc10d84c902321a4434f80050006313c36e834503a206f465384c90d3e1a4432386dd06220d1425681371a320c8408280531216057432981d50432370c04081630262063437f83ed0e82502426e872b048e02b449e418d876e3982082c105031a194410985992c12137404586531b1e114c6db873b09c6123439884470871086e00180050002086c15ad1c921fe0aae2ac91c2843700141558105077e002425e8001027e191c38586b70dd61a8492b8319062e0e5c0e9821b056a1b4420c8d1b16b62a7455b8597013d0ad635b96a11b020d9464796bd10c5086e1cb83bf001212f4323870b0dd61adc3508317000a04fc16e821b0da210641a48765052a15f41da8241ac66174a10dc0050c8e000c00084bd05560e5c16e813f03a60efc004870b0dd61adc35083170632495c0828d1906425a846c083650bb257fc64788b509fa0c3c0ea8dc304360674b3686ff056a180430d856f079e09040428bd3073312342438932861f041437583bf0012191c0d49601079e186c3e3854b061e0eec0398f38872f0efc00484bd0c8e1c2c37586b70d420c5c18c8005055604140018001027e0c840de83312d4210642318399051e346c54e859d04d2162c2df816305820f44afc83af2b160e5c0ea84dd076e137c7e78f39100604c226fc5a10ab23cea1cbc1610996138c26f8131072e43dc74788031e71137e7cf8f8d03b23b1a1cbc03902621cec3cb839709be156403283db23710e5e73083971e0d0e66190813f0006000400284bd0556191c38583bf00121adc0de86eb0d420cc4b50846300a6106418c8d190ca60e640ea82190a8a370c37f884527b201fc0b1940909ba04c41e683b70e8225e439580ad810e02b42468d56873304fc0018005077e002425e86470e161bac35b86a106620b7419080010556495c0de96a108c60c64baa816102c6587422084e3073243dc85781d91e710e6632394cb07322712271c4dd076e35a46ab446388321adc0828d19031a19441098a9d0b32194c6c7873b0e821cc4395830f08c6323c2e683b888c713f426e854b011602b4223848d0873576479c430faba20c3a1ddc5590aae47121dbcf9f1e0e43dc6c28130861f35a48de90f70aaa46fa155c6470002074438586b7038a0d941df8009097a) (q (ReplayFast.packedGroup 6 0x1b3c37585030006130c25b84c108aa06342c38fa9220a44b486c911b064e15c45a48b5d16da33cc5b140958a361cc4a4040678dd61a84b6582390c0101862c68b32800b145c36286d30a2a143436786eb0006130c25b84c1031a001404a806704e6033404e8061015a030404f82811e3a03c4739409f9e9203c4750406180c209fc143809f1cfa3c8c821813101e3077c6c2406781da3ee408680f10802019c7bd8e4b08a60032033c40101da059c0068066821b03b47dc8587000605cc0868401001a019c7148e471ca60c9c2b888cf0915019e02588770e36019c71f8e2f0f121e042b885b7078e1cbc2c583af07e238e2086c48f021a3dfc726903d064e1234a72410d81da21dc71b81531f2606f47f3409580061bac25b84c1031a130c32381d1037603ec0a8809504e6043494d96030435025607d815101da0254078840103ce3dec823901308a6013469a41e790ee3f62078cfdb23ae3514832409581f605447dc8095294a03c20e2c04f009a412a078c40102e603b407881e7038a3dd469a900e83cf01340248ede838b4a2c3a095631ef903c60b980ed009621dc3878731090e3b2caee8f90812b0904a52817301da3f9c43b80951dce01242454005890249e400280f1038a442414090d481e3124424092790302119c2298c2f10ee079a002c1d101f600140a88fa308a603c2120c40923d1086e04286a12cd2008c18f41e7801a40aa0e2c27f050e43720c6d47705225b6c125416380961d820a8c055051602120a2c32720410416a248e5e81e303c4880832721ad03c601c81310e7a124443b81810ac2408a066c0cd1fc60a047da40cd84fe0a1c7df40ada0d20a0481c409f84fe0a1c1ad904302c63c8a04ac32720750016139899f0605000e323813f00060004002809f012a02b40668449056902c62ac90fe815b025404f864708921c2c3758095013e000432386b711ee02b424b80f7146e10fc23285012dd61b72056c095013e001400080030c8e02b487b94a50bb2355a056c095013e00140008003027e0c8432380ad0bb203c4058818d1fa103c60de81e6816302c40b881310e821cac10d855902a23982058d0f9216232f474840ad8002025437586b711ee027c02880f1012602c41b28363010a057425680ac8163000435b81d1038902561908003000a0004323813f013e025406680b10362071c7eb91c31d2e42d46c780e90e821cac0a240cd892e03dc631846518361322058c095000a000400182b4812b027c000813f0c8e1c2c04a849701ee318c23284c90d22574204ac005000604fc06681c91f92191c09f80cd013e03cc0e386b70dd60144002800100060c846c78741012a0d941b186d110be02141048dc30e0e0fdcbb5942529b217bc06a95bb010e02c421084bd2bfe04148de9059174646da082c0e91b71025600081c90129033632386b70dd6027c02880050002000c09f8321294a04140ea8241037a02640f38363019a247a120cd5f04d60b946c787410e560902172cf9f1f1a075c7bc426ba1ee42bc0eb90588483086c0a28e6103ae392210dd0b10ab2424a082c0050006000404f86eb0d6e52946af813f0c8e04140de81e706c61b44066821b041e536443188af077646a42aa91bc8437014404c86b7123d079e09f80990d6e1bac0289745189e54141a486dd0d3e0c5c4bc850b052a500405683b5079a509412041058642000c0028001027e027ca528104828b1234b1141059abe079c6c787410e561cec3a98105028a042c0459623032a123482c837f022d079e7e88fcf031b15647cf4145a162424c2ac90ae820b39840828e8e815b04fc2d283cb12f1027e09f8647013e02b40a2817b031a17ec24b8691096204642c28c00831b02b404f81b1038e00140008003027e0c848e491c31fae3d0485a8e9702e204c40f88d84829f07c40fb9010828b02b404f813f0c8e051421685fb092e04043488119248e08aa0a2c0ad013e06c40028003028a3d0485a81eb20c10516056809f038e00140008003027e0c848e18fd71e823a5c6c28d8e815b027c0e48001027e191c38580ad00a605ec6498c4f2a0a0d24349869f02b21b74a008229052a4bb2056c09f0362071c0028001000604fc1908647015a10b424b8101088e128411583f7081e07542a38dbf028a1cd4aec8ec71e763b845d18f36828b1cfc3a58d8f1fa23e347bc8fcd1fa605ac08884cd029102b604f81b1000a000c09f80ad0b1e000c002809f038e06c40568145027e00040e480950da204dc1908d8f0e821cac0a78f391dee05462468c08829f1cac35b86eb0362053c0a884bd03ee415c21d905882a31b442d2833303e236ea0a2ce211c9207ac72c40b1909a36fa056c6b70dd6027c0e381c9000a0004001813f012a1b4409b80ad19c23f447e78e311d8e3de47ea8407006e0224024816b02a23f2c25e95ff1f660a0466c40ad827e000c002809f038e191c00081c903620254368813706c60c846c7873b0e821cc439580ad088e02c411d83330f1a203c0a295d928ca3962058cdbb28ca3cca056c321000600140008d8f0e821cac04f86b70dd606c40e380ad097a02c40a2cf391c423bdc2768f34816312f41908003000a00046c787410f221cac39d8731027e027c0e38137036202c4b54937b028a57640a7808911ae3614311842525ba18240558d9f26f2) (ReplayFast.packedGroup 6 0x1b414882630bda17e42ff82af127a019c09a829d031a0eac5998b2b165e1eb459643b3890e2cea1ccd06306a645f21cac487173629bc3ea8b98853b26b41bf81c1890e054e2468b8a8263145410482030a4608a40c4800303820df41588131055a0ecc17141318c8e08a424f81d5043e000c17f8271026206340a9823b06b60fec3c3938e82a7191c17f829d132221841ca88c48263000c15a8491026208ec1f841318c8e0bfc14e899110c204c41f64143853a0e644c8413186b20e1c829813102a6050c45443ed890e238a1d9c1512b250c0e36295d1000a14541f686c508320c0a09bc13707650c0e38385f52caa50943238229093e1d0c18144219fd247b48fa906d23e63d3c75283ff116d0f661d582ef07b22b3220cc1c900090fee1f8818d20b2045c7e743f1856a532c1c382d705420aec3b78815296a2e7c2428b9487db1b14a1294ba87b345548fa857123c90f4623e8fbf10ee410a1e3c019072f19241cb431386260014286945686271b3c00282070dd61b14bac85ef19650c0e8e783a5234900163698004805b00cc49e83bc800b001418984e1060605fc01686eb078e159c44143cb877654a21e3c00304a10f0eb5d864e8607001418984e119fe0c0a1ddc3a7239d0c0e00283130dfa21a4270817f00a61bac00186470a8e057408e94f31156125c1be8302815b0ea40564311aa520ea46ab40ad815a3f3c8db8311215d0ede0bf8a748757473c7f4832722a90ce619c8fa8872f11f48ac43959f9e4664193914486b7181c30597168673441419390d8863f43dc0ed90ae862700140bf86eb0a1a1b14bac85ef29e90c46027830f82da34d2181d35d056a3712176c039007a00dc71b4239851a09b210dc23904350b960ed81e120210b5e2468a6c856b121c5a1426ba986596a120c3bf001257e49ee423981d6357a10dcd5f01de039c73441f385de532a0f3d67f274649820e2d6892f860c8a0ccc3fb07b106360c69067069a41320c6c34f06a645fa006c2d700190496092893a830315ac4ca416385e629a2078c2ef2ed1033644b8eea817f190423d809f88ee10c41f8409d80960712006c1f31de607dc806400580061b3c36980050982027c04a8647013a03340068162812b0a1413e828301e2453a006c6d30d9e191c00680bf080210140c095d301ee0eac7509069012a3d220c0c3ab23bd02fe05f83ab20c902fe323818d2ba603dc1d58e9b1e8602560ef82f305de108a006c6470302003405f95d3092e03dc223819907563b8c024809502da130c68e41998756392a05fc3ab20d21924833400d807a191c025816710ee0034ae9849701ee111c05f80950756130c76440bf82ce012c38e873503c20eac17780bf1c45003643b8167033200341d584c31fbd06661d58e9f0c923a820c0c64703020664832907902e6192483a95d3092e03dc2238ee7009202520ccc6470096059c0c695d3092e03dc223809507563d0a0c6c3ab23aa19248eb418187563a6a0b1c647013a130404f80cd000a1b4c36792850302058c93c9119080a125c51b845f206a39bc78b8447226a0224a5584c31f5d058e36786d3013a130404f8647019a00149428181031a066481390350c9240bcae9849701ee111c0b18edb012a130c1894199a50a21dc0cc816909863e820ccc8770096191c00681992ba6125c07b8447012a130c762419989863ea20c6c181007a191c7318e6f1c8a1924617804b02d239a4716871d2ba6125c39a80f7088e3874aee8e55036a39920c0c6471cce40ac88f9103009605a4324911b2ba6125c07b84471e1a022404a911908be4474b3780bb12de1cca04ac089006e1c7404a872905da02aa066c0db01d603bc07395d31cd1027e261809e815b03344ab409f8982027400286d30a2a1b3c0018647031a027c7e3919520a6467422980c1080a012c3a08877058603c48a0409f8c8e1454002809d031a130436986cf0006027c0c081bd1f92415443b80ad080a46820c0c6cf0da6027c1d38180831b036c2508d5e830306647cf90f52126409487e95d308a6042c02584052a19027e078809e813b073404e40f184e654f466840cd880210248d9409f84fe0a1c8a3409d800a1b4c28a86cf0c8e130404e809f019a03c4aab8fde81e3191c1d595571f9d033632380cd01e203acaab810da3aa419c8ef8405050a21da078d5572331033632381d12aae033204fc4c1000a1b4c3679285013e43c47d0910905ee33aa04fc09d0a2a191caab80f0813b130400286c50da61b3c001809d021a04c40768453013e192483491d700960424200871f04e609f4668953d229d027e07686eb20a646540a98d930096042420084b70e3e1a8413993de813b027404f83ab03a23f2204fc1d1013d0276240928524f206340c080ef013906367cf86491f5d060624081810c92351a0a9d053228246740258d2482633f1c3248fe2821b43c4324910881e340bc7d480c10e761d1c88781b91572426a04fc0ad01da19242048287013d03361d591a4815b5a148d5409f90ee415204ec4911a8d00160018647000a027404f84c3019a1b3c36280ad0da6130422a90671fbe477c8ea914d0a263a7a066c6cf0a2a1b1428b80ad0da6130406681cb08aa473a066c0fb02a2555c8338fdf23be47545fd8405044a21da056c6eb096e063204fc3a7013b001436286d30a1a)))) (q (q (ReplayFast.packedGroup 6 0x14402b847686d70c741b589888b0b0be417d80848b034bfc3c2457d86fe2eca2b0c61309061e1a29ac38d13bd146637a85190de5146e24e86f3101a1f44919853c8a271834191450b96e62b4c2c88b3689db28542418a2289c715c4122419980a2066226fc1892605137632182ad025e0b9a26cc60725621e4a266c6070f461e4a25ed3090de912ee310861f148112e616382cb1e5d12de9dc86f4883310640f681f11de1106678081f7203d053e0a7841889670ec41fc83da894f1cc446b41d983b23c3c81681eb213107660ec8efb03be40520ecc1d903ae3ba224fc7f90f761d32233c11108cd123e56e852915cd0fbe23283ee88fb212c3908a2687830ba41e0430d861a1c32234c0550b01119e0b387da88c7181cb96414b82ca052a229c2931929010e20d8042889b18a425944498d4a5e6a21cc6c11309108637684a688333b840f68ef680e701cc77081e11e0d0fee390853486030e1c1c089ec814b0c0405243ef81ee5e8a0f3c1e707dd0fb62a1847687b31bb4a094145828a3dca1e8c3d10a6614a458043d19632149c58543cb811a2f52031c0e900c50f1eafc83b9249d0f062f985ff26fa218204ac09523360ea488343bba63e14bcbd743b3876603b407591be876743ec077912a87570bbc1798a5284a703b406f8f6082870a440a1825287430404bd14397889a5e4cbc8439584a21e9a1a4c3ff18950006000800528150cce30387a32df50bdebbc911680530cf4a8d4001805206dc000429d8d6e5b82000c6b7000a0004b70426fa0c245ec4468fd6800300043238547092d000613786b7000a4c1c32382ff000a00a400086b7033e151c98382030daa06f41d083ca80030004137c6b704dd0276198837c800300a40dd8029041e0ccc35b80050e0617bc2a393072bce1bac36c84b709820bdc35094ef033e06f400083571aba191c14e82ff086a3d9475b808901390cce01480050d6e000409b807b26ad0c0e18191cc86271a7434d8948860745ec2c691ba81f73c5c84f81eb206900a628a8647098600a418181d32aae145c35b800501f647dc8d686490d861b5490143038986071c28b8029000a0c0cb1096292606036c9fd887523590c0e32384c3096e17ec35b8029000a5d8c9839441074247da17bcb910b0e0ccc14993de85eb0bd485081ed206d0bd60ed81e1203d00a60e7802881f703ec44e8044851335541448f0103be407a16bc6a10db20cc49ab429da99626b415a8c1505de1dd466f428983b2075c77840298d6e00a4137c0052dc1066607a8044815b36cc43b409da10a400c6558eb68053000400297630d6e4c1c28b85150dd61c0c2f285ef053a0a2402882092afe084406a8085008a00a413984b709821a849cb8647092e0014982810d254a027405685ad0daa0c44a6582d7056902b63238497043609bc4af819901590a2600286b70e0617bc28b86eb03920a2216bcc152dce0e1c16b429d8d6e001438185e5260a0004323807b06fa4d5c15897b109824e5a0ccc19903e60c3c7eb4289a9ea084a137d26521fd02fea7580be84db07b4849426384da0b8211bd25b04da0d12119c3a521e5050e0a1834282c70dc40d28cb482871aac1a441258d3a1a6c09241378312581a098c3bb221d04be145826c821b10441f94095874a0e9c87d4067853254da00ec8e513da0e144ff40058da6143420c801d062600140c486eb00061b3c115930300f6036c08080f301f2019cb3f95e1098612dc26081b1295a161c11b80bf025e3fa409b83ab021a02544a591e502de0c8c52f83c1118d04beb3f95e103ce0f1c09840bfacd209a2033c0050312007411580f901e60404034807b26061b1428a86cf08320c4c10f86eb0006130c25b84c1036225249ef8587028602fc2918067026e0eac4a5816328a60c8a033d3df028619040979669254a334411983d100cd08ce1f8829c825f4ec4375826f0f7e066417b812e82870fcc2a58143084107064a0847882870ad41cb8135a286464c1938fc88263123459c838313c504be2468b7907022b5a033c2f305de292200ec313000a062410f86eb0c8e08a4181852304121bfc2a385450d9e00742b493d30d7a59fcb5e849f1322054414493d904ca161c17a806703864f642c38647026e4e3ca2987b680cf532c1c381c0803b00140c483030a8a1b3c2a386ff0dfa0824101822903aa0c4c37586470a2a127c0988067028608cc0c69255003a0dccba492a4803b496c02a8003072a0b8c13182af127a06040198107026a3fa41d5812f0e761d1c836801d239d0e5692d82710ada08dc35084b90976161c1ec91a4846707540e18fe9022e41b20a1c00506260c0c10182090dfe151c2a286cf0262019c00181432bc20b741d08373056206941ba93df046617b4159806d196248d217bccd1265e136417b864910ee41c20a1c00506260c0c10182090dfa1bfc2a3854503121b3c28a813100ce08a437580030286015492a827307da59a4aa282e304c64b14157893d030200cc09a8395078e0eca1cac003072a0ad21f6c2710ada08dc15886a109760fb41fd83b386fe0eca1fdc3d107e3592482a43ed87da2ca41c08ac687db0a741e8c2f70c92123c1e8429d9e6641548568c8d1f91019e002831306061bfc2a3854503121b3c09885150c8e08a424f86fd0412080c281800302a20bfc18382e72cd2) (ReplayFast.packedGroup 6 0x1434221413380b614543fb400980b6070c0e381c50ada159c34e834304a21a741a18009077e365c6728d63194a5f142d98dae825b016c00483bf0d36246a08ac68f0d2a0452092c68f0bee17e42b69367127604944a98d79040e11fa08ac209040e0c4a087c1c900b7016c09982710aea043c367811509860154029869d0ace5eac1a2935d118a234462f8dd0822b15d42618575021e04cc22a8575021e1b3c00483bf1b2209c4099805b2b66145428b85690ad62a1c09697ab26ba1a741a2856705be161469e8ce5195a04540b9848a85bf1c2c0008b6516ea2dac5af8845065e2d2a138c57500b607163698dd2826715d4087805b0da65692087cdd300b7073c2ba868f00b60714099810f08aa1b62099c5690ad615d40e2850d150e106c2f785f704e20b7c09987092a0104ce09985f705be06f42b4856b0aea07142868a8704e21b3c2fc85670ada109c6ed807b2e6e11fc1288321277e0c3c7078d511b4a37ac4328cf4861f14dc067856485bf07440de82710aea0714286805b0d1e1a5416f870907de145c24b890b0a8e057c18942df837a166409985ef0bf2159c19d927b05c237849df856484e3016caa841c580b607140de869d2f560d142fc895e838b15d402d81c50a1a17bc2b385e70cea06f4187842724f615d400085ef0bf21a741bc82df04e220044078310884f016c0de833b8bf21a741a2895e861f179c2f781c50cea1a3c02d870b0db105ce0b6817319c507162ba86cf061e06f40e2430f8bde159c2f385692f560a5433b97a4838b016c2ba86cf038a15a42b5850d150e04b40048d591c0235cc67d8d2f1b7a09fc3bd95c4838b016c2ba86cf2aa1016e0de85750daa0cec0c586d30d1e15a42b5842728ea14346b88a871a72165c0e881c50086014c02d830f1ab107166b88009077e159c4a381c5061f33ec1878d2e884f15d436a833b0da615a42b5850d150e34e40e894751ae2002401e8d591c0233ec6978cb702da109a096c91f025a332a2bac9570aea3144347931d0db5255e4ab85752b49257e1bc837c926719ac38545758aea06dc2ba895f039e0734ac189330da225a2499c57512be0734ac181cf0d1e1b5c0879475126525a64c789489267002401e8dc91a4224cc6528d631b2e35ec20182b7009a26624afc575039e56424abc1cf0ae925266cb80090ace32946b18cf71ba1251e08a8d3701ce325a499cd3d02ea372248fc04f0092333a485c06f00d2128247bc46b019623da407c80f138923fe0789694873f119424b427184e20e7c0c8427183225ccc50542358bda08d413848f788de00b2172c619272d09b6172826d2049233e080926a8d871b0c86548c7881e555245bc2952dbe094242dc50d0001058e0b181a70065212e42d884a916b09ec00848af8652170435d84ad2b661434b8848ab807200f47fa44b9897245ec1678f40913b126420a84c884e309c413445c38bda4c8a138c5c304e10e661cc834f069a4122196c6bb0659225e2ce97c0911b4aec94b4875a3fe455c8f38ea7145d216e16388748fa747e442d87d289ef343427b488382aa0d9a43cc8791f4605c4888487982ea05b47f546499cca1924879487585963ca22b2c3850ac921b62938c8890bf12b4b8696b090b715542a9910e909b56cc9448500909754ec799484596ca14945af42b5856a50722bbc07b0aed20a60bd94f4901f0dfc1c094cb15c5200e1c38bb29003151c6e18cc48fd30e3c3efc38b158d182e292848d10510f0e179860b0786157a3edc7db1822123461e47db890e512a3eac49723e51f4e8f98559222516de2b885b68bbf129429285de8f8f18644d747bf808231ba23dc20708f51eee1758aa88f6f553436b447b840a11ea3d6c38f0f4f0e2c56e44598a721b9c31484588b8b4c9c99543e18c7a0f842e295ec8d231a4426445c784ca171c59247a1849e1b6a3c4c17d29e915961c78bc488b30f542b284a5252e11643d087c101660a7c3ee878905cd1e8e1cd87c08f4310ac94c97428f2f0a2cb2d478da3fa41cc2679200873718241cd444d87aa11322d0c0cf128e16823c4c25525391e0e8a886f10c2a0c8a329c3cd0ca51e0635c95148eeb084c23282168ecb0ab417e42d78db20d8c16b47619cea10ec8a9472f8d3e1cba3a8c0312c1911fe2f78ca908fd1d2e365930a8e8707d40fd900c8e5f25841bc40c1822e03041c384a70e751c861c6838307122b52051c2b301451c6e4dd837f137110b6a2f842d10021282346c293049513b66b484ec80b30164346470d83e207b477646c39576428202cc0590d851a3602c913288274e14333865b1ecd027e04f84132b31027e31b847b2b32170404f4657abc2195a336c66d0d191bbe332870a8cdb076c0f081e9203510fe081866d087d1b2e2f685f50ce91b0e89b8553225d08ce11991008d830ea48d646ab869e23fa34bc1e1211d104e20984768d1b42740f690328caf315417046538bda4e5a328d4b729a5144e30a85128c9f0e0c5c44649856e435a127c365049d17ee4c986d68be70204a4145d9850a4a2a2e9d43b276903f607e85e0893b127434545cd87162dfa2e5cf1503ee40ca2dac0f72e6d16ae32b85aa8b670c9c15b8a5e8b57198c30045a5a43248a42c691908b4318e4b7686728b3703ac0728e928b33106ca3f441f883e106c33c4597801210141fc8dee8b1f)) (q (ReplayFast.packedGroup 6 0x9bc830825d1e8200ec0ea85552396083c85a86c1045a022c1bf8e1704bd0296a5e90ff04de41840b3825d1e82075405291c30aae472c10790b5022206cc3a48147018e3a5c04586c106fe073c12fc9a304be1d5a0d9c1b3039a06cc393825d1e8252f487f80a52386155c8e5820f098a136a0d9c73d04ba3d04a5e90ff014a470c2ab91cb041e06cc85a43f983a21b02052d4bd04ba3d0401d801703160292137c25d1e8252f487f8211239600ec05285550aae05f48e480172385097612e90b5037a46b212ec25d04de063c05994bd1b5a084c167917b014a044c2cf856d2dd50976137808d03aa3f5c085825d0e761d4c1c08194867f0cfcaf0430382fa585a149c7350e7e57aa137d4bd21fe236413781cf235909be39a825f8e7e0976a5e81b321fd096e0c189a8845b059ca3441b3abd63f5a041c04f04e64a2c1fe83f90106472201dc03b06ae0536a5e80a48077031c01d4089836642d201dc03b233d020e26091b4807752f487f8e970526452401d807b010601fc49a917b045a0a6c8e6827303aa02247a0825b029a4184108820b239642d42aa91c904be09740b68fd7098a46d447787290ebe1d9c121425f881210141ff91c3236a46ec23083b509ca583212ec0891e8203948bd804d0e1e1c8c2ab838704be470c51b8302829b0754139807b010601fc49a829b052645248bd822d007652f487f8e9701123d0407291cd02ce0d4c12e91c92b7a1d340a6863f099e42d410791ca84bb059c0a08e9701ca0a6c8e6807b010601fc49a917b052609cc13791490076013426291b5080a4a2c38c874d0eba18fc12190b5036a10d212dd4bd21fe3a5c0728293229200ec03d808300fe24d48bd822d009a0a6c8e6827303aa0974830816706a6096c39187690e1e1d3c20584052b3647248da84c51fad097612e8e9691df3a5cacb8767839e10d212ec1d504e601ec041807f126a0a6c149914922f608b401d94bd21fe02247a08211239647342aa85572392470cb9b95d3146e111c0678cc50b4e46ec18188cb0a5e2c82044c0e522f601348e68089059e578c39a876729f209741a9858b0606418401a91c911d305d4b8747ad8f5a5a92008c2870021235607280df1d2e2346a528f409187117c9ec48bb88060ff48da91bb076a523a45bc16702da41849e58fd691170424a5983272b09219614d893088fb222c77643fb87f611f242fc0e501ba3c5242acebd1ce2155475d47618ec24552422cd1b2a7e1b723edd25b045e4a3caf6463f82220d4c0a343518c8a18fc94441f99e5e0d4477841df83be07e487545bd8ad64cc227ac45f09e9151e02993728a434f1cb50424984920102245c5bd126e57842a842198a42063c17982ef149e122c54b87db05d2191c4228547019e5b94b5c8c5d0432020ca57484585e60bbc527848b152e1f6cb5b833315222a3425287cd1529148617982ef149e122c54b87db2d6e0ccc32182e9108a29fc95092a3152202cc54684a50c4614e421585210f821ebc2438456908b0bcc1bf8a6c8fb70bcc4de838914d9122e179848a86670ccc4228c24866721543ed944506651f6e5a28c230d4a2114612885510be284c0cf8a8f0fb60cce1998afa8fb74b642a38c11103630843ed8623190d217e1c48b8c908b0e2c5c6433390361adc6118855066621145a243339842189417786a506661f6ca95838d142521565c6837f179d21160018c208adb1aec2b64801a9ae2002415c6a5289a4902400c565100120a6b2281d2901f0a349d2466d8502456a11ac2350cd9202e1ea811490032b9c1bf8af68b9b0e142e647cf86b223d23d4c37b14791e2649f96928ef72b6456d96d515c11136358844c8ecb1d942ba400980125aba3a1c00910511c1e004878885af002416b44138012104a07ec00901f916ae00485aa8d430024a9a436b80120daa1ecc00907b11a7600494f482b700240ad469b801230aa2f0c0090bc10b1600482c48d2b002442a4473801211ca347c009117519de00488ee8c03002448b45f980125d522fbc009131117be00492da8bcf0024a5845c780125b2a2dbc0092b8516ce00495ae8b33002492b4597801257a2091c009024515d600495308adb00249e2456b801253ca2b4c00929fd159e00494fc8a23002440544fb8012180226ac0090d41122e1c58a6c88ff188426c4455a836290a222c425118612143cf87a908ad109e2f685f50ce10fbea6c961d10bd0d861e6824c868b3014ba1434390122c4a19dc38b15c9058e1b88162865f186433a43138d4a1a8c5a4430fa53a31c216fc127089109c600483152a6a28f2128c28f046d08d60f48742838b22dc1254189850216da0b4d75d0469043e0b4810e82e7144441541338c7e171a096d2a90f9e4b9a092c60918b5045629c84d4821f09e41b0405b87fa2e8a021c103083625ca004c12d0012015c02a805300b61a742b38569038604cc36986cf03920d0c7fc935d11a223544628d2b09f63412004c05b0012040434785f9024a062420d810f0086054433795092f4658dc17f410f822a016c0e1810f0ada1a741a18567038e094409281330d9e2522099c10f1ba5049608a805b0012040434786db18a223a42228c1f00fe06c40e181252a0d045608781c502590026087805b025a062434785ef0d3a06c40e181c7001204cc1a197ab26ba4c0c08a87071b9a) (q (ReplayFast.packedGroup 6 0x22602d80891036015c02881350c6e5c8409e82d90319077e0d88418831b01a403682fc826b25ac1c788a505b220842f78385121902260c6808905b220842f7881b11fa26d2044c05b00a2022409a82cf117a063602d818d1036014402b8397088e15220c6c7ed026a014404482cf031a18e416c882108ee17bc453829f03be262c44a89a70c2a5d043f041df83be0e1448a41dfa57a18541c28866831b23041c5889a826b0144044805700aa4624225918a823f2284125405b80b6077c08f870b026a01ac034822b0406072402b86330a4606344508548831b015c028972107da17fc1ba9325031a262c4a8824b905e25fa0c6d2f3070a24549548908826b228c02b870b0c665bd40cf9325031e148c09a892f06fe240209ac38525e61bdc48a411f80b61bfc0ef8709023e063403580690456015c02880531142000c2a584790bfe0b64466824b026a0032125c83d108e20ec352848d11f504d6035802300a2014c03681b7037a0f04125836700e604d441e418da836216208fc70900b61af40ef852300d601b42a28dc1023e0d9c0c680031342260c0238976831b000c4b1404787aa1ac4314842b008e37ccba181150f821f0c28385050f5e1f7440b845110124544243848904f620b4a2e411f9b82047c47c88e711c61f5c475411f9b821af402a8053031a11f44b1895b12ba2554359811f09f352d4352830b0bbd11f627c853f08fa121c4bb453f890e260a27cc487134111f6243859488ef0154028863905cd09663f8971a83bf077c02d89ab0e161af44d2898704b2033442e8dc10a8a259c4bd887f12990336035806900a2014c0ea822b01990966246894c83bf016c29180570e1218cc4da89a525e6207c95d88a112f625349d08986823f000c464405b8a7e1af4028805708ee0154029805b12ba047c42488850cbe11f4486895b0a5606f447192d5114a096479681df209d11f6029805100ae11dc424865f0042007c1b481a8823f54bc0d8965c80b714fc02b805300b6047c296847d09f225b223ed2e3000a260a08fc53f00b6151c4c1848710b6015c908805100a611f427c811f09a225b22a3c7090a7d016e293853f00ae01442cb805b023e0014971805700a6151c4bb405b8a7e165c02b80530a0613e402d870912ed016e02b805100a611f4243921100b63b4c0e791f28b2f014402b805308fa132c2cb84870002224490845978d7a1c244d0859590fe25122a3c6bf2bad14fe2ca853f0b2e151c24e805100ae014c29c847d094a136c3e087c30f4a205c8a889510c26120c6cc978f2a8248422a3c53f0b2e16542de897f0a8e140cbc789508b7b14fc2cb859511424afc19945978b2a165c450897a8b2f2f844da453f91421654028805708ee014c4c587ef12da24e423e853f09062094908871309a248ea2cac05100ae11dc4b3896b12b6165445089548b2b1ab429784a5272a20343f0886e8ad7153c964854c83b3015c028805303b1031e323806900da0b0417780c6897b184c25e45098c465c7226dc527252d133e17f8ac3007513169d086e708520a84b7c44858f762c3a238c37f181511b60928b94886b25e426a43f9a352469c2aa90f287b7182424684290d0d0f0e3d7839b100a1e1219fc623084a121422b42cd8c2618b43718533273a205440688170f4a1ebc919871324964dc49f786fb08460b3434187e6864f130c09d87b70db50c16243862307850aae0c786f684df0ffc2c6847107b503366b381e10199097e14182870c9901d62cb807484bb0e241bf8a0a83f34fdca2b86bf0ad506ce2de84e727f505363219758829700cc1e682e4811301b40448f4b1ea605340d98f19044206cc78c8225029506ce0e48f52829b385c76b414b80a63bc40b3803901123d2c02b8f5d00aa3cbc0298ef100d601b41b3832111be33e43a084d1116a3dac36a8f6e828f4e3c01d410f8ade32fc095408980aa014c77881f9021e051c0a580891dad052e09f814700aa014c0fc88c4828f008c0368321028e0c9c76b81cf1ea5043e0298ef100ae3d742688f6b021e130c76b410f821e0c84011806d064e051e1258f24821f015402981f9118a3bc4797810f0efa1cf446f813f1dad031e182803a81134cec0a54083809a4eb201dd4bf235a00ec0de90b48077235404491c9098602248e4803b116e08847eb8039021657ac39d87410ea6031c8e5887d0aae3d048e1805101ee106ca3884612376529474b808b032e14940418201010a05fc83040c79fae042caf5873b0e8e1d4c063808b07f23a5a063c089239200ec110819506fe08b44349060811346b40e88e9701ca06f485a8089044200ec0e78fd7021615648e195eb0e761d1439887470f3a031c265854b088e1194a328f40818f022401d88b7044214240a488bb20c102c6a789464814b165423694c8807752f487f825d1e8202948e4803b018e42d201dc25d1e8202c48e180f7297a43fc0a38e9701ca00dc01d8755014a4724137906102ce012c0ea81110116065451b91bb07fa57243a685552516472c23286c12dd20dfc8e68117058609ec7eb9149067e45ea058c0a5239252f4058414784ba2342063c20f011315548e5403b84de4184a5e90ff03aa1d2401d80c70ff2119c0448fd6818f09bc83080a5239252f487f825d1e8213448dd8a37055500ee0a694bd21fe3a5c3a480a52392) (ReplayFast.packedGroup 6 0xff4148855523d6480c8f792010772117c27a843f2dc6125a0c6d1eb2a82012c90191eb09a205ac1ff94f7031a46b41ff80370966236c2c5858d0b62111c8c294372b5603747a9418d87fe00dc0738285286d052608084a1294a3aa423091ef08ca4804269804b1baa04440f781490e9a0d248e9818d08260e920c6c44708c247bc232920109a604440f781490e9a1e6c46d91eb0e9e1da4067834f074a10fc901828707fe09bc1eb83dd230a0ebc2c589b303190e961d2803a86930b74035920300760a141a443c589a608021d8d4a51ea50b0e8e98279050e461460e92028357013c93695ad23dd06362a8955e800f47dc754818701fe1e44003920310ca06341f191ee800f1e4439b91f71d5203a4035800722b60ec416191fd1fe256f48398113035642fc04583c523d610348f794fb1ea608149e343c58e5658aa003cea923ee01ac14b83c50792001a1e2c79123ee3aa403591ef078a105c1f1d1eb087636521e2d1ef052e0f147f883c9867a4f521e2d1fd23ee3aa4074803702e222d48c282c90e6e53ec6248f5285ab57647a942c9836242fa003c79101d23fc41fb8411081a47f48f5817108760f24164856f000e56a493d827b23090b0e3c880e900d60fdc07f8281076247f40b895bd0e020b0c41a90731ea601348f7918505aa0f8a1d8c3f70822105c8f791eb076210ec1e2457b8af65dea148c3fd080647bc1da91ea80c7018ca48406d852201b21b0c03106c116162fa85e081d70a1407588768ad70a5c2b5458182fa48c40e9456b882a040c01f40b1889e02c21cfc413073d151e34a936e8a7b0dfc5c541a585fe5dcc145959282c706940b144cf93d608fc4e644b18e16133a244c4b1063a13521e1c2b303460dd2197c5c9065d0c160a687d907860c143848c0a860b148c1e18bf909122fbcb5b8541141a2f941108305151112261e186090fb21bf429186430c164e8411087c1141a37045f2839b08b21e121e1c7d90e12190c1e185232eb10f0e2a389c5078614f45f68be32d6e1224505453d8ad65adc2c084890f7a14f45ef45819406281c31194190fe64a9c4dd456b87862f743118be928321fcc9538a808a8f0f0c6e0814d0a822fb45028be90a7f12343de853da8321f2a283c40b286d0f0e3ec87090786184c4178bf7140e123411085310f0d0f0e3ec86431b821adc38497590a460f0c4178bde878720bca1a8bf7078620521b5c495049d0a7e1b58081053d0c9e09f8326891308842b0447d95de141c576853f15e62bd4244880d24661f4423e8af70a5214f4979858115d514fe577800315922bd423e8af70a521a9444086af15a9141e5268af508fa2bdc29786ad10221f842ed880d0fa21f9457744f98c8e0bcc1f644898fc2293223ec48915d658742448aeb15de2bb440d8af31b8211f2244c81b15de2bcc24489d315ea24640018ac889132bcc243862315de149c21584890a8a14041e98af508a221b43d58681111912265798aef15da12943e68af488fb274c110860b15d111e63ad8bae88ef18f45fe41258c121234b5a87fb0e261fcc95d82ef0c4a10a409292ef0a3a1ef415282a9095212ac00a444b888e149c3ea4435af0a31dc2928c66883305eca83406f862a01bcbb743ed85fe00ea1f5c59b21f6039c73643c18bea17b407b851082b705fc0ad43a3802a14721cbc175286d007e00f84348297007c0a54163803e058a021c01f00850dae00f87a085fb007c47b42dd803e20e20e0c01f03810b6600f872e8557007cb7b429f803e17ea127c01f049d092e00f836a83b3007c2c2402d803e00b20c6c01f1a6504f600f83ea8037007c00d4045803e011209ac01f1325047e00f899081f7007c4c640cd803e17da063c01f12c9022600f8960810b007c4ac406f803e253a036c01f128501ae00f87f680d3007c4a0405b803e24f2019c01f0065015e00f808480ab1ad427c40538c825d644fe854113e627d441789ee80a3141c111855c808f0e041bf8ad8804b07dc80d4023a0a24624268918e8043490c37d401f80420e14011801f00d201bc02b88dd0932008402a886b071e226a011c06b003e541c01080250042011c37c801f00a2014c1d1828900b61c2c01188f280b7008402386f9003e0154028805305120764110870b0cd203ec2c690231e0a07ac848405787160082023c047033e00841c2838b11b9011e02b80470a46063c01086f900aa213c2b5885125e61bdc42e405787220082023c021072206c4010965d004b0e2c41f402380ae015433485a68043008c40d8020804725444da811f13150086485801f80b60224023801f00a201a402a806d060e00ec16e8860803f26ac4d88021003e008c01280c72f06146c4c140c7936201ac034805500a2014c2c78523018e4b242a189a110b208ac4c192f305560a22063c58f0a4626c44bb86ad130612949ca880d0fc22222023c05b0112011c063838711f1031e0638135031a218401d4047818e04d4066883b031a011c0a340cd818e04d445c93c3114a121c066413585b220842e340c7818e04d409e824b008e0e0c41d40478d6e1c0c32088a52816148c35e88b32be622a402388ac849704d40638381027b1af444f87850d6e502c38185230c8224341c688412be624540238910818f04d409e889f018e248a09ec135070222f209ac06900aa0144036830705b9))))) (q (q (q (ReplayFast.packedGroup 6 0x59401c91170162075417b9495275200ec237812b23de1d0445f827704fa4614a87915a81630264032801120e6004c7f8810902ca04ac10081170e76132c39880b11ea602d41c3837f033e11f205ac54b0376111caec8ea88163083c14e854c8133019404691f70a06004483980131fe242fc04c911703ae57ac10081170e761ad4398875301623d4c88b86c1116203d4b3840b183ae03b467683cb022a519204cd0bf011a47dc28180b1217e148c04c40b1802207b48394099802241cc0098ff102120594095873b0ea6080410f81c70aba3aa43e5806301164aec21b87e5032d019616080131fe2004483980b500ca037c88b80ef013242fc0eb811706ba474c36a920301d609ec51491ac81330b0405a80df01620b0405a80ef0132083c0098ff1002241cc6ea82010996153435b8807024606a2077c0df222e004483980131fe204240b28f5305ee03bc85f812b03761cec2538ea881df1c14af540df81be004483980131fe204240b2962f1ea603bc0ea8203217e5284ad340ef80263fc4008907309be588401d80f905e2168c75440df811a47dc07680ef222d02d604691f7002241cc0098ff10212059402580df01de02d438f40ef811a47dc06d80e32c4208247a940df811a47dc88b80ed002241cc0098ff10212012cb9d80b5880202d2058c221222d001e0e38006815f004483980131fe2059401c804b00d61b5401d920301de10242ec408d80263fc420d808d217e02bc058821f03a6555422394a51ea6037c14994648163106c04690bf015e445c008907300263fc4084816508360234095873b0e62071c75490bf2bfa111c0a482d4815f004483981ef03d60d24900408d815e02c404640c7802241ccadc81fb240102c6265801120e6004c7f894e7040102be04684cb00263fc400890730402445c008907305ee078cadc9200811b02bc0468101026d0236008907300263fc488b88b1008600ec36a920301d610148f583ff011902be0dd8ea92402004483980131fe204240b281b1222e078c05891ef018e04ac51b873b0a5a02bc7a940c7a22e004483981e30173004c1008ff08163445c008907303c6004c1e28ff0811b230c8f74083a40649fc8c2403f8cda480a009c1c3002500f60d690be80270734009801120e6445c0b3804b1d52039426184c723fa47ac9c481b7217e04440eb808b007e00f401d808323de57243a4874d0e4e56a417880aa8107586422f8871092d00f6261938923fa004c0089073020600f426891ef08be01b62078498807b06dc85f9117002241cc26191fd098e47ac2018167007900fe0db90bf222e004483984c323fa131c8f5840302ce132c01ec7b308cd004e01f91168023004c88b803d240215548fe855723ee106c036817f09863fc40b684c1115601846ea83b702ba1a7485f802f0ad21b34af595f52406474c3a0801123dd01b600991170a1a47f401e85552401018607280df07623aa201fd2010aaa130c8fe4013802600fc01e91fd23ee154c900403f838607fc85f801323fa3fc40b8810b02561cfc0e38ea9007e1062027c46123dd00fe01e920103aa08147a9808d0e6a1d5c43d95d8802700fc063801302ae5422009c0c70836260404890bf007e139c27284cb02f600f49008159040a3d4c041801303863fc2009cf53011a0754080841b23de049c027803b0596038405c80130e6a0ffc39f920305ba0a548e995c522b5013e8f782970036362c0a8806d0b52474c901918526c20d34030401380723d4c0468273009e02ec058873500261c740b791d305360a5c14692031096232c8c240c7812242fc01f84e523de132c8fb80c703aa08147a987390169031e6ea81b2816b13048f5403f82f605749fd8d65217e071c75481131fe237540ea82051ea6037404194650e6a00fc8e986cd0e85020e01e9201088e113cbc391ee807f1cfc083816f025500f601e820710d200f4103803f01063aa4074841923ed020e0e3803c807f47f401e803f1d5206fc04190bf1fe2042c0bc91d302ee02d48f7804f07fa1c7c141827f058646b48ad91eb021e050a05ac083217e042c01e80f902f2474c0bb817b293a0a44936871f04e60a1c4989202807f05e48e991fd02ee020c85f803d02f6081c01f91ef09e20a4405a8b03005e041c7f8948f23ee018c21d91eb03560b0c38f403f82f2474c8fe817707fa00dc027803f25161d0404190bf007a081ca488ff12c8a132c108403f810642fc045817923a600f40bd8283050e0b0c8d69203007e031c8fb4211a3fa0ff4027803723a605dca1b4179807a081c6ea86948107024401e403f9a0647aa01ed117069e05e41d291fd271209bc4589781217e00f4108952d105100f60be817524da3d4c1d491ad052e15ac08180c7007e47ac901840f007a0b3c2d78735010623a48c282810fb6456a167c2c1059e583c8c243a582f2375445886cd0e0d0b0e8e9827f058505e688b834f0996138427891ef02f20e941d742c38586456a1d7d1fd07fa013c88b81752712452c8e98ff1007247f421f9203050e50da1d2cdd50d2a0e9427084f30a864e2498d9554874b05e47f884e123fa13c48f783fd09960e9410690bf02161ed21d2c58102f313cc88b84e102f24e241d491ad018e1b5a1a7c0ed01ca037c8fb8ea92a5a3d4a1a4d47f1ea50a462038291291e47da137c4030816) (ReplayFast.packedGroup 6 0x5ec074912b08ba09ac1f5417b82f639b4074912b07d619441f58e6d01d244ac0c3c66f226d05ee73680e92256217c1f58d5305a615d497c417182e205ec21f83ea82f705c421f8179a1f6038478a809329c505de7d681cb222505c607183b3053254dc335913681c7094c89580e31e2905bea8c92c70ce505b62468b0c82cb2c5c2938b0882b32fe42938be480eb191403a4121977a05640b68165174a0484bb38bba82db27dc0ac812117761c243ec817082b305645df4165975e2ef44178b8e82432ebc0bc89f702ca2efc0b7858b02da148c47688f102ee2e642a08ba504422ef4302832305e61f843c38815101a205c40c84910f2a1f4438987150fca01441d685db04be048426c4177888e05e44fb816d0a9605dc5de4179977a05b40b28bbf0a8a2e946e08b990fae2eba0b7c16d0a4605945df8bb90c3e05bc6e0854517322ebc5d2848707aa10ac22887ab25765d0a0bbc165177e58745cc8baf071a0e0c48c8adf17025114598416f93ee08843028bbd02da148c3c3848d171d05b65de8165177e05bc5cc816d00a505c61c68ade82df05945df86b7175e149ca128adf0cfe0c8a0b6c6b7071a509456f4165977a05665d7816d02b22e040cf852902ca5aa415883231662490440680ed24662e949798bb9027a5b520b6c39113ed05965cc8baf0a264af20acc323171e056434087e1101a1f4423c415982b20e744fb4159a73a203491987d102b22e645d784790d1614a42518ba525e6150c0368bb882b31b9416640118d7e4b8c3848545064e00420a8c6550cba13ea01cc165007103de376938501ee17bc06340218c5e00820a4c6ed019a0acc019414790361522094c1032a3900e602580390251050e09a8678826f0cf412d411d8a86140208bc6070856188c2938463090e1424ba1845708a2156c2af828501c20ffc1cb41158b5a187cb5141138dba1ae411b4111855e1a6c2db82e2821f07ec0fe81f51db1042603d880e820301a433b40f981f231142928c3c81f314b42938c5881df494c65d87510c6503b635684a5272a203437a85d50bae4cf2075c2312c3d037e17f814681bb0df400340c781ae18dc28840c18756121205cc623088902d6376827081630da42e240af8d32092a052c5ed0b0901d62f3807480a73704029409b806211da04cc6eb03f102362028188810f17f41e040838dda122203bc1d7045901b6286952280c70a6409a830680c307dc060405f8dda17e2027c5150a2e015a01fc1a3006500f6048803c80371dfc349801b0db100f61b9831d27ed004e0ac815f096a047430040118a821bac3848547115d001e003801100c2445a008c06523fa0044839803d0f1a13448f780131ea60824a4e804e802701948fe801120e600f426891ef0f1a132c003805f00ba004c7f8816501c603848fb91ad08be233cb0c95490c8e162c3b185b9240500f6003801120e600fc0318f5301ba07ac01e8ea880c706c401f81d5002241cc85f81ef2402071c027c0071baa3aa407480e723ee0e7c8d6403f802202e48394007802241cc0098ff102120594095806523fa0044839803f09a247bc265804f23ee154c900840700263fc40b28039009637543a0928b000e474c445827905060a1c8ad9185235a480c117859d112e02942bd927505a213ea003c01120e6012c0098ff10072059403291fd009e47dc2038741251600fc26891ef09964e24003803b050a09dc041403f80ca47f40279389007e3d4c008907300263fc4084808d0e761d1c03b81eb0591013e03191ef009e00fc7a9801120e6004c7f8810900da445c17b962d022e1cec46387311a623aa2036c04f00c647bc20795fa80c701948fe801120e613441fe801317063fc2027c03f002201948fe907300da47bc26884471ea6004c7f8804f093e0bdc080810902ca012c38f806323d60ae446d406d807e0194008907300263fc422f878d2d8e0802027c03f00ca47f40098ff1002241cc28283fd23de080422f96c6807f01948fe803f2402154c8fb806d07ee0ff4027947080db01948fe803f2402154c8fb80f70aaa445c008878d20e6004c7f8810902ca00e4025806d088e11848f7808711b647ac20a806302921c3c85f8747018e01da043c01120e6004c7f8810902ca0ae2036c0131fe2004483982572b6242fa031c415013100fe03291fd007e0fdc203947f23ed00fe032803f23de01b48fb9389041206c407990bf038e3aa4043806300263fc4008907310ee026613982c3030e015a043c0f326b101b603291fd002241cc26895b908ca42fc036820928f251fc7548415083a0632036c0131fe200448398087222d00fe03280131fe20044839806d007e445c9c495b9217e021e0eb8200807f11bc079949d041230e4b6e937f1d52515485f809b007e103ca3f403f802241cc0098ff1021205940258dd523ee018c1a884fb077215e42bf803f0e3d018e008907300263fc40b291eb0876018a036c46f00ca004483980131fe204240b284cb2b5a47ac09587410e5601b48fb9389293a0824b6e8ea9010e58aa036c0f700d90236008907300265ca2032c01120e601949008099217e07bc04691f700263fc408481650aae445c09582010e761d04269874723de104405786ab23a502660329201011a47dc2ab81b1222d019604c81b10132019404691f7002241cc0098ff10212)) (q (ReplayFast.packedGroup 6 0x2a9a103c53b01d902e624384cc81474aec3888518811b206c03fc6eb2eb201fc0c88a231486148c2a58a3109da2854265856d095a1434a0c83090f96157c1118225148628543098a312f1e214c42b94352842205425587a527da5cf41df87b5286e50041ae808c80ff13b424b800300fe0df438d82f3234a48ac98193b5026101fe37597590a9615b418d86b7010613b4256885b0a4650c403f86dd0a424ab4103836d08a6073c1ad8083099207441df928908420ee42c185eb014602cc05c8793102a1e5410682190a122842106c7a507364fb450e40b9944a02e450b4207a55a020c256820709924a2421081a302f1081e25685990dba15dca2f849703060aacb0b8071040d01fe24b84ad0d6e1b4403f92ad088256cc48d81cf026101fe37585f9013201fc03c83070621078600189e48357507c2bb80d724ba078448281aa83c34f24ba893c681c3038484980e103e23c1a0ebd06b03c2442a0e5c37b000d070630b84c482672de4099838b17b504ce5e8813310362f5a099c00317b2240c4838b39296a205440688170f5e1e543e88713022e2f346e08a0107122de204bc3250f5a30b463c861302662da415693bf0342068c1bd8315000e5d1409f80970da648fc0bd823b06c20efc0198247133a31ba099cab5064a072c4098773176e0c2c1ac86e118de070463c8c77296a20543ca8ab505e60c845db838716320e2451a819f287204cc639861f2e3630b2099c5bf02661c2c9b141c183822ad20e5d24118f107065db8c790d4a0c2c1ac94730dc208ec3df419d86165a6a0bcc2b12cd20dd41b985f505660c7421c41778fde000497180f882472b5c1c78b9681b30ab406c40a18db60b7436b401f8da21b4c36381d702461c2c6e186ff0a8a1bac0de813f00065aa40ce801f0d3e12bc02d8347014208c4123861b09f5007e37584c9003e4f641e696bd02f2066c1bf8bed17ee2ffc0bb8be2833731d46198c6518a621fc6424179973a2ecc5c9812117522bc45e3412383ae083436386d30e12048c2a4817909fa06f409f84c90336067413a41798e12048c25685488247075cb5481d70a861c2410783630d8e1b4c36881cb024605e40e081190d420c5c19a82692bde4c820e0c2370c6e22640e085e7049505e63638123046e18dc38483650da61b443a58179048a0704125c0310232007a122c1d9081a05ea0e5c1d70c6e1c24107836306ca17f440081cb040a0f840de813f10c5075e36381d7003a04642cc41d7848a024c0eb408981124a1a124ca2b148628544178a30848b1b1c2cc81d78e12000c0eb423789260daa119c57728be1262117c0e7267d08b618e803284131c5c9b8420789da23fc8d241798cb219942f341398f02164a089d7092559013e0278209099629ec2568a7314da10a40898a79027229bc29384832f1e506428187ab0f9628244dc96bf0a8a18c4b8496b08273013c104870925bd044e5368a73009e081c0bc848d00a6205c2959300809f29cc0898a7914fa14a453d804f14e204e453792ff14ee4bcc9548a6c827329ec95f8a6c822729f4294811314f5013e53e8a7b0a5e29cc0278a79022704b4536404f8a5e1ab453d849d0d1612949ca8a6f0d461a943cf8637064629743f582490b920efc1e78a6d10624fb431786270902292c53b832f05f60764496804f049e04e4089420994e2082453c820700a629cc252853102f220343e892ef14d908265398a710a4a29b453d93990d4603ec191420794de0824103421180060372104c00314f6297435281d50c0e1bc440a87950a120bbcb5f882714e5081e5378a7b1372000c52e891914e505e60bc94b514f5081610782e684070e3c1c58ad881bf1c2c06f41ff8d76143414f41f9972e07ae2b181ea8257042c5fa812a83d71ad40f541efa34e0ea488841eb8d4e19ea0f2c6110241078e17e821281c708cc1d380e283b70cc43bf416d82da2a342438a9283af09740c8401d91ca00741c8864e82ff05fc34e4047808e11f41c38b7a83971bb42f885fd1002076417141bf8b9a0c9204dc6b9013506ce48293a905e906b630f84ef04b103ae02080eb28dd06ae47f803a835322641f384dc832f086401d418d85fe1e2401d41898d62202a0c3c1870d2e44da0c3c1fb03d240da0bdc119280105e60018a5c82ef2bc45eb4171860a11f2012c70d004a3bfa07ec6432541038e11983a9232503860f281db1ded036e06d81fd03d23c1a06dcf3d03ca43ea049c089283d023652189e7142a184c224405d82f60174a5280e280bb023402e90eb01263c54070879721f502360bd818702f101760498f1501c243ec02e93bb226d01760498f1501c243ec0bd8d5300ba0be4347405d81fa441c0c482c101263c5407090fb00ba036c0bb8645093644741a682610ed61ee40bd8171226a0234a3690da82ef03f40c482c101263c5407090fb02f6063420a8176831b024c78a80e121f605ec07e8189058206340bbd11d28da05ec0b8913521b605dc271418d8126354c0bd80fd03120b0406d849b078e15bc2f0857f21b605dc12240fd81263c5407090fb1aa605ec0c681970cce03f20cbc0931e2a03849e790fa831b024c78a80e121f605ec31c963a8313162c0b8912508b6103c0498f1501c243ec0bd8d5303120abc2ba9556812705ec0498189a9c605ee73680e922560fac0c38e6d10be) (q (ReplayFast.packedGroup 6 0x4c1c0b3c1b328aa077a0a8d40b0a8a1adc98386f90706004427c8138826f502c2a286eb0a8d0346a0585450d6e1c0c32085f5260e206c28682ff03561dfca074027804e0342066c4c103c502be066819f28721bb4a229749056202bc15681370d3e1a4c31c81c9039e054428695b3077213dc319884505cd054640d86930a922b2cb83817f0e0e5a84990966d02a104de40d80cd033e50e434994452e922df40e481cf026e2b2c9b2815c826f4dbc19488af26ca5532073cc83158a08fc5bb40e58fde15248f140cda88a067ca1c82b10d260ab45be86ed2d86033495186610dde0be49b1408fae9251140cf9439056202bc28986e30d260c2431c8b7d011e148c966809702ce04dc07287b101ce2cdc0b58b6e81cf023c31c819f28721a4c29192cd012e0ac4a2283092e9202bc5be86e302ce04dc07287b101ce204c3b982ad02ea1b842938c4c82cf148c2658539094a08740678ba115462d640f58c4c811f5d24a22819f28720ac40578513011e1f22073d749288a067ca1c82b1015e144c37a40e5855a2df437680cd2546033c2a186672b1d023eba49445033e50e415880af0d260c241568b7d0dda1f4404796c3019a4a8c43580e70cc204bca158136811f1f44ba49445033e50e415880af0d26023c07280e78dc6025c25292fd152e2d3c0fc8c30811f5d24a22819f28720ac40578309055a0da4073813702ea023c0278b3702ce2efa047c309012e04dc3e8851303aa023c5358a9706462a2c55182532459023e04b87790fa20c240ea816b16de266c4cb8c310d4a48b437892ef089220544098685095612a4100876f0ee60d541958255047a4b8400a82e90116023c15e416b82d62d3c5ac860f102a1e942868d99077e073c990417586ae0cb49b789330b82346c970416b86b2059e18488f4826f2d845568bad0f9e3182073c19f28721a4c072c709260d02be3498639055a0b9424586192cae17bc057973905cd02ae64d8c6880ef12342438c1880cb1854413867f15b501865cd8ba7104e2ec2026c671082a5222025c1cf0d2101265aa8acf14ce2d9433f8b74807343340f6908e806f097402740298fda4b7c1d0401f849e037200cc6d303920192007c0e30032003c00f8e6521e640a47d180e7000e1b44369911503de0a143c5401f801e006407181371cca43cc814864921ae013c13e800706a61b4436990e5222a07bc0b5840b0096039c01b87190eba060c146961707920c8400f90d70e5a08ba00fc32101ce0adc17890d700720cf47d140118022291a007c0e3003243cc00f80071cca039c36886d3222a07bc205804d00523c2c10590970116012486b82b701561ca4392875f0ea6074c007830321ca131c121910c801f0c843f1804f001e586a024c13703a500a614280e7006e012468582cb11ae0bcc15b873521ae1e3c38e85bb10f215bc014404d8032038c69f82c4803f34fc0be81d50bf1006600f83a91d12039401b8019000e038c030817d06061b448b991ab009a09ec0ae86d3099607bc0ba850680c30ea482a83a91d12007c00383a901c6018436991a680c3001c1d480e30a0615641fc91a500c242b436891ab081601da030c3a92b7206dc79980611f9101de0b3804b01ca00dc1d4808b00ee56f4945914304f657848b940778e9a1d6403b837f1345007e1d4800701c61b4c1fc813f003e074a07dc5ff2e010046b2980111486285c30480fb038228b4000848d146610a49d087c10f4a10f41df8275a82a4c840e781b72cd1070632180112b9e01fa008c01101f728341bf89fc802328cc0088a2d094a1b9c4fe89cb038227a40f580fb147107060088a2d139628cc09f944506f648fc50b89dd2a1e07044968a3e83c30784137c26f0c8e27c41c389d50c8601fa0f0c26f03c22894b7d880d2466289c1fd92d113e109be13789f1144600441c58a2684df288c40d8a2514360784513868b1439078613786ed144a19f435186a5143e279418a89bf0ada078451180fb0b925b7c51393d90ffe18cc5108627102107860f08a2484e3190c046426f94060dfc4f841e18d4a0782135c9f925fe0642130c52901460e1440f978c84bf18ec0464177960a37040bb425d870e0e2c52d425b8816100c2b942598c2612da125c7c51032146209cc06d0712013a08ac6bf00260d9c27e81390659003691593b700260cb4033800c80db26f403689c104962734417824680db01b4289824b139a181c07d89c880db09644e4824b139a091c41b88330dea205440688170f5e1f743ca87d10e2601b408b89be80db12b44e4824b139a1bac2a089fb00da1434280856d058a013c4e396a107a6045212cc24b00222732129c6f5102a1e949eb96cd249605d41d3808b02561122125c38b009d091e027838913860e1c52a96b7048e298c3528253009e0e244e182590e122ac41c38a551b822a6c40a87950c0e14243d78aa50a5a092c17480fd01660cfc10c42598d6e4c1c40d818c84a75bec3c180fb1561091e027824704970dfc541424786f6001c384800315610916295853e84634aec388976109b5083652d8a5114b2146c52a41a98bda06a434f940c8353083435b819f0bd61bac04183d909aa0dc40d181b70066186c1e683bd2b66152c22f846f03525512106c6b707b20dc404182ff0362068c0db80330c360f3426486d301c503a619c80e9020a) (ReplayFast.packedGroup 6 0xf49d5831d00120dc401f8371007a002401593ab063a1f640a68015035206dc2e380692cda03aa01ec2ff001200040ea8049044243cc01e88d320aa07dc7994009800259a417f81d504420024024c015271e0bcc09c400986ea17d42f681d50dda42b487981ed03e200f40048ee480031adc00080890b3100061b880270dda005400080572cd20dd42e9868d0bda17d41598577085a17840248dc12996035485e91a51d4a252c6038f4e80af00042bb819f24ba016c156800128be15dc0cf81bb016a003c915805680b700042bb85d3033e06ec024d25d001d00061b88027002a012424b806500b601ccb3482ff2996469428f92fb000101ce24b8015033e02446b4813080b7012403280150732016c145828f07e200040cf935501c50006b3480a106e603c42a280012d4101960138073033e59a40508ad915ca2b7402785230a8a0192039c27113a1016e1b8928f017e067c0464049802a014c6e086b72ba215049ff83990c821c0c1b886ed00da0bcc1f882ff2eba1e64b3493ab09ba0c740d48084804f0b0417f8026806702e40084027802a0bbc08481d50132009c06d807301c213ac96993cb24624f240d1811b0d6e0f6416086b706e20124019850f2b660f34aa54027813204240ea82c10d6e1bb4009826d034606849d493cd0c825744237846b00fa06f41b88033005a016c1e6824106de1352009c0272c3a035c03c8012804f057c0b08079004d026608481d50582026407981c92efd026608481d5013206c40a741098212044c00a8625026e190405cc0b903c104de03f838700a5044e6e080152d52030431280b90226091c0278a9900aa2982089c113070e2caa089c6250d4a0e1c0a98c8682131be40088dc102120e1c5cf4109802a044c3128109070e013c150846c8227149c084c387176903ae42d932081a317d407540b5852e0422036c06d139502962fe80a48127040c3b24051827e0dec003809301690056a0d801480930dc4b19817907d2068401f4015802a01440898dc10092030406883811709034600a80510226370406080d106fe2f8a068c01500a2044c6e080c1009205d41c08921123a04da060c5452d8a18ec42681cf122501260ba84ad1b821514b5b86bf018203445838ae30a4e5084344837f08fa5b142cc863b00921434280928906b203e209bc0d10182149c21594210dea12ac2548815101a5a743e882a505520e8a089c01500a2044c09b84ad0d76166428684ad0182034413083850a365c4c5f14137979212b435d859906fe3032089c0150a1a044c9b486bb0e160c9a089c01502261c2c9b74113802a014428686bb0e160ca414d888313f64ab42a1844081f30b7c9b440ed86524dbc2b6884d066a5532028c01501a2030402881e10a3629140c881670c860e1c4ed4051ac3a05445224015849203440b580ed0d6e0da40608dc101f2092c3bb81750dea205440687a50fa204dc0c782d90b3201444ba8971187a2ea4554811316be0c2c1ac8681095612a4195823d002a0ccc045924a80a3034406086f5101a1f4405187cb00a21f94413842f173a2a7c5aa812b06160d644154175a80e03420b5c16b17da0dfc5d4416b818203b46e080d1105e305c06880c1280e209a076c0ed18ce0e2c5d440ed8182034441780c1086a03440768c3481830624518818318b22ecc2be8bf702ea3704622816b102a1f740cd8b150b1231c431d96a90181066e2be8bf7031228c40ba816b102a1f746e08c450d6e060c62c82ad029a190c06085992d22069c102805b04aa099c18740c1831228c40ba816b10261dcc40a87af1b8231140c18c5917662d94185835915621b8463580c118522014638418987122eca0c1cbb303060e24518418382ea2eccb5b8387162905d663b838b176505aea2380d082cf587403f41518716064209bc51d2aca10ac61e411381a230f4a108c5881a311540688bc7026e1c2cb5b8112826f03445e395f30716322a068cbc701a2044e1c38b2281a311c41c48a430716322c63a86e718ca129456096a916ea07ac63f8dc10c86066c060c5bf178259649ec95e10b0d02de25284d681431adc9de4029862a0d02011c6b7260e206c1f6802300521adc983881b0181008e01186b700521c0c32080010a0602dc050881b01a2062440140d1870e2e7205bd305103600a4011800101421adc98382ff00760bac55e4023816e1adc36d80a100524c1c40d93050dd6243c38382ff00760b1c01140b7814200a435b87030c824c1c40d93052b760fd41f994c900621b7cb3094b70971028601480a100021adc38186410c3a502c2919307016e121c5848b010c0e044c06887f319d21932068c0a3161102de01480a100021adc38186410c3a502c2919307260a02dc30380d11602044c32580a30fe5044e2d694d481a34f8c30384630fea1fcc94f8231068502de58f8b09162e10ac9f1844c81431adc3818641260e206c9828b1d160e2c540c4942d068900a635b930701a2054423e813728161514381864110361be40b3811300222f940d98487016e51547b280290141044e40d86b7260e1c0c320940b0a8a034409b815102ce1874291860702d609bc503842b090e08c43d5885b0225059e0b38a0a82a3502c2a286b70e061904291930710361be40a8816b002209bc4ed8a310cfe27220b5c1372816151435b87030c82)))) (q (q (ReplayFast.packedGroup 6 0x6c0ae80670425014659e821080670794027401180a2035c036838b00a627b40368051006601a406d83cd077e1bb4028801113de184ca1a88150f4a366404681e106360c740a4403380da0144008812122a22034919803313ea14a428d92f304d60782019c01100662784352806f00d90236008803313c21a942b6806f93e61a2c4fa406d93fe004401989eb0d4a01b451d915110261dcc267947280db00cc4f58359061600443528051008208ec50c832b2d564e72028c05100022cf4008803300a2000403789eb0d4a52d4409877313fe51cc40a879500da133c1798a3b0076015c50c93b509d212ecb8d406f802200cc03786a507162782037c01100a2000459e86210c0e5bec3b888150f2a0e2c4f983290b5a544c4f74051803a014c1808171026500ce02881a700a6007401987850c760232019c053003a00cc182813280671be4029847d0c560234b0e806f05de00ca0d3c053002201445028a07105e04ca029c06d00a60e141bf89fe811b5874046405381ae00443f0837f0c2a0bcc40a87950a12014c0f0401193fa0e2c00841a5967a001a0d1c3b52bea1b7206fcb6706b22ed2000c647000102be32380de802b02bc00a404d809a0052047c08f0029068611b801483374d6c00a419183fe00520c6c647031905be0b7801481a3034400a4147828e00520a4c149002903be07780148287050c00a40f781ee0052063c0c70029063e213801483130a7c00a41858c8e112a0c1c6470961052e0a5801482f34b8400a4093812600520b4c169002905d60e2801482db170c00a416b915e00520b3c7c700290586438801482a7168400a409f813e00520a8c6cb0029053e2d58014829b076400a4137883e0052033c64700cd04d6323951e8237283c00a411588d20052020c0410029044e421801482135e8400a40fd826a0052078d489002903ae971801481c751bc00a40e1a6a2005206dc7eb0029035e40d801481ab4bdc00a40c1925a005205fc185002902e62e48014816b170400a40b385f60052053c709002902863358014813319a400a40918cce0052044c66500290216331801480ff197400a407d8cb6005203cc659002901d632a801480e718e400a40718c6e0052037c635002901a630c801480cb174400a405b8b9e005202bc647245501263378014807f125400a403d89260052015c6470c35004e33a8014801b19e400a400980560034004881b007a2c640098b11105e2bf201ec02b062a004c37687a7040e0e2c2b68ada8057002440d802b0fbe2b4a015c0090026206c35286f310261dcc0158ae7007a296a015c013001200ac35286f3101a48cc223819f10360e2c3d682b1007e1a2c979877a80570024009881b07a2012402b85610056083202bc2031615012656b838b15f900fe004881b091d00ae0098009103600ac5698ae70d4a49044098773007b51cc11d8041004500ae3f483a70026067c004881b2482203491983a907160ac4015892d15c2123c979402baa1e32ec1348041051a048411f914080472c6c11f8ad28027002419d881b164d003635d806e8013000401b801500021c2c27c400180020bfc156814d0c8600049158009034a5adc5be800d033e0574109400d80120ab40a68001002a216c1078067277e50e49db96a080130004915864326060024006816680130024009869f037a50e2009c14d0a960004915801510b61adc3768599276a004c011861b0cee01d421884d5004f0c6c11640238d6e1bb45c8878109b9004e03386dc8003000435b86ed002a004c321814d055a03f4038885b282a09d418d88450056152cad684731782186a009c001004e1be400a80490026276401f803c8027000400481bd0392004a000cdc103aa00040e48022807f009c6e089d10df2004400a80092c3a0dec4eb8055139d008e01586f9002a00f402b803f00460bcc10c8a9b105e2a62011c0150f2620343e888150f2a015c1ad802b0012008cb8d805b0bb62a6c3f28a98804700543c9880d0fa2015c015802715f20ccc6099567031e5a4401182b500aa2e2a02dc0150f2620543ca876f0f4a1234b8d84bf0bba176c2d682bb087a08ec2b883bf06f6161c0908b5118760154621403f802a1be401e8057092e0d6c015802706d22a845848c47183230fc1798643091a5d94252860b033e2074111803f287242bc053831100e2167c0958fce80af00ac00a885b0d6e015c01182e905e6086402d938f033e2acc555864300e20ac429393a10f46211202dc015048e1e4c15f8815101a205c3d787950fa21c4cba18873022d015e24380148047125c011802b002a002442d86b70dda067c158803f062246f43688453039e47048a281d11f9e102c14087070436327201fc02b002a216c17f922b16fa5a44a1c93b702ba5a840338212807b01b40088d6903c20bcc31184cc80571be400a961d005600f401f82e9001a07843118032801b0024376800d06da15b2006c2ff2d22003201fc03d2c3a005401f814d01fa148c059805705e60864036813902da2a843de86230411015e01f803d0056190c03882ad029a587400a800910b61adc37681bd039e500c158807f095a56cc422826d04ca045434a80810f02090201fc03d0056587424b8009004e0054a6580492ca606f4266831f04be2a1201ed61d018100ae0e48008802709b400980e08013) (ReplayFast.packedGroup 6 0x67c376801b0d261b2401083770bda17d4078402180020054b3b81cb276a04343f780210c06024401580e50b4a488c030848306b22d4a010c0010fde03c403e84c1005607449078ebd0876488a005c00101ae00843f78001028e0254376802100161b143f78001033e010416c84d480831b3cba28147063607240e384c101b605d443a400b8fde00040a3800b248900d607e81dc8043000436986d5039608cc006401b808a066434e82148017000409b8227045212640a14005800202e4020806900e2066c09481668007067c376837906e60b642b384d50d52072400086ed000617fc0c7809304e6040c2408015039659dc9da85ed01a217d40b780e102d2140c0cf8005028233fc0ae8035005e041c01580a51c16002c29184bd0002005400480ab016e008404b400b8396002c112805d1f6205dc22180a90209002e1768001002a00240cf81d506d2006c11183a72176002c0ca812b0eae3f8ca5c8fdc8017002c045838700dd006e88c8cd31f6232848854005842e1dd42a44003833e1bb4084816d026e0194364811f02fe1dd40a382168003000c027838b0001000e00086f900062cf400d40018006000400280d880030144000802b000a01d41c3817080a301fc000c0050002014459e801b027101460008b3d158a006e00d8006808f108c7b6400580a6011c0288b3d00060014ba4801b1a25014e00280af008f00140008052800b021cb7d88170e2620343e888150f2a1ebc00280470c0e1424179804f0716025c449888f022d021e00280870c0e1a04a1040878d4a011c04b800307162cba002c047167a00140c68047000a025c1c58047034a2cf400280970b9a511400d804e80ab03242b24005800a011c0d28b3d018e0decba6801b009e0e2c5358aa300aa4a8c43580871559031e0238050811b002423e407f967a037203bc36901b9015e1c2837f1741011e015885b008e1adca12848d0c0e1bd440a87952d6a3704a6280030002015c57f837d0fa6070c1f74057808e12346e094c5000600041be91f2808f123430386f5102e1c4c291855f043e3704a628003008e04c41d491a5052e015c1b340478002000c1be4005800601dc1be8211000a011c0d294bb0a56149c0088dc119d2469c2a994c52349011e03b80030f2620543ca837d034a181c046807f1b82011c41383ab0a1101fe03b807e811b000c03b837d00fe0694a5d8dc10a8a46a467481f3030901de00081830a5204b4015405380a62ed41bf8bf880a701dc02985250a4e14ac0468c3e80a701dc0298bef06fe2eaa029c02b0852182406380df15ca4e8432187c10d6e01d46e08b9f08b2014c5e140df8056031c1bf8170818f00ac304848d09fe4e8203bc0df2cf2031c06f961d00ee531435f86eb0a8a03a40b2922323ba1b4400184ad13f614040c0945f02ae079a074d61d005603a406f961d05de00ac07994c500ee182434394bb1b3d03ce2128429188d03a6494892517f2056409240dfad6e00ac182837f00e9031e0638b870dd201d46e096b700561824b12966b173e2b945e18425054e06b2063c02b018e5adc2a28dc1298a000c2468359167e037c5688b5707b6149c6fc40c787120042015c0c7005630dc079800101d204ca079c0c70056035c61b40e986fe2e52063c0c7005603a409980f300225aa45cb8a97070e2bf40479749167a006a079c0c700560e245cb40e9818e00ac1c940c781ae000409980c701b30e0c00840c7800204cc6e0853d0c0e031c34086a5000650845a340c7adf620543ca860704321422015c10f01d200ac05ec015019100ae37c8b3d01ea1be459e802b01b202f408886070c4203a4a22939f01ee1ab402b93b5018d00ae074810f033e02f437c80f3167a0ac401580f516fa040207ad4bb01e904460018312817b02f4087c391002103261c78008817b0364074810f01ee0ba405e85ad08fd02f60cf82b12d52587ca1c82ad0b0631b42f285eb004e2384064974b0179043e37c838b024503fe0cf82b12d52058c329837481ef1be459e819681eb33c401d40f38a5214cc60940e9870a04ca06cc38b1729031e9b78332815b2f2c2978baa810b0214008408d9b820042043c13d025d0216a4a804281030e441c48bca80ff1c84008407580ea035c000801100fe09141c1813280ff00441c18b7e80eb004406b800107062e1a029c4870c461ebc3ca93e08087014c021406f9d3a3a84adf8e8280c301845e1403980220094031808501e600e4b10822b167a020403780a1017202d403a807f023203ccb3380d3018e0444b6e891b125657e423a406f81e608ac040925d2c425a8404381a300de0072043c0f324ba5884a81891a810b00e459e808501ee007201cc011007207d4493406f86f217d42ff80d9055a021c23a4025821e0092036c0110a6e15340214067a5e21b4c04a4043910e172a002c005167900f601f803d0316010c49a81092e15018e11a82170021014e0fd81e903fa3b6a00dc2f30076015c06e800109f24ed400d819f037206d40d7801124620e441c4818703ae241459b83a701ea019c09a95b52b720d7c0a280e9015a3ec200dc057276a0374156801b06f22df4029401b81ba015c9da86ed00361ff400880630dbe14340af93030511018e008805700c603fc144936f02bd006e008805703ba006c2fc80670511014e02b936f03ba)) (q (ReplayFast.packedGroup 6 0x1401e850d00360372002c017000a143404b8003004300ac417807f003f0dfc0334005888e00140ea8003000e007c0e481bd039e074489990cb200e3aec112804101161ccc05d8f6b019e010a00fc0170006007c04b80050042008c06e800122a220343e8825b000e04fc05283bf0ae616b436f81a1039200ac0de86c3155e4e840c987b480470dfc0904021803e0084018401f800201c403480b902ce035436f803f003d008600b9151101a1f44010800100860ea401d80b301ba0644022807e804300048a888190e2a1a8c031804301ba00d40b086a90d76054c03f82e90bbe0d2c1d64005803a000e00280110722000400b800502721854001807100220884003837b012e14ac3f080a30f0e20543e584811aea4b940b38503071204840428033247a16b41df804b0dad00160008017000e0dec1b48015011a008401180050a261bd440a876f006e0e1c17582a102424ddc0424029870e019a011c001007a1aec9b78329064e0a6c441816a8043000405e4017809a00040068015002d006e0ed856c800701b40014019803200a402485ad00361b3c03785728037000400c80290da202e400d801107065d14018401b80020124090837f070e00c4047802e803300040148049012e02e400d86f310261dcc40a87dd1aea02d42d68019004200b41918033071216441bf94730022008c00a80308033000402480b900361bcc4098773102a35d405a805b00ca1b3c05080990b5a15cc1df8019024e04ec07e805100a6015c02340538092006c37988151aea1f74308805300220e240424053800200540554051824e0124306801b0de620344098773102a35d402c861100a2013c1c182a300225a1c08f8053039a5c8a02cc0470092006c02bc19d0065006600c84c88053000402b86d100ca02e436785ad00b201841c28bf90f520dec01481b72c8501be1df80a480c35d1405283bf0ae60e145f940598002016405a80550019016602b86d12e89015e00080b5017216b402b852900aa016497988231aea01841c5803280c300940308b3f06fe2cd2030c001002a013202cc05500b22dc202ac0010722015413040598002016402ec39100ab0154012405984c21e1455f82db18f5015e0008391004a173402ac015002101260308049000201840268015070e0172026c081002101261bf8054808b4e84015403d80de000a00dc6a30d4a00b200bc025013d0036993809b00a9000e00080bf007a006c0018059002e01240aa8045009a053400680b501d9013600d800300b2005c02181cb04664dba022c6bb2635005e00b80930396006c00180590466011200bc0930086000c00d80590002005c21f86df012201cc2f9804d014a4ed2005c00b00ad020600580808157002c28540238016008a04bc00b012d02a600581be814f002c29a401d80160072052c00b02f500de0058036813f002cb32409b801602c204ac00b0619024e00587ee810f002c99c408580162cda041c00b15cd01fe0058bf080fb002c620407b80162c4203cc00b174101de0058b0a80eb002c5f3406f80161522036c00b0a9d019e0058bac80c7002c5c4406180162f2a02ec00b164d01560058c0e80a7002c5ac405180162dca027c00b1681011e0058a6a8073002c55640318016300a017c00b163500b60058b6e8043002c63e40178036000c02c8001001a016caaa8065007a17ccb748017001605ec06e40178186000403980e305820164aaf802f0062093442a81d502ba018c0de8ea7008d0036000807301c6006c0018059007a0cdc36f810902c208cc09f940106c62274aaf80c300625162001c00b000202fc28687ef0232000c35c80b500420b5c90040038016000426080db0a2a145c28680030fde00f4086804300e6053400b802d001a5cdcaaa85b506fa01ec32b8874805b000403996f101f9005e005851702321454000814d002e01cc26084c3017e00e407e856704a2030c18b831905c203ec157802c80730004039800d021207742da97a9022a0b8200bc00100e602fc36a86cd0072003408484d506c6005c131403d801600f40e483fb240100f600583fb007901260b9816126d5011636f95492489010e00588008083022c085873d0eaa33340ca832100ed00f62f18010807300043698577001a00f4b9b403580e605840c480b32de1009602a810e8043000405a80c102260a3436c40198232002e00080d68007000400580d70006145c28a93fb0a9a00e400c806d004205340424021a94a06f4007401980020082001c00101ae002c376819f004a000c349817f0d26145c28a80190eea084c062819902850066114801900690096005819f05621b1404186ed02fe00940668216804b145408f821f0d8a067c04186d30d9e0ac4000801500125aa406b800b0a0600ac0e481c7098203fc0b183c302ea026c01280490082000400a96a90ec2096402a80e68083148c0bb8443077608fc353963f0eda1dbc3b9881528e650d4056402582960e52010d509260658a404f401b8392001a005c001028e03ac00593fb002200e400d81b10085006e00593fb0002051c07580390036004412b8186803700040a386ed0016056c008801b2c5206c4012401b814e1fbc031806700d9002e3768001002a067c0a3800b00361b140448079010616cc10e401b8002002c00a80ef01821454b3b814701ae) (q (ReplayFast.packedGroup 4 0x81c1c280550a360e2cbad4005800e00140018019065a002403689fb02fa017c00e4009800201240028009011e003c0058074801f00040248009011e000c0038019065a0d5c04b800f28421bd434488150f4a005c093813f0892004a00bd5b3077e36640154009812e00140048079070e01da004c527006e012433f808300120dfc23e400f8092184c0154007800e01240108096800f001404b802b0002012404380a30f9620bc03e8039141219fc008801500f5001600080490056025c4178005000e003c03f801500520022007c049105e007a003c001000a000c024802b286a025c00c88150f4a184c196850d06ae001c007848103424fb404a83bf01f2004e042837f009d003e0008003000a001c2a189fb023a0f7c2868019065a01c4069856d001e004c035809d0fa5003e00080710bd60224ac7847b013a529400740078002150c4fd8157023a0f94376856d004e0c6c15980cb086605240a7958e800b00040158049000650d404b882f0032206438a861300e20044110852b0f0e1204002942b065a0d5c1d682e9002605442f4856d047205e4053400580220e240334003800a000c00b800700aa1732003c001000e00f405a8328800f00040028003002e111c0038207070a01541c5811a800f001400185cc800b00040018007017e) (ReplayFast.packedGroup 1 0x100060032000c0010009000e00280030003000402e40038152000c00c800500020e440128011002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35260 : (runProg 6 (evenMask 217) (s35260,get4 s35260 0) p35260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [14] [1, 2] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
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
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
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
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h31 h32 h48 h64 h78 h86 h91 h96 h106 h110 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u95 := (R u31 Z1553 31)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35260 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,Z7161,(R u1 Z4 1)⟩,⟨Z733,(R Z4967 u102 102),(R (R Z7767 u30 30) u64 64),Z733⟩,⟨(R u4 Z1831 4),(R Z5575 u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2752 117),(R Z6670 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4171 u86 86),Z7280,(R u68 Z172 68)⟩,⟨(R u4 Z986 4),(R Z5106 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2030,Z5859,Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z6806,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4368 u91 91),(R Z7434 u30 30),(R u68 Z378 68)⟩,⟨(R Z1231 u86 86),(R Z5260 u109 109),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2241,Z6176,Z2241,Z2241⟩,⟨Z3258,(R Z6931 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u68 Z583 68),(R Z4634 u109 109),Z7586,(R u68 Z583 68)⟩,⟨(R u32 (R u31 Z1555 31) 32),(R Z5425 u91 91),(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨(R Z2607 u122 122),Z6424,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3613,Z7047,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,Z7188,(R u65 Z25 65)⟩,⟨(R u48 (R u32 Z768 32) 48),Z5007,(R Z7836 u64 64),(R u48 (R u32 Z768 32) 48)⟩,⟨Z1865,(R Z5676 u102 102),Z1865,Z1865⟩,⟨(R u53 Z2808 53),Z6719,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4206 u102 102),(R Z7306 u64 64),(R u65 Z219 65)⟩,⟨(R u53 Z1027 53),(R (R Z5146 u86 86) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2082 u102 102) u112 112),Z5982,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R (R u121 Z2945 121) u122 122),Z6837,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u65 Z430 65),Z4407,(R Z7467 u64 64),(R u65 Z430 65)⟩,⟨Z1288,Z5306,Z1288,Z1288⟩,⟨Z2321,(R Z6254 u30 30),Z2321,Z2321⟩,⟨Z3357,Z6954,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z631 78),Z4696,(R Z7644 u30 30),(R u78 Z631 78)⟩,⟨(R u31 Z1571 31),(R Z5463 u91 91),(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨Z2659,Z6470,Z2659,Z2659⟩,⟨Z3672,Z7071,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4068,Z7212,(R u68 (R u65 Z63 65) 68)⟩,⟨Z885,Z5050,Z885,Z885⟩,⟨(R Z1948 u46 46),Z5724,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2846 117),(R Z6747 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z307,Z4252,Z7371,Z307⟩,⟨Z1129,(R (R Z5188 u86 86) u126 126),Z1129,Z1129⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6046,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨(R u121 Z3039 121),Z6884,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z493,(R Z4498 u102 102),Z7501,Z493⟩,⟨(R Z1336 u122 122),Z5339,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2444,Z6318,Z2444,Z2444⟩,⟨Z3417,(R Z6981 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z690 78),(R Z4912 u86 86),Z7676,(R u78 Z690 78)⟩,⟨Z1724,(R Z5499 u91 91),Z1724,Z1724⟩,⟨(R u124 Z2697 124),(R Z6538 u30 30),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3738,(R Z7094 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4124 u86 86),(R Z7237 u64 64),(R u4 Z155 4)⟩,⟨Z942,(R Z5077 u86 86),Z942,Z942⟩,⟨Z2010,Z5806,Z2010,Z2010⟩,⟨Z2898,Z6781,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z340 4),(R Z4327 u91 91),Z7411,(R u4 Z340 4)⟩,⟨Z1178,(R Z5217 u91 91),Z1178,Z1178⟩,⟨Z2222,Z6122,Z2222,Z2222⟩,⟨Z3105,Z6905,Z3105,Z3105⟩⟩,⟨⟨(R Z545 u91 91),Z4539,Z7546,(R Z545 u91 91)⟩,⟨(R Z1418 u60 60),Z5389,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6358,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3493,Z7024,Z3493,Z3493⟩⟩,⟨⟨(R u31 Z711 31),(R Z4937 u91 91),(R Z7722 u64 64),(R u31 Z711 31)⟩,⟨Z1797,Z5537,Z1797,Z1797⟩,⟨(R u53 Z2735 53),Z6622,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3797,Z7123,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R Z7171 u64 64),(R u1 Z12 1)⟩,⟨Z740,Z4974,Z7803,Z740⟩,⟨(R u4 Z1837 4),Z5580,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),Z6682,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4176 u86 86),Z7285,(R u1 Z176 1)⟩,⟨(R u68 Z999 68),(R (R Z5113 u86 86) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u48 Z2039 48),(R Z5868 u126 126),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z2928 57),(R Z6819 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4376 u102 102),Z7442,(R u1 Z389 1)⟩,⟨Z1235,(R Z5266 u126 126),Z1235,Z1235⟩,⟨(R (R Z2266 u42 42) u60 60),Z6186,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u124 Z3295 124),Z6935,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4646 u109 109),(R Z7617 u64 64),(R u68 Z590 68)⟩,⟨(R u32 (R u31 Z1559 31) 32),(R Z5430 u91 91),(R u32 (R u31 Z1559 31) 32),(R u32 (R u31 Z1559 31) 32)⟩,⟨(R Z2611 u122 122),Z6438,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3625,Z7053,Z3625,Z3625⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3915 u91 91),(R Z7192 u30 30),(R u65 Z29 65)⟩,⟨(R u78 Z786 78),(R Z5021 u109 109),(R Z7852 u64 64),(R u78 Z786 78)⟩,⟨(R u53 Z1879 53),(R (R Z5683 u102 102) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2818 53),Z6731,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z244,Z4220,(R Z7331 u64 64),Z244⟩,⟨(R u53 Z1039 53),(R Z5161 u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u57 Z2100 57),Z5998,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2999,(R (R Z6847 u30 30) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z461 u14 14),(R Z4415 u126 126),Z7474,(R Z461 u14 14)⟩,⟨Z1308,(R Z5313 u91 91),Z1308,Z1308⟩,⟨(R u48 Z2404 48),Z6270,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,(R Z6961 u30 30),Z3375,Z3375⟩⟩,⟨⟨(R Z651 u109 109),(R Z4714 u126 126),(R Z7649 u30 30),(R Z651 u109 109)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R Z5477 u91 91),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2663,Z6486,Z2663,Z2663⟩,⟨Z3680,Z7076,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4080,(R Z7217 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨Z905,(R Z5057 u86 86),Z905,Z905⟩,⟨Z1982,(R Z5731 u109 109),Z1982,Z1982⟩,⟨Z2878,Z6752,Z2878,Z2878⟩⟩,⟨⟨Z321,Z4272,Z7390,Z321⟩,⟨Z1135,Z5194,Z1135,Z1135⟩,⟨(R (R u106 Z2186 106) u122 122),Z6058,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u124 Z3086 124),Z6890,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z515,(R (R Z4506 u102 102) u126 126),(R Z7511 u64 64),Z515⟩,⟨(R Z1340 u122 122),(R Z5357 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2448 u109 109) u112 112),Z6326,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3424,Z6990,Z3424,Z3424⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4917 u86 86),(R Z7681 u64 64),(R u110 (R u78 Z694 78) 110)⟩,⟨(R Z1738 u42 42),(R Z5505 u91 91),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u124 Z2703 124),(R Z6550 u30 30),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3758,(R Z7108 u30 30),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4142 u86 86) u102 102),Z7246,(R u68 Z160 68)⟩,⟨(R Z964 u91 91),(R (R Z5086 u86 86) u126 126),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2016,(R Z5816 u126 126),Z2016,Z2016⟩,⟨Z2902,Z6787,Z2902,Z2902⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4338 u91 91) u109 109),Z7417,(R u4 Z347 4)⟩,⟨Z1182,(R Z5223 u102 102),Z1182,Z1182⟩,⟨Z2226,Z6138,Z2226,Z2226⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6910,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4549,(R Z7556 u64 64),(R u4 Z554 4)⟩,⟨Z1447,(R Z5396 u109 109),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6377,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3505,Z7029,Z3505,Z3505⟩⟩,⟨⟨(R u31 Z715 31),(R Z4950 u126 126),(R Z7746 u30 30),(R u31 Z715 31)⟩,⟨Z1805,(R Z5551 u109 109),Z1805,Z1805⟩,⟨(R u117 Z2739 117),Z6634,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3803,(R Z7131 u30 30),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,Z7176,(R u1 Z16 1)⟩,⟨Z749,(R Z4991 u102 102),Z7820,Z749⟩,⟨(R u68 Z1853 68),(R Z5654 u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),Z6704,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4186 u86 86),Z7294,(R u1 Z193 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5130 u86 86) u102 102) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u48 Z2050 48),Z5958,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2937 121),Z6824,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4388,(R Z7448 u30 30),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),Z5284,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u124 Z2276 124),Z6210,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3331,Z6940,Z3331,Z3331⟩⟩,⟨⟨Z615,Z4678,(R Z7631 u64 64),Z615⟩,⟨(R u32 (R u31 Z1563 31) 32),(R (R Z5449 u91 91) u102 102),(R u32 (R u31 Z1563 31) 32),(R u32 (R u31 Z1563 31) 32)⟩,⟨Z2635,(R Z6448 u64 64),Z2635,Z2635⟩,⟨Z3637,(R Z7058 u30 30),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3971,Z7197,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5032 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1909 117),(R Z5697 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2822 53),Z6736,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z4234,Z7338,(R (R Z277 u86 86) u102 102)⟩,⟨(R u117 Z1067 117),(R (R Z5168 u86 86) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6018,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3013 57),Z6869,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4470 u102 102),Z7481,(R (R Z466 u14 14) u42 42)⟩,⟨Z1315,(R Z5321 u91 91),Z1315,Z1315⟩,⟨(R u48 Z2408 48),(R Z6292 u64 64),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3382,Z6971,Z3382,Z3382⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4720,Z7662,(R u110 (R u78 Z682 78) 110)⟩,⟨(R u1 Z1663 1),(R (R Z5483 u91 91) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,Z6502,Z2670,Z2670⟩,⟨Z3719,(R Z7081 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4104,(R Z7226 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z915 u86 86),(R Z5062 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1998,(R Z5745 u126 126),Z1998,Z1998⟩,⟨(R Z2884 u64 64),Z6761,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z328,Z4292,Z7398,Z328⟩,⟨Z1156,(R Z5206 u126 126),Z1156,Z1156⟩,⟨Z2198,Z6077,Z2198,Z2198⟩,⟨(R u124 Z3096 124),Z6896,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z520,(R Z4512 u102 102),(R Z7521 u64 64),Z520⟩,⟨Z1349,Z5367,Z1349,Z1349⟩,⟨(R Z2452 u112 112),Z6338,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3430,(R Z6996 u30 30),Z3430,Z3430⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4922 u91 91),(R Z7695 u30 30),(R u110 (R u78 Z698 78) 110)⟩,⟨(R Z1761 u102 102),(R (R Z5524 u102 102) u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u124 Z2710 124),(R Z6562 u30 30),(R u124 Z2710 124),(R u124 Z2710 124)⟩,⟨Z3762,Z7113,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4154 u86 86),(R Z7255 u30 30),(R u68 Z164 68)⟩,⟨(R Z969 u91 91),(R (R Z5093 u86 86) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2022,(R Z5828 u109 109),Z2022,Z2022⟩,⟨Z2906,(R Z6792 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z361 68),(R Z4347 u91 91),Z7423,(R u68 Z361 68)⟩,⟨(R u32 Z1193 32),Z5230,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2233,Z6148,Z2233,Z2233⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6916 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4605,Z7567,(R u4 Z561 4)⟩,⟨(R Z1495 u95 95),(R Z5410 u126 126),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2576,Z6394,Z2576,Z2576⟩,⟨Z3534,Z7037,Z3534,Z3534⟩⟩,⟨⟨(R u31 Z719 31),(R Z4955 u91 91),(R Z7754 u30 30),(R u31 Z719 31)⟩,⟨Z1815,Z5558,Z1815,Z1815⟩,⟨(R u117 Z2743 117),(R Z6650 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3826,(R (R Z7136 u30 30) u64 64),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3879,Z7183,(R u65 Z21 65)⟩,⟨(R Z755 u95 95),(R Z5001 u102 102),(R Z7831 u64 64),(R Z755 u95 95)⟩,⟨(R u68 Z1860 68),(R (R Z5661 u102 102) u126 126),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2780 117),(R Z6712 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4194 u91 91),Z7300,(R u65 Z212 65)⟩,⟨(R u68 Z1015 68),(R Z5139 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2078 u102 102) u112 112),Z5972,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u121 Z2941 121),(R Z6829 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4402,Z7461,(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5291 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2316 u46 46),Z6224,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3351,(R Z6945 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z624 u14 14),Z4690,Z7637,(R Z624 u14 14)⟩,⟨(R u31 Z1567 31),(R Z5458 u91 91),(R u31 Z1567 31),(R u31 Z1567 31)⟩,⟨Z2647,(R Z6456 u30 30),Z2647,Z2647⟩,⟨Z3644,Z7066,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4054,Z7204,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z854 65),(R Z5045 u126 126),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1931,(R Z5717 u109 109),Z1931,Z1931⟩,⟨(R u117 Z2836 117),Z6741,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z302,Z4240,Z7351,Z302⟩,⟨Z1095,(R (R Z5181 u86 86) u126 126),Z1095,Z1095⟩,⟨(R u106 Z2164 106),(R Z6028 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6876,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4484 u102 102) u109 109),(R Z7488 u64 64),(R u78 Z478 78)⟩,⟨Z1325,(R Z5328 u102 102),Z1325,Z1325⟩,⟨Z2412,Z6306,Z2412,Z2412⟩,⟨Z3390,Z6976,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4906 u86 86) u91 91),Z7668,(R u78 Z686 78)⟩,⟨(R u65 Z1698 65),(R Z5494 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2691 u60 60),Z6524,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3732,Z7087,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4108,Z7232,(R u4 Z147 4)⟩,⟨Z935,(R (R Z5071 u86 86) u126 126),Z935,Z935⟩,⟨Z2003,(R Z5792 u109 109),Z2003,Z2003⟩,⟨Z2894,Z6767,Z2894,Z2894⟩⟩,⟨⟨Z333,Z4310,Z7405,Z333⟩,⟨Z1167,(R Z5211 u91 91),Z1167,Z1167⟩,⟨Z2215,(R Z6098 u64 64),Z2215,Z2215⟩,⟨(R u124 (R Z3100 u122 122) 124),Z6901,(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4522 u109 109),(R Z7529 u30 30),(R Z540 u91 91)⟩,⟨(R u32 Z1395 32),Z5372,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u48 Z2472 48),(R Z6346 u64 64),(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3446,Z7016,Z3446,Z3446⟩⟩,⟨⟨Z707,(R Z4929 u109 109),Z7712,Z707⟩,⟨Z1788,(R (R Z5530 u102 102) u126 126),Z1788,Z1788⟩,⟨(R u53 Z2726 53),Z6606,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3780,(R Z7118 u30 30),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4160 u86 86) u109 109),Z7270,(R u68 Z168 68)⟩,⟨(R u4 Z978 4),(R (R Z5098 u86 86) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2026,(R (R Z5837 u109 109) u126 126),Z2026,Z2026⟩,⟨Z2910,Z6800,Z2910,Z2910⟩⟩,⟨⟨(R u68 Z371 68),(R Z4356 u91 91),Z7429,(R u68 Z371 68)⟩,⟨Z1215,(R Z5247 u102 102),Z1215,Z1215⟩,⟨Z2237,Z6162,Z2237,Z2237⟩,⟨Z3211,Z6921,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z574 68),(R Z4614 u126 126),Z7576,(R u68 Z574 68)⟩,⟨(R Z1499 u95 95),(R (R Z5419 u91 91) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2598,Z6406,Z2598,Z2598⟩,⟨Z3572,Z7041,Z3572,Z3572⟩⟩,⟨⟨Z723,(R Z4961 u91 91),(R Z7760 u30 30),Z723⟩,⟨(R u4 Z1822 4),(R (R Z5564 u109 109) u126 126),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2748 117),Z6661,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3830,Z7155,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3841,(R Z7162 u64 64),(R u1 Z8 1)⟩,⟨Z735,Z4968,(R (R Z7768 u30 30) u64 64),Z735⟩,⟨(R u4 Z1833 4),Z5576,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R Z6672 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z173 68),(R Z4173 u86 86),Z7281,(R u68 Z173 68)⟩,⟨(R u4 Z987 4),(R (R Z5107 u86 86) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u48 Z2032 48),(R Z5862 u126 126),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u57 Z2920 57),Z6807,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4373 u102 102),Z7436,(R u68 Z379 68)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5262,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2242,Z6178,Z2242,Z2242⟩,⟨(R Z3259 u95 95),Z6932,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4636 u109 109),(R Z7591 u30 30),(R u68 Z586 68)⟩,⟨(R u32 (R u31 Z1556 31) 32),(R Z5426 u91 91),(R u32 (R u31 Z1556 31) 32),(R u32 (R u31 Z1556 31) 32)⟩,⟨(R Z2608 u122 122),Z6425,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3615,Z7048,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,Z7189,(R u65 Z26 65)⟩,⟨(R u48 (R u32 Z777 32) 48),Z5008,(R Z7841 u64 64),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1871,(R (R Z5678 u102 102) u126 126),Z1871,Z1871⟩,⟨(R u53 Z2809 53),Z6720,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z225,Z4210,Z7308,Z225⟩,⟨(R u53 Z1032 53),(R Z5147 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2083,Z5986,Z2083,Z2083⟩,⟨(R u57 Z2951 57),(R Z6838 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4408,Z7469,(R u65 Z431 65)⟩,⟨Z1290,(R Z5308 u126 126),Z1290,Z1290⟩,⟨Z2401,(R Z6256 u30 30),Z2401,Z2401⟩,⟨Z3359,Z6957,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z633 78),(R Z4702 u126 126),(R Z7645 u30 30),(R u78 Z633 78)⟩,⟨(R u31 Z1572 31),(R (R Z5473 u91 91) u109 109),(R u31 Z1572 31),(R u31 Z1572 31)⟩,⟨Z2660,Z6471,Z2660,Z2660⟩,⟨Z3674,(R Z7072 u30 30),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4074 u102 102),Z7213,(R u68 (R u65 Z64 65) 68)⟩,⟨Z887,(R Z5052 u126 126),Z887,Z887⟩,⟨(R Z1949 u46 46),(R Z5726 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2847 117),Z6748,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z315,(R Z4254 u91 91),(R Z7376 u64 64),Z315⟩,⟨Z1130,(R Z5189 u86 86),Z1130,Z1130⟩,⟨(R u110 (R u106 Z2175 106) 110),Z6050,(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨(R u124 Z3083 124),Z6885,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z503,(R Z4499 u102 102),(R Z7502 u30 30),Z503⟩,⟨(R Z1337 u122 122),(R Z5352 u102 102),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2445,Z6320,Z2445,Z2445⟩,⟨Z3418,Z6984,Z3418,Z3418⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4913 u86 86) u109 109),(R Z7677 u64 64),(R u110 (R u78 Z691 78) 110)⟩,⟨(R Z1734 u42 42),(R (R Z5501 u91 91) u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2699,(R Z6540 u30 30),Z2699,Z2699⟩,⟨Z3739,Z7095,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4126 u86 86),(R Z7238 u30 30),(R u4 Z156 4)⟩,⟨Z944,(R (R Z5080 u86 86) u109 109),Z944,Z944⟩,⟨Z2011,Z5810,Z2011,Z2011⟩,⟨Z2899,Z6782,Z2899,Z2899⟩⟩,⟨⟨(R u4 Z341 4),(R Z4328 u91 91),Z7412,(R u4 Z341 4)⟩,⟨(R Z1179 u95 95),(R Z5218 u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2223,Z6126,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6906,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z546,Z4540,Z7547,Z546⟩,⟨(R u124 Z1435 124),(R Z5391 u109 109),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6362 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,Z7025,Z3495,Z3495⟩⟩,⟨⟨Z712,(R Z4940 u102 102),(R Z7731 u64 64),Z712⟩,⟨Z1799,Z5538,Z1799,Z1799⟩,⟨(R u53 Z2736 53),(R Z6626 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3799,Z7126,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R Z7172 u64 64),(R u1 Z13 1)⟩,⟨Z742,Z4975,(R Z7807 u64 64),Z742⟩,⟨(R u4 Z1838 4),(R Z5582 u126 126),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R Z6686 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4182 u86 86) u126 126),(R Z7286 u64 64),(R u1 Z180 1)⟩,⟨(R u68 Z1002 68),(R Z5114 u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2042,(R Z5871 u126 126),Z2042,Z2042⟩,⟨(R u57 Z2929 57),Z6821,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4379,(R Z7443 u64 64),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5267,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2270 106),(R Z6196 u30 30),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z6936 u30 30),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4648 u109 109),(R Z7622 u64 64),(R u68 Z592 68)⟩,⟨(R u32 (R u31 Z1560 31) 32),(R (R Z5443 u91 91) u102 102),(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,⟨Z2613,Z6440,Z2613,Z2613⟩,⟨Z3632,Z7055,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3931,Z7194,(R u65 Z30 65)⟩,⟨(R (R Z809 u96 96) u112 112),Z5025,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u53 Z1885 53),(R (R (R Z5685 u102 102) u109 109) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2819 53),Z6732,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4222 u109 109),Z7332,(R Z249 u14 14)⟩,⟨(R u117 Z1062 117),(R (R Z5163 u86 86) u126 126),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2102 57),Z6002,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3010 57),(R Z6862 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4416 u126 126),Z7476,(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1310 u30 30),(R Z5316 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u48 Z2405 48),Z6274,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3376,Z6965,Z3376,Z3376⟩⟩,⟨⟨(R u78 Z679 78),(R Z4716 u126 126),(R Z7650 u30 30),(R u78 Z679 78)⟩,⟨(R u32 Z1623 32),(R (R Z5479 u91 91) u126 126),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2665,(R Z6490 u64 64),Z2665,Z2665⟩,⟨Z3682,Z7077,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4086,Z7220,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z911 u86 86),(R (R Z5058 u86 86) u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1984,Z5738,Z1984,Z1984⟩,⟨(R Z2880 u64 64),Z6753,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z322,(R Z4282 u109 109),(R Z7391 u64 64),Z322⟩,⟨(R u31 Z1137 31),(R Z5200 u109 109),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2189,(R Z6062 u30 30),Z2189,Z2189⟩,⟨(R u124 Z3087 124),(R Z6891 u30 30),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z517,(R (R Z4507 u102 102) u126 126),Z7515,Z517⟩,⟨(R u31 Z1342 31),(R Z5359 u102 102),(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6328,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3425,(R Z6991 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4919 u86 86) u126 126),(R Z7686 u64 64),(R u78 Z695 78)⟩,⟨(R u106 Z1740 106),(R (R Z5508 u91 91) u126 126),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u124 Z2706 124),(R Z6552 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3759,Z7110,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4143 u86 86) u102 102),(R Z7247 u64 64),(R u68 Z161 68)⟩,⟨Z966,(R Z5087 u86 86),Z966,Z966⟩,⟨Z2018,(R Z5824 u109 109),Z2018,Z2018⟩,⟨Z2903,Z6788,Z2903,Z2903⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4340 u91 91) u109 109),Z7420,(R u4 Z351 4)⟩,⟨(R u32 Z1184 32),Z5224,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2228,Z6140,Z2228,Z2228⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6911,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4552,Z7559,(R u4 Z555 4)⟩,⟨Z1478,Z5404,Z1478,Z1478⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6378,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3506,(R Z7030 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z716,Z4951,(R (R Z7747 u30 30) u64 64),Z716⟩,⟨Z1808,Z5554,Z1808,Z1808⟩,⟨(R u117 Z2740 117),Z6642,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3805,(R Z7132 u30 30),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,Z7177,(R u1 Z17 1)⟩,⟨(R Z752 u95 95),(R Z4993 u102 102),Z7821,(R Z752 u95 95)⟩,⟨(R u68 Z1854 68),(R (R Z5655 u102 102) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2761 53),(R Z6706 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4187 u86 86),Z7295,(R u65 Z202 65)⟩,⟨(R u68 Z1010 68),(R (R Z5134 u86 86) u102 102),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2062,Z5962,Z2062,Z2062⟩,⟨(R u121 Z2938 121),Z6826,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4390 u109 109),(R Z7450 u30 30),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z5287 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2278 124),Z6212,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3337,Z6941,Z3337,Z3337⟩⟩,⟨⟨Z618,Z4679,(R Z7633 u30 30),Z618⟩,⟨(R u31 Z1564 31),(R (R Z5450 u91 91) u102 102),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2639,Z6450,Z2639,Z2639⟩,⟨Z3639,Z7060,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4049 u86 86),Z7199,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),(R (R Z5034 u109 109) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1913 117),(R (R Z5703 u102 102) u126 126),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2833 117),Z6737,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z281,Z4236,Z7341,Z281⟩,⟨(R u117 Z1069 117),(R (R (R Z5170 u86 86) u109 109) u126 126),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z6020,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3014 57),Z6871,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4472 u102 102),(R Z7482 u64 64),(R u78 Z472 78)⟩,⟨Z1316,(R Z5322 u91 91),Z1316,Z1316⟩,⟨(R u48 Z2409 48),Z6294,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,(R Z6972 u30 30),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z683 78),(R Z4730 u126 126),Z7665,(R u78 Z683 78)⟩,⟨Z1680,(R (R Z5484 u91 91) u109 109),Z1680,Z1680⟩,⟨Z2678,Z6506,Z2678,Z2678⟩,⟨Z3725,Z7083,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4105,Z7227,(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z916 u86 86),(R Z5064 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1999,(R Z5748 u126 126),Z1999,Z1999⟩,⟨(R Z2885 u64 64),Z6762,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z329,Z4294,Z7399,Z329⟩,⟨Z1158,Z5207,Z1158,Z1158⟩,⟨Z2207,Z6078,Z2207,Z2207⟩,⟨(R u124 Z3097 124),Z6898,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z523,Z4518,(R Z7523 u30 30),Z523⟩,⟨(R u31 Z1358 31),Z5368,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u48 Z2459 48),Z6340,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3441,(R (R Z7000 u30 30) u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z699 78),Z4923,(R (R Z7696 u30 30) u64 64),(R u78 Z699 78)⟩,⟨Z1765,(R Z5526 u102 102),Z1765,Z1765⟩,⟨Z2715,(R (R Z6566 u30 30) u64 64),Z2715,Z2715⟩,⟨Z3763,Z7115,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4155 u86 86),(R (R Z7256 u30 30) u64 64),(R u68 Z165 68)⟩,⟨Z970,(R (R (R Z5094 u86 86) u91 91) u109 109),Z970,Z970⟩,⟨Z2023,(R Z5831 u109 109),Z2023,Z2023⟩,⟨Z2907,Z6795,Z2907,Z2907⟩⟩,⟨⟨(R u68 Z365 68),(R Z4352 u91 91),(R Z7424 u30 30),(R u68 Z365 68)⟩,⟨(R u32 Z1197 32),Z5231,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2234,Z6150,Z2234,Z2234⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6917,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4606,(R Z7568 u30 30),(R u4 Z563 4)⟩,⟨(R Z1496 u95 95),Z5411,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2581,(R Z6398 u64 64),Z2581,Z2581⟩,⟨Z3566,Z7038,Z3566,Z3566⟩⟩,⟨⟨Z720,(R Z4957 u91 91),(R Z7756 u30 30),Z720⟩,⟨Z1816,(R Z5560 u109 109),Z1816,Z1816⟩,⟨(R u117 Z2744 117),(R Z6652 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3827,Z7146,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,Z7185,(R u65 Z22 65)⟩,⟨(R Z756 u95 95),Z5003,(R Z7832 u64 64),(R Z756 u95 95)⟩,⟨(R u68 Z1862 68),(R (R Z5672 u102 102) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u126 126),Z6714,(R (R (R Z2805 u86 86) u102 102) u126 126),(R (R (R Z2805 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4196 u91 91),Z7301,(R u65 Z213 65)⟩,⟨(R u68 Z1016 68),(R (R Z5140 u86 86) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2079 u102 102),Z5974,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z2942 121),Z6831,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4404,Z7462,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5302,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u46 46),Z6226,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3352,Z6947,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z626 78),Z4691,Z7640,(R u78 Z626 78)⟩,⟨(R u31 Z1568 31),(R Z5459 u91 91),(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2648,Z6462,Z2648,Z2648⟩,⟨Z3647,(R Z7067 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4056,(R Z7205 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨Z864,Z5046,Z864,Z864⟩,⟨Z1937,Z5719,Z1937,Z1937⟩,⟨(R u117 Z2843 117),Z6742,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z303,(R Z4246 u126 126),(R Z7352 u64 64),Z303⟩,⟨(R Z1098 u30 30),(R Z5182 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u106 Z2166 106),Z6030,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6877 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R Z4490 u102 102),Z7490,(R u106 (R u78 Z479 78) 106)⟩,⟨Z1326,Z5329,Z1326,Z1326⟩,⟨Z2413,Z6308,Z2413,Z2413⟩,⟨Z3412,Z6977,Z3412,Z3412⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4907 u86 86),(R Z7672 u64 64),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u65 Z1700 65),(R Z5495 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u60 60),Z6526,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3733,Z7088,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4114 u126 126),Z7233,(R u4 Z152 4)⟩,⟨Z938,(R Z5072 u86 86),Z938,Z938⟩,⟨Z2004,(R (R Z5794 u109 109) u126 126),Z2004,Z2004⟩,⟨Z2895,Z6768,Z2895,Z2895⟩⟩,⟨⟨Z334,(R Z4314 u91 91),Z7408,Z334⟩,⟨Z1174,(R Z5213 u91 91),Z1174,Z1174⟩,⟨Z2216,(R Z6100 u64 64),Z2216,Z2216⟩,⟨(R u124 (R Z3101 u122 122) 124),Z6902,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z541,(R Z4524 u109 109),(R (R Z7530 u30 30) u64 64),Z541⟩,⟨Z1396,(R Z5382 u109 109),Z1396,Z1396⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6348 u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3488,Z7017,Z3488,Z3488⟩⟩,⟨⟨(R u31 Z708 31),Z4933,(R Z7717 u64 64),(R u31 Z708 31)⟩,⟨Z1789,(R Z5531 u102 102),Z1789,Z1789⟩,⟨(R u53 Z2728 53),Z6610,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3787,Z7120,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4166 u86 86),Z7272,(R u68 Z169 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5100 u86 86) u91 91) u126 126),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2027,(R Z5855 u126 126),Z2027,Z2027⟩,⟨Z2911,Z6801,Z2911,Z2911⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4362 u91 91) u126 126),Z7431,(R u68 Z372 68)⟩,⟨Z1218,(R Z5249 u102 102),Z1218,Z1218⟩,⟨Z2238,(R Z6166 u64 64),Z2238,Z2238⟩,⟨(R Z3232 u64 64),Z6925,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4616 u126 126),(R Z7577 u64 64),(R u68 Z577 68)⟩,⟨(R u78 Z1532 78),(R Z5420 u91 91),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2599,(R Z6410 u30 30),Z2599,Z2599⟩,⟨Z3581,Z7042,Z3581,Z3581⟩⟩,⟨⟨(R u31 Z724 31),(R Z4962 u91 91),(R Z7761 u30 30),(R u31 Z724 31)⟩,⟨(R u4 Z1825 4),(R Z5565 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2749 117),Z6662,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3831,(R Z7157 u64 64),Z3831,Z3831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3854,Z7165,(R u1 Z10 1)⟩,⟨Z736,Z4970,Z7797,Z736⟩,⟨(R u4 Z1834 4),Z5577,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),Z6678,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4174 u86 86),(R Z7282 u64 64),(R u68 Z174 68)⟩,⟨(R u4 Z989 4),(R Z5109 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2033,(R Z5864 u126 126),Z2033,Z2033⟩,⟨(R u57 Z2921 57),Z6812,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z384,(R Z4374 u102 102),Z7438,Z384⟩,⟨(R Z1233 u96 96),Z5263,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u48 Z2247 48),Z6182,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3260 u95 95),Z6933,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4642 u109 109) u126 126),(R (R Z7596 u30 30) u64 64),(R u68 Z587 68)⟩,⟨(R u32 (R u31 Z1557 31) 32),(R Z5427 u91 91),(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨Z2609,Z6426,Z2609,Z2609⟩,⟨Z3619,Z7051,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,Z7190,(R u65 Z27 65)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z5010 u126 126),(R Z7842 u64 64),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u53 Z1874 53),(R Z5679 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2810 53),Z6725,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z228,Z4212,Z7320,Z228⟩,⟨(R u53 Z1036 53),(R (R Z5157 u86 86) u109 109),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u57 Z2095 57),(R Z5990 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2953 57),(R Z6842 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,(R Z4413 u126 126),Z7471,Z436⟩,⟨Z1296,Z5309,Z1296,Z1296⟩,⟨(R u48 Z2402 48),Z6262,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3372,(R Z6958 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z637,(R Z4704 u126 126),(R Z7646 u30 30),Z637⟩,⟨(R u32 (R u31 Z1611 31) 32),(R Z5475 u91 91),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2661,Z6482,Z2661,Z2661⟩,⟨Z3675,Z7074,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4075 u102 102),Z7215,(R u68 (R u65 Z65 65) 68)⟩,⟨Z888,Z5053,Z888,Z888⟩,⟨(R Z1950 u46 46),(R Z5728 u109 109),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2848 117),Z6749,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z316,(R Z4256 u91 91),Z7386,Z316⟩,⟨Z1132,(R (R Z5192 u86 86) u126 126),Z1132,Z1132⟩,⟨(R u106 Z2177 106),Z6052,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 Z3084 124),Z6886,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z512,(R Z4500 u102 102),Z7506,Z512⟩,⟨(R Z1338 u122 122),(R Z5354 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2446,Z6322,Z2446,Z2446⟩,⟨Z3420,Z6986,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z692 78),(R Z4915 u86 86),Z7679,(R u78 Z692 78)⟩,⟨Z1735,(R Z5502 u91 91),Z1735,Z1735⟩,⟨(R u124 Z2700 124),(R Z6546 u30 30),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3741,(R Z7097 u30 30),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4130 u86 86) u91 91),Z7240,(R u4 Z157 4)⟩,⟨Z950,(R Z5082 u86 86),Z950,Z950⟩,⟨Z2012,(R Z5812 u126 126),Z2012,Z2012⟩,⟨Z2900,(R Z6783 u30 30),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z345 4),(R Z4334 u91 91),(R Z7413 u30 30),(R u4 Z345 4)⟩,⟨(R Z1180 u95 95),(R (R Z5220 u91 91) u126 126),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2224,(R Z6130 u30 30),Z2224,Z2224⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6907 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4546 u126 126),Z7552,(R u4 Z548 4)⟩,⟨(R u124 Z1436 124),(R Z5393 u109 109),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6370,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,(R Z7026 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R u31 Z713 31),Z4941,(R Z7742 u30 30),(R u31 Z713 31)⟩,⟨Z1802,(R Z5540 u126 126),Z1802,Z1802⟩,⟨(R u117 Z2737 117),(R Z6628 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3800,(R Z7127 u64 64),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,Z7173,(R u1 Z14 1)⟩,⟨Z744,(R Z4977 u126 126),Z7810,Z744⟩,⟨(R u68 Z1848 68),Z5583,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2758 53),(R Z6688 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4184 u86 86) u126 126),Z7290,(R u1 Z186 1)⟩,⟨(R u68 Z1004 68),(R (R Z5127 u86 86) u102 102),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u48 Z2044 48),Z5895,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u121 Z2935 121),Z6822,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4380,(R Z7445 u30 30),(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),(R Z5277 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6202,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3317,Z6938,Z3317,Z3317⟩⟩,⟨⟨Z595,Z4674,Z7625,Z595⟩,⟨(R u32 (R u31 Z1561 31) 32),(R (R Z5445 u91 91) u102 102),(R u32 (R u31 Z1561 31) 32),(R u32 (R u31 Z1561 31) 32)⟩,⟨Z2623,Z6442,Z2623,Z2623⟩,⟨Z3633,Z7056,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3958,Z7195,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z5027 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1888 53),(R (R Z5686 u102 102) u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2820 53),Z6733,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4224 u109 109),(R Z7333 u30 30),(R Z250 u14 14)⟩,⟨(R u117 Z1064 117),(R Z5164 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6006,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3011 57),Z6863,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4418,Z7477,(R Z464 u42 42)⟩,⟨(R Z1311 u30 30),(R Z5318 u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u48 Z2406 48),Z6284,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3378,Z6968,Z3378,Z3378⟩⟩,⟨⟨(R u78 Z680 78),Z4718,(R (R Z7651 u30 30) u64 64),(R u78 Z680 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5480 u91 91),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2666,(R Z6492 u64 64),Z2666,Z2666⟩,⟨Z3683,Z7079,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4090 u109 109),Z7221,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z913 u86 86),(R Z5059 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1986,Z5742,Z1986,Z1986⟩,⟨(R Z2881 u64 64),Z6756,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z323,Z4290,(R Z7396 u64 64),Z323⟩,⟨(R u31 Z1143 31),Z5202,(R u31 Z1143 31),(R u31 Z1143 31)⟩,⟨Z2194,Z6070,Z2194,Z2194⟩,⟨(R u124 Z3088 124),Z6893,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z518,(R (R Z4508 u102 102) u126 126),Z7516,Z518⟩,⟨(R u31 Z1346 31),(R (R Z5361 u102 102) u126 126),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6330,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3427,(R Z6993 u30 30),Z3427,Z3427⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4920 u86 86),(R Z7687 u64 64),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u106 Z1746 106),(R Z5521 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u124 Z2707 124),(R Z6558 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3760,Z7111,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4144 u86 86) u102 102),(R Z7251 u30 30),(R u68 Z162 68)⟩,⟨(R Z967 u91 91),(R (R (R Z5090 u86 86) u91 91) u102 102),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2020,(R (R Z5826 u109 109) u126 126),Z2020,Z2020⟩,⟨Z2904,Z6790,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z352 4),(R Z4345 u91 91),Z7421,(R u4 Z352 4)⟩,⟨Z1186,Z5226,Z1186,Z1186⟩,⟨Z2230,Z6142,Z2230,Z2230⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6914,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4592 u109 109),(R Z7560 u64 64),(R u4 Z557 4)⟩,⟨Z1479,(R Z5406 u126 126),Z1479,Z1479⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6382,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3530,(R Z7035 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u31 Z717 31),(R Z4952 u91 91),(R Z7748 u30 30),(R u31 Z717 31)⟩,⟨Z1813,Z5555,Z1813,Z1813⟩,⟨(R u117 Z2741 117),Z6644,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3806,(R Z7134 u30 30),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,Z7181,(R u1 Z18 1)⟩,⟨Z753,(R Z4998 u102 102),(R Z7822 u64 64),Z753⟩,⟨(R u68 Z1857 68),(R Z5657 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2762 53),(R Z6708 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4188 u86 86),Z7296,(R u65 Z207 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5136 u86 86) u102 102) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2066,Z5966,Z2066,Z2066⟩,⟨(R u121 Z2939 121),Z6827,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4392 u109 109),(R Z7451 u30 30),(R u65 Z418 65)⟩,⟨(R u121 Z1268 121),(R Z5288 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6214,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3339,Z6943,Z3339,Z3339⟩⟩,⟨⟨(R Z620 u14 14),(R Z4686 u126 126),Z7635,(R Z620 u14 14)⟩,⟨(R u31 Z1565 31),(R (R (R Z5452 u91 91) u102 102) u126 126),(R u31 Z1565 31),(R u31 Z1565 31)⟩,⟨Z2645,(R Z6453 u30 30),Z2645,Z2645⟩,⟨Z3641,Z7061,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,(R Z4050 u86 86),Z7200,Z35⟩,⟨(R u65 Z849 65),(R Z5035 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5704 u102 102),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u117 Z2834 117),(R Z6738 u30 30),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z290,Z4238,(R Z7342 u64 64),Z290⟩,⟨(R Z1070 u86 86),(R (R Z5171 u86 86) u109 109),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2125 121),Z6022,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3015 57),Z6872,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4478 u102 102),Z7486,(R u106 (R u78 Z473 78) 106)⟩,⟨Z1317,(R (R Z5325 u91 91) u126 126),Z1317,Z1317⟩,⟨(R u48 Z2410 48),Z6298,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,Z6974,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z684 78),(R Z4732 u126 126),(R Z7666 u64 64),(R u78 Z684 78)⟩,⟨(R u65 Z1689 65),(R (R (R Z5486 u91 91) u109 109) u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2679,Z6510,Z2679,Z2679⟩,⟨Z3726,Z7084,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4106,(R Z7228 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨Z917,(R (R Z5065 u86 86) u109 109),Z917,Z917⟩,⟨Z2000,(R Z5790 u109 109),Z2000,Z2000⟩,⟨Z2890,Z6764,Z2890,Z2890⟩⟩,⟨⟨Z330,Z4296,Z7400,Z330⟩,⟨Z1161,(R Z5208 u91 91),Z1161,Z1161⟩,⟨Z2210,Z6092,Z2210,Z2210⟩,⟨(R u124 Z3098 124),Z6899,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z526,Z4520,(R Z7525 u30 30),Z526⟩,⟨Z1365,Z5369,Z1365,Z1365⟩,⟨(R u48 Z2461 48),Z6342,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3443,Z7010,Z3443,Z3443⟩⟩,⟨⟨Z705,Z4926,Z7706,Z705⟩,⟨Z1782,(R Z5527 u102 102),Z1782,Z1782⟩,⟨(R u53 Z2721 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3776,Z7116,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4156 u86 86),Z7266,(R u68 Z166 68)⟩,⟨(R u4 Z973 4),(R (R Z5096 u86 86) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2024,(R (R Z5833 u109 109) u126 126),Z2024,Z2024⟩,⟨Z2908,(R Z6796 u30 30),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z366 68),(R Z4354 u91 91),Z7426,(R u68 Z366 68)⟩,⟨(R u32 Z1200 32),(R Z5233 u126 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2235,Z6158,Z2235,Z2235⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6919,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4607,Z7572,(R u4 Z564 4)⟩,⟨(R Z1497 u95 95),(R Z5413 u126 126),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2582,(R Z6400 u64 64),Z2582,Z2582⟩,⟨Z3568,Z7039,Z3568,Z3568⟩⟩,⟨⟨(R u31 Z721 31),(R (R Z4958 u91 91) u109 109),(R Z7757 u30 30),(R u31 Z721 31)⟩,⟨Z1817,(R Z5561 u109 109),Z1817,Z1817⟩,⟨(R u117 Z2745 117),Z6654,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3828,(R Z7151 u64 64),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,Z7186,(R u65 Z23 65)⟩,⟨(R Z757 u95 95),(R Z5004 u109 109),Z7834,(R Z757 u95 95)⟩,⟨(R u68 Z1863 68),(R Z5674 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2806,Z6716,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),Z4198,Z7304,(R u65 Z214 65)⟩,⟨Z1018,(R Z5142 u86 86),Z1018,Z1018⟩,⟨(R (R Z2080 u102 102) u112 112),Z5978,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u121 Z2943 121),Z6832,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4405,Z7465,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5303,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2319 u46 46),(R Z6232 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3353,Z6948,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z627 78),Z4692,Z7641,(R u78 Z627 78)⟩,⟨(R u31 Z1569 31),(R Z5460 u91 91),(R u31 Z1569 31),(R u31 Z1569 31)⟩,⟨Z2649,Z6466,Z2649,Z2649⟩,⟨Z3651,Z7068,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4060,Z7207,(R u4 (R u1 Z39 1) 4)⟩,⟨Z869,Z5047,Z869,Z869⟩,⟨(R Z1945 u46 46),Z5721,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2844 117),Z6743,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z304,(R Z4248 u126 126),(R Z7356 u30 30),Z304⟩,⟨(R Z1100 u30 30),(R Z5183 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6034,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R u121 Z3036 121),(R Z6882 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4491 u102 102),Z7495,(R u106 Z482 106)⟩,⟨Z1328,(R Z5332 u109 109),Z1328,Z1328⟩,⟨Z2415,(R Z6310 u30 30),Z2415,Z2415⟩,⟨Z3413,Z6979,Z3413,Z3413⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4909 u86 86) u102 102),Z7673,(R u110 (R u78 Z688 78) 110)⟩,⟨Z1706,(R (R Z5497 u91 91) u126 126),Z1706,Z1706⟩,⟨Z2693,(R Z6530 u64 64),Z2693,Z2693⟩,⟨Z3735,Z7089,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4116 u126 126),Z7235,(R u4 Z153 4)⟩,⟨Z940,(R (R Z5073 u86 86) u91 91),Z940,Z940⟩,⟨Z2007,(R Z5795 u109 109),Z2007,Z2007⟩,⟨Z2896,(R Z6778 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u4 Z335 4),(R Z4316 u91 91),Z7409,(R u4 Z335 4)⟩,⟨(R Z1176 u95 95),(R (R Z5214 u91 91) u109 109),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2220,Z6110,Z2220,Z2220⟩,⟨(R u124 (R Z3102 u122 122) 124),Z6903,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R Z543 u91 91),Z4536,Z7540,(R Z543 u91 91)⟩,⟨(R u32 Z1399 32),Z5384,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6350,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3489,(R Z7021 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z709,(R Z4935 u126 126),Z7720,Z709⟩,⟨Z1790,Z5533,Z1790,Z1790⟩,⟨(R u53 Z2729 53),Z6618,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3789,Z7121,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4167 u86 86),Z7273,(R u68 Z170 68)⟩,⟨(R u4 Z982 4),(R (R Z5101 u86 86) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2028,Z5856,Z2028,Z2028⟩,⟨(R u57 Z2914 57),Z6804,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4364 u91 91) u126 126),Z7432,(R u68 Z373 68)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5257 u102 102),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2239,(R Z6168 u64 64),Z2239,Z2239⟩,⟨Z3243,Z6926,Z3243,Z3243⟩⟩,⟨⟨(R u68 Z580 68),Z4618,(R Z7578 u30 30),(R u68 Z580 68)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5422 u91 91),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨Z2602,Z6418,Z2602,Z2602⟩,⟨Z3582,(R Z7043 u30 30),Z3582,Z3582⟩⟩,⟨⟨(R u31 Z725 31),(R (R Z4964 u91 91) u126 126),(R (R Z7762 u30 30) u64 64),(R u31 Z725 31)⟩,⟨(R u4 Z1827 4),Z5572,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2750 117),Z6664,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3833,Z7158,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3861,(R Z7166 u64 64),(R u1 Z11 1)⟩,⟨Z738,(R Z4971 u109 109),Z7801,Z738⟩,⟨(R u4 Z1836 4),(R Z5579 u126 126),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),Z6680,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z175,(R Z4175 u86 86),Z7284,Z175⟩,⟨(R u4 Z990 4),(R Z5110 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u48 Z2038 48),Z5865,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2926 57),Z6818,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z387,(R Z4375 u102 102),Z7441,Z387⟩,⟨(R (R Z1234 u86 86) u96 96),Z5264,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u48 Z2249 48),Z6184,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3263 u95 95),Z6934,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4644 u109 109) u126 126),Z7613,(R u68 Z589 68)⟩,⟨(R u32 (R u31 Z1558 31) 32),(R (R Z5429 u91 91) u126 126),(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,⟨(R Z2610 u122 122),Z6430,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3620,(R Z7052 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3899,Z7191,(R u65 Z28 65)⟩,⟨(R u78 Z785 78),Z5011,(R Z7847 u64 64),(R u78 Z785 78)⟩,⟨(R u53 Z1877 53),(R (R Z5681 u102 102) u109 109),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2817 53),(R Z6730 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z238,Z4218,Z7321,Z238⟩,⟨(R u53 Z1038 53),(R Z5159 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u57 Z2097 57),(R Z5992 u30 30),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2955 57),(R Z6845 u30 30),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z440,(R Z4414 u126 126),Z7472,Z440⟩,⟨Z1302,(R Z5312 u126 126),Z1302,Z1302⟩,⟨(R u48 Z2403 48),Z6266,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3373,Z6959,Z3373,Z3373⟩⟩,⟨⟨Z639,Z4708,(R Z7647 u30 30),Z639⟩,⟨(R u32 (R u31 Z1612 31) 32),(R Z5476 u91 91),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2662,Z6484,Z2662,Z2662⟩,⟨Z3677,Z7075,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z88,(R Z4076 u102 102),Z7216,Z88⟩,⟨Z899,(R Z5056 u126 126),Z899,Z899⟩,⟨Z1977,(R (R Z5730 u109 109) u126 126),Z1977,Z1977⟩,⟨Z2859,Z6750,Z2859,Z2859⟩⟩,⟨⟨Z317,(R Z4266 u102 102),(R Z7387 u64 64),Z317⟩,⟨(R u31 Z1134 31),(R Z5193 u91 91),(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z6054,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R u124 Z3085 124),Z6889,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z514,(R (R Z4505 u102 102) u126 126),Z7510,Z514⟩,⟨(R Z1339 u122 122),(R (R Z5355 u102 102) u109 109),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2447,Z6324,Z2447,Z2447⟩,⟨Z3422,Z6987,Z3422,Z3422⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4916 u86 86),Z7680,(R u110 (R u78 Z693 78) 110)⟩,⟨(R Z1736 u42 42),(R (R Z5504 u91 91) u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2701 124),(R Z6548 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3756,Z7107,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4136 u86 86),Z7242,(R u4 Z158 4)⟩,⟨Z956,(R Z5084 u86 86),Z956,Z956⟩,⟨Z2014,Z5813,Z2014,Z2014⟩,⟨Z2901,Z6785,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z346 4),(R Z4336 u91 91),Z7416,(R u4 Z346 4)⟩,⟨(R Z1181 u95 95),(R Z5221 u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2225,(R Z6132 u30 30),Z2225,Z2225⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6909,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4548 u126 126),Z7555,(R u4 Z551 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5395 u109 109) u126 126),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6374,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3501,Z7028,Z3501,Z3501⟩⟩,⟨⟨Z714,Z4948,(R Z7745 u30 30),Z714⟩,⟨Z1803,Z5541,Z1803,Z1803⟩,⟨(R u117 Z2738 117),Z6630,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3801,(R Z7129 u30 30),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,Z7174,(R u1 Z15 1)⟩,⟨Z746,Z4978,(R Z7816 u64 64),Z746⟩,⟨(R u68 Z1851 68),(R Z5586 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2759 53),Z6702,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4185 u86 86),(R Z7291 u64 64),(R u1 Z192 1)⟩,⟨(R u68 Z1006 68),(R (R Z5129 u86 86) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u48 Z2047 48),Z5954,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2936 121),Z6823,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4386,(R Z7447 u30 30),(R u1 Z396 1)⟩,⟨(R u57 Z1244 57),Z5281,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u106 Z2272 106),Z6206,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3323,Z6939,Z3323,Z3323⟩⟩,⟨⟨Z599,Z4676,(R Z7626 u64 64),Z599⟩,⟨(R u32 (R u31 Z1562 31) 32),(R (R Z5448 u91 91) u102 102),(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨Z2634,(R Z6446 u64 64),Z2634,Z2634⟩,⟨Z3635,Z7057,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3959,Z7196,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z5028,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1891 53),(R (R Z5696 u102 102) u126 126),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2821 53),Z6734,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z256 78),Z4230,Z7337,(R u78 Z256 78)⟩,⟨(R u117 Z1065 117),(R (R Z5166 u86 86) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6010,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3012 57),Z6864,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4420,(R Z7478 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨(R Z1314 u30 30),(R (R Z5319 u91 91) u109 109),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u48 Z2407 48),(R Z6290 u64 64),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3380,(R Z6970 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z681 78),Z4719,Z7661,(R u78 Z681 78)⟩,⟨Z1659,(R (R Z5482 u91 91) u109 109),Z1659,Z1659⟩,⟨Z2667,(R Z6494 u30 30),Z2667,Z2667⟩,⟨Z3684,Z7080,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4092 u109 109),Z7224,(R u4 (R u1 Z92 1) 4)⟩,⟨Z914,(R (R Z5061 u86 86) u102 102),Z914,Z914⟩,⟨Z1995,Z5743,Z1995,Z1995⟩,⟨(R Z2883 u64 64),Z6758,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z327,Z4291,(R Z7397 u64 64),Z327⟩,⟨(R u31 Z1146 31),Z5204,(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨Z2196,Z6074,Z2196,Z2196⟩,⟨(R u124 Z3095 124),Z6895,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z519,(R Z4510 u102 102),Z7520,Z519⟩,⟨(R u31 Z1347 31),(R Z5362 u102 102),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨(R (R Z2451 u109 109) u112 112),Z6332,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3428,(R Z6995 u30 30),Z3428,Z3428⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4921,(R Z7691 u30 30),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u106 Z1752 106),(R Z5523 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u124 Z2709 124),(R Z6560 u30 30),(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3761,Z7112,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4148 u86 86),(R Z7254 u30 30),(R u68 Z163 68)⟩,⟨(R Z968 u91 91),(R (R Z5091 u86 86) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2021,(R Z5827 u109 109),Z2021,Z2021⟩,⟨Z2905,Z6791,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z353 4),(R Z4346 u91 91),(R Z7422 u64 64),(R u4 Z353 4)⟩,⟨(R u32 Z1191 32),(R Z5227 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2232,Z6146,Z2232,Z2232⟩,⟨(R (R Z3179 u46 46) u64 64),Z6915,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4604,(R Z7566 u64 64),(R u4 Z560 4)⟩,⟨Z1490,Z5407,Z1490,Z1490⟩,⟨Z2560,Z6392,Z2560,Z2560⟩,⟨Z3531,(R Z7036 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z718,(R (R Z4954 u91 91) u102 102),(R (R Z7753 u30 30) u64 64),Z718⟩,⟨Z1814,(R Z5557 u126 126),Z1814,Z1814⟩,⟨(R u117 Z2742 117),Z6646,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3823,(R Z7135 u30 30),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3878,Z7182,(R u65 Z20 65)⟩,⟨(R Z754 u95 95),(R (R Z5000 u102 102) u126 126),Z7824,(R Z754 u95 95)⟩,⟨(R u68 Z1859 68),(R Z5659 u102 102),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2763 53),(R Z6710 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z208 65),Z4190,(R Z7297 u30 30),(R u65 Z208 65)⟩,⟨(R u68 Z1013 68),(R (R Z5137 u86 86) u102 102),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z2077 u102 102) u112 112),Z5970,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R u121 Z2940 121),(R Z6828 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4398,(R (R Z7452 u30 30) u64 64),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z5290 u109 109) u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6222,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3341,Z6944,Z3341,Z3341⟩⟩,⟨⟨(R Z621 u14 14),Z4689,Z7636,(R Z621 u14 14)⟩,⟨(R u31 Z1566 31),(R (R Z5453 u91 91) u102 102),(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2646,(R Z6454 u30 30),Z2646,Z2646⟩,⟨Z3642,Z7062,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4051 u86 86),(R Z7201 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z851 65),Z5042,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1928,(R (R Z5707 u102 102) u126 126),Z1928,Z1928⟩,⟨(R u117 Z2835 117),Z6740,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z301,Z4239,Z7347,Z301⟩,⟨Z1088,(R Z5179 u86 86),Z1088,Z1088⟩,⟨(R u110 (R u106 Z2163 106) 110),(R Z6026 u64 64),(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6873 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4482 u102 102) u109 109),(R Z7487 u64 64),(R u106 Z476 106)⟩,⟨Z1319,(R Z5326 u91 91),Z1319,Z1319⟩,⟨(R u48 Z2411 48),Z6302,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3386,Z6975,Z3386,Z3386⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4904 u86 86),Z7667,(R u110 (R u78 Z685 78) 110)⟩,⟨(R u65 Z1692 65),(R (R Z5487 u91 91) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2690 u60 60),Z6512,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3729,(R Z7085 u30 30),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4107,Z7230,(R u68 (R u65 Z118 65) 68)⟩,⟨Z926,(R Z5067 u86 86),Z926,Z926⟩,⟨Z2001,(R Z5791 u109 109),Z2001,Z2001⟩,⟨Z2893,Z6766,Z2893,Z2893⟩⟩,⟨⟨Z332,(R Z4306 u126 126),(R Z7401 u30 30),Z332⟩,⟨Z1165,(R (R Z5210 u91 91) u102 102),Z1165,Z1165⟩,⟨Z2212,Z6094,Z2212,Z2212⟩,⟨(R u124 (R Z3099 u122 122) 124),(R Z6900 u64 64),(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z532,(R Z4521 u109 109),(R Z7528 u30 30),Z532⟩,⟨Z1394,(R Z5371 u126 126),Z1394,Z1394⟩,⟨(R u48 Z2463 48),Z6344,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3445,(R Z7015 u64 64),Z3445,Z3445⟩⟩,⟨⟨Z706,Z4928,Z7710,Z706⟩,⟨Z1787,(R Z5528 u102 102),Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z6602,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3778,(R Z7117 u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4158 u86 86) u109 109),Z7269,(R u68 Z167 68)⟩,⟨(R u4 Z976 4),(R (R Z5097 u86 86) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2025,(R Z5834 u109 109),Z2025,Z2025⟩,⟨Z2909,Z6798,Z2909,Z2909⟩⟩,⟨⟨(R u68 Z367 68),(R Z4355 u91 91),Z7428,(R u68 Z367 68)⟩,⟨(R u32 Z1202 32),Z5234,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2236,Z6160,Z2236,Z2236⟩,⟨(R (R Z3183 u30 30) u46 46),Z6920,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z566 4),Z4608,Z7573,(R u4 Z566 4)⟩,⟨Z1498,(R Z5417 u126 126),Z1498,Z1498⟩,⟨Z2585,Z6402,Z2585,Z2585⟩,⟨Z3570,Z7040,Z3570,Z3570⟩⟩,⟨⟨(R u31 Z722 31),(R Z4960 u91 91),(R (R Z7758 u30 30) u64 64),(R u31 Z722 31)⟩,⟨Z1818,(R Z5562 u109 109),Z1818,Z1818⟩,⟨(R u117 Z2747 117),Z6656,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3829,Z7152,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R Z7187 u64 64),(R u65 Z24 65)⟩,⟨Z758,Z5006,Z7835,Z758⟩,⟨(R u68 Z1864 68),(R Z5675 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2807 53),Z6718,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4200,Z7305,(R u65 Z218 65)⟩,⟨Z1023,(R Z5144 u86 86),Z1023,Z1023⟩,⟨(R Z2081 u112 112),Z5981,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u121 Z2944 121),Z6833,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4406,Z7466,(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),(R Z5305 u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2320 u46 46),Z6234,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3355,Z6953,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z628 78),Z4695,(R Z7642 u64 64),(R u78 Z628 78)⟩,⟨(R u31 Z1570 31),(R (R Z5462 u91 91) u126 126),(R u31 Z1570 31),(R u31 Z1570 31)⟩,⟨Z2658,Z6469,Z2658,Z2658⟩,⟨Z3671,Z7070,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4064 u91 91),Z7209,(R u68 (R u65 Z62 65) 68)⟩,⟨Z882,(R Z5049 u126 126),Z882,Z882⟩,⟨(R Z1946 u46 46),(R Z5723 u126 126),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2845 117),Z6746,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z306,Z4250,(R (R Z7361 u30 30) u64 64),Z306⟩,⟨(R Z1101 u30 30),(R (R Z5185 u86 86) u126 126),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z6042,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨(R u121 Z3037 121),(R Z6883 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4494 u102 102),Z7496,(R u106 (R u78 Z485 78) 106)⟩,⟨Z1331,(R Z5338 u126 126),Z1331,Z1331⟩,⟨Z2418,(R Z6312 u30 30),Z2418,Z2418⟩,⟨Z3415,Z6980,Z3415,Z3415⟩⟩,⟨⟨(R u78 Z689 78),(R Z4910 u86 86),Z7675,(R u78 Z689 78)⟩,⟨Z1712,(R Z5498 u91 91),Z1712,Z1712⟩,⟨(R u124 Z2694 124),(R Z6532 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3737,Z7093,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4122 u86 86),Z7236,(R u4 Z154 4)⟩,⟨Z941,(R (R Z5076 u86 86) u102 102),Z941,Z941⟩,⟨Z2008,Z5802,Z2008,Z2008⟩,⟨Z2897,Z6779,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4322 u91 91) u102 102),(R Z7410 u64 64),(R u4 Z339 4)⟩,⟨(R Z1177 u95 95),(R Z5216 u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2221,Z6112,Z2221,Z2221⟩,⟨(R u124 (R Z3104 u122 122) 124),Z6904,(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨(R Z544 u91 91),Z4538,(R Z7545 u64 64),(R Z544 u91 91)⟩,⟨(R u32 Z1405 32),Z5386,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6354,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3491,Z7022,Z3491,Z3491⟩⟩,⟨⟨Z710,Z4936,Z7721,Z710⟩,⟨Z1796,(R Z5534 u109 109),Z1796,Z1796⟩,⟨(R u53 Z2731 53),Z6620,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3795,Z7122,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4170 u86 86),Z7275,(R u68 Z171 68)⟩,⟨(R u4 Z984 4),(R (R Z5103 u86 86) u102 102),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2029,(R Z5858 u126 126),Z2029,Z2029⟩,⟨(R u57 Z2916 57),(R Z6805 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4366 u91 91),(R Z7433 u64 64),(R u68 Z377 68)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5259,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2240,Z6174,Z2240,Z2240⟩,⟨Z3245,Z6929,Z3245,Z3245⟩⟩,⟨⟨(R u68 Z581 68),Z4620,Z7582,(R u68 Z581 68)⟩,⟨(R u32 (R u31 Z1554 31) 32),(R (R Z5423 u91 91) u109 109),(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,⟨Z2605,Z6422,Z2605,Z2605⟩,⟨Z3586,Z7045,Z3586,Z3586⟩⟩,⟨⟨Z732,(R Z4965 u91 91),(R Z7766 u30 30),Z732⟩,⟨(R u4 Z1828 4),Z5573,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),Z6666,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3835,Z7160,Z3835,Z3835⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35260 ok35260)
