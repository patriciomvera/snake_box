import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s17936 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1022418281489170468) (lf 155659) (lf 155659)) (node (lf 12282388627) (lf 1153025970828460092) (lf 12282388627) (lf 12282388627)) (lf 17114587355) (lf 3424567)) (node (node (lf 9731956877) (lf 124809469722718) (lf 9731956877) (lf 9731956877)) (lf 8523341879) (lf 1958091) (lf 3424633)) (node (node (lf 14698373275) (lf 990906277297782806) (lf 14698373275) (lf 14698373275)) (lf 5302231115) (lf 9445818464107209818288) (lf 139653412798566)) (node (node (lf 12416524455) (lf 8560118002699601379364) (lf 12416524455) (lf 12416524455)) (lf 132505178595533) (lf 9335178535360133824700) (lf 9371981937213971415130))) (node (node (node (lf 1384593) (lf 140752723427366) (lf 1384593) (lf 1384593)) (node (lf 105015642742935) (lf 8191246185913173721150) (lf 105015642742935) (lf 105015642742935)) (lf 57731139018789) (lf 3260743)) (node (node (lf 10403094675) (lf 7674638245168773726220) (lf 10403094675) (lf 10403094675)) (lf 1441185969646010400) (lf 16175177957) (lf 3408255)) (node (node (lf 846764701211852940) (lf 990882088712699936) (lf 846764701211852940) (lf 846764701211852940)) (lf 8043708269824413548682) (lf 2023603) (lf 125356540198966)) (node (node (lf 11611234443) (lf 972880885416689712) (lf 11611234443) (lf 11611234443)) (lf 14698569875) (lf 9408965512754617893054) (lf 1022439170599796748))) (node (node (node (lf 13624270987) (lf 124809335210040) (lf 13624270987) (lf 13624270987)) (node (lf 101717040758936) (lf 140752254009424) (lf 101717040758936) (lf 101717040758936)) (lf 9076870067985174806694) (lf 3539291)) (node (node (lf 152835740336151) (lf 7674674275065304383502) (lf 152835740336151) (lf 152835740336151)) (lf 125357748953282) (lf 8523735119) (lf 1966192)) (node (node (lf 1315075283132653602) (lf 8560118000500578123808) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 8707800064226900869260) (lf 17114783975) (lf 139651667968076)) (node (node (lf 103915460010125) (lf 140751985311792) (lf 103915460010125) (lf 103915460010125)) (lf 999917878626533526) (lf 3293449) (lf 124809334915092))) (node (node (node (lf 1216014781417381898) (lf 124809335308356) (lf 1216014781417381898) (lf 1216014781417381898)) (lf 8389107771) (lf 1080992018976014504) (lf 3391851)) (node (node (lf 10805780629) (lf 1153009475469443092) (lf 10805780629) (lf 10805780629)) (lf 7047028807) (lf 132507192074449) (lf 131953878499386)) (node (node (lf 126455112851618) (lf 1153029267484344352) (lf 126455112851618) (lf 126455112851618)) (lf 8781650092566125297862) (lf 2056411) (lf 139654889193596)) (node (node (lf 7583703085) (lf 8560145035292481929272) (lf 7583703085) (lf 7583703085)) (lf 9224371956933029675210) (lf 3293461) (lf 1022407286104293408)))) (node (node (node (node (lf 1335435) (lf 124809066610724) (lf 1335435) (lf 1335435)) (node (lf 34638441930803) (lf 1153030368875036732) (lf 34638441930803) (lf 34638441930803)) (lf 6376005665) (lf 3473723)) (node (node (lf 10805715085) (lf 140753059471464) (lf 10805715085) (lf 10805715085)) (lf 17047216314) (lf 2056363) (lf 3539321)) (node (node (lf 14832328853) (lf 140752253534230) (lf 14832328853) (lf 14832328853)) (lf 5302214667) (lf 974931) (lf 119858310889516)) (node (node (lf 15637749925) (lf 8560081975002093977638) (lf 15637749925) (lf 15637749925)) (lf 132505178579089) (lf 14093884496544902398014) (lf 9298240003512342544486))) (node (node (node (lf 1646761) (lf 1022424879364341808) (lf 1646761) (lf 1646761)) (node (lf 9076653869361651925142) (lf 1153035866567475262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 134705812644005) (lf 3457357)) (node (node (lf 12013723795) (lf 1153022669072302092) (lf 12013723795) (lf 12013723795)) (lf 13624713411) (lf 16980484325) (lf 1409068)) (node (node (lf 990895282450497676) (lf 8560036935707285307424) (lf 990895282450497676) (lf 990895282450497676)) (lf 12249124497688531386380) (lf 1859795) (lf 112162668904506)) (node (node (lf 33538393350181) (lf 1153024870511509552) (lf 33538393350181) (lf 33538393350181)) (lf 14967054547) (lf 17249059056) (lf 1022420479036063758))) (node (node (node (lf 1155085) (lf 1022424880169648188) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665770) (lf 127558114541672) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 7584161895) (lf 3440993)) (node (node (lf 100065759912082) (lf 972881982646632462) (lf 100065759912082) (lf 100065759912082)) (lf 1468216364308684866) (lf 17114734831) (lf 112162400469046)) (node (node (lf 125905692565667) (lf 990895282852429856) (lf 125905692565667) (lf 125905692565667)) (lf 1695823) (lf 16577781943) (lf 131955220676686)) (node (node (lf 8707655931444491223180) (lf 1153043562209460272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1108007568218308758) (lf 3244301) (lf 1022405086409916438))) (node (node (node (lf 13825605775) (lf 124809066889286) (lf 13825605775) (lf 13825605775)) (lf 139100906021037) (lf 892971) (lf 3408241)) (node (node (lf 14563942553) (lf 990906277163565076) (lf 14563942553) (lf 14563942553)) (lf 13490512069) (lf 132507191877809) (lf 125358016593996)) (node (node (lf 2751782949) (lf 1153035864554209312) (lf 2751782949) (lf 2751782949)) (lf 8781650092566125265038) (lf 1711436586065690684) (lf 8043708269816829296716)) (node (node (lf 97318323159184) (lf 990906279579484216) (lf 97318323159184) (lf 97318323159184)) (lf 9224371956382669815962) (lf 3277079) (lf 1022420480244023328)))) (node (node (node (node (lf 1597603) (lf 140752723410980) (lf 1597603) (lf 1597603)) (node (lf 101717107957911) (lf 1153035866433257532) (lf 101717107957911) (lf 101717107957911)) (lf 827491) (lf 3375425)) (node (node (lf 14027071633) (lf 6493974566855176880140) (lf 14027071633) (lf 14027071633)) (lf 4228325425) (lf 8389533805) (lf 3391869)) (node (node (lf 10805747853) (lf 1153018271965249562) (lf 10805747853) (lf 10805747853)) (lf 13758980291) (lf 679987) (lf 138550008840236)) (node (node (lf 8560118009301034123428) (lf 8191291208715307974694) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1080978823360086160) (lf 141304358953151) (lf 1022407284762116108))) (node (node (node (lf 1812045835) (lf 1044959919931719728) (lf 1812045835) (lf 1812045835)) (node (lf 1515577) (lf 999920076306759742) (lf 1515577) (lf 1515577)) (lf 9003056068993060733092) (lf 3391829)) (node (node (lf 7748434236364146507923) (lf 999917873928060940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8338874188302428700867) (lf 16980484269) (lf 113261241024556)) (node (node (lf 270353) (lf 990888685782564896) (lf 270353) (lf 270353)) (lf 112713566560397) (lf 16980549861) (lf 131953878499386)) (node (node (lf 90673421238059478307651620) (lf 1153025970023153712) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 16577716441) (lf 3416479) (lf 1022405086275698708))) (node (node (node (lf 1207006484530069517) (lf 1044959920737026108) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 105015911276699) (lf 1153049062854688862) (lf 105015911276699) (lf 105015911276699)) (lf 132506789404841) (lf 3391845)) (node (node (lf 3825410071) (lf 999917874062278670) (lf 3825410071) (lf 3825410071)) (lf 13893165251) (lf 17114718415) (lf 126456051843126)) (node (node (lf 125355869642914) (lf 7674701306558673305632) (lf 125355869642914) (lf 125355869642914)) (lf 52232238784527) (lf 25233899576) (lf 138553095848026)) (node (node (lf 3288653839) (lf 972880885953560632) (lf 3288653839) (lf 3288653839)) (lf 12765696389844703002698) (lf 3162383) (lf 140752723296278))) (node (node (node (lf 3288473615) (lf 124809066971216) (lf 3288473615) (lf 3288473615)) (lf 1564735) (lf 811083) (lf 3506545)) (node (node (lf 50031738707987) (lf 140751985082388) (lf 50031738707987) (lf 50031738707987)) (lf 14027399365) (lf 132507057660081) (lf 125358150811726)) (node (node (lf 3288670245) (lf 1044956070567280672) (lf 3288670245) (lf 3288670245)) (lf 62127843434573) (lf 141304224719069) (lf 8486529206778466173004)) (node (node (lf 131953274978448) (lf 999917876880851000) (lf 131953274978448) (lf 131953274978448)) (lf 16980353229) (lf 3227941) (lf 1022431475360464928)))) (node (node (node (node (lf 598041) (lf 1022424878693253158) (lf 598041) (lf 598041)) (node (lf 101717107859607) (lf 999920076172542012) (lf 101717107859607) (lf 101717107859607)) (lf 1876195) (lf 3547567)) (node (node (lf 1812111379) (lf 972865489837752332) (lf 1812111379) (lf 1812111379)) (lf 4094107681) (lf 7315693645) (lf 3506557)) (node (node (lf 14832607393) (lf 999917874867585050) (lf 14832607393) (lf 14832607393)) (lf 14698537163) (lf 2007251) (lf 9372026947921477763116)) (node (node (lf 483371) (lf 990893084902883376) (lf 483371) (lf 483371)) (lf 1794259) (lf 140203773386943) (lf 1022424876948422668))) (node (node (node (lf 11476770955) (lf 1022421581366280248) (lf 11476770955) (lf 11476770955)) (node (lf 466969) (lf 1153035867104346182) (lf 466969) (lf 466969)) (lf 108203214782563847118798886) (lf 3391835)) (node (node (lf 10201768082) (lf 972865489971970062) (lf 10201768082) (lf 10201768082)) (lf 125907840311491) (lf 7584211023) (lf 1687630)) (node (node (lf 11476967587) (lf 7674674284960909033504) (lf 11476967587) (lf 11476967587)) (lf 121509793800333) (lf 974951) (lf 119860458373196)) (node (node (lf 103915728511141) (lf 990906279042613296) (lf 103915728511141) (lf 103915728511141)) (lf 14161600663) (lf 3178761) (lf 1022420479438716948))) (node (node (node (lf 13758505101) (lf 140752723623998) (lf 13758505101) (lf 13758505101)) (lf 9224218816401005428890) (lf 1080992019110461608) (lf 3359079)) (node (node (lf 10268893333) (lf 972859992816402452) (lf 10268893333) (lf 10268893333)) (lf 1035941177416278210) (lf 13577312605488510992432) (lf 112162668904506)) (node (node (lf 6912663591) (lf 7674728328156437577760) (lf 6912663591) (lf 6912663591)) (lf 122609573945543) (lf 1007707) (lf 139653278580836)) (node (node (lf 11142328850567661961230) (lf 1153024871048380472) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 122610379350227) (lf 3178773) (lf 1022424877887946778))) (node (node (node (lf 5435957261) (lf 15235514584) (lf 5435957261) (lf 5435957261)) (lf 516151) (lf 1941731) (lf 3424627)) (node (node (lf 12550627475) (lf 1153018271696814102) (lf 12550627475) (lf 12550627475)) (lf 15638077641) (lf 141303419117745) (lf 139652607492186)) (node (node (lf 7046832169) (lf 6789194542823244169252) (lf 7046832169) (lf 7046832169)) (lf 7583965257) (lf 139104127525053) (lf 9298140911126400680014)) (node (node (lf 3959840803) (lf 140752253812792) (lf 3959840803) (lf 3959840803)) (lf 8523604059) (lf 3457325) (lf 1044959918857977888))))) (node (node (node (node (node (lf 286739) (lf 1022420480512458788) (lf 286739) (lf 286739)) (node (lf 12550824099) (lf 990899682778054716) (lf 12550824099) (lf 12550824099)) (lf 140202699612367) (lf 3359035)) (node (node (lf 10805715087) (lf 127558584336488) (lf 10805715087) (lf 10805715087)) (lf 140200551866551) (lf 1958059) (lf 3449251)) (node (node (lf 981886983751221386) (lf 8191291199919214952470) (lf 981886983751221386) (lf 981886983751221386)) (lf 6107537483) (lf 9445818464106941382832) (lf 102266124582956)) (node (node (lf 15637749927) (lf 990895283120865316) (lf 15637749927) (lf 15637749927)) (lf 114912858316945) (lf 2089087) (lf 9298239996915272777818))) (node (node (node (lf 1646737) (lf 1022418282294476848) (lf 1646737) (lf 1646737)) (node (lf 135802505322647) (lf 972891881472655422) (lf 135802505322647) (lf 135802505322647)) (lf 13134568226422340206660) (lf 3342663)) (node (node (lf 12013707411) (lf 1153018271025725452) (lf 12013707411) (lf 12013707411)) (lf 1441185969645944864) (lf 16980517101) (lf 3441023)) (node (node (lf 990879889287708812) (lf 1153011675298037792) (lf 990879889287708812) (lf 990879889287708812)) (lf 1679437) (lf 2056419) (lf 126456051843126)) (node (node (lf 12550758563) (lf 990895283926171696) (lf 12550758563) (lf 12550758563)) (lf 22817685572) (lf 141304359002353) (lf 140752723214348))) (node (node (node (lf 11476885643) (lf 1044959920468590648) (lf 11476885643) (lf 11476885643)) (node (lf 12416516248) (lf 1153043564356943952) (lf 12416516248) (lf 12416516248)) (lf 1908841) (lf 3318163)) (node (node (lf 100615582834835) (lf 990893082621181966) (lf 100615582834835) (lf 100615582834835)) (lf 125358017388738) (lf 1040495) (lf 2064508)) (node (node (lf 10773348923201055662114) (lf 1153022670414479392) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 8707854109071898132620) (lf 2089207) (lf 119860592590926)) (node (node (lf 130303739076749) (lf 999920075367235632) (lf 130303739076749) (lf 130303739076749)) (lf 1108007568621060246) (lf 3326217) (lf 1044959918052671508))) (node (node (node (lf 9664848010) (lf 1022439174357893188) (lf 9664848010) (lf 9664848010)) (lf 8389107757) (lf 909421) (lf 3457387)) (node (node (lf 12416393365) (lf 1153018271562596372) (lf 12416393365) (lf 12416393365)) (lf 5436416069) (lf 132507192074417) (lf 139650460008506)) (node (node (lf 1035927981128999074) (lf 990906277968871456) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 8191291231262545068174) (lf 2056379) (lf 8412697182392592056374)) (node (node (lf 7583703081) (lf 1153025970560024632) (lf 7583703081) (lf 7583703081)) (lf 9224371956933029675162) (lf 3162391) (lf 1022408385615937568)))) (node (node (node (node (lf 1597579) (lf 124809335046180) (lf 1597579) (lf 1597579)) (node (lf 31339772698647) (lf 972891881338437692) (lf 31339772698647) (lf 31339772698647)) (lf 23623090256) (lf 3522875)) (node (node (lf 11879456909) (lf 5903597691702104670220) (lf 11879456909) (lf 11879456909)) (lf 17047216310) (lf 1663147) (lf 3187075)) (node (node (lf 12684845197) (lf 1153049058022850582) (lf 12684845197) (lf 12684845197)) (lf 6107521091) (lf 974899) (lf 125355869110316)) (node (node (lf 12416589993) (lf 1153018272770555942) (lf 12416589993) (lf 12416589993)) (lf 1080978823360118984) (lf 14093884496544365527102) (lf 1022398488668962828))) (node (node (node (lf 109962438312080) (lf 124809066709040) (lf 109962438312080) (lf 109962438312080)) (node (lf 9076626847213796245654) (lf 120960776126526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 128108474179749) (lf 3490125)) (node (node (lf 14161207443) (lf 1153024868095590412) (lf 14161207443) (lf 14161207443)) (lf 13624729795) (lf 15906676941) (lf 100067101294636)) (node (node (lf 990895282853150860) (lf 1153012774809681952) (lf 990895282853150860) (lf 990895282853150860)) (lf 12249124496039062568972) (lf 1859763) (lf 113262180548666)) (node (node (lf 26941055082509) (lf 7674701315354766327856) (lf 26941055082509) (lf 26941055082509)) (lf 14564352199) (lf 17249042672) (lf 1022424877082640398))) (node (node (node (lf 1206988890464952330) (lf 1022431477239513148) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 94905178124558541550665754) (lf 17181671640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7584161893) (lf 3473761)) (node (node (lf 1253401) (lf 8191210130727875624974) (lf 1253401) (lf 1253401)) (lf 1468229558448218178) (lf 16175194319) (lf 113261912113206)) (node (node (lf 94569275629730) (lf 8191201133424225517600) (lf 94569275629730) (lf 94569275629730)) (lf 44535523139599) (lf 2023607) (lf 139651802185806)) (node (node (lf 8707709976289488486540) (lf 1153049059767681072) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14564262040) (lf 3260685) (lf 1022418280549646358))) (node (node (node (lf 1187857) (lf 124809335324742) (lf 1187857) (lf 1187857)) (lf 16980091067) (lf 909411) (lf 3441009)) (node (node (lf 14564139161) (lf 8191291198819703324692) (lf 14564139161) (lf 14564139161)) (lf 14027399367) (lf 132507057856721) (lf 131955086458956)) (node (node (lf 3288670247) (lf 120960775880736) (lf 3288670247) (lf 3288670247)) (lf 8781650092016033906830) (lf 208915598884924) (lf 8486430127586663841868)) (node (node (lf 131953275011240) (lf 8191291218610912624696) (lf 131953275011240) (lf 131953275011240)) (lf 139103053766861) (lf 3195163) (lf 1022421579755667488)))) (node (node (node (node (lf 106663500726410) (lf 1022413883576811558) (lf 106663500726410) (lf 106663500726410)) (node (lf 105015777091751) (lf 120960776110140) (lf 105015777091751) (lf 105015777091751)) (lf 843875) (lf 3408193)) (node (node (lf 14027202705) (lf 7231844329804901122060) (lf 14027202705) (lf 14027202705)) (lf 4228325409) (lf 7584194637) (lf 3416479)) (node (node (lf 14832378005) (lf 1153024869035114522) (lf 14832378005) (lf 14832378005)) (lf 14698520779) (lf 13651140118577370775602) (lf 139649520484396)) (node (node (lf 1400875) (lf 1153035864956862502) (lf 1400875) (lf 1400875)) (lf 1080978823225868432) (lf 141304358887647) (lf 1022413881831981068))) (node (node (node (lf 1812062219) (lf 140752723509296) (lf 1812062219) (lf 1812062219)) (node (lf 3825655849) (lf 7674737355146901635140) (lf 3825655849) (lf 3825655849)) (lf 9003074083391570215076) (lf 3424597)) (node (node (lf 1220629) (lf 1153043559793541132) (lf 1220629) (lf 1220629)) (lf 1613893) (lf 15906480301) (lf 1490998)) (node (node (lf 10805772432) (lf 8191147090228696973344) (lf 10805772432) (lf 10805772432)) (lf 121510062301381) (lf 16913440996) (lf 138550948364346)) (node (node (lf 90673421238059478307651596) (lf 1153029268558086192) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14967054487) (lf 3514795) (lf 1022407285298987028))) (node (node (node (lf 11610988683) (lf 140752723607612) (lf 11610988683) (lf 11610988683)) (lf 9224227824150620029098) (lf 132506789388489) (lf 3424613)) (node (node (lf 2214797333) (lf 1153043559927758862) (lf 2214797333) (lf 2214797333)) (lf 127007486173379) (lf 1974385) (lf 131953610063926)) (node (node (lf 125355869667493) (lf 972881983854592032) (lf 125355869667493) (lf 125355869667493)) (lf 52232104501263) (lf 25233784888) (lf 139652607492186)) (node (node (lf 4228259855) (lf 990895284463042616) (lf 4228259855) (lf 4228259855)) (lf 12765696389844703002650) (lf 3211535) (lf 1022405086678351898))) (node (node (node (lf 5435957263) (lf 124809335406672) (lf 5435957263) (lf 5435957263)) (lf 4228341815) (lf 811051) (lf 3539313)) (node (node (lf 50031738707979) (lf 1153049057888632852) (lf 50031738707979) (lf 50031738707979)) (lf 14564270277) (lf 141303419314385) (lf 139651802185806)) (node (node (lf 3825541157) (lf 140752253616160) (lf 3825541157) (lf 3825541157)) (lf 7583965263) (lf 141304224719037) (lf 8855464088253328293964)) (node (node (lf 1080961228892078224) (lf 140751985377336) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 138553297944780) (lf 3260709) (lf 124809066577952)))) (node (node (node (node (lf 598057) (lf 124809066627110) (lf 598057) (lf 598057)) (node (lf 135802102669463) (lf 1044956072446328892) (lf 135802102669463) (lf 135802102669463)) (lf 1892579) (lf 3195205)) (node (node (lf 3422724115) (lf 8560009903114404757516) (lf 3422724115) (lf 3422724115)) (lf 4094042145) (lf 8389501005) (lf 3539325)) (node (node (lf 14832279693) (lf 140751985131546) (lf 14832279693) (lf 14832279693)) (lf 13893197963) (lf 2007219) (lf 112162400469046)) (node (node (lf 3959775243) (lf 8191183127821809025072) (lf 3959775243) (lf 3959775243)) (lf 1728707) (lf 9445881521099734106334) (lf 1022431474018287628))) (node (node (node (lf 13624254603) (lf 1022424879901212728) (lf 13624254603) (lf 13624254603)) (node (lf 101717040758936) (lf 120960776274000) (lf 101717040758936) (lf 101717040758936)) (lf 128108608413863) (lf 3440987)) (node (node (lf 1237015) (lf 1153009475066789902) (lf 1237015) (lf 1237015)) (lf 125907840344261) (lf 925807) (lf 1785946)) (node (node (lf 12013838499) (lf 972878685319659552) (lf 12013838499) (lf 12013838499)) (lf 130305886822541) (lf 974903) (lf 125358016593996)) (node (node (lf 97318390243469) (lf 1153035865627951152) (lf 97318390243469) (lf 97318390243469)) (lf 14966907031) (lf 3211529) (lf 1022424877485293588))) (node (node (node (lf 13758734477) (lf 1022425980218163268) (lf 13758734477) (lf 13758734477)) (lf 9224227823600260169882) (lf 8855486620552901755048) (lf 3408231)) (node (node (lf 10805780631) (lf 6789122476433113088020) (lf 10805780631) (lf 10805780631)) (lf 1646665) (lf 13577312605488510795824) (lf 113262180548666)) (node (node (lf 127005875314855) (lf 972885282389524512) (lf 127005875314855) (lf 127005875314855)) (lf 114912858267791) (lf 1007675) (lf 131956831289446)) (node (node (lf 1450033) (lf 7674701319752812838968) (lf 1450033) (lf 1450033)) (lf 122610379350219) (lf 3195157) (lf 124809066528794))) (node (node (node (lf 3288604689) (lf 124809469689950) (lf 3288604689) (lf 3288604689)) (lf 8523341879) (lf 1941707) (lf 3252619)) (node (node (lf 14698111123) (lf 990893083158052886) (lf 14698111123) (lf 14698111123)) (lf 15638143177) (lf 9445818464107210014928) (lf 126459138850916)) (node (node (lf 7046897705) (lf 8560081973902582349860) (lf 7046897705) (lf 7046897705)) (lf 7583965201) (lf 9445872513900345131228) (lf 8855464089352839921742)) (node (node (lf 3959840787) (lf 1153043562746331192) (lf 3959840787) (lf 3959840787)) (lf 8523604047) (lf 3359023) (lf 140752723378208))))) (node (node (node (node (node (lf 1161964990027153418) (lf 1022424878559035428) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 12550824083) (lf 1153029269363392572) (lf 12550824083) (lf 12550824083)) (lf 17114587343) (lf 3391803)) (node (node (lf 11879456911) (lf 1044959923018727518) (lf 11879456911) (lf 11879456911)) (lf 12819316918) (lf 1859787) (lf 3473785)) (node (node (lf 10805797005) (lf 1153035863883120662) (lf 10805797005) (lf 10805797005)) (lf 5302214723) (lf 9445818463007429755056) (lf 112161729380396)) (node (node (lf 11879653541) (lf 1044956070835716132) (lf 11879653541) (lf 11879653541)) (lf 132505178595529) (lf 14093884496544902529118) (lf 9298194966416557129828))) (node (node (node (lf 1384601) (lf 1022420481317765168) (lf 1384601) (lf 1384601)) (node (lf 7010591510958326464662) (lf 990906279982137406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 13134568226422340206628) (lf 3391821)) (node (node (lf 14161191059) (lf 7305739392490930634764) (lf 14161191059) (lf 14161191059)) (lf 4765294659) (lf 16175177933) (lf 3473791)) (node (node (lf 990895282853200020) (lf 6789149504627947126816) (lf 990895282853200020) (lf 990895282853200020)) (lf 44535388872717) (lf 2056403) (lf 131953610063926)) (node (node (lf 12550758539) (lf 8191201142220318539824) (lf 12550758539) (lf 12550758539)) (lf 22817685524) (lf 141304291885296) (lf 1022405085873045518))) (node (node (node (lf 13624369291) (lf 140752723574840) (lf 13624369291) (lf 13624369291)) (node (lf 1531963) (lf 1153049061915164752) (lf 1531963) (lf 1531963)) (lf 62129454243941) (lf 3375457)) (node (node (lf 12282175639) (lf 1153022669206519822) (lf 12282175639) (lf 12282175639)) (lf 125358017413317) (lf 909391) (lf 2080894)) (node (node (lf 1315106069458231330) (lf 7674692299359418548256) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 8707854107422429315212) (lf 17114783927) (lf 125358150811726)) (node (node (lf 6936768500368374268044) (lf 1044956071641022512) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1108004269683425430) (lf 3178765) (lf 140752723279892))) (node (node (node (lf 113259362508938) (lf 1044959921273897028) (lf 113259362508938) (lf 113259362508938)) (lf 1423205656064114732) (lf 893027) (lf 3285391)) (node (node (lf 14563877013) (lf 972878684514353172) (lf 14563877013) (lf 14563877013)) (lf 7047028805) (lf 141303419363537) (lf 113263388508236)) (node (node (lf 126456052375714) (lf 8191291205416773091360) (lf 126456052375714) (lf 126456052375714)) (lf 8781587041621250719886) (lf 2072701) (lf 9371864826031473524794)) (node (node (lf 132503030833321) (lf 990899682509619256) (lf 132503030833321) (lf 132503030833321)) (lf 9224371956933029609626) (lf 3211543) (lf 1022413883174158368)))) (node (node (node (node (lf 1335443) (lf 1022439172210409508) (lf 1335443) (lf 1335443)) (node (lf 93696104730989123407855654) (lf 990906279847919676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 23623090208) (lf 3244349)) (node (node (lf 14026940557) (lf 7674485122781442850828) (lf 14026940557) (lf 14026940557)) (lf 4228358201) (lf 9224444023323630321834) (lf 3219847)) (node (node (lf 14832328845) (lf 7674566195271317061658) (lf 14832328845) (lf 14832328845)) (lf 6107521035) (lf 811091) (lf 126455380754476)) (node (node (lf 15637815465) (lf 8560118003799113007142) (lf 15637815465) (lf 15637815465)) (lf 941365585509941392) (lf 115457101795695841518534718) (lf 1022399588180606988))) (node (node (node (lf 1138699) (lf 120958091026480) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651826838) (lf 999917877283504190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 9003074085041039229124) (lf 3211601)) (node (node (lf 12013756563) (lf 972891878117212172) (lf 12013756563) (lf 12013756563)) (lf 14161600707) (lf 15906676909) (lf 102266124582956)) (node (node (lf 1318945) (lf 7674638256163890004000) (lf 1318945) (lf 1318945)) (lf 121510062301387) (lf 1728691) (lf 119859250413626)) (node (node (lf 33538393350157) (lf 972881984928333872) (lf 33538393350157) (lf 33538393350157)) (lf 14564352151) (lf 3162371) (lf 124809066430478))) (node (node (node (lf 1207006482650996746) (lf 124809066807356) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 94905178124558541550600218) (lf 140752388292702) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132506789404901) (lf 3490145)) (node (node (lf 1677910037) (lf 972891878251429902) (lf 1677910037) (lf 1677910037)) (lf 13893181639) (lf 17114718439) (lf 119858981978166)) (node (node (lf 1026915284316102818) (lf 8560136014899087638560) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 52232238784583) (lf 25233899624) (lf 125358956118106)) (node (node (lf 8707709974640019669132) (lf 7010609525898806263864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1794139) (lf 3293453) (lf 1022424877619511318))) (node (node (node (lf 1140973581) (lf 1044959921408114758) (lf 1140973581) (lf 1140973581)) (lf 16980091053) (lf 909387) (lf 3457393)) (node (node (lf 7969822190145161576596) (lf 1153035863748902932) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 14564270279) (lf 141303419347153) (lf 139651667968076)) (node (node (lf 3825541159) (lf 999917875270238240) (lf 3825541159) (lf 3825541159)) (lf 1712209) (lf 1711436586065690684) (lf 8855419052257054507084)) (node (node (lf 1080961228892078224) (lf 1153035866164822072) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14832853197) (lf 3244315) (lf 1022424878290599968)))) (node (node (node (node (lf 204817) (lf 1022418281623388198) (lf 204817) (lf 204817)) (node (lf 105015777091735) (lf 999917877149286460) (lf 105015777091735) (lf 105015777091735)) (lf 811075) (lf 3440961)) (node (node (lf 1204243) (lf 7305631306099873546252) (lf 1204243) (lf 1204243)) (lf 4228259873) (lf 7584194605) (lf 3441021)) (node (node (lf 12684894349) (lf 972881983451938842) (lf 12684894349) (lf 12684894349)) (lf 13758980235) (lf 2023669) (lf 8043600165833586163756)) (node (node (lf 368683) (lf 7674674293757002055728) (lf 368683) (lf 368683)) (lf 1728595) (lf 141304358887615) (lf 1022420478901846028))) (node (node (node (lf 9597722763) (lf 140754334122032) (lf 9597722763) (lf 9597722763)) (node (lf 466999) (lf 8560181070686570725444) (lf 466999) (lf 466999)) (lf 57731273252903) (lf 3490133)) (node (node (lf 151734215417874) (lf 1153049057351761932) (lf 151734215417874) (lf 151734215417874)) (lf 6778626117) (lf 7584211047) (lf 1523770)) (node (node (lf 2617548835) (lf 1153018272367902752) (lf 2617548835) (lf 2617548835)) (lf 114912724033677) (lf 2023543) (lf 139650460008506)) (node (node (lf 97318390292621) (lf 1153030368069730352) (lf 97318390292621) (lf 97318390292621)) (lf 14564253847) (lf 3547567) (lf 1022408384810631188))) (node (node (node (lf 13758472331) (lf 1022424880303865918) (lf 13758472331) (lf 13758472331)) (lf 9224227824150620029082) (lf 132506789388457) (lf 3457381)) (node (node (lf 3825410069) (lf 5903633724897170210836) (lf 3825410069) (lf 3825410069)) (lf 15503777987) (lf 62129454063665) (lf 138550679928886)) (node (node (lf 1368103) (lf 990896382364074016) (lf 1368103) (lf 1368103)) (lf 114912858300615) (lf 1024123) (lf 126459138850916)) (node (node (lf 4228177935) (lf 8191201146618365050936) (lf 4228177935) (lf 4228177935)) (lf 12765696389844702937114) (lf 3244303) (lf 1022420479841370138))) (node (node (node (lf 2214731789) (lf 1044959922079203408) (lf 2214731789) (lf 2214731789)) (lf 516155) (lf 109412288176133264657432618) (lf 3359091)) (node (node (lf 1270046982567772170) (lf 6789122477532624715798) (lf 1270046982567772170) (lf 1270046982567772170)) (lf 15638012101) (lf 141303419314353) (lf 125358956118106)) (node (node (lf 7046766629) (lf 1153043561135718432) (lf 7046766629) (lf 7046766629)) (lf 7583965261) (lf 141304224653501) (lf 8855473095452583051340)) (node (node (lf 1466419) (lf 999920075904106552) (lf 1466419) (lf 1466419)) (lf 1826911) (lf 3309861) (lf 124809335013408)))) (node (node (node (node (lf 1188989886728962064) (lf 124809335062566) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 105015642841239) (lf 140752253845564) (lf 105015642841239) (lf 105015642841239)) (lf 1859779) (lf 3342661)) (node (node (lf 1812127763) (lf 1153009474932572172) (lf 1812127763) (lf 1812127763)) (lf 3825606689) (lf 8389500973) (lf 3359103)) (node (node (lf 14832607381) (lf 1153049058291286042) (lf 14832607381) (lf 14832607381)) (lf 14698504387) (lf 2023651) (lf 113261912113206)) (node (node (lf 11611234467) (lf 8560118009296671146032) (lf 11611234467) (lf 11611234467)) (lf 1728659) (lf 9445881521099734106302) (lf 124809066414092))) (node (node (node (lf 10403045515) (lf 1022425979412856888) (lf 10403045515) (lf 10403045515)) (node (lf 12416630952) (lf 140751985573968) (lf 12416630952) (lf 12416630952)) (lf 9076870068535266394310) (lf 3473755)) (node (node (lf 1252030384833749010) (lf 1153012773601722382) (lf 1252030384833749010) (lf 1252030384833749010)) (lf 112163609419970) (lf 7449927759) (lf 1867876)) (node (node (lf 8338730055520019054755) (lf 990893083829141536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8707854109071898132676) (lf 8523800631) (lf 126457528238156)) (node (node (lf 103915728511117) (lf 120960776011824) (lf 103915728511117) (lf 103915728511117)) (lf 16577519767) (lf 3227913) (lf 1022431474555158548))) (node (node (node (lf 918828891648401546) (lf 1022431477776384068) (lf 918828891648401546) (lf 918828891648401546)) (lf 1548349) (lf 1049465172316979368) (lf 3457383)) (node (node (lf 12416393367) (lf 7674566191972782178324) (lf 12416393367) (lf 12416393367)) (lf 4899528773) (lf 13577312605488242360368) (lf 119859250413626)) (node (node (lf 127005875298467) (lf 990899680899006496) (lf 127005875298467) (lf 127005875298467)) (lf 122609573945487) (lf 2072827) (lf 139653412798566)) (node (node (lf 401453) (lf 972881985465204792) (lf 401453) (lf 401453)) (lf 122610379350171) (lf 3227925) (lf 1044959918455324698))) (node (node (node (lf 5436088337) (lf 127558584303720) (lf 5436088337) (lf 5436088337)) (lf 1040447) (lf 1941675) (lf 3375481)) (node (node (lf 12550627467) (lf 1153024868766679062) (lf 12550627467) (lf 12550627467)) (lf 8560262142083443769540) (lf 9445818464107210014896) (lf 131956697071716)) (node (node (lf 11342766245) (lf 1153018272636338212) (lf 11342766245) (lf 11342766245)) (lf 101553901283135817486237712) (lf 9445872513900345131196) (lf 8855464095949909688410)) (node (node (lf 12550856883) (lf 7674701321951836094524) (lf 12550856883) (lf 12550856883)) (lf 69825364451407) (lf 3457327) (lf 1022408385884373028))))) (node (node (node (node (node (lf 1204363) (lf 1022431475628900388) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 990900782289698876) (lf 1499191) (lf 1499191)) (lf 139652943790286) (lf 3440955)) (node (node (lf 14026940559) (lf 140752723886174) (lf 14026940559) (lf 14026940559)) (lf 139650796044470) (lf 1859755) (lf 3506553)) (node (node (lf 14832378011) (lf 140751985098774) (lf 14832378011) (lf 14832378011)) (lf 6107553867) (lf 974947) (lf 113261241024556)) (node (node (lf 12416524453) (lf 6789194543922755797030) (lf 12416524453) (lf 12416524453)) (lf 132505178579145) (lf 14093884496544902529086) (lf 9298240002412830916708))) (node (node (node (lf 1646745) (lf 1022421580829409328) (lf 1646745) (lf 1646745)) (node (lf 9076653869361651925158) (lf 8191291221909447508030) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 13134568224772871192612) (lf 3440973)) (node (node (lf 10403111059) (lf 8560117989505461846028) (lf 10403111059) (lf 10403111059)) (lf 13356277955) (lf 16175177901) (lf 3506559)) (node (node (lf 990895282853200012) (lf 7674593220167616217120) (lf 990895282853200012) (lf 990895282853200012)) (lf 12249124497688531386436) (lf 2056371) (lf 139650191573046)) (node (node (lf 1417261) (lf 8560136023695180660784) (lf 1417261) (lf 1417261)) (lf 186922480205844) (lf 17249059068) (lf 1022413881966198798))) (node (node (node (lf 7453250302387237781643) (lf 1022421581634715708) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638710399003) (lf 122060556402782) (lf 34638710399003) (lf 34638710399003)) (lf 7047274597) (lf 3408225)) (node (node (lf 12282159251) (lf 7674692289463813898254) (lf 12282159251) (lf 12282159251)) (lf 1630279) (lf 16175194343) (lf 102266795671606)) (node (node (lf 95119098552483) (lf 972880884342947872) (lf 95119098552483) (lf 95119098552483)) (lf 8707854109071898083468) (lf 2023655) (lf 126457662455886)) (node (node (lf 8707709976289488486564) (lf 140752253747248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1108007568620961942) (lf 3195149) (lf 1022401787874983958))) (node (node (node (lf 113259362508938) (lf 140752723673156) (lf 113259362508938) (lf 113259362508938)) (lf 12685107373) (lf 893003) (lf 3375473)) (node (node (lf 12416458905) (lf 1153024868632461332) (lf 12416458905) (lf 12416458905)) (lf 7047094345) (lf 141303419363505) (lf 119860458373196)) (node (node (lf 1384489) (lf 8560226086891635212320) (lf 1384489) (lf 1384489)) (lf 8781650092566125297806) (lf 208915598884972) (lf 9371972912422530613306)) (node (node (lf 132503030833297) (lf 972891881070002232) (lf 132503030833297) (lf 132503030833297)) (lf 9224362949183415074970) (lf 3227927) (lf 1022418281220735008)))) (node (node (node (node (lf 1597587) (lf 1044959919126413348) (lf 1597587) (lf 1597587)) (node (lf 93696104730989123407855638) (lf 8191291220809935880252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 23622975520) (lf 3350935)) (node (node (lf 11879587985) (lf 6125039685380314759180) (lf 11879587985) (lf 11879587985)) (lf 4228358177) (lf 7584194661) (lf 3375485)) (node (node (lf 14832607387) (lf 1153009475872096282) (lf 14832607387) (lf 14832607387)) (lf 13893214411) (lf 811059) (lf 131952938975276)) (node (node (lf 15637881001) (lf 1153029267886997542) (lf 15637881001) (lf 15637881001)) (lf 1080978823360118928) (lf 141304358953199) (lf 1022405085738827788))) (node (node (node (lf 1006739467) (lf 124809335144496) (lf 1006739467) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 140751985426494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9003074085041039229092) (lf 3375445)) (node (node (lf 14161240211) (lf 1153035863212032012) (lf 14161240211) (lf 14161240211)) (lf 14161633475) (lf 16980484301) (lf 112161729380396)) (node (node (lf 270361) (lf 972874287273082912) (lf 270361) (lf 270361)) (lf 121509793849541) (lf 9224480056518695862450) (lf 126456320278586)) (node (node (lf 33538124849165) (lf 990896383437815856) (lf 33538124849165) (lf 33538124849165)) (lf 14967054535) (lf 3195139) (lf 124809334865934))) (node (node (node (lf 9887797121270329483274) (lf 1022439173821022268) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 94905178124557991190806554) (lf 1044957174105440350) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 132506789404873) (lf 3514795)) (node (node (lf 2214797335) (lf 1153035863346249742) (lf 2214797335) (lf 2214797335)) (lf 15503794375) (lf 16040911055) (lf 125356540198966)) (node (node (lf 125355601207458) (lf 1153024869437767712) (lf 125355601207458) (lf 125355601207458)) (lf 44535523106831) (lf 206716105719864) (lf 131956025983066)) (node (node (lf 8707709976289488437388) (lf 7674692312553558081592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 52232909840411) (lf 3326221) (lf 124809334931478))) (node (node (node (lf 2214731791) (lf 140752723689542) (lf 2214731791) (lf 2214731791)) (lf 138551150198956) (lf 909355) (lf 3482023)) (node (node (lf 1269787) (lf 999917874464931860) (lf 1269787) (lf 1269787)) (lf 15638012103) (lf 141303419347121) (lf 119860592590926)) (node (node (lf 7046766631) (lf 140751985180704) (lf 7046766631) (lf 7046766631)) (lf 5436465229) (lf 1711436586065690684) (lf 9371927886321861476428)) (node (node (lf 131953275011216) (lf 120960776077368) (lf 131953275011216) (lf 131953275011216)) (lf 16980353243) (lf 3195173) (lf 1022425977802244128)))) (node (node (node (node (lf 598033) (lf 1022420480646676518) (lf 598033) (lf 598033)) (node (lf 135802505339063) (lf 140751985410108) (lf 135802505339063) (lf 135802505339063)) (lf 811043) (lf 3522881)) (node (node (lf 1543675923) (lf 7674566187574735667212) (lf 1543675923) (lf 1543675923)) (lf 4094107697) (lf 8389501029) (lf 3473789)) (node (node (lf 14832377997) (lf 1153035864151556122) (lf 14832377997) (lf 14832377997)) (lf 13893198019) (lf 2007267) (lf 8412697176895033917484)) (node (node (lf 3959791659) (lf 972878686393401392) (lf 3959791659) (lf 3959791659)) (lf 745555) (lf 141304358756543) (lf 1022421578413490188))) (node (node (node (lf 10403029131) (lf 1022420481854636088) (lf 10403029131) (lf 10403029131)) (node (lf 466985) (lf 1153030369411907652) (lf 466985) (lf 466985)) (lf 108203214782563847118798918) (lf 3359067)) (node (node (lf 10268876947) (lf 7674566188674247294990) (lf 10268876947) (lf 10268876947)) (lf 11953940561512800755778) (lf 8523751535) (lf 1671244)) (node (node (lf 11208532131) (lf 6936804522011184791584) (lf 11208532131) (lf 11208532131)) (lf 121510062301325) (lf 1040503) (lf 113263388508236)) (node (node (lf 95119232770189) (lf 972891880533131312) (lf 95119232770189) (lf 95119232770189)) (lf 14967005335) (lf 3383707) (lf 1022418280415428628))) (node (node (node (lf 11611021453) (lf 124809066823742) (lf 11611021453) (lf 11611021453)) (lf 9224227824150619963546) (lf 1080992019110461640) (lf 3506533)) (node (node (lf 3825475609) (lf 6789077440436839301140) (lf 3825475609) (lf 3825475609)) (lf 15503843527) (lf 13577312605488510992464) (lf 139650191573046)) (node (node (lf 3691323431) (lf 8191210140623480274976) (lf 3691323431) (lf 3691323431)) (lf 122609573945547) (lf 1040507) (lf 131956697071716)) (node (node (lf 11142328850567661961254) (lf 8560136028093227171896) (lf 11142328850567661961254) (lf 11142328850567661961254)) (lf 12765696388194831515674) (lf 3326223) (lf 1022421579353014298))) (node (node (node (lf 3288473613) (lf 140752723771472) (lf 3288473613) (lf 3288473613)) (lf 8523341883) (lf 1958125) (lf 3391859)) (node (node (lf 1270064574753816586) (lf 972865490508840982) (lf 1270064574753816586) (lf 1270064574753816586)) (lf 14564335817) (lf 132506789224625) (lf 131956025983066)) (node (node (lf 3825606697) (lf 1153049058693939232) (lf 3825606697) (lf 3825606697)) (lf 5436448785) (lf 141304224522429) (lf 8855419053356566134862)) (node (node (lf 3959873587) (lf 1044956072177893432) (lf 3959873587) (lf 3959873587)) (lf 6376087631) (lf 3391789) (lf 1022439171941974048)))) (node (node (node (node (lf 1253521) (lf 1044959919260631078) (lf 1253521) (lf 1253521)) (node (lf 100617327796375) (lf 1153043563014766652) (lf 100617327796375) (lf 100617327796375)) (lf 1859747) (lf 3162439)) (node (node (lf 10134659219) (lf 1153012773467504652) (lf 10134659219) (lf 10134659219)) (lf 1441185969646010416) (lf 7315497005) (lf 3383707)) (node (node (lf 14832607373) (lf 7674584212968361459744) (lf 14832607373) (lf 14832607373)) (lf 14698504331) (lf 2023635) (lf 119858981978166)) (node (node (lf 12550774955) (lf 1153022671488221232) (lf 12550774955) (lf 12550774955)) (lf 14698569923) (lf 9445881521099733975230) (lf 124809334849548))) (node (node (node (lf 11476787339) (lf 124809066774584) (lf 11476787339) (lf 11476787339)) (node (lf 12416630936) (lf 1044956073788506192) (lf 12416630936) (lf 12416630936)) (lf 9076870068535266394278) (lf 3490139)) (node (node (lf 152833727062034) (lf 1153018271159943182) (lf 152833727062034) (lf 152833727062034)) (lf 1026932878649893058) (lf 909415) (lf 1884262)) (node (node (lf 1351717) (lf 8191183119025716002848) (lf 1351717) (lf 1351717)) (lf 8117504253868195217548) (lf 7986798647) (lf 131955086458956)) (node (node (lf 130304007577741) (lf 999917876343980080) (lf 130304007577741) (lf 130304007577741)) (lf 1108007568621060294) (lf 3260681) (lf 124809066479636))) (node (node (node (lf 1171471) (lf 124809066872900) (lf 1171471) (lf 1171471)) (lf 4094124077) (lf 1080992019110232232) (lf 3359083)) (node (node (lf 14563877015) (lf 972865490374623252) (lf 14563877015) (lf 14563877015)) (lf 5436416071) (lf 13577312604388730732592) (lf 125356808634426)) (node (node (lf 100066833784994) (lf 8560172043696106668064) (lf 100066833784994) (lf 100066833784994)) (lf 122609439695047) (lf 2089211) (lf 139654083887216)) (node (node (lf 925745) (lf 990896383974686776) (lf 925745) (lf 925745)) (lf 122610245001371) (lf 3277077) (lf 140752723329050))) (node (node (node (lf 5436219409) (lf 17181728984) (lf 5436219409) (lf 5436219409)) (lf 8523341883) (lf 1958115) (lf 3408249)) (node (node (lf 14698111115) (lf 972881983183503382) (lf 14698111115) (lf 14698111115)) (lf 1663051) (lf 8892402629997261095088) (lf 139653278580836)) (node (node (lf 11879653543) (lf 990893084097576996) (lf 11879653543) (lf 11879653543)) (lf 114912858317001) (lf 9445872513899808129212) (lf 9371972930014716657754)) (node (node (lf 12282388643) (lf 8191210156016643063868) (lf 12282388643) (lf 12282388643)) (lf 14967070927) (lf 3359031) (lf 1022413883442593828))))))
set_option maxRecDepth 524288 in
private def p17936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1892318c6930c61193e34986508c871a7c32c45ff8d3e17fa2f9c6650be5172e33285ca8c43199431045e78cf6179a2eec67b0bb918d632786348c57193c31544758cde11d2319c66f0cd9188e34186808c3b1a0c319461b8d06194a307c60f0c3917d630786228bd7190c2fa40058d1a00122e1c68d0c35170634685ea8b5b1a2c2d6401d8b8600722ddc5c1003916e62dd801c8b5f16e400e40058b5e001231cc5570c7109262ad8248849f156c127424b8ab6092a52fc55514bd16362ab858c87ab15641ea43d18ab20f421e9c55907a50f5e2ac83d6884b104421244278822109a588c55f16212c3e20d8b0e94430e045104b1d894a2c7256bc4b315ad29862b18a609583157c5604aaf8abe2aba593c17d02bd2aee0cf8aba94e315845384a8582fa2a122cfc55f0b3d16762af859c8b37157c2cd45a18abe1682529c55f14a50f962b083e487c715841f1425b8ac6096a1f4c56107d10f862b083e087cf15841f3413d883e04f2158c41d0561110620d8440885f10642174431883210c221fc41b087d10f620d843c84a7158c12942558ac6095212bc56304ad09662b182588867106421945818aba16022bfc55d0afd15f62ae857c8af715742bd464d8ac219322d6c5ad00090106031803f00821232023c52f0162011a592c487034a068c2978b2387360e740094047890e12140238ab49643253c4ec829d135125761aa82ab05b124864ae842112412c7e0cf8267020a072a11dc0eb04752886265830f06cd232e4658a27069e288258ec4cb0702140229fc413097e14fc0ac84388c07155430145698aaa15a22fcc66f0bf12c6e1838a5c9633067c0e6456b8aaa15aa54bc2831621180e2b48a970c052c5e34d85b5053d2a860cb825f154117ee34f85fa962b05a440f4b0d961a0072589c01d161a0142588c4c90b392c3e263843e8c2329d430846378c6e1a7c322840a8cab19bc32a45bd8cf616f400e4afd803a2bf40a0467781ba00aa2f1c68b0bc5144e34986770a25176e34685da961b171c2dd4b0b812e02fa584c0df0191180634186008cf31a0c33c85128ba31a2c2e8462d8c5a171e34685c6960f02440154b058b8e1a342f24b038bca02fa580c2b307452bfe00e814315fb17bc2dd4afb83ce00aa57cc18b03d117c633d85f095ef021c0154af581d600aa28fc51f14b92bce32683e7091a0e841cf8af183422bbe0ce801295db02440998027072129861338a6095d7081410183148d3b023c0994619812600aa305c6190c151976337865c8c071a7430185878aae161c28582489543156c1398aa095d3024c1c98ae7805207ca572c5630afa146c129464d890a14a41f345678ace1932571c45915c3062c1214adf84c607741514add861e0cf2561c56314ae096452c8203040a2b0a2dfc5bf0039295e2b1848b0346069452b4adb8876117256cc4a509f5198e25b858488eb198c23a4ac18992166a557c5430b351a462b1852d0406081456083e88b6316c43484a198ab2126c55749f594320a644fa4ad589662b5256bc19f04ce2b5602d81ca956f1a7c31b464d8ab20f541e9846d156d162e2ab858a8c7313042c545b78d221a4c30945678aaa1a7435085b70b621a3c31c85668b6716cc326456787aa147e233856683df0a644ba41eb83de00840f543c78c6e16dc33384da87830f1c28f83c095a7132c2464ad186360c5c0094acf85ae0dac1b0808700c52b3620d84cf05ae151c2204ab1861e2ac2565c5a30b39197e2db865f08e92b26253895f92be0582563c41b083e058231fc5b30c7d2b16349863895870c7c560c31d00250c5618a831100252afe2c2838f871e18e255ec045055e02bc0094abb84d212c40e34ab983c2136255bc5090b092ad620e841f002518a6337862895671a443498668956312cc5404aaf8d3a16dc3478566955b155c2c34aab83c2136a554c4190a6212a42174aa7883212b45404aa5952e1a7211fc23f08e92a8e02d81cc954307dc1244a9f89222a762aa856695370bcc1e545858aae161254cc637152f1a7c34745fd8cde17f254ac09f017116fe33285be9527080429780ab04512a460be8137029d2a3e10a823a814b05fc0af40a3814a028c2974a8d8a960322545c5210a5a0efa1d8c3a9076214ba544c0e300552a1e09b814a950b04dc0a64a83833a05824b3ca81091a1584081495f82fe05f40e3495992b2257c171896692b30b9c17289589503158c0cf848c94ff133c187848c94fb084c1424a7b830200aa1efc3df091929e64bb84d512d117be34685ee94ef039c099461f8d16187a33ac19f039a043412c456f8aba12a4298857c88cb11942b7868f0b6e180c33a824908e6144a232c46508d2144c12486790d06181a53ac69f0c050e3e2d886a087170e2c011838e94ab29541f44a738aae09fc26181990b16299c1264a7187320f8a216c419085929be2a5852e8c2f158418983e68b6b16d430b4a6d94b61912535c56107320ffc18c83e094d315841cc83ff06320fa2533c6a10c0b1a4c3024a6586de102a531c5570c6e18e42db85b10d1e1a842b384630b0929860cf82568cc307f4145423f8d26198211ec23f004a08f252fc49b0ad129762ac839707a1296e34f869c8adb1274131856c94b30f9c296825894af0f9c52ac39f0742004a529c5450b41116600f802503e5115e22b802908b1) (ReplayFast.packedGroup 6 0x153253fc41b14fd2e562b18b9497e3168c2be4bef830a07a25f6c6230cd506c60f081b097d707f41294ab9892a2ae25f4c32706da13ea5f3c4c9155d2f9632a863c97bb18ac32b41538312054a5d0c2f505892a8615983268c2308d41398aa10c220a7a0afc13702bd25ce4b986a48c9f193c3344425889610945aa854e96cf112c2114b558c9e19fa528c0e91483024409949738c661362055c38b0726021c1b540a9815602a429745d78bea175a1a3c47709020d0219fc34708f60cfa491c20303460962469c5e30179138623e848b06850da617c839309d61384246436386c60da2459c4cd0b411dae049839286f70cdc1c94353804a2e820dec3ed16cd055e23b8481068500b60ef802c8287135452840c1805200841c8404f888a0ada016cacf16aa134c016838b17960c8c4e489c105ee0e44010806b0122021c0468935117e228c097802f009a17242e285e70ba201841a989b505b20ed400888f902c2055c060402d959e2d54269802d037a013c035837b03e2050c4b4404f959e2d5401681bd1166134c02783750ed522ce26983730ed71dac4b4404f89a606f45aa8acf005a2abc2418477009e25cc3b5c08f03e2050e0128132809f134c0f5804f011e046408b81f1030a0732027c4d303d6069c4b48379009e07c40b3818b031a06140bf894312ee248c495813502860354470811d023607320a1c1a70b722c4c2f7889d0286016c222876a809f022c042889d009e22ea0decb55159e00b455784830a86167c4dd893506f60dd44e089c7022e228c4e381190226041c47181bd019a035447c899f042a0a1458480a904b106f64e38113020e238c488809900622f7405a402d805a019e4e48409137500b6098812f09a607ac0d388d303e200a40b3818b031a22cc20489ed148a0a6450881bd148222bc033800b005a0b640258a390b922f8e17085bc9167069c098812f148627ec1ba837905322c4c50f81bd1165234e04580851482290c45988d306e60dd4027c02f009e0182520c409115e233c5208a3d005e012c2e485c50bce174403083f706a628e41da890516162f5c4768109122d055e0ef84d307160c8c5e5898b02ae270417b8391004201ac0488087011a24d445f88a3025e00bc02689c70b920ccc2de89b305ca117c4e54bcb81260e44290c02903e108b623d848b038d089611685210449178604b80bc8b9b02045e540ad815a14ba00dc13b029d0066214814e802f006400b801b028217ac2f085cd016a0004025421b84360844297421f843e14ba027cbdf009d2f862f585e097ab00bc5ea4bdf8b8e174a5eecba300992f6e00f838c974f02d45d380be97b30b5c1c0845e97ab01845ea85d297af027407b80bf0bce17b25eac5c70099019601a808100c91826295851d0455161e2ad8bd508ea1824352858697ab141c2878a67955a299c1244bd3833e2ce41338203039607345e8c185029d2e965688ba4979f061c0a64bcd811e29da399c0cf178602742ea85e7017d1c46399825f0e212f2e01a805c97930e8c318867e928f28545058409128d2f1e2858248842f085c1098b0e978b038c1214bc3806601825e0c4bf086d2efe59183c2977b007c1214bbb8c461a8a5dcc13502811f1e03080330f8d2ede0dd814c976b02140f44bb384c609843814bb1833e2eac5cf4baf8ac607f45374bad833e095a5d5c51b04b12ea6267815d08812e9e2ed85e4974b133c246425583fa0a0c12a4ba38b96177a5d0c01f03e12c965928252973f12c4134857c8c5b18b40274b9d8a1211b41e84b9b833e099c1294b998d4e1a642c5846315392e5e258857c972b07f42974b93827e10925c8c4cf0a8e0b5c21e4b8f85f611825c6c4c30b152e2e0ff8160971301d40284b87872e0f4a5c2c73f06de1d225c1c2350aa12e06568848c96ff2a74552858896af133c5ab4b7d88e20f42531c0350025159e531856696f716f42ea4b7980522dde01283ca96eb122c0e5424b83ee092a5b9c0e90796008c0994b71803e0e4a59cc26716712dbe059812096db176c2dc4b6b803e0f2a5b4c10115852d9e1898b4e96cb12c4136858096c7097c0cb824c8c0f188c3034b61833e094a5afc31307da0f9a5aec4b300b60d1a5adc49715392d661f8858096af0b5c1b04b558a8213342cd4b4f8966016c1a1451f8a3e298c1e886a1169d2d4e54e84630b092d4652d83d1169f11b42c24b4d8c7e0f4a5a5caa50ad12d2609d814a968f060c0af4b458c1e00725a1c4a90a6215ea5a0c04106c9190e321867c857712ac15d842c966312a45984a5d856a297259fc03d00c52cf62d8867e967703ac1e54b39833e096259bc18f08bd2cd6223869389321a4a52eca5d0d05147e56285b10a3d2cce05e85e30b5d2cc6298842c965f108c596c3a30c6a195a595c49b15392ca654c856a95e7021c0344acf89a22aba565c3f1095e15fa551c30307a12a5e0c6845a951f0c1c1e84a5d8746296630e863a94ab029c064469f86060f52349c2b508451a360c6845e86c712041b1468b888e1532341c30314b91a062678ace8cf7158457946758ac619d2232c55508c9147e2aa851e8cdf158452a466d8ac62962332c55f152d15b62aa856c8cb30374547465389662a8a328c55f159509362ad824c884710442114437882610da2c4c5570b1110e620984388bef1a4c2fb46258d26)) (q (ReplayFast.packedGroup 6 0xa0c5f54315862a2bac07c8258994f08d42a74aef87e2305233dc5a30add03fe02d8419062619ec1a2848d01f603fc15c8aee994b09b42d1857e994709b42bf4ca194ea092264fc31307da0f92533c2a7087911a6231846914cd32762a4844095eb062c57a4c9b830a052a64cc2f909ee06342304c978052008c0dd8bb70012017264ac02900460ef221dc43b05b110ae215814e9927021459f4c9188ee120c0e34043808a010c24641ed812607b2647c35d010e0e32646c4cb061e12942464b0781b62c1a588c5431621184612f8610991703f407c8ab4991312945108c87810a0102642c301064d320e55984da99030bac16c40018ba2178c03080010179076625d81d8982712a46094c7f973612c428d858098fb0e6420083e098f7131c21e4c7981ba08540644c77857a0a9c154836098eb12842174c73804a008409940ad815e02b2026c02f00da0132638c1b7091931be17185be98db0bb4015462d806618b2632c07d019e31942d74c6b8bb602d2634c0950169234e05a88d30bb113ae2758460839f03a41e541c5838a11f40e74c6785f60f2a632c5e3017d318e0758c5695b7052c56d814e854f0a9c17482bc98c301e4192804c98bf00c40264c4b8a86101462542c985be0b2262ec0e9010604ca62dc02f00da0182111c21d044614ba62cc2a50591315e0c7824298ab007c01183ca98a7063c22e4039807200ec246462d869e01821bec2e300e60c94017862d06f9314617b8392989713442d04acf880a2b3a61fc099016910a62148a90984b004400682c1004e02e25fec02300420b04008814e9613029c584414582d204d40a24b15831e061c21748398fa60a4c42347f7852a0a3c41247ef8fde209414e88368fdf0a6414d88228fa70a6414788388f6b00f455a473380de1cca3a3c48716291b1e1cb8bfc84f709ec37182730dad09ee13b827b0d8d16ee258851704da15f42c0851d0a52121c20c841d034e0fc416185bb0f6a30943f687470212046c3e981cb0f1e00c43f7804b0fe201b427c876b07161e9417b82eb06ba0efa3a3c5bb04da30943da84b10a2e16041f8857d0e8e106420e82c30fda121c0d3810d03961e3c3f787f109f21dac17b87f28fdf0c9403c80508e8f16ec61284190962145c136857d090e106c3a387f9189e071c0c4845d05f61fca3a3cc2504da048402985bb0a5214ac3f987b308fe121420d841f01be0ed41d98ab507961fbc3fb80c700520bdc0b187f106c21f8c1a684350e8d3096258851704da1604243811716291ed62dd84b10a2e09b42c084870f6a2c5408681170fa51ed62e485dd0b7612c428b826d0b02309408b805302361ec404c87b50fce035405a47b581de121c60f87b5038d178606685e0984b12c4243826d162b2c540e545bb896209b42438c4b0b762c5662181cc825f04bc2e44aff8532210a097c12f0b792b2617b876a90cb03ac400c2f707951d5e20d844b088e0ad43ba45bb88361064258851704da15f46258c4f0b020fc420e82c3021a014c08d81bb0b761ed43ab829910a221243de842110051ef620c841b0ea91d5e20c841b108630943aac75508921d5a3dac5290a56062c12180dd0f6702c455a45bb8a2e09b462581bb0962160408d841b083215f462783f1090e107c0d381e509f22b242dd80cb01ae034c12187b68b77106420e82c30ffa17ac2dd87b30f861eec3da8aff0f7916ee20c841d05861ff42f58c51026216ea3fecc3f10ca0b8c43a45eb8ffa2c5440745bb8b7616fc2f585df100202d4001814090030a64400824301d62022628c85110061ee4424881710961ff461f80d315ff108409a807d15fd313e27a8456989712c413684871896071a626c0d30f7d312e6258c4d005200940c383cb107d313620c841f029d312e20c841f029e00a401283cb05322132040c081189300d40314c4780ea3116018804a9887106420f8bd0988303941e547fd82ea05bc3fe4c3f85ce0b9442e4afd826a2bf219cc339058530f661e883102d6207a61ec17902de204a43dc7f310e2102443d4c3b81d60bb41e54bbd80422ef261cc0270052090a61bc4190836063c22e80270485307e20c841f183d30d621087ec9867033c05f4c318a3a14a420d841d078a0f0c1ac82d8985f0bec22e4c2d8b2e16a2615c419083e06240a74b2f89320ad45974c298832107416042bf86660bc415f433585e2023419a8392984f210c14e8830984b2004210883a86f702341bd4c23811a0e32610c51d0a56106c20f802501d605841154c1f830e053a60ec7fb108a0a744194c1b82fe058260cc4190836009c012845a9583168c5604c1781260e4260ac26d182714c42c04c1181fe03ec0094c0f896e14dc5564a9585de2a52543ca91150e2b6e256842c952b060c56d4a8d854e0b021dec4cb03e10ee61dc83bd0a5d231645f829d1189094e0c08162843f2a3410f80c881b3036454a41a38406068c1294b4788822d1c21e4c0d886606242164c0b89560ae42194c0989660732603c08b01260d02561c10107da2b0a278c4f109d21232348c52d0d21069624581a3034a19ba602c28314a5300e2d18be6980319f42a8450585321542281c50508ee140a54cca9907ad2ffe54e8a99151d2ff631b8a8e97f710042d04bf997da135a5fbc92d12a20a4449c469187d20c7c3484bf585ae151c1df4bf38896) (ReplayFast.packedGroup 6 0x16635b85ab04d6016429884a9084a1d3c2d5826b00b214c4254842515920dd42d584a90a622c0432489d10f122c54120802701d610e2212c55319e60e5c58086d30c7619fc666863101de0e8c49184248aa70c0c2498375126e1cb458085530c4e2a8202cc26b12e61d3c1ba861b046a016230dc4930e2a1d8c0f0864f0896186c33584de80b30dd4249853b00b2154438b868503c22d1a505c4bb09b525ce4b98a0b0cfe33cc369c5510a761b4a505c3970c620e8c15a86fc92e70e5c308893712e608d439049738aa214ec367493786ea124c18183970d0a19fc3438629158a18c42d98329199a0e94207804901de02cc30ac12d0241109615989728657109419586b48c230ad4596864e88730e4c505432b8b5609b4258819f06562bac2b8843917061844580823d0c2a18ec4e8893714c209c42cb8b6b054124de0778107126e10245c386e6970708d438d4611833e2bac3088b8314c22f4c11e8597022e2dac49b4b83833e2bac083810d039a072c0c2814f047a068c49b859716d710244ea44398b5609b40cf8aeb16d61b4c29d82350aa219fc56286f7072e333455180ef07ea29842a1859508712dae2d5826d033e2bac1ba823d0e5a27464e889cf18a20bdc5b54ac9846a1c7a308c19f15d62b245e9823d00ae18444e84ac9833e2bac08681cb047a274456489ce8e5b08d4359461198a2273a212c5ab0962159421286110a621cb4394473187ee2c6a396c1a70e620dd4324861d160208e414c872d04ca103c1cb860d0c8e0e942ee8ac5016a026466646118e521b841ba8b83081e0a6c30886de9707192c32a864f0dbd19261ba84930c4e1924335840f0536136c26f846d1543110c5504b478976333a580c61d0c46154c2a884430a122c042164a5d8a762e0a2c8c39714b9163e61c8b3a878f1b8436c86dd092633341ba81df09760f1a212c5ab04da067c575842514c2165c2c885950d6610e60cf8b39040a09b44918aeb08720d4c06480b90d3a04841a9805700a607c401483cb177d10e6258819f0b76157c246826d15d6072c029823500260aac5a38438884b16ac136819f15d61acc2d5832b0ae2043407c80fd0b5609b40cf8aeb0962072c1a980c9039a06140f88023079616ec21285930b1e16540d18bbe88731b0421c86be884b067c2af848d084a052400982a905562d1c3214425846a14ec09f86c1084a1af2195c5ab04da067c57585bb0962157c60a8c7f0b2a33f436486d30e420cac38f4cfd891a332411e82350d6e279415a86bc836712742b681dd032a06cc34b44bd882612f4183847499ef031c1ce80b095c333dc1d140dd81ba2b8267dc4850a5d11ce239850f049117162d685c493332d9c4cc4cf988420ada67bc443056610b267ac28904512dee5e180d716f533ce11a872499e307743874cef86060ca25b3cb67135d33b609b822a99d704dc0b04ce985062e6a65cc291053a25525f2c4ab08592dee1738b7a9727124c5f2869296cf0a4c498424d84ea0664126424b84e6092a55cc011057225ca4a6c2010025195e65c8ab88c9f0ad45b3463585820cfa315c297053a2532211c02508c106ce2fc81b2874f0db419e43718972112c24782b506e22d9c32784d6873f0acc33583450c362e4c1cf432b891e0e5c18182b508462d9c07786570c5618d419583a7009202cc0944ce785660e9a672c4cd0a8210fa66dc473049d0af617982bc8c2312ec66d439f88f6122c0e6406383c2184202cc2b5073e2d545b3405580b201540314ce386ce0bfc23a4ce1861e0d0a66fc4bb08962ae266ec00f020502b6056810299b70ad46654cd999ae2b8262bc0dd18ad335e012801f03d13356045805c99a7029c63c4cd185520c8221cc15908711e26010801f048106960d2869104b11e1e3c384470f110cee198833b0919333e31984da884f0ad42138ccd872e3332212c48f0849333618183d69997123c2258b6717cb193c26c442797ca109a664c2a90585331e17982c08847123c2258397056a0c0c2118be507ad331625d84d895432a84216471983ba077c38c4cc381ca02e2660c2d5002532fe0c081609683120c243848b1681265e4cb8291052624ba4cbc997052a24ea5f5c2350e4d294e153842d05de190e606845f0859153e5f5848314a510e629c84b5089210e4321854e997b12540d94cbb8ab20e5c2894cb997da15324b9c433181a052a1f1c4a70a010e860ef8972873f112c653431f863a30441f183e507420c7c009413d82ba04f218ec39f063a0f82189c31300b632de2598344994f14ec6534cb5894e32ce0cf81c68ca3128c32885150af9303e0c7846092e712dc2478c0f089625ca0d8c19703613286347846f194130260cf8bea97a312cc6048bd103952b96258819f15c92d2e5a58aac974b106c5d24b258ac62c925ecc2ef17b1319604e8c64968f13345a34ca58946329263fc26d18fd32c606a8c3e8c5b01cc3164839846220e25eac06d17a932be0b9814095df12ac5774cad86ba2bca21dc2ef087510ae0c4842a8033062400c4bb982d22ee25b3c48f16cd30562548c148e8f11e43a34c2181be30825dbc0e301712ec61348bb0975315245d44b0b830a2eda546c0cd1615194626486508ccb151433242e985d22a32655c2f3185122ce2a088b292bb0bac4ae4b27826e2c9a5a3c541168d32a622685a895d7))) (q (q (ReplayFast.packedGroup 6 0xa06223828087af0dbc642437188f616020fbc4b5089207da0cdc19b0c750c7625a84d685032cf42a642738abe150c29783c91516037c05480c8833712a4298861d0c46066a0fbcbf90a99066e570854c81770334125400583ee02ec103800509921c5c1228284800b066c13080050ea2066c05d81f70b46128c12e857d0a2a2b0400284010d75092e04b8ba683ef0a0436240bb840e092c05d81f70b562974002819b0d0e16cc13982450c9d09ce13085ab0ef21e0c1b9802d07ea102a107c199049107de05d8281033609843b040bb84960a040028a5d03361a1c12e825f0b660f5c05d81f707d60fbc2b7857f09621c1c387870506e21c2a0fbc74f005a0fd420583730e8502ee140800503360f941f7819b04ba0a0411a82730496001452e83e504be0f5c0fb853b0cfa17fc1068155041e02ec2008c13063a0e642a18a7f07860f242ca82ed05b20f2c211843e87cb097412f805907af16a43a983ef0afe12c4389424b849616ac567819b04c2092c1408760849709cc11a82810a7607dc1038a5d0cfe00140cd825d07ae092c1f78acf0ea5092e10381f70a7608d41398a5d0cfe00140cd825d07ae0fbc02c85a8833700140fb853b04e608d452e867d0bfe083c33f86050aa6092c12480cf03362f5a1ebc3d714d615121ebc6050ab616a402c831908060f841f2839501de336c289400594ba19fc11a853b03ee00141eb45458afe12c411e854513b1113e2a3844e850314ec140832b0d452c062658364954714345514aeb86ea124c26d443d89962e021fec3f916fd0e3e21e83fd071d29961fc8aa28b1b0fec532444f85ae0f2221ec4c107fa1632050c0a119850b3e2278547098e0b3c21e43eb895e0fac2bf4a67833e07a2226c469169502962638a67089a151c0528b0e9417129c27e40ff941603fa215c19d08552afe660844082af11dc0ab834505e20e42238c4af16b10f5e562839707ae11c465d42d185a20ac2363c3cb07890a0614086c694cf1284533465f8332197a556c54705ae2fd458483c8886f112421b4aab8a6e198a374c5590b0a1a8c37486a09543106c22b8888951f2e440b046658b46199233cc6790c760f4252cc3a514b20f4253fc717090231f2533c44d09f9197e26283010cbd295e24181ca9493129c0e54a0b89062b524fdc3c318760f224eec0d902410c4e1f6831293a304940958037020526be0808b3893470fbc652494d83fe25324b9cba1058a0bc427f495f8a861004560464f850a193a2bdc4a30b4615ea2c3c49f0b0d24de4cb89dc905b1814239823e8e2b0f8408783e88b3f167c38a85a08f130e6420083e88dfb14dc37e476387de29aa2c3c4c10602161a38bc54317f51c5626485aa8dfb09f4363442d898e10b2341c4b1157613d42174655957e1a0a216c44d14ce10b2314c499056a0c0c26484a315820fd4341863d0caa18a437e86928e072e8416282f109f51bf62218be88def18fc34146eb87fa2c6a374c679158a2df2370c4cb070213fa369c49515551b1e2618aac8d5f1524587438f871e2a3a0f7c1ef143d1ab617a8c2883df07bc4fd46898a320f22338c3c307820e6c16c466b839a04dc4af465799122c72327c5430802167a290c0230a41192625783f104d615fa323c10114ad18de5e48a5c8c4f0e0418783408c370e041878b4e8c0f09a46044553846a09cc52e86890b6a0a8212ac097019a234a125c2550495105e1348b6084ab181c52e405980b21b042d584af04aa2bbc35484390d7610442af86bf0d7213341878a7f080a0b5c340803f06d5095612a86bc88230dcc1cfc3f70d8d09562d58553073e095425783f1091e112c208855b082e19ac33482750332077c25d86230c0a08fc665854d05fe0acc28583450492016c2a2c25f0e110e9e17f83a684ab1514247844b04ea06640ef84bb01e619ac33486670c462b142fd854d0e62075c29c86b902aa1afc2688254873f0e7c35e454f81d204ca1cfc44b07e20e7c13681eb03be189a1cfc3f10896153c1cf81eb0c360784313c9bd0a0a271230dc7030506077c4d7828d13450e7e25783f100b6123c22581df097603cc1cf8cca8a9f153c61c858f181e292230ac26b0c23067c575454f8a9e27ba20bc74d0896105a2a9c5ab07e208f4359823513de1af4225854f93ee141663382fb0845105e24780f280b3016435b4415899a10f20d8c495036103ce0ef8cc480b3016436040b385e60b12002c0f101e60e5c13981f70a76297433f867d0c6232ec2ff83a5082a105c1078005019a2c0a02cc0590d76124c1ba8303081e2fb40594439896a112429c8656884b14c42548432881f077c50543c78c9e112c30886550a121a142a6432b8c462972059c55b04ea06640ef84bb09b619a43388605047e16cc28384730a0a103a02cc32b00b21ca4195805901661b82194c36f07ee090212ac2d7088102ce19580590dba0cac02c85ab0ab20e5c18181eb06ea124c35683c703c2065425d80ef09b619ac33486710c3a189411f85b3074a0ca4416840f016601242bb8614848318dc34140598b5609ac02c854504aa0a0c077854f07ea090421284390dd510960fe826b084910e63738b870c7a18cc3748cdf0d5d09060fe80ef04d60904212c531164909061fa82410dee164437e424189260dd4205864b0c8e19543198ac50c9e333438b81dd1415) (ReplayFast.packedGroup 6 0x5a200fc01f0bc2171c026803d0f5600bc01a804a807b008c2f085db007a2f340b4c7ed01a62ad2026c075030100d60d38034804717842e387d900461e6402681691051013603b804d188905a60b48181979a1fb20b4c7d900461e6400f85e10b8e311c0d3804d105200d60c5809303e613e443340238fb2008c01a882902d2026463585e082d3039c00f808d0bc217bc066885f0f9a0bdc53d8b071032061c4028115109206a45dc4035803e02642f085db031602d4066885f0f9a0bdc58340238fb202642f085db17f21fb200fc181103200d441481d10f56020400f81690302206401a882902d621543cc804d0cd9007e01a8829030220640e887ab167e008c00f83cb10bd05a601a88290bc217bc0c08819186a171c0b48799022e21820b4c04d188a1f64030c10710c1013620c841f034e06ac5e78804806b17842f78181103230d42e380350f562c0c3cc802f009a1fb402581a7166e31f4402404d806a1eac5818799005e17842f78181103230d442a885d0b8e034c41c8805009a05a42de85d506de0182581c41f08322c2c4028181103217842f785db1772069c5a880370fb2026405a80d316061fb25a8c48508f2335419e810d022e1f643f6808581322fe201ac5e10bb6307c5a887ed01a6021401a8ab598d22ad2042c181103217842f78c1f100a05a442a8b510f3232144248085034e19b457cc10f10c102160428af896a317842f78181103220145a8879918fb31f44248c85835e2ee263ec11910c12d465638b50986b217420c841f00fe01cc03c807d10521eac3cc87ed16162d444028ac7834e2ee20c0c181158d215616d8419083621522f0c5e10479215662987fc8bc3178410a8c3510aa147423f85a118ef09f43624c358766217a2f0c2070bca17843e64c2782de16e2607c85f01d21a7242dc3b510b530060478b7c97f70b6c5e387fc96a3121423c8b510b992fe606980b490732cdc0d3804a84a7094c0bf883b106f0a7441447d38fa620e441b4ba988322ea20bfc41b083e05fc0b14bf58836107c0c1816297e721f41738870857f106420e82be97db2fb444442538836107c1294bed904210d44374be99112219c210881096b72d6c3fc4b61890e14ac5b04bdd85f6319c0128aaa97a70bec5e34bc9831e2c325e3c18d15552cde20c841f166d2eae14d88489753107c0a84ba78fca06a43f44ba18f2a2124192884a97331e3c3f281ab0fc12e3e17d8aaa96ff096c1374b7d81b604ca41ec815086a20f20d9c26303652dae20d841f18352d8664582588c13106c20f8c1b0c112d6e61a87e096b3121c23c81c903ca2b1a5aac189171d193620f841d0c992d4608b833c9697204441981ab0f45116e20c841b0046008422d464d982219325a3cc270ff12cf626a88328fdf1fbc3f487e7052e1f920dcc419083e06e459bc18502992cd64298b2d908a0a643fd4b2590161084430466d8fda1e643ec807501a619b23dac0a70f692c6e26782d719392c5662a8b0f85ee0e42586c2f915552c0e0478af895ef0bdc57b4afd8022057416c4ae583be271a17ac2f518ed2b8629b83f914423002537c94d14dd1a2e268830f06d5161629c868a898313042c24ad985da0bdc1b043e58a720f9255cc54b03fe14ba500c29b052a2802363c0c90d8d16062588580956704045304aad87322ab2301c5a90829130e26186028a1f12c4134819f175616021f4c56119f60fa2283c4cd02ba3272232c50d0a0e143c2324aab8836106422e4a85892215a2237c63f0d4e1904305846e944706240a64509806e004a234c4d30b511136288850904c209dc234844d194215a2340c30f0d0111862308440887f2a142208461087d26862048a228dbb26842bb89bc8d9b1b7400286cc8d27142c2a643d789320f5c349465f8ab6197a140c53905012a8619e811f06812a760bf81f095170cac5ad4a5d952a0f12510cab716a1286654a822a93b314dc5558bbb17e511be13b846e87af2f741eb4783889e0b5c5ab8ba9018e2b42237c58b0b1211bc5e347798046009c099405587020c3c2658a2106c2015417485fe8ec316ac56746558caa2caa3afc39707ee2ffa3aec40306320fa2230c2ef031211823acccd70d391d46268836087c30c6420183e08e6b28645cc85890c7e142453240ad808602b232acab3081d161629b85848c6f0fe432a42cd859a0d8a281c4ff0a06128c2d343bd82d22bf2034c085190e0ef4034453f800a14fc31b826b0e6919261cb83a28c6f14fc00287610e6a099c389856d06570cac34a453f8a7e1d8400287350ac6081c11e823514ba169c33f89d9108a2b142d8826316562a7438987410922067c561875f191a1d4c398874a8a7f0014324873506e21d4c1cb8a5d0c6e1a1415982b50cba1d642b78b31088632a429f875c8e9f2e7c28d870e8c93001439a874106e212bc32483f10ea616a41cb8a5d0c6e19fc1598ac50e621d2c323c30f07020cf21b8c37107de191a387c28b17351c1e1c084cb15b1192e325840a8cdb2c34623465188322a82327c2e519f1189e2558ab8874309f41d045ff894a189a09ec1ff0279154e2d186508a8b09a4572451385f62cda1b8c3ef04d6040412c851b06e219b226bc5151581108e17b838c882b12c465143eb8a821052140c28116b50f5e15a83d681ff15841f680fe87cb111c59a8b550a99)) (q (ReplayFast.packedGroup 6 0x135448e47b5881228f23c1c53d04191bde0bd8c648d4f0fec1fc86ee85a70b4c1584683804e2dc218ec49306ea0c7233cc03101e9162e0c581870389162625184c90b4613ea260c07918bd11b61fd84c087ff0fbc5b241d7873229a41ff81d70d0511ae236846b0cf113ae22783f91699119622783f90ded11461fc844f0b12162c31f8b9c889f0fe43538b8c877f09ac1f9436b86062a64595436987ee1afc35c83f5007f106c01f40f384ea0984079434b82fa33aa18dc261049a182c017c69b0ad5007e62d802f003d017601c805c82b7056c22886ae807f133c58d82d7172205740c181d70a4a2c8c18d8b5706d60be4043803f00820da425584ea83af2e4458d818302ba0b5c2a484cf0f060efc22780c701be2b4457b836a81e711940cc8555092212ec0ef85690d2e1a3c34d85fd0c6611d453a85b503b2075c20780f3049a0a8c14f8073069605bc5bd47b18b6215aa051c0a319851ebe10582548f1b13241454045808a0c82293c527040a080c0cf843c8cdb04dc0dd814a8c330bdc30c465589361952073c0e70cd91cd61fc8734891312243c647ab883e2ae2341c3ff155912662988682884f1264213479985ba3162261c5a309850b461cd82d08403080467b46298b4618a20fbc53903ed03fe25580fe82af12040ab478d88fa2d02250c4cb191110b6250842c8d071a0c5cf478b99722d9a3abc75700051c1e19285e28d5b09ac60946578a2a14641e2436181ae1542125c707163a06341c084cb061e0d8432b82ef1555087610e852e826b04d4125466d977a04ca011c1ad0045198e1fd83f70df113c64ae84f08be7152c20383be8be308945c582288bc701d462f42e785c60b9c51a446788ce15a22f0c4b10b9707140e58139029d163660d822a8a13043c4e344c38946132427e427f84fe066426144f78cc62a9454f438f872e0e3a26cc4b709b113062c68a6d09810e462508432867324844b842c381ae239215fc53908921532123c24701e9092e6578be1196105360398c6e81630804058410587ea00b200ac131029a00543e481170f9d01c61ac8140802b053409880150222046c3fa4015829a04c400a8105021a1fd200ac339029a04c400a806b00060acc294852b0832107c05882c304961ec43d2809700e601c43f887e505ee2c2c08a82bf0fc22d6c3f180b517c20512125c14d002a045c12587c08673053427b8391022e1ebc0a684f70722045c039833910e50e4609887a500e60e4227bc14d00d614a429582c3167e02c21c8c3390fe10b0e20f841d14c505360a682c306731474294833907890b0e0a682c300f221c20a6c2c3029a01e409887f101d201ac099414d80d6153c17b82c300ee01b4098806b0f4a1f940a6835d072213e43fd414d829a147429483c886730bac61842c385861e343c5801504950b0e098878f02261e7a15fc17f15ea18220a6c35b0283106c20e8c80822b0be408a406182f205ec0ba8061104500f620c841b0079014617085be8007000c65580030d5a106c20f805102ce21f40b78161103504be20c841f187a2c2c2f54061983e1ffa028c2c30f3a05040018879057e21c403e8bf300c20c8c61480510fb604bc62f4051800621e415f8bf305861e740308323028221c403e8419083e00a40848c4d0b72171c02881a7029a20240d7810f10990b0e00188790832107419c406180c2000a129c0d7107d07ce27c85aa83a315dc2d541c188361ef4223844b0eb505060a0800319561fca0c0c18f151105a623f841908f2106c22b8bc70a01050600187791851045620c841b09ee2a5a030c419083a0b0a026c597080d012e4448b3d10ed007e5ef804a8007217c00f83b30005005e20285a680071f3443080030f76042408987d90fda033c04e80030f76047408d88490f32005c62385c90bce17c405e82070532094c41d8819183e2ee4402403d89e6115a00fc861003e000c3dd885f006b0394400401f90ba218c00187bb0812044c3f64017834e06bc0d68805166e20a2001c003003e20ec0bb81731052310c4024003802e217400f883b01aa000c3e68097016a177c01a85f300fe30d441488190c1205fa01ac097003e20ec06a85d90bbe178c2df87fd017a081c1058bf51031000e00b885d003e20ec06a8035009a177c03085b90bde04544028cb1016a1f6404a8003028205a43cc81af007905a620f841d0a11045608a87ab188620a420c8a9103a2206208ac04d0bbe007c41d8cb10f6a1f62030c06b00e601e43d58c490f31013600b885d0be6013403f8c3510522dac40c404d802e217401a801f107603542df403585be216c42f4017803e20ec01a87ed106e005c3ec8099003e20ec06a80b50bbe17cc62188050836107c43384f9183607ac5638818806b303c0268805002e1f6404c801f1076035405a85df0b9620a401a87990356008a01ac829003e20ec08a8034809b005c3ec8099003e20ec06a80b50bbe172c20c841f1886054441481a700461e640e08035852e2122011c03100ee012a00bc01700c21fb200bc01f1076035400b806f0f561ed412587cc802f007c41d80d50836107c14c829d10ce212441484f90372042c60d88050f32206409a81eb034e005c1de401f803e00d43f6802310c220a40878baa807b2be44244037839209ba01ac0610045007e01185e10bb6007c3cc8037020a) (q (ReplayFast.packedGroup 6 0xd240e78c4106f6050c0e8c8c510a9050e1918b9109a6042c1ad814305ce1a245f241439396242c4bb88f300f6217a051c0390232047c269803903a222d410e811d11ca0ecc0a183b5085e01fc069842f081226ec0518a44843b00e408f82d7007222d4087811904390b5e01c829589a60742027c5b9003a170c2fa82a5009e0b2a051c17909aa28e45f185c903c20a544148c471452334c3dd40878576134c04e8c330bca171c2f1832318a20e2c043834901450aee04e8c330bca171c0f08c46843b10bc3dd821d10ba033c04e80bf0bca171c4938c46843b2174067809d043a02fa135ca8d043b0dd44904157813a30ca091c30f0ea1042e1ae891e81530e6430b40a38e6622fa01ccae50072163c62a854f0836134c20c845705ce2d1a01cc4d3007215841cc85a914fe1004538831f0ae604043d5828480732dcc26985a90146312c2a1821d0072042c62a84d30b52157c2b985ab0b1e09ac2ba8839015a055c42d403989a616a4051821d01520bec6338505004a0394075845f0246133401c88b280c7253411440398752134c2d48c4b18aa157c2b985ab076209ac13685751692017401c8c0b14de20e41b986b10db6018c36540a98b1e1e2a051c4d30b5208742cb85950ae616ac2ba80a90abe09b462a8543014609ac056812300ba00e42c784d305760bec6338505004a189c22f86810d720b5c59183ab0a0e0a1216bc3730a86157c1e48a6f08761ebc1fb86cc857709b462a80a304d602b4091805d05760b5a054c5430abe037c05442d784da163c26988eb05ae22dc21f890309b90aee15d8b7706750b5e3ff88d4843b134c17b85a90abe150c1e58c55162a009407280e90d0603ac20284d1061e15cc2d5826b04da15d40568041091a048c34587fd066a0b5c5ec843105ce25c448189c4815302a410e80c88cc7198c35386f28a4f14ac29342c381a60b0a25ec5590979191e46d888c862f034c32342d1862e0b42494c547157d0c562458314924f07844dd475f89221d7a492c397165d248658285e291d7331c174839b07911a2628a8688918b2314475491f810e2c3a446c48508fe0d9a0b8c88d02e115ce2b985aa90bf2a342f285e90b8e078c0f0829d1712217a462c8c5053a2f54454490383c20a7438589e513ee10844bf48eb91762f5444e41439486050c4e447af93d6264447587af1205247650789eb05322592486c09118a10226044854e9203052421948f58922320c54242e185ca0b8451b47ed8fda1232476c5dd010923a628b852b0a52011a42ec90b11f213544824837906e217245ac8a3116a135445748e591c623cc26a88ec91bb077c0ec442f94f224d219dc4ab085e2f943fe833a87bb0f741f948cb867a046c1a0433d88f2121419e47b38a5614a43d9466f833a19ba44bc90104aa23a2424c8cb147d1e2e3c588b682e321240b8897902ea26723c5c78b112e27a245bc8b712c5190e256864291b70ebc3ec48c7861e32da445c8c71115236623c84870399235e548822a837f06d40df848c8c5718ac4eb829b13391dc623c8487039511ee23d8b7488ef11dc52b44df889611243b840cd89be033246ac2e712e1233e56883648387070c63848cb85ca0b8451948c7918e276c14789ce912f225c4cc483997ee232c41c489789aa225a465c29d052a276a3c2c44908961e12453c8a711b922460c38242801b0024006483195b6006c448407f906201fa463c293053227f2066c0cd11aa034446d4897852a0a744f0488b92a224e41468944909305c4445483180f6212203fc84900fe01dc44b400b801633723ffc4d308ae0b9c51f8409149d1e4e5ad8b990e151bee00181c50f26209441881af0ffd0b9e22584490df50b7e16f82e690cf219c0b9817b1309003600681029183070c0db8147170122de49884d512e1229e4938939121a04d448f48a580de136c14c88c089b701f426d44df81a6137a0bbc057005505c60bc817102ee22344c0488b911a222a450c0430025224620f852e911b059c543816a911705cc0bd897a8c5718ac14c89a690fb03f4009486792fe05d44fb408381062df2402c409137d1ed63da8a4c80f301e403688ce819b035406980cd11e91ba640286e890c720d4419852e90c3244445187071365217e45380511149217649a89a90532267a42ac8bf17aa228a424c84900ea01f44504849912201e4496483b90762154424485b86ea0dcc372485580f201cc4454849912e01b445b483b80ea01f4037888c9073265414989aa89bf035c06788d689bb270c20489b888c7137c23184dc906f076c590829b052e250a414c9ed053a25a2411c0d310451ef60d587bc9047033447b4647819e2362316c4a50c8d175e2cb85a6868311e42428340869f0d3c31685d70f31206e49f8933052e252a40cc1bb19a905ae40c881b02f205ac4c6481b9032261c0b7899c903305b40bd8177131120160b7817b12491ba6494816d128114361cb8ae0898b158c5d2421d875a087224ec8bf069e26d2235c46b0dd1065624e81950aaa0c1c262850d08ea1a5c2b6450d8a1a2ffa26dc06f118d08fe2ac83750606136c3348ac5154608fa3fec1b70fdb04e40a547e382f603545f147d9890a11fc1b24001800216ba2e7c5f50b9d1f362c1834907f6101c465440d8c8a10320c1c183005506be0d787bd88421c2a3ddc911122e) (ReplayFast.packedGroup 6 0xfca0b5c62710fe00f41ee8c371856176c3f9403790fe1e143c5807105ba047c08c80770c4e043c2bb84870a5610642eb825b0eca0fcc19180370eda2a440b585b90b8e265c3c3476d890e11e40e4876c8f1715dc23f847909fe16aa3c3c79718be1f5a3c2c87f0aee00f43bbc7650be11db6243852b0bae2dfa3b2c47f0bae1c5c2d34747983e1fba14dc47908fe13fc24381cb00060acc20c86fb0f260a6c3a3418b83161474294852b0a46145c32c8bb5008d1b7e27d85128c8b1a9c2d844598dbe106420f8b0b0836069c02987b301ba2cb460d864482d3009c0b484588ea31fa44258409109d1d1e1a080030566106420d8ba10842214426f87728e531ca436246458fd204c4322472984fa21620d7c1af109d17ae0e386de83571d1c1a08003056620944018795174206aa0d7c003083222143d081af101916fe1a083f28843000c401842110a105fe0bf817b02de20520bfc84302da207a068c7d30fd61f9c14687e8810b2d84621801501a218243d9817f00a617ac32885bf0fd21ee43ea85df01091c8e08687b28e272d843284711983e046c384c8d90dc3000c20c885311121e8c0d788108dbf194442941ad8df6194434441a9835206b43c8441d883e10741f98c1102411b6e00182b30a3a14a429184190a2e20c231ac0d301ae1eda2d8c48708f2072400182b3083216c22edc63502621efc3ed8809013202d42ed85b902e620fa36bc83f053a20aa365c7e116b62e9c38546b18df61a2414d85ca83db062c27c81ec8b97236400184190b951a9e00182b30a3a14a429184190a2e061c4184689800610643ca88030f7a2142341c10d08321bec14d884c8d031fdc14d88468cdf04c42e887a705361ea203bc1310fca01dc3c743dd87ba04341a045f180060acc24284790be117462d785d100021f1a32fcad507e510ee20f843a806f121c23c8c1f006d0b7616e80028ca32ecc38843bd90220ef4410464590060ef440b425384a61fca31ac00305c621c2313cc4d0fe5185e440887308121fd22f8c577009d17863cd8875100e06bc42545cb8fc21fa43c781af0ff106ee0dd8bee8b87128c5f8437b85ae0dea2d8cbe916961c2a068c5b10fce03443e445b1819e035c3e5459584fa09d43b2435d89960d74643850087bf15841ef44ef975a165c5d840a98152101a22ac45504510d5e2b18a6709de123210ec3570439001e0048007034210f22bfc33718450b7616e88688aeb2c4420345738992132c203454f8a9608aa2a3c35f088110ae0e2842b039514962b785e0871f152c031413597d62b241c781348a270704328434f937626d445f89b3069e2442198c33119a1141e2a585f08a0b30ac0e144ed8a2a14641e142c3858624ec06a80d711bd139615c834689bb1c4c1fc8708899f16ec267414182820d0226ac1df19e1133e0cf84b108ee11ec24644c186de1ca2255c4b30b95054e0a9818909561fb2256c76d06de1dda206ca21081912a639780050e4510ce2548531054e10ca252c22f045230e453d418d953a063467244838f0a1e1a237c19904ea2372235c4431781119e0a48c7488bf29d413a84730cbd116e155804488ab32fc117445384d22eb21c4c81b0712275414e89a4862f0c5c41188de889b2db46584139827200621a0c00305660d0221fc187044910ee0c3814a886b098435a443190b62e12217c58b048510063da896e8757097c62243a988aa114c0154023923226fc45888ef142a27c46588ba3004502460488a768733128c2bf4393926e265c4a9829d13590e2614d829913350dee23e848309fd0de640c81bb0012326a18cca0113520a3c4d842958ac20c64337829480bb022c0df805c86b712b448043439826178212ac8df04aa23da19dc88f113610d444a433585e20bac15843338dbe0ad436c4311852e24ba170c96b148e102451d42df87120e1c01542d7804e2f6a10ec4e504390aee37180050dad0a562538ad284d71024518414580060acc408882117d205120d5c1ab0e0905a623f847902d213ea11ac3f9072e11aa10ec4ed0919029e006800b014e22820f1c2fb05ee13fa0e8c2df1091050e00182e505ba21b209ac2350e39042e183839714b102ae0f28afa8147113413b83f908a211bc35083d10b62119a043c4a50dc101fe13a820e80f72884322404b80960d0a030c45918aa2b9c1e540398072134c1a985210795012e1888634807300e414a804a809f2a841f9404b807201fc051804b05ee134c1bd8119009e043c3ef87a30ff6021c3e8404f80fe028c02580390232134c17b8003195611fc24283b3076a04740558323106622243fd87c510de01ec03082e101a6013a051c039021e134c01c807f0836306417d845b030610645aa8513023a047c422882110221f7c3e28b4b026901fe01c81190072043c16b8039023e028c17d8c4118ce032c07580df02160aec1ba814304d601fc15d837903c2078c14e8b131151042e26980a305f6319c012845f0a8e037c2828c55162a31445ec84cf09560744085821c83a3134c58a8c5518a2028c1918c67069203ac0e8426b91f2244445188e304d626ea18fc2a505ba0b2a15dc8af120a25a44dd82bb122d08761e485250081073e3318974828725a44708943113a243c26085c90bba32c2051c0a305ae00e426982f718aa0e4c19983230796037c07580cb162a))))) (q (q (q (ReplayFast.packedGroup 6 0x11a01ec04f006e005c00a851d0a5214ac28b81150682041c1f483f2806f005c20c841b006e00f42dd811700aa2ea437d868903521c2c1f8870d07ca1c1202ac16b002d00f601b8487083211e402781cb007a2ea437d87130d1100f601b848708f2013c0e58419083e288c02a803d0e2606aa02ac0370a56121c23c804f0396107c20c8a23002e005428e85290a2e041c1f48060809f045c00b40378232005e23c8517002e013c01b85bb0afa2d8400a80710d6a1aa412f8750808f0d042104037802a005c023804f006e07cc1a0841c806f00dc09a404f890a00542948715002e06e402780370836107c60d805500e217c202ac0030ff622244108145026218d417285ef184d013e0278017008e1474295810f03160a6a027c0170372011c00181a700aa07b402780710a262d643fd8889026218d417283bc809f16ec24280150a521c5400182b308f2013a02ac017002a147429480dd13f5011e00b80150a3a14a429584790a2e047c08683e9008e015403b84f9066e15f41f94077802e0054023808b10f62de40f44055806e2b8c0e0885115fe1fe2023c52b0a2e14a400a851d021a0fa400b8419083e2c2c08f84870b76194c1f9403797a6045443d4017890e106423c8073002e00dc0e58ba90d6100de00b87ef002e005428e8529090e14ac28b810d07d200dc0428ba8806f005c0398037047a14a400a851d002e27ec10a825a802f005c20f80770832054200bc0170aee169c03b808d023e043c24280150a521c5423f80730b56000c15984190f2609bc602841b083e05940c8847908fe13fc00a851d0a5214ac29184190a2e0fcc02a82df15e6011c06f86d680ef023408f8485002a14a438a847900e6005c2bb85ab00060acc28e84870a46106428b81a7039220c40b8807707e62de4191808704a605040a18b130f39023608f847900e6005400b8577090e1a9c0e485a708fe09bc602823c810b16ec32f40738296005c01e8015090a14a438a85f0802f005423f8479002e01cc04284fd07ba2ea43b8808d066e314443f40858a2e1474294852b1792218c4298297108901ce039811f0c8a3072039c015002e12142948b0d03121c5408f8061890e11e40e4847f0a3a166c4438b4b09b9005e443887708121fea00ac01500c2005c08c811700e2310c46c81150dc1005e039801500c201c400b811d166901c627c81f30b760fc45744017802a310c0308115002e1c24039801508f2145c00b857d00c204540388143021a02141d9887e802f043c08f801501a2005c43f40d18a3a11fc068859d0e51034600a851303ca043c2958b3900c221fc1428c210c3101ce00a8061022a01cc0b481f30e2203420b4c4790a2e074a068c01500c201cc08a81f301a204d6621870881a3005403081f3035a189c0398b61022a01c40a1810d08b101ce0308015023a047c087851d0a46037465688e880c3018408c8117002a310c46c875880c300540b4806105ba11e428b857d16c201cc06c860901a2165c1434073802a05a42dd8b3700c20b7420d841908f2145c2be8c4f07de0fc45b0800305662fec20f80d10b2e306c0398121080e324c14387d907761822039c17f0d8a14ac0688271083604342e6817300e60ebc1d986470a9e14dc2548135107901ce129883f0f7e21343ed87ad0532113403987f085bb05a400a85bb19b105ce3fc8843101e1f0c3ee81310c6a05cc226416985ba01845b0801503da05a42eb80d08843000c159841911b219442108ba10e750f7644480030566106420d8be90ea90b7600a806116c207b40b485d70a3a14ac14dc23d01ba2dac117416988fe106423c841b083e13ec4298889090621fc13083af18362fb43974061802a11fc23c829b0b7615dc0b4887f18ce13ec030429b802a07b43bb847f08f21b7a0f6c41908362f4c627887e83a716ec0f6857c835b024c17b8af4802f147429183b316f22ed44744015802a005c08d811d022606b43f785bb03a506b600a811d0226052e61b87ee802f005400182b308fe12142438479083e005c08d8109039606b401a8c41119600a417d81e307e6052c3c485a50b6106b600a801716c206b20e9c419183e1ac20d6c48708f2046c0e58651109900de2438479038e000c15984190d95005e08e8015802a2dcc00a80170b1e1fba00bc017002a15dc2c78c1c802f005428e85290a56148c28b8017020e045c1d98c5d008d005e00a80370766005c5d4877100a61c8a00bc01505ba11e423f81d309fe078c14d803716c2121c20c81c7035a005c2bf42dd8b560a6e01b87ef006e2d8400a829b08761dc4029810d07661eca14dc479090e17aa0e9c037002a106420d82fb18a61fba01bc015006e074c01b80150536047c087876c8537047c2d881d396f21b6a01bcbdd002b121c20c8479083e00dc00a81170396039c0a8816b0df61a2414b883e82d7106420d8c730ef2117200ac0370fde05ac01b8c3703a601c42dd843b07e2106411e8bbd18720e346478349002a0434358401585ba189c00a87f304b71fdc3408826802b081c10a8213002a30f42e8866f0f49074e01b816b0b7621fc61b83f108f211fc27f843b0836107c14d8c2d0b9a32fc42b87ad03aa074c409416b806e1fbc0b58037090e11e412d810d039610ec34185ca84b705ac01b887f024211fc23c85d70b4e16ac27f83370e2e) (ReplayFast.packedGroup 6 0x81c119823b133d04662e385c1023105c60968836823301d410a40d5817623e2064c2f705e60bb41a7406b8176238a019c033039e2442019c0db010600cc5be8a41137603240a188e318e619644cf80d500d622fc5e185d50bba30fa064c8bf06a212741dd89c88067020c45f81711362036c52a80c902662904488809500d626ec01989c907662702019c03306a22f0c4e385d30232170412389a882e326c40b889a90232271a0b8c28d133e08640b841cf820e271a0b8c1d51315050e08989c681a7043448840d182ea05bc4be898b04262c9a04fc0d7019e034c4cf88f911c6027c5db4097913e22f44c9837d131d01e6491856315a205c4268828a80e70814004819f04ce248c07c84b3043e025c0a181a315ae324c32981371586016c19181a7047e034463c8c0102560cb41978073009a0ecc128807880e70814004819f04ce248c07c84b3043e025c02d8ac3028608fc0d18ad701a23004095832f065a0bfc1388c9301de194c09b801100e6073c33186bb07aa18fc22786c4839f31e43088b090e5a04ee4f8840913cd01ce56b8c0100b6099c09583f101f231e40a18323034e01e4600883b0b4e31e40d386110192009c065835309ea01ca03cc8e1113a2584495896912860b8c0b680d500f101ce374895919ca007458982d90bea224c19d8073112903461338205043e050c004819f124603e42598097047e2b5c02d80d1065a04ac528822315d903461338205043e050c0cf84b3047e194c0a48ad700b60344095804b004e1a72068c0d104ce0814491819f0ca604dc561821f028605241f8810704a604ec0a1825b080e073a12dc6110e5a250a09dcad704ce04ea129c267040a248c083821f07e22b0c12d814304a503461338ac3040a087c0a18009033e248c07c84b3012e08fc02d812d02560cb4068826904a7163c2008253080d09a602d812d04ce04ac1f8825b8b4e094e308823c81a304b402d8267040a2b5c0cf821f1586050c11f812b07e2194c09b814901a204ee2d386110d8604ec27a8ce504a62a2c35e42538d9e0a04368413b8d761b043af86b881a3099c102821f0286067c11f812d00b604ac3298137029204ec068425193e60a6450b40d187e214cc2a785630e1e2abc068872d13e508fe133892315ae067c329814900b603e408480b9184a330c013833f182e088e27c8a4a80f301e4589421f8902099c102892315ae067c329814900220614561805b043e2d3c1a3810717fa0b04663823f192a088a11fc4c903e1088e20381f109ce100210fcad704ce067c3298185012613a40f84205843e03e610280f91671087e02d8267033e2f4418a8aa70ca62b5c0c284b30446298459c81fd0f1a087a111c05b04ce067c5e88315154e194c56b81850966088a11cc53f0e4d088e07c80fd043e004c27484e4843f0c541a981f10172023c6038121057221f210ec4d70b85086e29e83fc8377138c0b8408b811606ea10ac3ab0cf1082e3b582f905d60faa0f9c36104720a820f6c563033e02341288675164e116c22041e99672198453040a9993e0fb405441d38b5215ba0e5c3f9081907261308b2907a1070e256837506e61da20bbc0ab094e067c1338cb5039606240bb41ad893606b20e0c19f04ce2ce40868a48837f129c05141b984c61aa20d7c0470e1d06b622f868e8357001435941a98db20014364418d8a6215242164183845603b40c1400380060f7a003c003000d062e001821c82ff000c1ab41538006054a02ec00300b905e6001829482e7000c1114171800606fa053c003014d05ae00181c282d3000c4604165800613c20b1c003043505460018a6e80d3000c03440ad800602b20a5c00304e50516001843c8287000c55840438006010a0a0c003191904d600184a08263000c1dc412f8006087a08ac003172904460018bae8083000c02040e980062a4a068c0030761028e0018a80812f000c4b3408d80061232042c0030a5d01de163846a80e70a9416540718006132c23e848b06ba0d92036c4b5086d0186010818c80ab09a4277401f80da007a027c2610145011e2538526807700ec198403d892608fa01bc1a30989005e03e88a4802b04b43154003806e00543268003007a03a423f847907961a740f14003802a2f74441803d00060acc2428479008e04441a2879f121a005c1928872808f0054441803d01d2000c159847f090a10643e08c5516f20f2c63682f710d60cf443980170eae0dd41bb836f009e1df43bd80d50a1a2b6420286c4807b00543fa8131006e000c62a8b79171e00f40158c6d05ee21ac4398617054a0ecc3e780cf008e013e001801511060b941b783250f321e7c30f85af02f205d4097882f0cda202a023c01511061fd409886db00060b9400a82b3164a202c15b8175168900f60018015171e220c172841b083e032c07280eb01be1f0442087cf012e05ec59982070416058c40e4037802a21e200bc41b0832137c3b984470ee9005620c84790836145c00a8017006e046c08e8113007a16ec2be8b37189e172c03885bb035e000c20c84090bc100f600b8037007a00d40f9887e807b005c08d803c806f005c089801700e600dc08e8747090e11e40e584190d6100f629585170a52005428e801702120fa42df40378236005e00b8037007a16ec3ac403d806e005c027803d02322d84621813503e6)) (q (ReplayFast.packedGroup 6 0x3ec00183c505aa2bc2011cc570d82022c27a84f30b46009413684b100460dc41ff83ef037a145428c851b0a6225cc144822715222a5411681c705620f9c0ce8c1080470364360808b09ea13cc2d1826d0962157404a80a70162020c06d813300ae11ec011840707762c02011c3670cc6008a058c55d0962022c06c8095014e1b0427a84f30b460094136812502420fc42b8805700a602c44a3809706220a7406940b789620bd4606835b07221ff402840b1880e03141db83a902a225cc1684097827624ea04ac6c109ea009413681fd0382284c4de829713dd022e01286c104da12c40d385650aba0e645cb8acb0ade1c0c1f7851b021e0254013802905b630e417d82f905de04cc28089f3142e1004034865701b20b0c05882450cca181c33a84070442022c1a480970c1a099204bc83b0b7a05b404b40b184da0e6406c855d096200a42808069021e009c0998a17187227cc1f78acb0ade1c0c0d380a70242325c0588289051a28ba058c91b0586285c4f9855311e2088465885df053208dc45d88a7029a258204ac10f04da0e641f7856f016e039c2c7818f0302314c33b80bd1932100404a86650c0e084c0644095816e039c2c7826d0ade063c087818118a619dc05e8c99080215742588b970a320e641f78acb040e02c4090800d0016010c0098095120e0c5c46988f08163314c02981b5021a0de409e80c3016215d453e8928817b043c1368b970a3212c4565856f0e060e642ae83e30a4a0e3408680b1017a08b40e382d315e102f609c811f02d502de08780bd016d043e136802103ce015c29240bd84da2e5c28d851507320fbc2b784b10cca19d40f481c102ee2a440c48107193208ac22e80df0192100205bc4b10aba02dc046826d172e14641cc83ef0ade2b2c05e811f0156043c08d810d0185047e1f181c706aa2a440c48c9d08b9030e0f280ab06f2117409e8ba5018602c205ec26d0732110c1368acb07de15bc05e86bd023e1ada087c51b0a2a07340a488d6816f09b45cb851b0a3214541cc83ef09622b2c2b78703088615740c9848b033e06840ce810f193206ec0558149045608a454a828909120ac410e801307ea02dc10080ef04e215bc05e8397170e18ec320861d0c46182c1d183330d26093a05ec56f017a1b9c1eb86f48293036c05389dc821f09b45cb81390732057c0e240258292160c360826d0516059c0b783f100b62bbc238810f00e6145428c827b02e206f41898b5f070e13e417480fb095600943634171880e198c518416f82ce05242c1828b0d8209b4258855d02de0dc40cf870f03d206bc0d18c7f0a3603f408684cf039a079c27a84e703ca05fc6688ada82df05242c1827b051605bc11e872d13bd05be1f781490b0609ec366814908ca06a20b3c1490b060a2c2a2823d04f61cb44f141498d8205244d1837105750526360826d096208e42d18553099232942e1867b043a2b2c28d81490509057e08b8836829301540df8675038203f40f2814f00222b3c190414581f2067c24c8143829201420a0c7530e960ca43a0411f87ca0da42c8411d823a11943758736823b1d0c2368738823314dc5c68bbb0aa1043e1f8861a818309444b7406787c2019a025c0c117962bbc02d83f10962148402540c180b60fc41368ad50686030427040ff81b6290207bc4c9037d035606f861881a720144db406d944a09ac4aa404181a61b54268855f09a6101406a86d1089214e415f84390d0a1aac32e8633096201b418e82c70d92048c34583830081035656781d700b1034e26985650ec101ee03d840a81a309f423240c9959a101a05fc3070a220fdc0e440a1824e028409540bd8dde1b9449286f0813f07ac38c803281330a7c2db8a5e80bf077c130849104ea15a40cc84bb0ab61a5c34785fd0c6629d40ec840f08e6017c1b68ce280c301840f8408180b6231a03ac01f08dd01c62538561000e05e2037c3ed0c3501ae2ae83f10c5a05041c0824b05d201c2033c1bd06260bc402d80c1182e03fc255406585260a444a5869d134901462ae84a3028900761528175003a17d4307864f06de0b22019c06511c6014449a803301a9019602881431269014604089bb0812271c4e480991382318c4e5806711f20194488810911c601bc03588a300ea027c1d78a8d136a17a402880d1063102664e3812d106e0194087891081032704096806f10ca20da037c0650a122442035c9c701a6019607789c1013e01ac03780eb00ce23e404e83cb153630ec17b89b3136a032405f89bb054a01942f483490c420b22037c06b138e047c0b8406b938201ac07280d911f201bc4cf83cb13820b6c17b82fb13761bdc4e5406f938201ac06c88f9013a228c4e3809f023a02044d4802905b60bdc17d81191376272c05e8c6502ea05bc103897d02be262a035c06b01de270404f88e30132019c47c806f01020b6c17b89bb10c231942e485e702ce02f2040cb3b138101be471809900d6228c01889c700de03bc4e0812d106a267c0e781210102218462f89bb064623b42ea85ed01ee0f341cf83f318aa2f0c2bc8c51071a22fc2658040839f01bc07789c105ee0bec17689bb139626d443087e30b91019e4e080df07960ecc17b806680d7270403588f901be2a6a035c9c105e63104035408191da1722037c07500de228c04088be823304642f2416782ce) (ReplayFast.packedGroup 6 0x2c8c0b1812f0d5e005c0db81910019005e2ae808d00a225742f94011802206740ff8467011a071c548832102d2090c113400f84da12c4524819d001d00360e281c7045a015c029819d15e200ac5918334801300043608025000e000c07f826d03ca13e406a80dd0181000e06280c7096215742c484ff09f60794034869d0156000c1d983bb076e0bf406c800907de15c420387ab119d002613684b10aba3054095805b19920172001c0c50d3a15742588069018e09b4166800305c2036406e80a100b600241b88289001a222c204893d00da0a344a4400d851200342ca827d123a0dbc379400d944e09ac4ab400984da0b84050805b13a2181c138866302822e343508ac50239000e16680c70a9609b4258855d07e20fbc2b88663000604c404283ad07360bf4578808d007601144ee4003842215c41f783f10aba000c0048097053225b2004c3b5075a0d8c0b9814104fa1f3435c4003818a251c4ea83ad00ca05cc4ff4001800e0094360826d096200045cb8acb09f6043c28a851b0012000c11482d70b1e13b41ac8656801309b45cb810f096213ec5658009159e108c1c682eb0cad0026505855d096213ec1368b970a36146428a83990ade0a240cf8675152208ac357858f02ca0f12000c007004a1b04136855d0b46005c000802900420794281838d00120a2426781e501f205a465a40098b46079428184b10052005c010838d04da079400681c7033a2aa4162800902b6008a006c17d087d00262c581c502fa0892001c5150a361292000c6c1004a001c00080090032000c5b2811b022e000410382548007015c00b85a304da12c428a851b0ae2009c00f822f0452129400e8bc5024a13b4006800314d606d41bd400d801a2a3c203402786e2181c01381be803300042d1826d00320dc430381e9037e04342c0802789da195c1af804c8033168c00f8c770031008e029854b0162115200fc5a30511006602980010b4612c42ae801f00320fd433189a10a962efc1e0819d06aa023200fc3ef1455006602980010b4612c42ae8a2d11fe101c2a58349003213fc5158069021a2324399891480330d640c583c5033a2c8a004c0250a961b0400385a3004a006400e823104da00242b883ef002e000425881a70aba008c09080ef015a181c0df84cf022a09c410b82af008a13e4034839506920514664801f07ea009c1e984eb0c761bfc38086230b09009e08c86f8803f009c00f840912b622e41be8898803f233400f88ac804f22c400f88d08047038c217401d979a024428140198b4609b40048571002e12c42ae80190512089400e8549031a31ec0ae80e9096209b400e8a91039a0684660401d950619aa00cc5a304da00242b884b103fa07a40df86750a9607f408a822b026e2af2004c26d0962160460a85150a360024114822b05122a4458c400981ce002200bc5a304da0fc402d847100e6145428d82890452039c2c58009978a04aa000c00907962004179800107e22d72000c58f0aba12c400483cb03c62de403482f316620b3c62a8c6d1002152c5b985a3040e09b4283828906e203e40fe81e9037e03f4115858d026e004433a832101720d2406680008013152c5b98b790b46081c13684b10aba032c07580e500460044004819d03fe00641c7808d045613e403481370512194c55483710cea0af4190834900020ebc00b89f50812225a000c86703a2005c000898309b628345018a1b003a281a00bc3390d79000614c80171186000447d402381ca03ac0138b7318aa2de42d1826d0962003c02d8023071a2e4402180f915a206fa021c2890a0d008e0298b2300b6152c62a8b790962157427f805d00460a24283838f05aa31ea011c37101f207a40418ad108b5003e2a5855d025604841f78571008602b45918110800f0094360826d0962157404585a309e613d40038b7916e6319c06f80e50a9603ac00c800f099e0d0c0318120803306740ff8ced038d003e029805b0a9631545bc855d1646008c00780190a360ffc04182a719820aac61785050721020e1e484070912014200cc26d09621574042822b0a62006454a8973045a0ac2011c38f002603e414440078d82022c0128023010602dc36080250116168c27984f50046020c003809500c713d42d1826d096215741f78571021a02b452481c50a920a240c48a830449001e0f4854b000e0bbc1e2852d19e9001e05b83f107de07a413684b10aba029c2038007015e152c215828905a2018a057c0b7023602ba05bc54b04da160460a80bc815f014c02b854b04da02bc16280b70b0202f628d8a190cad02de2a583ef022e101c0c180b185a22532057c057182a0ea408b80ec814f152c13684ed07820f0c2388b65055a14b41ce8af10456292454a811b0161020e27a84f30b4609b4258855d01ce30e45de81810106029c092812107e215c402980af0a960f041e180b1177e0ab454a8c53033a2b34190808c816306342a58201016e19c2057c053030209b42038201015e02c40db8433091102c62588143038d02be20382c518a60b44064815d0025029e0738c39177a0604041826d0962029c52481c7021a160460a82e10852032462940a78962157402180e718722ef40c08083033e002c0818289129a02bc053853102a1029e629854914ba08ba041c26d09620ffc1f785150a3214c409282e118a6))) (q (q (ReplayFast.packedGroup 6 0x1600286b706d2003400380098b462b3c19486b8800f003c00483290031001600286b707f211940038591003a1c82002c0270d6e003c11c8009065200641948543159e2f9c314871d07ea1d140028241002e003c33d83bf1685009e35b823906ea003c12080090209005e260872a801f003c00b876300020dc435c86a90d6a009c4af86c0804f065c12f855b09720dcc0f086d3092a19a433986050bee20b42da8b63049232f4180830506120a8c0fd81f90b8a178a007c6c50ec61ae41b88001002e0fec31c86a10c0a1aa435a800f16c61adc07780a8802f0dc400b827107de29fa012cb69135e04041ed8690804709843d84021880a00fa00fc9d50b2e273200bc27d002d007629b83970336299200dc6950d462d4a00ccacf0e91005e13a86e2802b156411a4013802623f400a80bb11cd005600a8a17143a253c00988fd0212244c04e8017075e28241fa80cf02ae17942f4811b0b8e170431088ab0062178c6238bd701ea0c8c24f83cd032e0fcc2b780b3140a1e6418f8707097a192a00bc94f0032287a009ca1701be004c4a78017143e10244008a10803310245088035142d004e50b80890032004c48988ab00620ed45048017143e0d3400d8a050f32173c630401b81b62a6a00cca511421005e1d98a16802b044c50e4013820e2872008c4d102a5003e13b819704be161a005c30b061a16b2004c5a300b1001e29e8557046a0824286400386ea07da000c00109a6000c039800700121504266800b082a305463f8c2d001e2aec548846119c9002e2588003000e002426680a304da185411e8073033e03e41b8800109a6157400583f500aa03bc07e8107021a133c0e681db041606140088b9b006e006c6688b310886005431e8b870025005626986330862118a009c1c31115004626680a30a8207b45938546801712c40018007001213342a0861501f20dc400084d304da15742d0800b099e2aec029810d164e248c494400b899a1504039819f01f201841a98057011e02e40e68121164e2b340f640098006001c1368615047a01cc0cf80f90002134c2588011001232cc0e68117021a015422980790a420d4c1c583cb00150046003826d00061854039800109a612c420a8c1518fe143c2cb8011001f14841a9876b0d3a0f2c17040098006001c1368615047a01cc0cf800109a61574004841704b2041c08684cf0a420d4c3b5868d0796002c2698c2d0ade27cc50b829905ce25da004c00301f2146c29682030012003c07e8013000609b42ae810d099e041c258857d000e000426980730c2a08f429083530ed6190c1e582a90146164c005400f8962001c00084d3000601cc529861500aa052a005c72d012d002600380030c2a09b4000801b030a31cc00740078002134c301800700060004269810d0b522ec2003c00301f20004269826d0aba133c1a980b90a42067c25881cd030a00ac04781210126076c00484b700e6001c2d48c5515221514200800b04e20fd45c686a50c662bac26f873b091e1362008cb1f001f134c22b823d0e5a0b9c00a89408013000c004874f08d20002004c0030002134c13684b103fa002409f801080130004001800f03d203bc003807306e2134c136855d0c06043426781db0011003e00181e90002134c136855d002e003c0ed84cf021a180a00bc00303fa0004269826d0962004633a8602801f000c0f480071522002e001807306e2000426985a90c06032401981070a420d4c3b583cb0801002625d80090ede1dfc5c984450f01002637684270dfd000e00084d304da000c00583ef001201642b740098012002c00083ef0e9a0fc41f783c70e71002e13685810a32000c00084d3001e019c005400f982a000435b83c70d79000e00480030002134c30183ef0ea5002600480030002134c007860307e21d02007c3cd0002002c1e684d300b21044567873680170004269826d09620fc402d8aef00963384040837f0582002c093812901c22902004c00300020c0c249800906ea003c20786690c4a0c9c15a80070ecd003e00083cd09a6016401683f5001b0dd412040098002124c0d383750976077c0cc840f007a19a433383f70c4a17ec03a8cee8007000c1f780010b06134c30140038002160c136800700060e843a640078002134c13681d2800714dc25b858309a616a431b83f9159615bc4ec873a80031b0401280010006132c264826d09ce0e641f78663080e001c06e8c0103dd001e26584c904da139c1cc83ef080e2e5c0f285190a2a132c263800707860f240b082ed15f9000e26584c7099209b423b8c910696000c2a5800716ca0ffc086840703d20a2411782250a5a27ea003c54b0992146428d854f045e27ec14483710ae5000e136847700ae324426584c9018a04cc00183ef021a198c20381e9051209b40038b79030e0e4a003c0c504860e22001c26d08ee015c0628133098e32441a584cb0992160428d88910a96089c14483710cc6101c1c44001804a1b0413684b1000e00042a580c7018a000c07f80090732160460a8ca509f2200406c85190a36003c02d805700a625cc006819d038e051c09b82430056089c175838505120dc42f9400d80260b441c68029029e0032004c6c1004a001c00080030012282c2b880c51002130c1f783f101fe031c2a5826d0962157406c800f00a604340f482890022) (ReplayFast.packedGroup 5 0xc004824d01de327c01886b7002a1ae201ac0f3000500160d38245000a000c004856b0d3616d43478a750d2a187413a81b3041e093456f80490a2203bc0968b6f0749001e26980068033134c00c4017802e1b02019c0f70d8100c603886c0805b01bc360402b83821b02014c0470d81009e2ff86c0804b1324360401d87021b02003c007159e1b0425d80030d720dcc0ef801c8043002404c401d801223d200dc26700490066133809e802f157c091813500ee021a007c00f001215aa007c68f14b61bf2004c25d04c610d400b801d0042009c38280090e721d0429b83f90a3e159c00d800f0a2203bc300873f12462ce453081fd04e21c6c00c80a517061e0c0ac873c804f008400481b916561a3c52d8017004e1bf43a9402796561a3c52d843504ba00a46048271004d00a621a819f04ba08f40148271051e0a3412b8943020e27e2014cb2b0d1e296c013c4510d89008613186a9003a10d412e819f0042095c07786b70a8600041fa801716561a3c55b869f0d75008621a825d0c221cb421a8021167207d4138801d0d6e10d412e86110d662cac34a86230c0214ec1068ca702aa110c67281590d7d00860778027072e00740104027886a0974308801d002e1ce438f832b165500861b586b6803b10d413180730d51006639a873b0e36125c10d4017886a097456186b7086a04040dc8b3903fa005c11c843503722acc12e8b69020206941ed83d915861d742cc81bf0d8210c432a401784c61aa42c18435020207a200ac261035a2caa008c56d04c6077458b400f87f213da006c00900250006000859e801300042d34007800216aa002c00104dd000e3618001800600043544003800a001c3628003000a0fc400380090a7214ec008853118262d0c2bd800d04ba0004007803903d6078436e4011800600141f88007001214e429d800d0022168c0354011801e01041b48001080a07ac26a89c2801f1c94010875a801b000c00283f1000e002429a800d0d82104435c400d8b462b0452583f50766242405d810b0d7100261f88397095e0024342867f0d0e17e43198ac50c6216cc398864905661b14006800f07a20e9c205400f87e212bc1fa800f15ba18b41b686c10d7a07842258462801f1d146018cdf0e9100361f885310d5a304c59884250af6097409f800d0e5606c43a4400d800215741878010801300242a6844308220e7c1b686c50b121b02004c6b90a9a1b142218b91159e1afc2d184390d81001e1cb850d0a6e0fe400a81cb144201ec06b862f0cfa01f432483a50a9a0b8c04d80b502f62db2001c003000b003c35d40038d6e034436286b7000a002424f8003000d)) (q (ReplayFast.packedGroup 3 0x14003800f0031001635a802d000a005435d400580060024002802f0c16101435c80bf00fd00160018009000a1aa40d58017005e182c3d8867f0c2609d418d807f0ad603c4288850b03f202fc34a803503921ae430e830300161adc2ec81f300b602d46738026802f0da41fb86b909a2104c00180090aaa0664011831b097e017c32d83cf0ad614e434b847509361adc00e8016801f003c001402d802a1b14001804f0d75005600286a90006002401a80150d8a00b435b849b04fd00b63628003001200b405486b901de0fec5394015800600242b5868f0d3229d42d9801507ea100c20586b906da0dbc0de86b6802b) (q (ReplayFast.packedGroup 2 0x2413380730036004c35b86bb003e00844e983f703b61ae4014802a801b00140fe8ce90001002e133800c8003000c354856d0d1e296c00086fd0d89000600786a9000a000c00586b90006150c003802500021c5c1fa81950d75003e35480050006312c005c27105061cb40084007800e11a400180090026) (ReplayFast.packedGroup 0 0x18009000a0004005800d0d6609e411e872d000e001400080330006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17936 : (runProg 6 (evenMask 217) (s17936,get4 s17936 0) p17936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h26 h32 h46 h48 h64 h78 h79 h87 h90 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4057 u15 15) u26 26) u79 79) u90 90)
  have u66 := (R (R (R (R Z4058 u15 15) u26 26) u79 79) u90 90)
  have u3 := (R (R (R (R Z4059 u15 15) u26 26) u79 79) u90 90)
  have u67 := (R (R (R (R Z4060 u15 15) u26 26) u79 79) u90 90)
  have u42 := (R (R (R (R (R Z4942 u15 15) u26 26) u79 79) u90 90) u106 106)
  have u60 := (R (R (R (R (R Z4949 u15 15) u26 26) u79 79) u90 90) u124 124)
  have u44 := (R u60 (R u48 (R u42 Z2254 42) 48) 60)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have good : Claims4 f s17936 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6358,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 Z1277 121),(R Z7740 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2439 107),Z3575⟩,⟨⟨(R u68 Z361 68),(R Z6690 u46 46),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u23 Z1571 23),(R u117 Z2744 117),Z3860⟩,⟨⟨(R u78 Z635 78),(R Z7279 u46 46),(R u78 Z635 78),(R u78 Z635 78)⟩,(R u53 Z1874 53),Z2909,(R (R Z5050 u15 15) u79 79)⟩,⟨⟨(R u68 Z1004 68),Z7520,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2059,Z3209,Z5831⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z6446 u64 64),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1384,Z7779,Z1384,Z1384⟩,Z2576,Z3647⟩,⟨⟨(R u65 Z418 65),Z6823,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R u32 Z1629 32) u64 64),(R u117 Z2780 117),Z3882⟩,⟨⟨(R u78 Z699 78),(R Z7407 u46 46),(R u78 Z699 78),(R u78 Z699 78)⟩,Z1919,(R u121 Z2938 121),(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R u117 Z1059 117),(R Z7647 u44 44),(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u121 Z2128 121),Z3263,Z6018⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z6518 u46 46),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z7839 u46 46) u64 64),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,Z2665,Z3741⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),Z6986,(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,(R (R Z1762 u66 66) u106 106),(R u53 Z2820 53),(R (R (R (R Z4948 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨(R (R Z885 u2 2) u26 26),Z7442,(R (R Z885 u2 2) u26 26),(R (R Z885 u2 2) u26 26)⟩,Z1973,(R u121 Z3036 121),(R (R Z5362 u26 26) u90 90)⟩,⟨⟨Z1119,(R (R Z7681 u44 44) u64 64),Z1119,Z1119⟩,(R u107 Z2237 107),Z3357,(R Z6154 u46 46)⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),(R Z6614 u46 46),(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,(R u32 Z1504 32),(R Z2718 u124 124),Z3803⟩,⟨⟨(R u68 Z583 68),(R Z7081 u64 64),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u4 Z1828 4),Z2891,(R (R Z4975 u15 15) u79 79)⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R Z7467 u64 64),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,Z2024,(R u121 (R u117 Z3148 117) 121),(R (R Z5417 u26 26) u90 90)⟩,⟨⟨(R u32 Z1197 32),Z7703,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2342,Z3418,Z6294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6382 u44 44),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1342,(R Z7753 u64 64),Z1342,Z1342⟩,(R u48 Z2463 48),Z3594⟩,⟨⟨(R u68 Z371 68),(R Z6710 u64 64),(R u68 Z371 68),(R u68 Z371 68)⟩,(R (R (R Z1603 u79 79) u87 87) u96 96),(R u117 Z2750 117),Z3864⟩,⟨⟨(R u78 Z685 78),(R (R Z7289 u46 46) u64 64),(R u78 Z685 78),(R u78 Z685 78)⟩,(R u53 Z1887 53),(R u57 Z2921 57),(R (R Z5080 u26 26) u90 90)⟩,⟨⟨(R u68 Z1012 68),Z7576,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2072,(R Z3234 u64 64),Z5864⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6462,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1390,(R Z7786 u64 64),Z1390,Z1390⟩,Z2601,Z3675⟩,⟨⟨(R u65 Z427 65),(R Z6838 u64 64),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1692 65),(R u117 Z2784 117),(R (R (R (R Z4905 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨(R u78 Z703 78),Z7421,(R u78 Z703 78),(R u78 Z703 78)⟩,(R Z1948 u46 46),(R u121 Z2942 121),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨Z1087,(R Z7651 u64 64),Z1087,Z1087⟩,(R u107 Z2216 107),(R (R (R Z3315 u96 96) u112 112) u124 124),Z6062⟩⟩,⟨⟨⟨Z228,Z6538,Z228,Z228⟩,⟨Z1469,(R (R Z7844 u44 44) u46 46),Z1469,Z1469⟩,(R u60 Z2671 60),Z3760⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z7004 u44 44),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,(R (R Z1787 u3 3) u43 43),(R u117 Z2834 117),(R (R Z4954 u15 15) u79 79)⟩,⟨⟨Z897,(R Z7449 u46 46),Z897,Z897⟩,Z1977,(R u121 Z3040 121),(R (R Z5369 u26 26) u90 90)⟩,⟨⟨Z1125,(R Z7686 u64 64),Z1125,Z1125⟩,(R u107 Z2241 107),Z3375,Z6174⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u87 87),(R Z6634 u44 44),(R (R (R Z332 u67 67) u79 79) u87 87),(R (R (R Z332 u67 67) u79 79) u87 87)⟩,Z1535,(R u53 Z2725 53),Z3827⟩,⟨⟨(R u68 Z590 68),(R Z7159 u46 46),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u68 Z1848 68),Z2895,(R (R Z4996 u15 15) u79 79)⟩,⟨⟨(R u4 Z973 4),(R Z7478 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2028,(R (R Z3180 u58 58) u64 64),Z5655⟩,⟨⟨(R (R Z1229 u87 87) u96 96),(R Z7719 u46 46),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2347,Z3427,Z6310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6398 u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1370,(R Z7758 u64 64),Z1370,Z1370⟩,(R u57 (R u53 Z2512 53) 57),Z3614⟩,⟨⟨(R u68 Z378 68),Z6781,(R u68 Z378 68),(R u68 Z378 68)⟩,(R u32 Z1611 32),(R u53 Z2755 53),Z3874⟩,⟨⟨(R u78 Z689 78),(R Z7342 u64 64),(R u78 Z689 78),(R u78 Z689 78)⟩,(R u117 Z1903 117),(R u57 Z2928 57),(R (R Z5086 u26 26) u90 90)⟩,⟨⟨Z1018,Z7620,Z1018,Z1018⟩,(R Z2081 u112 112),Z3244,Z5974⟩⟩,⟨⟨⟨(R u1 Z180 1),Z6486,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1394,(R Z7791 u46 46),Z1394,Z1394⟩,Z2610,Z3708⟩,⟨⟨Z436,(R Z6875 u44 44),Z436,Z436⟩,Z1706,(R u117 Z2788 117),(R (R Z4910 u15 15) u79 79)⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z7430 u46 46),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,Z1957,(R u121 Z2977 121),(R (R Z5336 u26 26) u90 90)⟩,⟨⟨Z1098,(R Z7659 u64 64),Z1098,Z1098⟩,(R u107 Z2221 107),Z3331,Z6110⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z6562,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1485,(R Z7852 u64 64),Z1485,Z1485⟩,Z2699,Z3776⟩,⟨⟨(R u4 Z554 4),(R Z7028 u44 44),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u107 Z1802 107),(R u117 Z2846 117),(R (R Z4961 u15 15) u79 79)⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z7455,(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,Z1986,(R (R u60 (R (R Z3075 u44 44) u58 58) 60) u64 64),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R u23 Z1135 23),(R Z7692 u44 44),(R u23 Z1135 23),(R u23 Z1135 23)⟩,(R Z2316 u46 46),Z3382,(R Z6230 u64 64)⟩⟩,⟨⟨⟨(R u4 Z340 4),(R Z6654 u44 44),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1553,(R u53 Z2731 53),Z3831⟩,⟨⟨Z618,(R (R Z7166 u44 44) u64 64),Z618,Z618⟩,(R u68 Z1857 68),Z2901,(R (R Z5006 u15 15) u79 79)⟩,⟨⟨(R u4 Z982 4),(R Z7484 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2033,Z3196,Z5693⟩,⟨⟨(R (R Z1233 u87 87) u96 96),(R Z7724 u44 44),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R u78 Z2394 78),Z3491,Z6326⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),Z6418,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1375,(R Z7763 u46 46),Z1375,Z1375⟩,(R u121 (R u117 Z2538 117) 121),Z3620⟩,⟨⟨(R u1 Z392 1),(R Z6788 u44 44),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 Z1618 32),(R u53 Z2759 53),Z3878⟩,⟨⟨(R u78 Z694 78),(R Z7389 u44 44),(R u78 Z694 78),(R u78 Z694 78)⟩,(R u117 Z1911 117),(R u121 Z2933 121),Z5189⟩,⟨⟨(R u53 (R u23 Z1038 23) 53),(R Z7639 u46 46),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,(R u121 (R u107 Z2121 107) 121),Z3257,Z5998⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6498,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z7822 u64 64),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,Z2635,Z3735⟩,⟨⟨(R (R (R Z490 u66 66) u90 90) u106 106),(R Z6941 u44 44),(R (R (R Z490 u66 66) u90 90) u106 106),(R (R (R Z490 u66 66) u90 90) u106 106)⟩,Z1744,(R u53 Z2809 53),(R (R (R (R Z4941 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨(R u65 Z843 65),Z7438,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1968,(R u60 (R u57 Z3001 57) 60),(R (R Z5355 u26 26) u90 90)⟩,⟨⟨Z1113,(R Z7674 u46 46),Z1113,Z1113⟩,(R u107 Z2230 107),Z3351,Z6130⟩⟩,⟨⟨⟨(R u78 Z269 78),(R Z6598 u64 64),(R u78 Z269 78),(R u78 Z269 78)⟩,Z1498,(R Z2714 u124 124),Z3784⟩,⟨⟨(R u68 Z574 68),(R Z7048 u44 44),(R u68 Z574 68),(R u68 Z574 68)⟩,(R Z1814 u67 67),(R Z2881 u64 64),(R (R Z4967 u15 15) u79 79)⟩,⟨⟨(R u23 Z935 23),Z7462,(R u23 Z935 23),(R u23 Z935 23)⟩,Z2008,(R u57 (R u53 Z3122 53) 57),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨(R u23 Z1153 23),(R Z7696 u64 64),(R u23 Z1153 23),(R u23 Z1153 23)⟩,Z2322,Z3412,Z6262⟩⟩,⟨⟨⟨(R u4 Z347 4),(R (R Z6674 u44 44) u46 46),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u32 (R u23 Z1558 23) 32),(R u117 Z2738 117),Z3837⟩,⟨⟨(R u78 Z631 78),(R Z7237 u64 64),(R u78 Z631 78),(R u78 Z631 78)⟩,(R u68 Z1863 68),Z2905,(R (R Z5035 u15 15) u79 79)⟩,⟨⟨(R u4 Z989 4),Z7501,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u48 Z2047 48),Z3204,Z5730⟩,⟨⟨(R u57 Z1253 57),(R (R Z7729 u46 46) u64 64),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u48 Z2404 48),Z3531,Z6342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6362,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1279 121),(R Z7744 u46 46),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2441,Z3589⟩,⟨⟨(R u68 Z365 68),(R Z6694 u46 46),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1592,(R u117 Z2745 117),Z3861⟩,⟨⟨(R Z651 u79 79),Z7280,(R Z651 u79 79),(R Z651 u79 79)⟩,(R u53 Z1879 53),Z2910,(R (R Z5074 u26 26) u90 90)⟩,⟨⟨(R u68 Z1006 68),(R Z7527 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2060,Z3211,Z5833⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6450,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1386,(R Z7782 u44 44),Z1386,Z1386⟩,(R Z2581 u58 58),Z3651⟩,⟨⟨(R u65 Z421 65),(R Z6828 u64 64),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R u32 Z1630 32) u64 64),(R u117 Z2781 117),Z3883⟩,⟨⟨(R u78 Z700 78),(R Z7410 u64 64),(R u78 Z700 78),(R u78 Z700 78)⟩,Z1924,(R u121 Z2939 121),(R (R Z5322 u26 26) u90 90)⟩,⟨⟨(R u117 Z1067 117),(R Z7648 u46 46),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),Z3292,(R Z6026 u64 64)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6526,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z7841 u64 64),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,Z2666,Z3756⟩,⟨⟨Z522,(R Z6988 u46 46),Z522,Z522⟩,(R (R Z1763 u66 66) u106 106),(R u53 (R u23 Z2821 23) 53),(R (R (R (R Z4950 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨(R Z887 u2 2),(R Z7443 u64 64),(R Z887 u2 2),(R Z887 u2 2)⟩,Z1974,(R u121 (R u107 Z3037 107) 121),(R (R Z5365 u26 26) u90 90)⟩,⟨⟨Z1121,(R Z7682 u46 46),Z1121,Z1121⟩,(R u107 Z2238 107),Z3359,Z6162⟩⟩,⟨⟨⟨(R (R (R Z328 u67 67) u79 79) u87 87),Z6618,(R (R (R Z328 u67 67) u79 79) u87 87),(R (R (R Z328 u67 67) u79 79) u87 87)⟩,(R u32 Z1515 32),(R u53 Z2721 53),Z3806⟩,⟨⟨(R u68 Z586 68),(R Z7117 u64 64),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u4 Z1831 4),Z2892,(R (R Z4978 u15 15) u79 79)⟩,⟨⟨(R Z967 u67 67),(R Z7475 u46 46),(R Z967 u67 67),(R Z967 u67 67)⟩,Z2025,(R u121 (R u117 Z3149 117) 121),Z5482⟩,⟨⟨(R u32 Z1200 32),(R Z7704 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2344,Z3422,Z6298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6386 u46 46),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1349,(R Z7754 u44 44),Z1349,Z1349⟩,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z3596⟩,⟨⟨(R u68 Z372 68),Z6716,(R u68 Z372 68),(R u68 Z372 68)⟩,(R (R (R Z1604 u79 79) u87 87) u96 96),(R u117 Z2751 117),Z3866⟩,⟨⟨(R u78 Z686 78),(R Z7292 u64 64),(R u78 Z686 78),(R u78 Z686 78)⟩,(R u53 Z1888 53),(R u57 Z2922 57),(R (R Z5082 u26 26) u90 90)⟩,⟨⟨(R u68 Z1013 68),(R Z7577 u64 64),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2077 u112 112),(R Z3235 u64 64),Z5958⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z6474 u44 44),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1391,(R (R Z7787 u44 44) u46 46),Z1391,Z1391⟩,Z2602,Z3677⟩,⟨⟨(R u65 Z428 65),(R Z6847 u64 64),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1698 65),(R u117 Z2785 117),(R (R Z4906 u15 15) u79 79)⟩,⟨⟨(R u78 Z704 78),(R Z7422 u64 64),(R u78 Z704 78),(R u78 Z704 78)⟩,(R Z1949 u46 46),(R u121 Z2943 121),(R (R Z5329 u26 26) u90 90)⟩,⟨⟨Z1088,Z7654,Z1088,Z1088⟩,(R u107 Z2217 107),(R (R (R Z3316 u96 96) u112 112) u124 124),Z6070⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z6546,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1470,(R (R (R Z7845 u44 44) u46 46) u64 64),Z1470,Z1470⟩,(R u60 Z2677 60),Z3761⟩,⟨⟨Z546,Z7006,Z546,Z546⟩,(R (R Z1789 u3 3) u43 43),(R u117 Z2835 117),(R (R Z4955 u15 15) u79 79)⟩,⟨⟨(R (R Z911 u66 66) u90 90),Z7450,(R (R Z911 u66 66) u90 90),(R (R Z911 u66 66) u90 90)⟩,Z1981,(R u121 (R u107 Z3041 107) 121),(R (R Z5372 u26 26) u90 90)⟩,⟨⟨Z1126,(R Z7687 u64 64),Z1126,Z1126⟩,(R (R (R Z2294 u106 106) u112 112) u124 124),Z3376,Z6190⟩⟩,⟨⟨⟨Z334,(R Z6638 u46 46),Z334,Z334⟩,(R u78 Z1536 78),(R u53 Z2726 53),Z3828⟩,⟨⟨(R u68 Z592 68),Z7160,(R u68 Z592 68),(R u68 Z592 68)⟩,(R u68 Z1851 68),Z2897,(R (R Z4998 u15 15) u79 79)⟩,⟨⟨(R u4 Z976 4),(R (R Z7479 u44 44) u46 46),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2029,(R (R (R Z3181 u46 46) u58 58) u64 64),Z5658⟩,⟨⟨(R (R Z1230 u87 87) u96 96),Z7720,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,Z2382,Z3443,Z6314⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6402,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1372,(R (R Z7759 u44 44) u46 46),Z1372,Z1372⟩,(R u57 (R u53 Z2518 53) 57),Z3615⟩,⟨⟨(R u68 Z379 68),Z6785,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u32 Z1612 32),(R u53 Z2756 53),Z3875⟩,⟨⟨(R u78 Z691 78),(R Z7361 u64 64),(R u78 Z691 78),(R u78 Z691 78)⟩,(R u117 Z1905 117),(R (R u57 Z2929 57) u58 58),(R (R Z5087 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z7622 u64 64),Z1023,Z1023⟩,(R Z2082 u112 112),Z3245,Z5982⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z6490 u64 64),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1399 32),Z7797,(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2611,Z3710⟩,⟨⟨Z440,(R Z6882 u64 64),Z440,Z440⟩,Z1712,(R u117 Z2789 117),(R (R (R (R Z4937 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z7431,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,Z1961,(R (R (R Z2998 u90 90) u106 106) u124 124),(R (R Z5338 u26 26) u90 90)⟩,⟨⟨Z1100,(R Z7666 u64 64),Z1100,Z1100⟩,(R u107 Z2222 107),Z3337,Z6114⟩⟩,⟨⟨⟨(R u78 Z262 78),(R Z6566 u64 64),(R u78 Z262 78),(R u78 Z262 78)⟩,Z1495,Z2704,Z3778⟩,⟨⟨(R u4 Z557 4),(R Z7035 u64 64),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1803,Z2859,(R (R Z4962 u15 15) u79 79)⟩,⟨⟨(R (R Z916 u66 66) u90 90),(R Z7456 u44 44),(R (R Z916 u66 66) u90 90),(R (R Z916 u66 66) u90 90)⟩,Z1995,(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨(R u23 Z1137 23),(R Z7693 u46 46),(R u23 Z1137 23),(R u23 Z1137 23)⟩,(R Z2318 u46 46),Z3384,Z6234⟩⟩,⟨⟨⟨(R u4 Z341 4),(R Z6658 u46 46),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u32 Z1554 32),(R u53 Z2732 53),Z3832⟩,⟨⟨Z619,(R Z7172 u64 64),Z619,Z619⟩,(R u68 Z1859 68),Z2902,(R (R Z5011 u15 15) u79 79)⟩,⟨⟨(R u4 Z984 4),(R (R Z7485 u46 46) u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u48 Z2038 48),Z3197,Z5694⟩,⟨⟨(R Z1234 u96 96),(R (R Z7726 u44 44) u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R (R Z2395 u106 106) u112 112),Z3493,(R Z6330 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z157 4),(R Z6430 u44 44),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1377,(R Z7764 u46 46),Z1377,Z1377⟩,(R u121 (R u117 Z2544 117) 121),Z3633⟩,⟨⟨(R u1 Z395 1),Z6791,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u32 Z1620 32),(R u53 Z2761 53),Z3879⟩,⟨⟨(R u78 Z696 78),(R (R Z7391 u44 44) u64 64),(R u78 Z696 78),(R u78 Z696 78)⟩,(R u117 Z1913 117),(R u121 Z2934 121),(R (R Z5315 u26 26) u90 90)⟩,⟨⟨(R u53 Z1043 53),Z7640,(R u53 Z1043 53),(R u53 Z1043 53)⟩,(R u121 (R u107 Z2123 107) 121),Z3258,Z6006⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6502,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1441 u90 90) u96 96),(R (R Z7833 u44 44) u46 46),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,Z2649,Z3737⟩,⟨⟨Z493,(R Z6945 u64 64),Z493,Z493⟩,Z1750,(R u53 (R u23 Z2810 23) 53),(R (R (R (R Z4944 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z7439 u44 44),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1969,(R u60 (R u57 Z3003 57) 60),(R (R Z5357 u26 26) u90 90)⟩,⟨⟨Z1114,(R Z7677 u64 64),Z1114,Z1114⟩,(R u107 Z2233 107),Z3352,Z6138⟩⟩,⟨⟨⟨(R u78 Z274 78),Z6602,(R u78 Z274 78),(R u78 Z274 78)⟩,Z1499,Z2715,Z3786⟩,⟨⟨(R u68 Z577 68),Z7071,(R u68 Z577 68),(R u68 Z577 68)⟩,Z1818,(R Z2883 u64 64),(R (R Z4968 u15 15) u79 79)⟩,⟨⟨Z952,(R Z7463 u44 44),Z952,Z952⟩,Z2010,(R u57 (R u53 Z3123 53) 57),(R (R Z5408 u26 26) u90 90)⟩,⟨⟨Z1182,Z7699,Z1182,Z1182⟩,Z2323,Z3413,(R Z6274 u44 44)⟩⟩,⟨⟨⟨(R u4 Z351 4),(R Z6678 u44 44),(R u4 Z351 4),(R u4 Z351 4)⟩,(R u32 Z1560 32),(R u117 Z2740 117),Z3854⟩,⟨⟨(R u78 Z632 78),(R Z7244 u46 46),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u68 Z1864 68),Z2906,(R (R Z5042 u15 15) u79 79)⟩,⟨⟨(R u4 Z990 4),Z7510,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u48 Z2050 48),Z3205,Z5739⟩,⟨⟨(R u57 Z1254 57),(R Z7731 u64 64),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u48 Z2409 48),Z3536,(R Z6346 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z6370,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u121 Z1280 121),(R Z7747 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u107 Z2444 107),Z3591⟩,⟨⟨(R u68 Z366 68),Z6702,(R u68 Z366 68),(R u68 Z366 68)⟩,(R (R (R Z1600 u79 79) u87 87) u96 96),(R u117 Z2747 117),Z3862⟩,⟨⟨(R u78 Z680 78),(R Z7282 u64 64),(R u78 Z680 78),(R u78 Z680 78)⟩,(R u53 Z1883 53),Z2911,(R (R Z5076 u26 26) u90 90)⟩,⟨⟨(R u68 Z1008 68),(R Z7562 u46 46),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2062,(R Z3232 u64 64),Z5855⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6454,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1388,(R Z7783 u46 46),Z1388,Z1388⟩,(R Z2582 u58 58),Z3672⟩,⟨⟨(R u65 Z422 65),Z6832,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u1 Z1663 1),(R u117 Z2782 117),Z3884⟩,⟨⟨(R u78 Z701 78),Z7412,(R u78 Z701 78),(R u78 Z701 78)⟩,Z1937,(R u121 Z2940 121),(R (R Z5323 u26 26) u90 90)⟩,⟨⟨(R u117 Z1069 117),Z7649,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R (R (R (R u42 Z2159 42) u44 44) u46 46) u58 58),(R (R Z3311 u112 112) u124 124),Z6042⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z6530 u64 64),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1447,(R Z7842 u64 64),Z1447,Z1447⟩,Z2667,Z3758⟩,⟨⟨(R u107 Z529 107),(R Z6991 u64 64),(R u107 Z529 107),(R u107 Z529 107)⟩,(R (R Z1764 u66 66) u106 106),(R u53 (R u23 Z2822 23) 53),(R (R (R (R Z4951 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨(R (R Z888 u2 2) u26 26),Z7447,(R (R Z888 u2 2) u26 26),(R (R Z888 u2 2) u26 26)⟩,Z1975,(R u121 Z3038 121),(R (R Z5367 u26 26) u90 90)⟩,⟨⟨Z1123,(R Z7683 u46 46),Z1123,Z1123⟩,(R u107 Z2239 107),Z3372,(R Z6166 u64 64)⟩⟩,⟨⟨⟨(R (R Z329 u67 67) u79 79),Z6622,(R (R Z329 u67 67) u79 79),(R (R Z329 u67 67) u79 79)⟩,(R (R Z1525 u14 14) u26 26),(R u53 Z2722 53),Z3823⟩,⟨⟨(R u68 Z587 68),(R Z7123 u44 44),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u4 Z1834 4),Z2893,(R (R Z4991 u15 15) u79 79)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z7476,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2026,Z3158,Z5531⟩,⟨⟨Z1221,(R Z7708 u46 46),Z1221,Z1221⟩,Z2345,Z3424,Z6302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1363,(R Z7755 u46 46),Z1363,Z1363⟩,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z3601⟩,⟨⟨(R u68 Z373 68),Z6725,(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 Z1607 32),(R u117 Z2752 117),Z3868⟩,⟨⟨(R u78 Z687 78),Z7301,(R u78 Z687 78),(R u78 Z687 78)⟩,(R u53 Z1891 53),(R u57 Z2926 57),(R (R Z5083 u26 26) u90 90)⟩,⟨⟨(R u68 Z1015 68),Z7586,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2078 u112 112),Z3237,Z5962⟩⟩,⟨⟨⟨Z175,(R Z6477 u46 46),Z175,Z175⟩,⟨Z1392,(R Z7788 u44 44),Z1392,Z1392⟩,Z2607,Z3690⟩,⟨⟨(R u65 Z430 65),(R Z6869 u44 44),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u65 Z1700 65),(R u117 Z2786 117),(R (R Z4907 u15 15) u79 79)⟩,⟨⟨Z758,Z7428,Z758,Z758⟩,Z1952,(R u121 Z2944 121),(R (R Z5332 u26 26) u90 90)⟩,⟨⟨Z1090,(R Z7655 u44 44),Z1090,Z1090⟩,(R u107 Z2219 107),Z3317,(R Z6082 u44 44)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R Z6550 u44 44),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1471,(R (R Z7847 u44 44) u64 64),Z1471,Z1471⟩,Z2693,Z3762⟩,⟨⟨(R u4 Z548 4),(R Z7022 u44 44),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u107 Z1796 107),(R u117 Z2843 117),(R (R Z4958 u15 15) u79 79)⟩,⟨⟨(R Z913 u66 66),Z7451,(R Z913 u66 66),(R Z913 u66 66)⟩,Z1982,(R (R u60 (R (R Z3073 u44 44) u58 58) 60) u64 64),(R (R Z5391 u26 26) u90 90)⟩,⟨⟨Z1127,Z7688,Z1127,Z1127⟩,Z2295,Z3378,Z6202⟩⟩,⟨⟨⟨(R u4 Z335 4),Z6646,(R u4 Z335 4),(R u4 Z335 4)⟩,(R u78 Z1546 78),(R u53 Z2728 53),Z3829⟩,⟨⟨Z595,(R Z7162 u64 64),Z595,Z595⟩,(R u68 Z1853 68),Z2899,(R (R Z5001 u15 15) u79 79)⟩,⟨⟨(R u4 Z978 4),(R Z7480 u44 44),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2030,(R (R Z3182 u46 46) u64 64),Z5683⟩,⟨⟨(R Z1231 u87 87),(R Z7722 u64 64),(R Z1231 u87 87),(R Z1231 u87 87)⟩,(R u78 Z2383 78),Z3445,Z6318⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z6406,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1373,(R Z7760 u44 44),Z1373,Z1373⟩,(R u57 (R u53 Z2524 53) 57),Z3616⟩,⟨⟨Z387,Z6786,Z387,Z387⟩,(R u32 Z1614 32),(R u53 Z2757 53),Z3876⟩,⟨⟨(R u78 Z692 78),(R Z7365 u44 44),(R u78 Z692 78),(R u78 Z692 78)⟩,(R u117 Z1907 117),(R u121 Z2930 121),Z5094⟩,⟨⟨(R u53 (R u23 Z1027 23) 53),Z7637,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,Z2083,Z3246,Z5990⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z6492 u64 64),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z7801,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,Z2623,Z3713⟩,⟨⟨(R (R (R Z461 u2 2) u14 14) u26 26),(R Z6883 u64 64),(R (R (R Z461 u2 2) u14 14) u26 26),(R (R (R Z461 u2 2) u14 14) u26 26)⟩,(R u42 Z1729 42),(R u53 Z2807 53),(R (R (R (R Z4938 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z7433 u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1963,Z2999,(R (R Z5339 u26 26) u90 90)⟩,⟨⟨Z1105,(R Z7672 u64 64),Z1105,Z1105⟩,(R u107 Z2224 107),Z3339,Z6118⟩⟩,⟨⟨⟨(R u78 Z263 78),Z6570,(R u78 Z263 78),(R u78 Z263 78)⟩,Z1496,Z2705,Z3780⟩,⟨⟨(R u4 Z560 4),Z7038,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u107 Z1805 107),Z2878,(R (R Z4964 u15 15) u79 79)⟩,⟨⟨Z917,(R Z7457 u46 46),Z917,Z917⟩,Z2004,(R u57 (R u53 Z3110 53) 57),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R u23 Z1146 23),Z7694,(R u23 Z1146 23),(R u23 Z1146 23)⟩,(R Z2319 u46 46),Z3385,Z6254⟩⟩,⟨⟨⟨(R u4 Z345 4),Z6666,(R u4 Z345 4),(R u4 Z345 4)⟩,(R u32 (R u23 Z1555 23) 32),(R u53 Z2736 53),Z3833⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z7191,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,(R u68 Z1860 68),Z2903,(R (R Z5030 u15 15) u79 79)⟩,⟨⟨(R u4 Z986 4),(R Z7487 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u48 Z2044 48),Z3199,Z5698⟩,⟨⟨Z1235,(R Z7727 u46 46),Z1235,Z1235⟩,Z2401,Z3495,(R Z6334 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R Z6434 u46 46),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1379,(R (R Z7765 u46 46) u64 64),Z1379,Z1379⟩,(R u121 (R u117 Z2550 117) 121),Z3641⟩,⟨⟨(R u1 Z398 1),(R Z6792 u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u32 Z1623 32),(R u53 Z2762 53),Z3880⟩,⟨⟨(R u78 Z697 78),(R Z7397 u64 64),(R u78 Z697 78),(R u78 Z697 78)⟩,(R u117 Z1914 117),(R u121 Z2936 121),(R (R Z5316 u26 26) u90 90)⟩,⟨⟨(R u117 Z1056 117),Z7641,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u121 (R u107 Z2125 107) 121),Z3259,(R Z6010 u44 44)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6506,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R Z7836 u44 44) u64 64),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,Z2660,Z3738⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z6970 u64 64),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,(R (R Z1760 u66 66) u106 106),(R u53 Z2818 53),(R (R (R (R Z4946 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z859,(R Z7440 u46 46),Z859,Z859⟩,Z1971,(R u57 Z3012 57),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨Z1116,(R (R Z7678 u44 44) u46 46),Z1116,Z1116⟩,(R u107 Z2235 107),Z3353,Z6146⟩⟩,⟨⟨⟨(R Z277 u66 66),Z6606,(R Z277 u66 66),(R Z277 u66 66)⟩,Z1500,(R Z2716 u124 124),Z3789⟩,⟨⟨(R u68 Z580 68),Z7076,(R u68 Z580 68),(R u68 Z580 68)⟩,(R u4 Z1822 4),(R Z2884 u64 64),(R (R Z4971 u15 15) u79 79)⟩,⟨⟨Z958,(R Z7464 u46 46),Z958,Z958⟩,Z2012,(R u121 (R u117 Z3136 117) 121),(R (R Z5411 u26 26) u90 90)⟩,⟨⟨(R u32 (R u23 Z1184 23) 32),(R Z7700 u44 44),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,Z2325,Z3415,Z6286⟩⟩,⟨⟨⟨(R u4 Z352 4),(R Z6682 u44 44),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u32 (R u23 Z1562 23) 32),(R u117 Z2741 117),Z3858⟩,⟨⟨(R u78 Z633 78),(R Z7256 u64 64),(R u78 Z633 78),(R u78 Z633 78)⟩,Z1865,Z2907,(R (R Z5043 u15 15) u79 79)⟩,⟨⟨(R u68 Z999 68),(R Z7511 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2053,Z3206,Z5824⟩,⟨⟨(R u121 Z1274 121),Z7735,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2415,Z3540,Z6350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z6378,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,(R Z7750 u46 46),Z1341,Z1341⟩,(R (R Z2451 u79 79) u112 112),Z3593⟩,⟨⟨(R u68 Z367 68),(R Z6706 u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,(R (R Z1602 u79 79) u96 96),(R u117 Z2748 117),Z3863⟩,⟨⟨(R u78 Z682 78),(R (R Z7286 u44 44) u64 64),(R u78 Z682 78),(R u78 Z682 78)⟩,(R u53 Z1885 53),(R u57 Z2920 57),(R (R Z5077 u26 26) u90 90)⟩,⟨⟨(R u68 Z1010 68),Z7567,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2068,(R Z3233 u64 64),Z5858⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6458,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1389,Z7784,Z1389,Z1389⟩,(R Z2585 u58 58),Z3674⟩,⟨⟨(R u65 Z424 65),Z6837,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1689 65),(R u117 Z2783 117),Z3885⟩,⟨⟨(R u78 Z702 78),Z7417,(R u78 Z702 78),(R u78 Z702 78)⟩,(R Z1945 u46 46),(R u121 Z2941 121),(R (R Z5326 u26 26) u90 90)⟩,⟨⟨Z1076,Z7650,Z1076,Z1076⟩,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R Z3313 u96 96) u112 112) u124 124),Z6054⟩⟩,⟨⟨⟨Z225,Z6534,Z225,Z225⟩,⟨Z1450,(R (R Z7843 u44 44) u46 46),Z1450,Z1450⟩,(R u60 Z2668 60),Z3759⟩,⟨⟨(R u107 Z535 107),Z6995,(R u107 Z535 107),(R u107 Z535 107)⟩,Z1765,(R u117 Z2833 117),(R (R Z4952 u15 15) u79 79)⟩,⟨⟨Z891,(R Z7448 u44 44),Z891,Z891⟩,Z1976,(R u121 (R u107 Z3039 107) 121),(R (R Z5368 u26 26) u90 90)⟩,⟨⟨Z1124,(R (R Z7684 u46 46) u64 64),Z1124,Z1124⟩,(R u107 Z2240 107),Z3373,Z6170⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u87 87),(R Z6626 u64 64),(R (R Z330 u67 67) u87 87),(R (R Z330 u67 67) u87 87)⟩,(R u78 Z1534 78),(R u53 Z2724 53),Z3826⟩,⟨⟨(R u68 Z589 68),(R Z7136 u64 64),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u4 Z1837 4),Z2894,(R (R Z4994 u15 15) u79 79)⟩,⟨⟨Z970,Z7477,Z970,Z970⟩,Z2027,(R (R (R Z3179 u46 46) u58 58) u64 64),Z5576⟩,⟨⟨Z1224,(R Z7718 u44 44),Z1224,Z1224⟩,Z2346,Z3425,Z6306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6394,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1364,Z7756,Z1364,Z1364⟩,(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),Z3613⟩,⟨⟨(R u68 Z377 68),Z6780,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u32 Z1609 32),(R u53 Z2754 53),Z3873⟩,⟨⟨(R u78 Z688 78),(R Z7306 u64 64),(R u78 Z688 78),(R u78 Z688 78)⟩,(R u117 Z1900 117),(R u57 Z2927 57),(R (R Z5084 u26 26) u90 90)⟩,⟨⟨(R u68 Z1016 68),(R Z7611 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2080 u112 112),Z3242,Z5970⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6478 u46 46),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1393,(R (R Z7790 u44 44) u64 64),Z1393,Z1393⟩,Z2608,Z3707⟩,⟨⟨(R u65 Z431 65),(R Z6873 u64 64),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u65 Z1703 65),(R u117 Z2787 117),(R (R Z4909 u15 15) u79 79)⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z7429 u44 44),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,Z1955,(R u121 Z2945 121),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨Z1093,(R Z7656 u46 46),Z1093,Z1093⟩,(R u107 Z2220 107),Z3319,(R Z6086 u46 46)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z6558,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1473,(R Z7849 u46 46),Z1473,Z1473⟩,Z2698,Z3763⟩,⟨⟨(R u4 Z551 4),(R Z7026 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u107 Z1799 107),(R u117 Z2844 117),(R (R Z4960 u15 15) u79 79)⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z7452 u64 64),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,Z1984,(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R Z5393 u26 26) u90 90)⟩,⟨⟨Z1128,Z7691,Z1128,Z1128⟩,Z2310,Z3380,(R Z6218 u46 46)⟩⟩,⟨⟨⟨(R u4 Z339 4),(R Z6650 u64 64),(R u4 Z339 4),(R u4 Z339 4)⟩,(R (R Z1548 u90 90) u96 96),(R u53 Z2729 53),Z3830⟩,⟨⟨Z599,(R Z7164 u44 44),Z599,Z599⟩,(R u68 Z1854 68),Z2900,(R (R Z5004 u15 15) u79 79)⟩,⟨⟨(R u4 Z980 4),(R (R Z7482 u44 44) u64 64),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u48 Z2032 48),(R (R Z3183 u46 46) u58 58),Z5686⟩,⟨⟨(R (R Z1232 u87 87) u96 96),(R (R Z7723 u44 44) u46 46),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R u78 Z2384 78),Z3489,Z6322⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6410,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1374,(R (R Z7762 u44 44) u64 64),Z1374,Z1374⟩,(R u57 (R u53 Z2525 53) 57),Z3619⟩,⟨⟨(R u1 Z389 1),Z6787,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 Z1617 32),(R u53 Z2758 53),Z3877⟩,⟨⟨(R u78 Z693 78),(R Z7387 u64 64),(R u78 Z693 78),(R u78 Z693 78)⟩,(R u117 Z1909 117),(R u121 Z2932 121),Z5166⟩,⟨⟨(R u53 Z1032 53),(R Z7638 u44 44),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u57 (R u42 Z2089 42) 57),Z3247,Z5994⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6494,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z7802 u64 64),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,Z2634,Z3733⟩,⟨⟨(R u78 Z467 78),Z6940,(R u78 Z467 78),(R u78 Z467 78)⟩,(R Z1735 u2 2),(R u53 Z2808 53),(R (R (R (R Z4940 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨(R u65 Z840 65),Z7434,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1965,(R u60 (R u57 Z3000 57) 60),(R (R Z5352 u26 26) u90 90)⟩,⟨⟨Z1108,(R Z7673 u44 44),Z1108,Z1108⟩,(R u107 Z2228 107),Z3341,Z6126⟩⟩,⟨⟨⟨(R u78 Z268 78),(R Z6582 u44 44),(R u78 Z268 78),(R u78 Z268 78)⟩,Z1497,(R Z2713 u124 124),Z3782⟩,⟨⟨(R u4 Z563 4),Z7042,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u107 Z1808 107),(R Z2880 u64 64),(R (R Z4965 u15 15) u79 79)⟩,⟨⟨(R u23 Z922 23),Z7458,(R u23 Z922 23),(R u23 Z922 23)⟩,Z2005,(R u57 (R u53 Z3116 53) 57),(R (R Z5404 u26 26) u90 90)⟩,⟨⟨(R u23 Z1151 23),Z7695,(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R Z2320 u46 46),Z3390,Z6258⟩⟩,⟨⟨⟨(R u4 Z346 4),(R Z6670 u64 64),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u32 Z1557 32),(R u117 Z2737 117),Z3835⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z7197 u44 44),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,(R u68 Z1862 68),Z2904,(R (R Z5032 u15 15) u79 79)⟩,⟨⟨(R u4 Z987 4),(R Z7488 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u48 Z2045 48),Z3200,Z5728⟩,⟨⟨(R u57 Z1248 57),(R Z7728 u46 46),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u48 Z2403 48),Z3528,Z6338⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z6442,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1381,(R Z7767 u64 64),Z1381,Z1381⟩,(R u121 (R u117 Z2551 117) 121),Z3642⟩,⟨⟨(R u65 Z415 65),(R Z6817 u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R u32 Z1628 32) u64 64),(R u53 Z2763 53),Z3881⟩,⟨⟨(R u78 Z698 78),Z7405,(R u78 Z698 78),(R u78 Z698 78)⟩,(R u117 Z1917 117),(R u121 Z2937 121),(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R u117 Z1058 117),(R Z7642 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u121 Z2126 121),Z3260,(R Z6014 u46 46)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6514 u44 44),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z7838 u46 46),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,Z2661,Z3739⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R Z6981 u64 64),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,(R Z1761 u66 66),(R u53 (R u23 Z2819 23) 53),(R (R (R (R Z4947 u15 15) u26 26) u79 79) u90 90)⟩,⟨⟨Z864,Z7441,Z864,Z864⟩,Z1972,(R u57 Z3014 57),(R (R Z5359 u26 26) u90 90)⟩,⟨⟨Z1118,(R Z7679 u44 44),Z1118,Z1118⟩,(R u107 Z2236 107),Z3355,(R Z6150 u44 44)⟩⟩,⟨⟨⟨Z281,(R Z6610 u44 44),Z281,Z281⟩,(R u32 Z1502 32),(R Z2717 u124 124),Z3801⟩,⟨⟨(R u68 Z581 68),(R Z7077 u44 44),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u4 Z1825 4),(R Z2885 u64 64),(R (R Z4973 u15 15) u79 79)⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z7466,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,Z2014,(R u121 (R u117 Z3142 117) 121),(R (R Z5414 u26 26) u90 90)⟩,⟨⟨(R u32 (R u23 Z1191 23) 32),(R Z7701 u46 46),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,Z2336,Z3417,(R Z6290 u64 64)⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R Z6686 u44 44) u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u23 Z1568 23),(R u117 Z2742 117),Z3859⟩,⟨⟨(R u78 Z634 78),(R Z7260 u44 44),(R u78 Z634 78),(R u78 Z634 78)⟩,Z1871,Z2908,(R (R Z5046 u15 15) u79 79)⟩,⟨⟨(R u68 Z1002 68),(R Z7518 u46 46),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2057,Z3208,Z5827⟩,⟨⟨(R u121 Z1276 121),Z7738,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2438 107),Z3572,Z6354⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17936 ok17936)
