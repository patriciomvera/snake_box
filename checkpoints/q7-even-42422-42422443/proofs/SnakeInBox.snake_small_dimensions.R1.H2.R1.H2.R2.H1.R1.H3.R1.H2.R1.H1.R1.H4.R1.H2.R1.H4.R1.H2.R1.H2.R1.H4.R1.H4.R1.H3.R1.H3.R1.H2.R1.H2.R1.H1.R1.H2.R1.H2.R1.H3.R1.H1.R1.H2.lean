import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s21691 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1144016568860000314) (lf 155659) (lf 155659)) (node (lf 1450152) (lf 1144014369366638646) (lf 1450152) (lf 1450152)) (node (lf 52232775720983) (lf 855780696156258324) (lf 52232775720983) (lf 52232775720983)) (lf 3514795)) (node (node (lf 5033271307) (lf 1144034161180262490) (lf 5033271307) (lf 5033271307)) (node (lf 3825655849) (lf 9298122895628379537484) (lf 3825655849) (lf 3825655849)) (lf 107598678076773038304280644) (lf 3440955)) (node (node (lf 118209782161559) (lf 119852807913516) (lf 118209782161559) (lf 118209782161559)) (node (lf 175926021685280) (lf 846753702403866636) (lf 175926021685280) (lf 175926021685280)) (lf 7315693613) (lf 3457387)) (node (node (lf 1351717) (lf 1026940568519524398) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 114361021259856) (lf 44535388921869) (lf 44535388921869)) (lf 7986798679) (lf 102263507337262))) (node (node (node (lf 1335443) (lf 1135019265344110668) (lf 1335443) (lf 1335443)) (node (lf 6863008549520194945170) (lf 1135007169977909302) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108004270018969750) (lf 855780696558911514) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3326223)) (node (node (lf 918813498284261508) (lf 1144040757645852677) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 94905178124558541550600218) (lf 981897975981359182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 108203214782563847118798918) (lf 3162439)) (node (node (lf 5973155865) (lf 1144039658134208556) (lf 5973155865) (lf 5973155865)) (node (lf 1026932878649892996) (lf 124804636344342) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449731119) (lf 3219847)) (node (node (lf 127005875314855) (lf 8412553066105004310580) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 882808887701962812) (lf 1695823) (lf 1695823)) (lf 16577667257) (lf 819754097153851444))) (node (node (node (lf 581639) (lf 117656670355540) (lf 581639) (lf 581639)) (node (lf 99517816152213) (lf 9298086856935755857978) (lf 99517816152213) (lf 99517816152213)) (node (lf 137453652033738) (lf 1044931881714122790) (lf 137453652033738) (lf 137453652033738)) (lf 3211553)) (node (node (lf 9731956877) (lf 125351036829740) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860077) (lf 126451354222676) (lf 68723570860077) (lf 68723570860077)) (lf 15638257865) (lf 3178841)) (node (node (lf 12550627475) (lf 927841584031383598) (lf 12550627475) (lf 12550627475)) (node (lf 7047028807) (lf 124806918242336) (lf 7047028807) (lf 7047028807)) (lf 111830139851395718072385586) (lf 9060384773)) (node (node (lf 12416524455) (lf 1144013269855010868) (lf 12416524455) (lf 12416524455)) (node (lf 1071970524325265550) (lf 124807858077766) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1007675) (lf 1144013270459334708))) (node (node (node (lf 1384583) (lf 139646433132551) (lf 1384583) (lf 1384583)) (node (lf 93696104730989123407855638) (lf 9371927876426256826426) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 17248755921) (lf 936856486444400708) (lf 17248755921) (lf 17248755921)) (lf 3506477)) (node (node (lf 14161207443) (lf 927843783054671916) (lf 14161207443) (lf 14161207443)) (node (lf 8523341871) (lf 9298194960918998990938) (lf 8523341871) (lf 8523341871)) (lf 1941707) (lf 3391845)) (node (node (lf 12617678988) (lf 1135019264605519918) (lf 12617678988) (lf 12617678988)) (node (lf 15638143177) (lf 124806382272550) (lf 15638143177) (lf 15638143177)) (lf 8389566565) (lf 125353251864620)) (node (node (lf 24741897609229) (lf 9297996782744185028662) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 846773496364630028) (lf 5839167571) (lf 5839167571)) (lf 14093884496544365527102) (lf 918836587625283642)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963882479369502796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879645328) (lf 9298122883533751631926) (lf 11879645328) (lf 11879645328)) (node (lf 103367511432038939215151174) (lf 972874286468104212) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211529)) (node (node (lf 9597722763) (lf 125353251962980) (lf 9597722763) (lf 9597722763)) (node (lf 11511025036863824265240) (lf 9371927886321861476428) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 107598678076771388835266596) (lf 3350935)) (node (node (lf 14429905047) (lf 139646433132588) (lf 14429905047) (lf 14429905047)) (node (lf 13624729795) (lf 124806382075918) (lf 13624729795) (lf 13624729795)) (lf 16980484325) (lf 3408241)) (node (node (lf 125906229469349) (lf 1144034160575987758) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388872717) (lf 15235154014) (lf 44535388872717) (lf 44535388872717)) (lf 2023655) (lf 8926167086))) (node (node (node (lf 1089541) (lf 113258623828046) (lf 1089541) (lf 1089541)) (node (lf 33538930286613) (lf 918836584202731578) (lf 33538930286613) (lf 33538930286613)) (node (lf 12691760790363645214744) (lf 104465416306720) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3293461)) (node (node (lf 9961593089371192508422) (lf 138547391594608) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105016045559963) (lf 1135020364117442638) (lf 105016045559963) (lf 105016045559963)) (lf 135805324288167) (lf 3293511)) (node (node (lf 12416393365) (lf 139646433361964) (lf 12416393365) (lf 12416393365)) (node (lf 98531217785703672605851654) (lf 1022420479572934678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13577312605488510992464) (lf 3441021)) (node (node (lf 8486322021408760414342) (lf 7896125296833490157620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523106831) (lf 1022435875286089788) (lf 44535523106831) (lf 44535523106831)) (lf 16443449529) (lf 927840488210939956))) (node (node (node (lf 1630343) (lf 119855827861588) (lf 1630343) (lf 1630343)) (node (lf 134702591025301) (lf 1035930175722389562) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126020317460381850) (lf 855785096081817656) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326241)) (node (node (lf 14026940557) (lf 837768490630152236) (lf 14026940557) (lf 14026940557)) (node (lf 68723570810925) (lf 139646433362004) (lf 68723570810925) (lf 68723570810925)) (lf 1049465172316979368) (lf 3293529)) (node (node (lf 14698111123) (lf 1035927976698888238) (lf 14698111123) (lf 14698111123)) (node (lf 5973352521) (lf 124807857881120) (lf 5973352521) (lf 5973352521)) (lf 2007219) (lf 98964972404780)) (node (node (lf 15637749925) (lf 9298185932829023305780) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 124809066037336) (lf 62127843434513) (lf 62127843434513)) (lf 2056379) (lf 100064484294710))) (node (node (node (lf 1384581) (lf 117656670568534) (lf 1384581) (lf 1384581)) (node (lf 105015777091735) (lf 1144016568390123578) (lf 105015777091735) (lf 105015777091735)) (node (lf 827491) (lf 114361021218896) (lf 827491) (lf 827491)) (lf 3440943)) (node (node (lf 10182836929063844724740) (lf 1026922976333217836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216672815) (lf 9298194966416557129828) (lf 69823216672815) (lf 69823216672815)) (lf 1958059) (lf 3539301)) (node (node (lf 12819030159) (lf 113257214492718) (lf 12819030159) (lf 12819030159)) (node (lf 6107553867) (lf 1022421580158320678) (lf 6107553867) (lf 6107553867)) (lf 7852564533) (lf 8926396460)) (node (node (lf 11068532865973856059428) (lf 8043699250522946633782) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430134467) (lf 936845488912203788) (lf 14430134467) (lf 14430134467)) (lf 1153061709118619838) (lf 102260219002885)))) (node (node (node (node (lf 1597573) (lf 1026932871938015237) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 9298140897932261146678) (lf 3959873587) (lf 3959873587)) (node (lf 119311441748119) (lf 7969840197942238478356) (lf 119311441748119) (lf 119311441748119)) (lf 3326217)) (node (node (lf 13624270987) (lf 1144039658134208517) (lf 13624270987) (lf 13624270987)) (node (lf 12416639129) (lf 1144026463994773580) (lf 12416639129) (lf 12416639129)) (lf 128108474179749) (lf 3473729)) (node (node (lf 2214797335) (lf 1135024762163740716) (lf 2214797335) (lf 2214797335)) (node (lf 97926090784102505085681668) (lf 124806382125076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 8523751535) (lf 3539313)) (node (node (lf 1026919682161262724) (lf 1135033558256893998) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306155323589) (lf 17181925552) (lf 130306155323589) (lf 130306155323589)) (lf 17114783959) (lf 126450682675205))) (node (node (node (lf 565253) (lf 1026933971449659397) (lf 565253) (lf 565253)) (node (lf 93089501971846011145191444) (lf 8486421110491804434490) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564384921) (lf 846773497975242788) (lf 14564384921) (lf 14564384921)) (lf 3227927)) (node (node (lf 927820697673220230) (lf 1144052852273938437) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9224218816401005428890) (lf 1135024762163740756) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 9076843046387410583718) (lf 3457359)) (node (node (lf 1269787) (lf 98961684070446) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 124804904779802) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1657386792527921232) (lf 3383707)) (node (node (lf 2751782949) (lf 8043708256622689763380) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465358) (lf 1044959920737026108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 15638143161) (lf 1026919680013271092))) (node (node (node (lf 335889) (lf 126450682986501) (lf 335889) (lf 335889)) (node (lf 9002839869819446395028) (lf 8043744288718243676218) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389304397) (lf 855787295105073212) (lf 8389304397) (lf 8389304397)) (lf 3162407)) (node (node (lf 1812111379) (lf 1135006070465789996) (lf 1812111379) (lf 1812111379)) (node (lf 16980091061) (lf 9371927891819419615318) (lf 16980091061) (lf 16980091061)) (lf 909411) (lf 3490139)) (node (node (lf 10403094669) (lf 102260219002926) (lf 10403094669) (lf 10403094669)) (node (lf 14027399367) (lf 127558583386144) (lf 14027399367) (lf 14027399367)) (lf 2056419) (lf 112155286667269)) (node (node (lf 1400875) (lf 1135006070466281524) (lf 1400875) (lf 1400875)) (node (lf 14027448525) (lf 140753059471464) (lf 14027448525) (lf 14027448525)) (lf 1153060609606975724) (lf 1035927978779656246))) (node (node (node (lf 1646737) (lf 1026940568519524357) (lf 1646737) (lf 1646737)) (node (lf 105015642742935) (lf 963882476215369804) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876195) (lf 140753059053672) (lf 1876195) (lf 1876195)) (lf 3473717)) (node (node (lf 12147957909) (lf 112155823800364) (lf 12147957909) (lf 12147957909)) (node (lf 17114325175) (lf 9372081021903331885156) (lf 17114325175) (lf 17114325175)) (lf 9224444023323630321834) (lf 3457383)) (node (node (lf 12751913102) (lf 125351037141038) (lf 12751913102) (lf 12751913102)) (node (lf 13758980235) (lf 124806919225400) (lf 13758980235) (lf 13758980235)) (lf 2007221) (lf 139646432804869)) (node (node (lf 11068532865973856010252) (lf 9371864823832450269238) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 981902380672499858) (lf 792714907807285262) (lf 981902380672499858) (lf 981902380672499858)) (lf 17249067261) (lf 981886982408585274)))) (node (node (node (node (lf 1597575) (lf 112159112429644) (lf 1597575) (lf 1597575)) (node (lf 12148170899) (lf 9298185933928534933558) (lf 12148170899) (lf 12148170899)) (node (lf 135804116066455) (lf 855780696290476054) (lf 135804116066455) (lf 135804116066455)) (lf 3162383)) (node (node (lf 9887797105876965343236) (lf 126452763590758) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1531963) (lf 1144027563506171982) (lf 1531963) (lf 1531963)) (lf 9003056068993060733092) (lf 3195205)) (node (node (lf 3825410069) (lf 1144034160575987756) (lf 3825410069) (lf 3825410069)) (node (lf 125907840344261) (lf 1022421578950361108) (lf 125907840344261) (lf 125907840344261)) (lf 7449927759) (lf 3539315)) (node (node (lf 88858040197222780681601030) (lf 9297978767246163886132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707800064226900869260) (lf 1022435875017654328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577650871) (lf 138547391594542))) (node (node (node (lf 1613957) (lf 1135020364117164037) (lf 1613957) (lf 1613957)) (node (lf 93091568025198314593222676) (lf 7896134307331279798330) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6376087579) (lf 140749300858916) (lf 6376087579) (lf 6376087579)) (lf 3195163)) (node (node (lf 5435957263) (lf 98959536537644) (lf 5435957263) (lf 5435957263)) (node (lf 4094124077) (lf 1135026961187029076) (lf 4094124077) (lf 4094124077)) (lf 62129454227529) (lf 3342673)) (node (node (lf 1269907) (lf 1135006070465789998) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 1022421579353014298) (lf 1646665) (lf 1646665)) (lf 974947) (lf 3506559)) (node (node (lf 7046766629) (lf 981883680853753908) (lf 7046766629) (lf 7046766629)) (node (lf 1071971074416656582) (lf 1022435875822960708) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1108019664322756792) (lf 98964972896308))) (node (node (node (lf 598057) (lf 138547391594580) (lf 598057) (lf 598057)) (node (lf 31339772796967) (lf 8412697184591615311930) (lf 31339772796967) (lf 31339772796967)) (node (lf 69825364418639) (lf 882809992380973118) (lf 69825364418639) (lf 69825364418639)) (lf 3375405)) (node (node (lf 12013707411) (lf 981884780365135916) (lf 12013707411) (lf 12013707411)) (node (lf 4228341807) (lf 1144031961552912470) (lf 4228341807) (lf 4228341807)) (lf 614443) (lf 3318163)) (node (node (lf 10335977612) (lf 1144016568389681198) (lf 10335977612) (lf 10335977612)) (node (lf 14564270277) (lf 846766896543399972) (lf 14564270277) (lf 14564270277)) (lf 1859763) (lf 117653515894789)) (node (node (lf 3020251147) (lf 837769591886659638) (lf 3020251147) (lf 3020251147)) (node (lf 14027432137) (lf 792716007184711692) (lf 14027432137) (lf 14027432137)) (lf 2089087) (lf 1144014369836744758))) (node (node (node (lf 7379454317793767374980) (lf 1135026961187028999) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9076626847213796245654) (lf 1144026463994544204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 8560181070686570725444) (lf 1876069) (lf 1876069)) (lf 3227961)) (node (node (lf 10256777027746147745798) (lf 1135019264605519916) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228325409) (lf 1144052852273938544) (lf 4228325409) (lf 4228325409)) (lf 7584194637) (lf 3309929)) (node (node (lf 12013838499) (lf 981902372551442478) (lf 12013838499) (lf 12013838499)) (node (lf 14698504387) (lf 124807321878590) (lf 14698504387) (lf 14698504387)) (lf 2023543) (lf 98959536537607)) (node (node (lf 11142328850567594852366) (lf 981884780365381686) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5704818709) (lf 675621310113693716) (lf 5704818709) (lf 5704818709)) (lf 3195139) (lf 102263507779642))))) (node (node (node (node (node (lf 286731) (lf 112155823800325) (lf 286731) (lf 286731)) (node (lf 11879645328) (lf 8043744286519220420662) (lf 11879645328) (lf 11879645328)) (node (lf 48934106488855) (lf 882802293920530452) (lf 48934106488855) (lf 48934106488855)) (lf 3547567)) (node (node (lf 1812062219) (lf 1035953265466703877) (lf 1812062219) (lf 1812062219)) (node (lf 3825655833) (lf 9371909871923351961676) (lf 3825655833) (lf 3825655833)) (lf 107598678076773038304280612) (lf 3473723)) (node (node (lf 12282159251) (lf 125351037141036) (lf 12282159251) (lf 12282159251)) (node (lf 4765294659) (lf 1044959917515800588) (lf 4765294659) (lf 4765294659)) (lf 8389501005) (lf 3539307)) (node (node (lf 55528894341157) (lf 1035947767908483118) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 124808529838160) (lf 42336231399437) (lf 42336231399437)) (lf 7986798647) (lf 112159112134702))) (node (node (node (lf 1597587) (lf 1144026463994478597) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 1144014369366868022) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 140749300776986) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3178773)) (node (node (lf 1171471) (lf 1144040758115811430) (lf 1171471) (lf 1171471)) (node (lf 94905178115550791936065562) (lf 9298140911126400680014) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 108203214782563847118798886) (lf 3211591)) (node (node (lf 10268893333) (lf 1135033558256893996) (lf 10268893333) (lf 10268893333)) (node (lf 1630279) (lf 1022408384944848918) (lf 1630279) (lf 1630279)) (lf 17114718439) (lf 3375485)) (node (node (lf 127005875298467) (lf 9297996781644673400884) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232238784587) (lf 891816086956720188) (lf 52232238784587) (lf 52232238784587)) (lf 17248985305) (lf 837768495663366196))) (node (node (node (lf 1171591) (lf 117656804573268) (lf 1171591) (lf 1171591)) (node (lf 103916265447589) (lf 963872580610719802) (lf 103916265447589) (lf 103916265447589)) (node (lf 137453652033690) (lf 140749300875302) (lf 137453652033690) (lf 137453652033690)) (lf 3244321)) (node (node (lf 11879456911) (lf 126450682675244) (lf 11879456911) (lf 11879456911)) (node (lf 4094074925) (lf 1135033558256894036) (lf 4094074925) (lf 4094074925)) (lf 15638257833) (lf 3211609)) (node (node (lf 12550627467) (lf 963870381587218478) (lf 12550627467) (lf 12550627467)) (node (lf 5436416069) (lf 103360737280032) (lf 5436416069) (lf 5436416069)) (lf 2023669) (lf 126452897726469)) (node (node (lf 15637749927) (lf 8043744285419708792884) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 1044959921408114758) (lf 1712209) (lf 1712209)) (lf 2072827) (lf 837769595174993974))) (node (node (node (lf 1646727) (lf 139647037456468) (lf 1646727) (lf 1646727)) (node (lf 93696104730988573316399126) (lf 9298185936127558189114) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1769680) (lf 972885283463430212) (lf 1769680) (lf 1769680)) (lf 3522861)) (node (node (lf 7748434236364146507923) (lf 102260219002924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576148527) (lf 1135026961187209306) (lf 34638576148527) (lf 34638576148527)) (lf 1941675) (lf 3424613)) (node (node (lf 10403111055) (lf 1144026463994478638) (lf 10403111055) (lf 10403111055)) (node (lf 1663051) (lf 1022418281623388198) (lf 1663051) (lf 1663051)) (lf 8389566549) (lf 125353386082348)) (node (node (lf 33538124849165) (lf 9371783759039157452854) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107603027) (lf 855780695619387404) (lf 6107603027) (lf 6107603027)) (lf 115457101795695841518534718) (lf 927843783054671877)))) (node (node (node (node (lf 1138821) (lf 963882476215304199) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 8412697182392592056374) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 96766956126228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227913)) (node (node (lf 10403029131) (lf 1135032458745249797) (lf 10403029131) (lf 10403029131)) (node (lf 101717107974297) (lf 9298185946023162839116) (lf 101717107974297) (lf 101717107974297)) (lf 130307766132933) (lf 3375425)) (node (node (lf 7896026202252887867526) (lf 981902372551442476) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14161600707) (lf 846754801915494414) (lf 14161600707) (lf 14161600707)) (lf 15906676941) (lf 3441009)) (node (node (lf 810740302977712260) (lf 1135032458745249838) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5436448781) (lf 127558583976040) (lf 5436448781) (lf 5436448781)) (lf 2023639) (lf 119852807602181))) (node (node (node (lf 106501) (lf 113258758045774) (lf 106501) (lf 106501)) (node (lf 31339638464533) (lf 7896125300132025040954) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549287205854838808) (lf 114361021104160) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3326229)) (node (node (lf 9961593105863934074886) (lf 138547525812336) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 103916399583387) (lf 9372081009808703979598) (lf 103916399583387) (lf 103916399583387)) (lf 128108608413863) (lf 3342663)) (node (node (lf 14563877013) (lf 1144052852273938476) (lf 14563877013) (lf 14563877013)) (node (lf 98531217821732469624815622) (lf 1022425977131155478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1657386792662171752) (lf 3473789)) (node (node (lf 1035927981128999046) (lf 8043699249423435006004) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 52232238784527) (lf 103360737558588) (lf 52232238784527) (lf 52232238784527)) (lf 17248887001) (lf 98961684070405))) (node (node (node (lf 139271) (lf 125351037140997) (lf 139271) (lf 139271)) (node (lf 6936804533563976614036) (lf 102262098264122) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6107603021) (lf 936849889374634040) (lf 6107603021) (lf 6107603021)) (lf 3178789)) (node (node (lf 14027202705) (lf 98961684070444) (lf 14027202705) (lf 14027202705)) (node (lf 12685107381) (lf 1144052852273938516) (lf 12685107381) (lf 12685107381)) (lf 909421) (lf 3359067)) (node (node (lf 12550627467) (lf 1135007169977434158) (lf 12550627467) (lf 12550627467)) (node (lf 7047094345) (lf 124808529051680) (lf 7047094345) (lf 7047094345)) (lf 2023651) (lf 100064484048940)) (node (node (lf 12416589993) (lf 9371972909123995729972) (lf 12416589993) (lf 12416589993)) (node (lf 62127843418185) (lf 1044959922616074328) (lf 62127843418185) (lf 62127843418185)) (lf 2072701) (lf 1026920777309929477))) (node (node (node (lf 1646725) (lf 1135024762163740677) (lf 1646725) (lf 1646725)) (node (lf 135802505339063) (lf 9372080998813587701818) (lf 135802505339063) (lf 135802505339063)) (node (lf 843875) (lf 140751448440912) (lf 843875) (lf 843875)) (lf 3457327)) (node (node (lf 10182981044251920580612) (lf 102262098051116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819325111) (lf 9371981942711529554020) (lf 12819325111) (lf 12819325111)) (lf 1859787) (lf 3359079)) (node (node (lf 10335993998) (lf 1135020364117164078) (lf 10335993998) (lf 10335993998)) (node (lf 13893214411) (lf 1022425978204897318) (lf 13893214411) (lf 13893214411)) (lf 7852433461) (lf 138546786959365)) (node (node (lf 11068532857727317475340) (lf 8412634131997808754742) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14430134419) (lf 96766419255308) (lf 14430134419) (lf 14430134419)) (lf 1153061709118554302) (lf 102263507550266)))) (node (node (node (node (lf 1138823) (lf 1026932874152804428) (lf 1138823) (lf 1138823)) (node (lf 12282405043) (lf 9371927874227233570870) (lf 12282405043) (lf 12282405043)) (node (lf 119311441649815) (lf 7674728321559367811092) (lf 119311441649815) (lf 119311441649815)) (lf 3195149)) (node (node (lf 7453250302387237781643) (lf 1144039658604183652) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416622761) (lf 9372081008709192351820) (lf 12416622761) (lf 12416622761)) (lf 9003074085041039229124) (lf 3522881)) (node (node (lf 3825410071) (lf 1026940568519524396) (lf 3825410071) (lf 3825410071)) (node (lf 97926681079912863791333380) (lf 1022418280415428628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7584211023) (lf 3359091)) (node (node (lf 1026919682362613892) (lf 138546787516462) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912724033677) (lf 846777891659677752) (lf 114912724033677) (lf 114912724033677)) (lf 17114783927) (lf 126452763508782))) (node (node (node (lf 1155205) (lf 1026933973664432206) (lf 1155205) (lf 1155205)) (node (lf 93091568025198314593337380) (lf 918836586081779770) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777865) (lf 855780697230000164) (lf 1777865) (lf 1777865)) (lf 3277079)) (node (node (lf 1187857) (lf 1144052852743716988) (lf 1187857) (lf 1187857)) (node (lf 9224227823600260169882) (lf 1144031961552699476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9076870067985174806694) (lf 3211601)) (node (node (lf 1270064574753816586) (lf 963869282075574318) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 8486430125394151096454) (lf 124806382174234) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 974965) (lf 3408255)) (node (node (lf 3825541159) (lf 9298086853637220974644) (lf 3825541159) (lf 3825541159)) (node (lf 114912858300615) (lf 140750105632828) (lf 114912858300615) (lf 114912858300615)) (lf 1153056760913527000) (lf 1026919677798285319))) (node (node (node (lf 598033) (lf 7516880901) (lf 598033) (lf 598033)) (node (lf 9002857884217955877012) (lf 8412679170193105797178) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909938767) (lf 882808892869345340) (lf 52232909938767) (lf 52232909938767)) (lf 3211559)) (node (node (lf 1812127763) (lf 1144013269854748716) (lf 1812127763) (lf 1812127763)) (node (lf 138551150198964) (lf 9298185951520720978006) (lf 138551150198964) (lf 138551150198964)) (lf 909387) (lf 3539291)) (node (node (lf 12684845205) (lf 981886979388424238) (lf 12684845205) (lf 12684845205)) (node (lf 14564270279) (lf 1022408385884373028) (lf 14564270279) (lf 14564270279)) (lf 2056403) (lf 113258623778860)) (node (node (lf 3154485291) (lf 1144013269855240244) (lf 3154485291) (lf 3154485291)) (node (lf 114912858316945) (lf 792711609138135052) (lf 114912858316945) (lf 114912858316945)) (lf 9445872513900345131196) (lf 100064484524086))) (node (node (node (lf 1384601) (lf 1035947767908483077) (lf 1384601) (lf 1384601)) (node (lf 135801968320663) (lf 981896874993287244) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892579) (lf 855785090578890808) (lf 1892579) (lf 1892579)) (lf 3424567)) (node (node (lf 810731505810817156) (lf 963882476215304236) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139650796044470) (lf 1135033558256975974) (lf 139650796044470) (lf 139650796044470)) (lf 1941613) (lf 3539303)) (node (node (lf 158331889188880) (lf 7516880942) (lf 158331889188880) (lf 158331889188880)) (node (lf 13893198019) (lf 103365904982076) (lf 13893198019) (lf 13893198019)) (lf 16980549861) (lf 139646903238700)) (node (node (lf 34637770711055) (lf 8412643139197063512118) (lf 34637770711055) (lf 34637770711055)) (node (lf 5973385285) (lf 792716007318929422) (lf 5973385285) (lf 5973385285)) (lf 2105599) (lf 1026922976333217797)))) (node (node (node (node (lf 1204363) (lf 1135019264605519877) (lf 1204363) (lf 1204363)) (node (lf 12550856883) (lf 9371972910223507357750) (lf 12550856883) (lf 12550856883)) (node (lf 1108004270019068102) (lf 140749300744214) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3211535)) (node (node (lf 9887797121270329483268) (lf 1135033558256893957) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 32439015923739) (lf 963883577471844430) (lf 32439015923739) (lf 32439015923739)) (lf 9003074083391570215076) (lf 3227973)) (node (node (lf 5972893717) (lf 1035953265466703916) (lf 5972893717) (lf 5972893717)) (node (lf 918844288368394372) (lf 1022435872601735188) (lf 918844288368394372) (lf 918844288368394372)) (lf 7449927727) (lf 3252619)) (node (node (lf 88859811120682653817520134) (lf 9371765743541136310324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1062963875027697804) (lf 1044959920468590648) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17249001689) (lf 138546786975751))) (node (node (node (lf 122887) (lf 1135020364855738446) (lf 122887) (lf 122887)) (node (lf 103916265447603) (lf 8043708259921224646714) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107521051) (lf 7674728330355460833316) (lf 6107521051) (lf 6107521051)) (lf 3244315)) (node (node (lf 2214731789) (lf 5637521452) (lf 2214731789) (lf 2214731789)) (node (lf 8389107771) (lf 1144034160575987796) (lf 8389107771) (lf 8389107771)) (lf 62129454227497) (lf 3473749)) (node (node (lf 1269899) (lf 1144013269854748718) (lf 1269899) (lf 1269899)) (node (lf 4899528773) (lf 124805575901216) (lf 4899528773) (lf 4899528773)) (lf 974899) (lf 3539327)) (node (node (lf 7046897705) (lf 1026919677798547508) (lf 7046897705) (lf 7046897705)) (node (lf 936862535504150670) (lf 1044959921273897028) (lf 936862535504150670) (lf 936862535504150670)) (lf 1024123) (lf 1135006070465789957))) (node (node (node (lf 79791760605869320014184452) (lf 138546787287047) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 31339772698647) (lf 8486484160886587736122) (lf 31339772698647) (lf 31339772698647)) (node (lf 1576312102422495310) (lf 936853187909517374) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3391789)) (node (node (lf 14161191059) (lf 1026920777309929516) (lf 14161191059) (lf 14161191059)) (node (lf 8523341883) (lf 8486529214475047567450) (lf 8523341883) (lf 8523341883)) (lf 109412288176133264657432618) (lf 3342687)) (node (node (lf 12617728148) (lf 112155823800366) (lf 12617728148) (lf 12617728148)) (node (lf 15638012101) (lf 1022420480512458788) (lf 15638012101) (lf 15638012101)) (lf 1728691) (lf 117656670355500)) (node (node (lf 3959808043) (lf 8043618185729653817398) (lf 3959808043) (lf 3959808043)) (node (lf 14027432081) (lf 96766418747404) (lf 14027432081) (lf 14027432081)) (lf 14093884496544902529118) (lf 1144014369970962486))) (node (node (node (lf 1006739467) (lf 1135026961925505114) (lf 1006739467) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 8412679180088710447180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64328477483045) (lf 8560226106682844512324) (lf 64328477483045) (lf 64328477483045)) (lf 3309881)) (node (node (lf 10256777044238889312262) (lf 1144026463994478636) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 4094107681) (lf 138001326563388) (lf 4094107681) (lf 4094107681)) (lf 7584194605) (lf 3342697)) (node (node (lf 11476983971) (lf 1035945568885194798) (lf 11476983971) (lf 11476983971)) (node (lf 14698504331) (lf 124807724531780) (lf 14698504331) (lf 14698504331)) (lf 8523800679) (lf 100059182383109)) (node (node (lf 11142328850567594819598) (lf 1026920777310175286) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974708232082422267924) (lf 6789077440436839301140) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3293443) (lf 1135009369000722437))))) (node (node (node (node (node (lf 548875) (lf 112159112200268) (lf 548875) (lf 548875)) (node (lf 1450128) (lf 8412679167994082541622) (lf 1450128) (lf 1450128)) (node (lf 52232641470535) (lf 891809493175287828) (lf 52232641470535) (lf 52232641470535)) (lf 3383707)) (node (node (lf 5033287691) (lf 1035953267547095140) (lf 5033287691) (lf 5033287691)) (node (lf 3825639465) (lf 8486484170782192386124) (lf 3825639465) (lf 3825639465)) (lf 107598382910851810972958756) (lf 3506491)) (node (node (lf 14429642899) (lf 7516880940) (lf 14429642899) (lf 14429642899)) (node (lf 13356277955) (lf 124804099473422) (lf 13356277955) (lf 13356277955)) (lf 8389500973) (lf 3285391)) (node (node (lf 88255274414891845003001860) (lf 119854284357678) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5167996941) (lf 114361021456464) (lf 5167996941) (lf 5167996941)) (lf 7986667575) (lf 113258623778862))) (node (node (node (lf 1597603) (lf 1144026464464650316) (lf 1597603) (lf 1597603)) (node (lf 29140480991253) (lf 9372080996614564446262) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777753) (lf 101166881374240) (lf 1777753) (lf 1777753)) (lf 3195157)) (node (node (lf 43433863553039) (lf 1144040758250029158) (lf 43433863553039) (lf 43433863553039)) (node (lf 94905178124557991190806554) (lf 9298185947122674466894) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 108203214782563297027211302) (lf 3227975)) (node (node (lf 12416393367) (lf 1144040757645852716) (lf 12416393367) (lf 12416393367)) (node (lf 56630687948871) (lf 124806382141462) (lf 56630687948871) (lf 56630687948871)) (lf 16040911055) (lf 3391869)) (node (node (lf 819747502366670982) (lf 9371783757939645825076) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535523139599) (lf 936852083230507068) (lf 44535523139599) (lf 44535523139599)) (lf 17248985273) (lf 918833285130780677))) (node (node (node (lf 1237127) (lf 119852807913477) (lf 1237127) (lf 1237127)) (node (lf 103916265447573) (lf 981886979388637242) (lf 103916265447573) (lf 103916265447573)) (node (lf 137453651968154) (lf 855775194974240806) (lf 137453651968154) (lf 137453651968154)) (lf 3277089)) (node (node (lf 14026940559) (lf 138546786975788) (lf 14026940559) (lf 14026940559)) (node (lf 8389107765) (lf 1144040757645852756) (lf 8389107765) (lf 8389107765)) (lf 15638241481) (lf 3227993)) (node (node (lf 14698373275) (lf 981884780365135918) (lf 14698373275) (lf 14698373275)) (node (lf 5973286981) (lf 124807186710560) (lf 5973286981) (lf 5973286981)) (lf 2007267) (lf 138547525812229)) (node (node (lf 11879653541) (lf 9298122882434240004148) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434573) (lf 140752723689542) (lf 62127843434573) (lf 62127843434573)) (lf 2089211) (lf 918834388467810358))) (node (node (node (lf 1187973) (lf 981902375571374166) (lf 1187973) (lf 1187973)) (node (lf 105015777091763) (lf 9298194943326812946490) (lf 105015777091763) (lf 105015777091763)) (node (lf 2097368) (lf 140750643134532) (lf 2097368) (lf 2097368)) (lf 3359023)) (node (node (lf 1220629) (lf 963872580610506796) (lf 1220629) (lf 1220629)) (node (lf 69823216705591) (lf 1144034160576168026) (lf 69823216705591) (lf 69823216705591)) (lf 1958115) (lf 3457381)) (node (node (lf 12819062935) (lf 963883575726948398) (lf 12819062935) (lf 12819062935)) (node (lf 5302231115) (lf 846767996055027750) (lf 5302231115) (lf 5302231115)) (lf 8389566517) (lf 126450682658821)) (node (node (lf 59926403915789) (lf 918834385179476022) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 882802293383659532) (lf 6107619411) (lf 6107619411)) (lf 1153061709118619886) (lf 927843783054671879)))) (node (node (node (node (lf 1204357) (lf 981896877879017548) (lf 1204357) (lf 1204357)) (node (lf 3691421747) (lf 8486484158687564480566) (lf 3691421747) (lf 3691421747)) (node (lf 103367511405016791359471638) (lf 140749300727828) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260681)) (node (node (lf 10403045515) (lf 1135032459349426276) (lf 10403045515) (lf 10403045515)) (node (lf 12416639157) (lf 9298194953222417596492) (lf 12416639157) (lf 12416639157)) (lf 130307766132901) (lf 3408193)) (node (node (lf 1253401) (lf 1035945568885194796) (lf 1253401) (lf 1253401)) (node (lf 1613893) (lf 124804502126612) (lf 1613893) (lf 1613893)) (lf 16980484301) (lf 3457393)) (node (node (lf 1026913085091496068) (lf 1144039658134208558) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5167947789) (lf 17181311075) (lf 5167947789) (lf 5167947789)) (lf 2023607) (lf 125351036829701))) (node (node (node (lf 172037) (lf 963883579015348302) (lf 172037) (lf 172037)) (node (lf 33538661720085) (lf 8043699252721969889338) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549287205720621080) (lf 11811930144) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3162391)) (node (node (lf 13892722831) (lf 139646903238768) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029098) (lf 981902372551442516) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 9076870068535266394310) (lf 3457357)) (node (node (lf 14564139161) (lf 819754091852234798) (lf 14564139161) (lf 14564139161)) (node (lf 127007486189767) (lf 1022435872735952918) (lf 127007486189767) (lf 127007486189767)) (lf 1657386792662171728) (lf 3539325)) (node (node (lf 1035927981061849222) (lf 9298077846437966217268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232104534031) (lf 124807186989116) (lf 52232104534031) (lf 52232104534031)) (lf 17248886969) (lf 98964972666932))) (node (node (node (lf 335877) (lf 125353251864660) (lf 335877) (lf 335877)) (node (lf 9002857885867424759972) (lf 1135009369000935482) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389353557) (lf 101166881685560) (lf 8389353557) (lf 8389353557)) (lf 3195173)) (node (node (lf 1204243) (lf 981883680853491756) (lf 1204243) (lf 1204243)) (node (lf 139100906021045) (lf 981902374027870294) (lf 139100906021045) (lf 139100906021045)) (lf 893027) (lf 3391835)) (node (node (lf 14698111115) (lf 1144014369366392878) (lf 14698111115) (lf 14698111115)) (node (lf 7047159881) (lf 124809065988128) (lf 7047159881) (lf 7047159881)) (lf 2023635) (lf 102258474057733)) (node (node (lf 15637815465) (lf 9298194940028278063156) (lf 15637815465) (lf 15637815465)) (node (lf 62127843418129) (lf 140752723837016) (lf 62127843418129) (lf 62127843418129)) (lf 14020088513050675347516) (lf 1026920779524898870))) (node (node (node (lf 1253521) (lf 1135024762163740679) (lf 1253521) (lf 1253521)) (node (lf 101717107859607) (lf 927853680941187148) (lf 101717107859607) (lf 101717107859607)) (node (lf 811075) (lf 140751985311832) (lf 811075) (lf 811075)) (lf 3522863)) (node (node (lf 10182981059645284720644) (lf 1135009369000722476) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 140200551866551) (lf 1135032458745348196) (lf 140200551866551) (lf 140200551866551)) (lf 1859755) (lf 3408231)) (node (node (lf 12751945878) (lf 1144027563506122798) (lf 12751945878) (lf 12751945878)) (node (lf 13758980291) (lf 1044959919260631078) (lf 13758980291) (lf 13758980291)) (lf 2072821) (lf 138547391594540)) (node (node (lf 11068532865973856059404) (lf 918834387058524214) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14698569923) (lf 140749300662284) (lf 14698569923) (lf 14698569923)) (lf 1148555360443678910) (lf 102260219002887)))) (node (node (node (node (lf 1204359) (lf 1035940071326973957) (lf 1204359) (lf 1204359)) (node (lf 12550840499) (lf 8486529194683838267446) (lf 12550840499) (lf 12550840499)) (node (lf 135804250415255) (lf 882786897133862932) (lf 135804250415255) (lf 135804250415255)) (lf 3244301)) (node (node (lf 1155085) (lf 1144039658738401380) (lf 1155085) (lf 1155085)) (node (lf 12416622745) (lf 113257214541902) (lf 12416622745) (lf 12416622745)) (lf 9003074085041039229092) (lf 3547567)) (node (node (lf 5972893719) (lf 119854284357676) (lf 5972893719) (lf 5972893719)) (node (lf 97926681115941660810297348) (lf 846758100450377748) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7584210991) (lf 3391859)) (node (node (lf 1368103) (lf 139646433361966) (lf 1368103) (lf 1368103)) (node (lf 1062963875027697860) (lf 1022420481854636088) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16577781975) (lf 8926396462))) (node (node (node (lf 1220741) (lf 113258624057422) (lf 1220741) (lf 1220741)) (node (lf 93091568025198314593337364) (lf 9298077849736501100602) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777817) (lf 882802294994272292) (lf 1777817) (lf 1777817)) (lf 3326231)) (node (node (lf 1140973581) (lf 1144052852273938439) (lf 1140973581) (lf 1140973581)) (node (lf 1548349) (lf 1035947767908483156) (lf 1548349) (lf 1548349)) (lf 1908841) (lf 3244369)) (node (node (lf 1270064576834265106) (lf 981883680853491758) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8486466154191170060422) (lf 846761398985261082) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 958563) (lf 3441023)) (node (node (lf 7046766631) (lf 9371873829932193398836) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967751) (lf 1022435875420307518) (lf 131405666967751) (lf 131405666967751)) (lf 1153056760913526968) (lf 1035926877187244037))) (node (node (node (lf 335897) (lf 8926396500) (lf 335897) (lf 335897)) (node (lf 9002857885867424645268) (lf 963872582355566650) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364451415) (lf 103365904941116) (lf 69825364451415) (lf 69825364451415)) (lf 3309863)) (node (node (lf 10134659219) (lf 918834384642424876) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 9298194958719975735382) (lf 1564735) (lf 1564735)) (lf 909355) (lf 3162463)) (node (node (lf 12684845197) (lf 102262098051118) (lf 12684845197) (lf 12684845197)) (node (lf 15638012103) (lf 124806382256164) (lf 15638012103) (lf 15638012103)) (lf 2056371) (lf 113258757996588)) (node (node (lf 3020251171) (lf 9372080995515052818484) (lf 3020251171) (lf 3020251171)) (node (lf 14027448521) (lf 792714907673067532) (lf 14027448521) (lf 14027448521)) (lf 1153060609606975676) (lf 1135007169977434117))) (node (node (node (lf 1646745) (lf 119855693824090) (lf 1646745) (lf 1646745)) (node (lf 9076653869361651925158) (lf 112157702914124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859779) (lf 7969876248729490063420) (lf 1859779) (lf 1859779)) (lf 3473719)) (node (node (lf 1237015) (lf 1026932871938015276) (lf 1237015) (lf 1237015)) (node (lf 4228358201) (lf 1144040757645934694) (lf 4228358201) (lf 4228358201)) (lf 7584194661) (lf 3228009)) (node (node (lf 2617548835) (lf 138546787287086) (lf 2617548835) (lf 2617548835)) (node (lf 14698537163) (lf 124807187660860) (lf 14698537163) (lf 14698537163)) (lf 16980549813) (lf 98959536537605)) (node (node (lf 11142112669538808283150) (lf 9298086854736732602422) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5973385237) (lf 96766552965134) (lf 5973385237) (lf 5973385237)) (lf 2105597) (lf 1026922978548154426)))) (node (node (node (node (lf 1335435) (lf 1135019265209892940) (lf 1335435) (lf 1335435)) (node (lf 12550824099) (lf 9298194941127789690934) (lf 12550824099) (lf 12550824099)) (node (lf 972895731106496662) (lf 855766398881218582) (lf 972895731106496662) (lf 972895731106496662)) (lf 3244303)) (node (node (lf 13758472331) (lf 1135033558861054054) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550665770) (lf 9298122896727891165262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1892455) (lf 3293509)) (node (node (lf 3825475609) (lf 125351842578476) (lf 3825475609) (lf 3825475609)) (node (lf 8412634141899923931268) (lf 124804502634516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523735119) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 7527109350565335220276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 855787289937690684) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17249001657) (lf 139646903238702))) (node (node (node (lf 188423) (lf 1144027564110495822) (lf 188423) (lf 188423)) (node (lf 101716973740181) (lf 8412643141396086767674) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909840411) (lf 1153029267752779812) (lf 52232909840411) (lf 52232909840411)) (lf 3277083)) (node (node (lf 5435957261) (lf 117653515911212) (lf 5435957261) (lf 5435957261)) (node (lf 33539064504365) (lf 125351842578516) (lf 33539064504365) (lf 33539064504365)) (lf 13282128667113555558440) (lf 3490133)) (node (node (lf 1532059) (lf 837769590141796398) (lf 1532059) (lf 1532059)) (node (lf 5436416071) (lf 124805710135328) (lf 5436416071) (lf 5436416071)) (lf 811059) (lf 9060057093)) (node (node (lf 11342766245) (lf 98963563380788) (lf 11342766245) (lf 11342766245)) (node (lf 1071971074416656526) (lf 140752723673156) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1040507) (lf 1135006071070359604))) (node (node (node (lf 1187975) (lf 139646433132549) (lf 1187975) (lf 1187975)) (node (lf 34638307581975) (lf 981886980865081402) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576329145188302926) (lf 104465416568894) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3440941)) (node (node (lf 10403111059) (lf 1135007169977434156) (lf 10403111059) (lf 10403111059)) (node (lf 4228309039) (lf 9298185953719744233562) (lf 4228309039) (lf 4228309039)) (lf 1958125) (lf 3514795)) (node (node (lf 12617728140) (lf 963882476215304238) (lf 12617728140) (lf 12617728140)) (node (lf 14564335817) (lf 1044959919126413348) (lf 14564335817) (lf 14564335817)) (lf 9224480056518695862450) (lf 119852807585797)) (node (node (lf 12550758563) (lf 8412553067204515938358) (lf 12550758563) (lf 12550758563)) (node (lf 941365585509941392) (lf 792723703766220812) (lf 941365585509941392) (lf 941365585509941392)) (lf 14093884496544902529086) (lf 918836583665713157))) (node (node (node (lf 1812045835) (lf 1144034160575987717) (lf 1812045835) (lf 1812045835)) (node (lf 1515577) (lf 8486466156383682871372) (lf 1515577) (lf 1515577)) (node (lf 57731139018789) (lf 8560226107782356140102) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)) (node (node (lf 12282175639) (lf 1135020364117164076) (lf 12282175639) (lf 12282175639)) (node (lf 175926021685304) (lf 124803965255692) (lf 175926021685304) (lf 175926021685304)) (lf 8389501029) (lf 3359083)) (node (node (lf 12013854883) (lf 117655261069358) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 107763951689796) (lf 1679437) (lf 1679437)) (lf 8523800663) (lf 100064484048942)) (node (node (lf 91277957943849737030778894) (lf 100063075008566) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 828743699054985236) (lf 1761367) (lf 1761367)) (lf 3416479) (lf 1135009369605242938))))) (node (node (node (node (node (lf 286739) (lf 963882476215304197) (lf 286739) (lf 286739)) (node (lf 11879645328) (lf 8486466144289054965814) (lf 11879645328) (lf 11879645328)) (node (lf 52232641372183) (lf 936845489449074708) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 5033385995) (lf 125351842578437) (lf 5033385995) (lf 5033385995)) (node (lf 3825639449) (lf 9298140910026889052236) (lf 3825639449) (lf 3825639449)) (lf 107598678058756990325784612) (lf 3522875)) (node (node (lf 118209782145171) (lf 138546787287084) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 1022408384407977998) (lf 14161584323) (lf 14161584323)) (lf 7315497005) (lf 3375473)) (node (node (lf 125906229436579) (lf 1135026961187029038) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436448837) (lf 11811971166) (lf 5436448837) (lf 5436448837)) (lf 2089207) (lf 5637521413))) (node (node (node (lf 7158066364012550996100) (lf 1144026463994478599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538930286629) (lf 7600977394952135344186) (lf 33538930286629) (lf 33538930286629)) (node (lf 12691760790363645214744) (lf 103365904662560) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3277077)) (node (node (lf 9961448974183116652550) (lf 138546787516421) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105016045559987) (lf 9298194954321929224270) (lf 105016045559987) (lf 105016045559987)) (lf 131407277777095) (lf 3260743)) (node (node (lf 14563877015) (lf 138546787516460) (lf 14563877015) (lf 14563877015)) (node (lf 98530627489893313900199942) (lf 846759199962005526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 17114718415) (lf 3416479)) (node (node (lf 1035920284480454790) (lf 918833285667848244) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 52232238784583) (lf 972880880249536572) (lf 52232238784583) (lf 52232238784583)) (lf 16443580633) (lf 918833288956182580))) (node (node (node (lf 1368199) (lf 119855693643860) (lf 1368199) (lf 1368199)) (node (lf 101716973625493) (lf 1026922976333430842) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126020317460381850) (lf 846777896827060280) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293473)) (node (node (lf 11879456909) (lf 139646432821292) (lf 11879456909) (lf 11879456909)) (node (lf 8389107757) (lf 138546787516500) (lf 8389107757) (lf 8389107757)) (lf 15638241449) (lf 3277145)) (node (node (lf 12550627475) (lf 1026920777309929518) (lf 12550627475) (lf 12550627475)) (node (lf 7047028805) (lf 124807723647008) (lf 7047028805) (lf 7047028805)) (lf 2007251) (lf 8925855788)) (node (node (lf 12416524453) (lf 8486529193584326639668) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434569) (lf 1044959922079203408) (lf 62127843434569) (lf 62127843434569)) (lf 2056411) (lf 100061195714565))) (node (node (node (lf 1253509) (lf 1026938369496236039) (lf 1253509) (lf 1253509)) (node (lf 105015777091751) (lf 1135009369001164858) (lf 105015777091751) (lf 105015777091751)) (node (lf 2097360) (lf 140750777352262) (lf 2097360) (lf 2097360)) (lf 3408175)) (node (node (lf 46732801155093) (lf 981886979388424236) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705583) (lf 9372081016405773746266) (lf 69823216705583) (lf 69823216705583)) (lf 1958091) (lf 3506533)) (node (node (lf 12819062927) (lf 981897974504865838) (lf 12819062927) (lf 12819062927)) (node (lf 6107537483) (lf 1022420480646676518) (lf 6107537483) (lf 6107537483)) (lf 7852564565) (lf 7516553221)) (node (node (lf 11068316684945203691532) (lf 7896125297933001785398) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14698602707) (lf 891809492638416908) (lf 14698602707) (lf 14698602707)) (lf 9445881521099734106302) (lf 927843786880041018)))) (node (node (node (node (lf 1335429) (lf 981896878013235276) (lf 1335429) (lf 1335429)) (node (lf 3959857203) (lf 981884781841825846) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038389123694614) (lf 7231970434992514236436) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3293449)) (node (node (lf 11476787339) (lf 1135032458745249799) (lf 11476787339) (lf 11476787339)) (node (lf 12416639145) (lf 1135019264605814860) (lf 12416639145) (lf 12416639145)) (lf 134705812644005) (lf 3440961)) (node (node (lf 1677910037) (lf 117655261069356) (lf 1677910037) (lf 1677910037)) (node (lf 55531042086981) (lf 1022407285298987028) (lf 55531042086981) (lf 55531042086981)) (lf 7584211047) (lf 3482023)) (node (node (lf 8412526037914533249156) (lf 126451354222638) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827885064449117683724) (lf 17181728944) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17114783975) (lf 125353251864622))) (node (node (node (lf 303109) (lf 981897977524863054) (lf 303109) (lf 303109)) (node (lf 64324987297813) (lf 8412634134196832010298) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777879) (lf 17181311008) (lf 1777879) (lf 1777879)) (lf 3211543)) (node (node (lf 13892706443) (lf 139647037456496) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029082) (lf 117655261069396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9076870068535266394278) (lf 3490125)) (node (node (lf 972878684850667668) (lf 918833285130780718) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 127008023109831) (lf 124804636852246) (lf 127008023109831) (lf 127008023109831)) (lf 1657386792662138960) (lf 3359103)) (node (node (lf 1384489) (lf 9371864822732938641460) (lf 1384489) (lf 1384489)) (node (lf 52232104501263) (lf 1044938474623098940) (lf 52232104501263) (lf 52232104501263)) (lf 17248755897) (lf 1026919677798285317))) (node (node (node (lf 204817) (lf 125353386082388) (lf 204817) (lf 204817)) (node (lf 9002857885867424759956) (lf 1144016568389894202) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389353549) (lf 140749837828152) (lf 8389353549) (lf 8389353549)) (lf 3309861)) (node (node (lf 1543675923) (lf 1026919677798285356) (lf 1543675923) (lf 1543675923)) (node (lf 16980091067) (lf 9298140915524447191126) (lf 16980091067) (lf 16980091067)) (lf 892971) (lf 3440987)) (node (node (lf 14698373275) (lf 918836583665713198) (lf 14698373275) (lf 14698373275)) (node (lf 13490512069) (lf 15234482208) (lf 13490512069) (lf 13490512069)) (lf 2023603) (lf 102263507337260)) (node (node (lf 15637881001) (lf 9371981916323250487348) (lf 15637881001) (lf 15637881001)) (node (lf 12396576851988690042896) (lf 127558583386206) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 141304224653501) (lf 1035927976698888197))) (node (node (node (lf 1384593) (lf 1135024762902249558) (lf 1384593) (lf 1384593)) (node (lf 100617327796375) (lf 9298086866831360507980) (lf 100617327796375) (lf 100617327796375)) (node (lf 811043) (lf 17181311070) (lf 811043) (lf 811043)) (lf 3424565)) (node (node (lf 12147925139) (lf 1144016568389681196) (lf 12147925139) (lf 12147925139)) (node (lf 17114325179) (lf 1144039658134306916) (lf 17114325179) (lf 17114325179)) (lf 1663147) (lf 3424615)) (node (node (lf 12751945870) (lf 119852807913518) (lf 12751945870) (lf 12751945870)) (node (lf 14698520779) (lf 140752723427366) (lf 14698520779) (lf 14698520779)) (lf 2007269) (lf 138546786959367)) (node (node (lf 90673421238057828838834188) (lf 9298077847537477845046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569875) (lf 1153029266142167052) (lf 14698569875) (lf 14698569875)) (lf 17249067261) (lf 981886979388424197)))) (node (node (node (node (lf 1335431) (lf 112157702848517) (lf 1335431) (lf 1335431)) (node (lf 12148170915) (lf 1026920778115612726) (lf 12148170915) (lf 12148170915)) (node (lf 118211661586583) (lf 828744798566613014) (lf 118211661586583) (lf 118211661586583)) (lf 3293453)) (node (node (lf 42332338626571) (lf 126451354222597) (lf 42332338626571) (lf 42332338626571)) (node (lf 833265998702641304) (lf 1135020364117213262) (lf 833265998702641304) (lf 833265998702641304)) (lf 8707908163813707907236) (lf 3178821)) (node (node (lf 2214797333) (lf 1135026961187029036) (lf 2214797333) (lf 2214797333)) (node (lf 125907840311491) (lf 1022420479438716948) (lf 125907840311491) (lf 125907840311491)) (lf 8523735143) (lf 3424627)) (node (node (lf 56628540203047) (lf 1144052852273938478) (lf 56628540203047) (lf 56628540203047)) (node (lf 936861435992506508) (lf 1022421581366280248) (lf 936861435992506508) (lf 936861435992506508)) (lf 16577781943) (lf 138546786975749))) (node (node (node (lf 1351813) (lf 113258758275150) (lf 1351813) (lf 1351813)) (node (lf 93091568025196665124454420) (lf 9371864826031473524794) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6376087627) (lf 936845490522816548) (lf 6376087627) (lf 6376087627)) (lf 3162395)) (node (node (lf 2214731791) (lf 1144052852877934716) (lf 2214731791) (lf 2214731791)) (node (lf 4094124085) (lf 119854284357716) (lf 4094124085) (lf 4094124085)) (lf 62129454243941) (lf 3260753)) (node (node (lf 1270064576834265098) (lf 1026919677798285358) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8486466157489772093574) (lf 1022420479841370138) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 958515) (lf 3473791)) (node (node (lf 3825541157) (lf 963869282075836468) (lf 3825541157) (lf 3825541157)) (node (lf 114912858267791) (lf 1044959920871243838) (lf 114912858267791) (lf 114912858267791)) (lf 1153056760913395896) (lf 1035926879268028468))) (node (node (node (lf 598041) (lf 138546787287045) (lf 598041) (lf 598041)) (node (lf 1499191) (lf 9298122885732774887482) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 140750106263612) (lf 69825364451407) (lf 69825364451407)) (lf 3326247)) (node (node (lf 10403094675) (lf 100061195714604) (lf 10403094675) (lf 10403094675)) (node (lf 4228341815) (lf 1135024762163953750) (lf 4228341815) (lf 4228341815)) (lf 811051) (lf 3244383)) (node (node (lf 12684796045) (lf 1135009369000722478) (lf 12684796045) (lf 12684796045)) (node (lf 14027399365) (lf 1022418281489170468) (lf 14027399365) (lf 14027399365)) (lf 1859795) (lf 5637505029)) (node (node (lf 3959791659) (lf 7527109351664846848054) (lf 3959791659) (lf 3959791659)) (node (lf 14027448465) (lf 7674512144379207122956) (lf 14027448465) (lf 14027448465)) (lf 1139548161054703804) (lf 1135007170581987382))) (node (node (node (lf 1646761) (lf 1135026961187028997) (lf 1646761) (lf 1646761)) (node (lf 9076653869361651925142) (lf 1135019264605585484) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1859747) (lf 7674737355146901635140) (lf 1859747) (lf 1859747)) (lf 3211577)) (node (node (lf 10256632912558071889926) (lf 112157702848556) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4228358177) (lf 9372081023002843512934) (lf 4228358177) (lf 4228358177)) (lf 8389533805) (lf 3260777)) (node (node (lf 11208532131) (lf 139646433132590) (lf 11208532131) (lf 11208532131)) (node (lf 13893197963) (lf 104465416609854) (lf 13893197963) (lf 13893197963)) (lf 16443547829) (lf 98964972404782)) (node (node (lf 11142328850567594852390) (lf 963870381587464246) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972254741) (lf 140749300678670) (lf 48933972254741) (lf 48933972254741)) (lf 3162371) (lf 1035930177802911802)))) (node (node (node (node (lf 1597579) (lf 1135019264605519879) (lf 1597579) (lf 1597579)) (node (lf 12550824083) (lf 9371981917422762115126) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068054) (lf 846773497304154138) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3260687)) (node (node (lf 13758505101) (lf 1135033558256893959) (lf 13758505101) (lf 13758505101)) (node (lf 94905178124558541550665754) (lf 9371909873022863589454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 57731273252903) (lf 3342661)) (node (node (lf 5972959257) (lf 1135032458745249836) (lf 5972959257) (lf 5972959257)) (node (lf 1026930679425286276) (lf 1044959918052671508) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523735087) (lf 3187075)) (node (node (lf 127004935774371) (lf 837768492375031860) (lf 127004935774371) (lf 127004935774371)) (node (lf 1062963875027648652) (lf 1022421581634715708) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16577798361) (lf 139647037456430))) (node (node (node (lf 319495) (lf 117653516222469) (lf 319495) (lf 319495)) (node (lf 103915996995749) (lf 927843785336537146) (lf 103915996995749) (lf 103915996995749)) (node (lf 104576584825607806998102042) (lf 936845490657034278) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3178785)) (node (node (lf 5436088337) (lf 119852807602220) (lf 5436088337) (lf 5436088337)) (node (lf 68723570860085) (lf 1144039658134208596) (lf 68723570860085) (lf 68723570860085)) (lf 15638257893) (lf 3424599)) (node (node (lf 1794203) (lf 918834384642424878) (lf 1794203) (lf 1794203)) (node (lf 5973286983) (lf 15235153952) (lf 5973286983) (lf 5973286983)) (lf 679987) (lf 112159246352389)) (node (node (lf 11879653543) (lf 1135006070466052148) (lf 11879653543) (lf 11879653543)) (node (lf 1071971074416623758) (lf 1022435875957178438) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1007707) (lf 1144013270325116980))) (node (node (node (lf 1253511) (lf 139646903238740) (lf 1253511) (lf 1253511)) (node (lf 93696104730989123407855654) (lf 9298140900131284402234) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1576329145188270158) (lf 140750240481342) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3457325)) (node (node (lf 12013723795) (lf 1144014369366392876) (lf 12013723795) (lf 12013723795)) (node (lf 8523341879) (lf 1035947768579670106) (lf 8523341879) (lf 8523341879)) (lf 1941731) (lf 3375461)) (node (node (lf 103364428988556) (lf 1035940071326973998) (lf 103364428988556) (lf 103364428988556)) (node (lf 15638077641) (lf 140752723410980) (lf 15638077641) (lf 15638077641)) (lf 2007157) (lf 125351036813317)) (node (node (lf 12550758539) (lf 837769593765707830) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 7674584201973245181964) (lf 1728595) (lf 1728595)) (lf 14093884496544902398014) (lf 918836587491065914))) (node (node (node (lf 2885787659) (lf 1144034160575987719) (lf 2885787659) (lf 2885787659)) (node (lf 3825655861) (lf 963882477960216652) (lf 3825655861) (lf 3825655861)) (lf 64328208785445) (lf 3391803)) (node (node (lf 14429659287) (lf 117653516222508) (lf 14429659287) (lf 14429659287)) (node (lf 1441185969646010400) (lf 124806382059532) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 7315693645) (lf 3391851)) (node (node (lf 8338730055520019054755) (lf 1135024762163740718) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436448843) (lf 124807858749510) (lf 5436448843) (lf 5436448843)) (lf 8523800631) (lf 100059182383111)) (node (node (lf 11879645328) (lf 1135007169977679926) (lf 11879645328) (lf 11879645328)) (node (lf 52232775721031) (lf 792723704303091732) (lf 52232775721031) (lf 52232775721031)) (lf 3482023) (lf 1135009369000722439))))))
set_option maxRecDepth 524288 in
private def p21691 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac62e482b0993316ec64c449788e2125a24dc4710935175e2e185d68ba7170c2e945d18b8617426cfc5bb1b3d364e01b8d928da3011c36845f78bee0022048c09109e136a612d8c1a9b4f0cd423a830b0ab9369627681df03ba15741f5c3e907d6009a049c4ed0125356e08d80311ab5024e275809319d5128e28b84a287670ecc18483329b4715142a585b29b4314040c181e89b3f16fc2de8ae69b3b15ec2be8ad49b2b0a446ca4d9b820210c26a9c01f06ee354a6afc4331abd36662a785491b2f16cc2da812d052d10c6218841c9b2b0a3c03c4d9380c2005c0c74d91808a011c13d4d7f8b1a0a4407e82768d0f1a1c34a8d7e9a1f16ec6874d8d88d6146c2c18d8c9b1f076c3f5c2e70fd536360cb84a28fd7147c397c5bb0e5d19f63ef84510fd51816302867c8cd319a40fb4d8b8ac213f42e6c5bb0b99197e387865e9b130b2c6c3c035006e15c46524ccd83b6349a64bc1db192d1cbe2e68ccd0e5d1ac638786b09b0b0b8416d87809b0711542ed4d0f9a1e19f26c0c72d0d260bf267fc5bb19fe17326adc3f71ab535e60c18d789ae715c46b94d7f8e7633f26bec2150596094a6bdc1d70572349a6bcc56908d214040e982c3090607a46bbc6e30e3a19726bacccb0d0535ce01a8037042635ca332c7310cc935ce14682509ae3060c5ad4b6d83622db26aacd5500b535be655868a9adb162c21785b28dcb1c3c3724d6b8a2e1282305c71b0c16016a324c6b902e61a243244d698ac213f42348251049e060415a84830b9a359e371871d0e51359609280789ac7104c0b84d399a7210aa6b0c6c10c5b1c7c3164d5f886a01e238ac7270e2a1502306c60d00b535760b98acf959e18c26adcd5701d6356636186258e4218926abc345085935566a386088c27033c07c4137826e184a6a9c3350781352e16d8d4a8ce71c743394d518ad21c5e38e87170a811b1638d86c49a9f18fc30cc71f0c3134e63628acf8e36190a551caa31a722b3a551c45508b22a8a6a6c2db05be27826a5c2d9132d35262258a928d671acc6a3c7210c25351608482789a870b0415f87488c4f0d742d9460d8c1a03ac38286269a83072c0ff48959126225403c4d3f818a01e269ecc8705f934ee09680789a73115c54e4d3783ae0b041504d35822604842054d298b8e111422184e71a5134ce10f821d06d9179e2e2858f0a46179a35fc71d0d7d34c628884550afa33da697c0cb00f134b634a86868ceb19d4378c70f0de119ae26d866b0d0533462e082e519a11cbe397867d0bbb16f42ee853b053934ae65587229a5315342f64d278b820b5c6684cd788d6335a692c57b0a2e176a691c3250941348625b852a9a3f0b1c1804d1d86d60e5268dc35b00f133ce2e48c810562320c10e821f19e5346631f86378e3e18da662ccc500b532062e484ef03ba077c6404d178c8619e638d86788cf71b6433d4d1587ca102a302c6050cb11c0638084da9a2716442f24cf18b7615f42ef44498b92156c10e821f19e21122392c5c9028a111422184ef0ab60aca2fec5fd0e4934461e2852c9a1f181439185cc9a1b04f468246cb8e621b2a2f0c5bd0bc1342e28e85e09a131c94393868c9a0f15fc2ef4cd38b92086c6694d058b92086c17582ae9a07172417785ec840b33343324201840a01bc1004c8f8b92053c64744218e0e14b220ec4210a9a1072680c51f0b7a15fc17485dc86e70ddc1b9802699ff19b467ec5bd0af6145c2ee44a588d6129267dc4730a4a0cbc2ca84b299f3070c0de849499ef32342ed46fd8c0a1bf426d46ff89b607dc37f87270ccd1b462398477034d180630086d099eb1c9c3664cf386f633c61bc802686db0dc41b68026995332a43664cef89f61cbc30287070a5533b6377873499d711d423b802699d315f422c85da8d5b1c3c3564ce7828e052c0134ce58e4a1c9c3844ce3990a1c1a670c4fb19b214ac33287310e0d337e2888cdd8b7a177266dc599021209da336cccd0e5d180e301866c8bff16f42ff46698cd21bbe38e86ee99b3074c0fb4c8b9916136a66bc3250949335606382068bff074c17085fe8cd71c3c38045ff8bc61cdc2ff866b03ed334e17582ac99a3084414e440987c210222edc5bd0bb5333e0ed81f6999b1cc43914ccb8e1e19aa664c66b0e1e1cda663c0d501e5069602381a4998b1c143064255806e06f40bb818e8497092c2a482549987189409bc7210c8104d61f3844281b704dc000813481b3036c06c855c998308541564cbf842609da65ec035025201e265dc177031932e62b8824e996f0d3c1a88394996b011c0e08078996701241aa8078996315c4129464d8e421932657c1bd008e05dc0d446a18e3e1a82656c3d900f105361af8078829305240a6802699571cc433e4ca98bfa1cca64ac4690ad2140464a4ca78212107a652c21504a5124e238849299471cec18086938c061a4a650c317004d327e2e383e706ea110264cc5650a0a0b242e64c938b7a327a33fc5bd193218143918c930cfe17f43998c9f8bbe178429984cb0b99324e14f8537192532763998c9b8e4e19fa64cc5bd0cfa1cbc14f853b0bbd325e107829c992b060c2444c938542133c2e64c918a3e263a647c3e70891323626d873319171c9c37f4c898a3e0b8417e85dd190f1a2c642c7310e5d320e223855b0561320622383ed07de009a63fc5930bd9) (q (ReplayFast.packedGroup 6 0xe541ce84930192131c26280789cd312dc2404cbf8b1a0a3465f4e678aca0afc2e64e6599c6176a660c5c91981167e178810a81bf037c070859e9c7b38f418d459f8b4e167c2ae4e638216398607080df0ab9397e1938e5d8d56188272dc4dd09ce0e621cfc39f09c20e5a324c0bf0c920f3a72cc21d03ba0ac2188c33b060603ac72383108917190c0b94391805602f42fd431d89160e4418e4e5789c613bc1cd4e55848e03ca31ac57709350efe355863487770eec1df4e538a4617b2728c2e105b20b744f14e4f840230ba726c13f0885392e30a80989c931374273839a9c8f1a7c3154e4589ce13741ce4e4389ee159416285cc9c83084c7094e3f839a080a707c0c11c1d38f61e883309c7703141db80b09c7305e40c74e37891e063a71ac56f092938ce248831e9c630344075408f811e02c2713c22b1c4d38be317862501d538b621c86309c57000404c4e29819e03ac311862d0c25389e02b8059030a388c0764e25830a192e0cd86110c95388e32786288c77096c0ba819a8c3701ec0548e230c3518c6069813301f218c431d4e239a8e02622eecc8519561772710c68d0d16326c64285dc9c3f15642a582789c3b170470d86f90d061cdc2ee4e1b8a7214f470cccdd193b327414e4e17838e063270ac20d04fe08ca709c58d04e9346e01c8d1a9347268c15c88d09c230b0c15b88ec9c1f02240504e0d87e21572705c53b0539382606980f69c0f020c0544e0587ea03aa6a0c0c71a81380e32786089c030f941f08aba9bff14142b185cc8d131a2431a4dfd8af633f467687009bf7153c2ad841e9bf3076c0fc471f869e1c7a464c2c705760b1446444cd899a1c5a6fbc525034612ca6fac0e90c4a18ba6f9c51f0bc5376e1068dce9ac313fc6ed44299ac210a26f8c56d0b6537862c68de084c309fc10682609bdf086c2ae4de18ae237826f6c5250b2a0cbc2564deb830615a42414de989b20a926f3c2bf0e05379628f85e09bc7084c65c4de1851a16da6efc213051a09326eec5770ab9026e05d809a9ba3140c6e84ddb861e12226e6c2cb1b99330610a8da5198117ae6d282b0855b17a42f5854f055936ee2928dba9b6315bc6d84dd98b0e17a26ebc089004d375610685651b9d374e0cb81f69ba3141447b467599da36322c1c583032e363412fc67504bd373e23585830e2d373610a82ae8e4314843904dcb896a12ba6e4c60b0c39371e0e081aa855b13a41564dc589a2176a6e1c215049d33ce0a28cf29b830ae40eb82a09b7f08542ae4dbd86de11026d8c5891b6136ee19783b89b73163c29185e49b6f141416385cc9b6b15ac38b4db1897e12b425884dd19f236c40d24db38cda17326d8c177092936be18283309b5b1734695829e9b57070c0d24d6b8a1215cc2e843198a160c642494ca78ada329a6b4c1cf0991354e16582b0894706ec0d984a29a6f17e430d4d3189c21742691c3d106d60ee2683c5870bc9329e28685d0992f15b42da4c89839a1322641c3e708811cc62c387278a4e1792390c1d30df10eee27383ba8e3f0c1419a471d8b7635a238dc5bd1a611c660098d528e2716f4644470f8b02348a2ffc51f0bfd1c362e48c82894711ac25147058b32329a381c5c1192d184e01e86128e0311ac6b546fb8b8234da37bc51519b11bd62de8d0685431704150448188d21202074c02d01d1128623584a0830b00bc0c2431380620c4a188c03106210c560188314813300ac04c409b8056026a07cc03d01f103ee01e80fa81ef00f407b40a78076029a054c03b015102ae01d80aa833700fc0cd4199807e06620cec03f033903b601680ec81d700b4075432980820ca2195c04106550c9e02083268bbf16f42ef465b8e4e196a370c7270dc1183e398860e8dd71cc437546dd8e0a1bda30fc7050c3d1ade38286b68d4f1c1435346a58e361bd234dc71b0d3518c638d86308d2b1c6c35246638d2a198a35ec6dd0d791abe36e86ae8df31c3c38046e38e1e1c32337c71d0cdd1b6e38e86e28d131a2436d469f8d121a7a36cc6890df51ae634486b88d571a2435546d58db21be232ac6d90ca9193e36c864e8bf31c842fc46998e421a6231cc7210c7117de38f85f68ca31c7c36a46118e3e19422a0c7190a81183e389854089b71c0c26d405b8c22016a304c60f00b5181e304805a8bf7181c02d40098bf600222fcc5f900111b3639987270d9a10fa685c5bd1a150a762e0829c854b1704152429f8b820a7a151c5c10545178e2de85e2887f16fc21f448388d2120a243c469090d12162348484891311a424443b380920eca689c5c51a2506f60de81a499f311c467c4cc7806a331a674c51d19d104d62e38134998317246604cbb837a32ea0d3c047034d06a602381a8835b011c0d6433580920cd2199c04906650cc60248330866f012419b45e98b8a17a22f5c5c50bd517962e285e48bdb17142f64c7f8b8a31fa0d5c0470355063601b818c888b171c22244438b8e110a159c5c9056511062e38440888f171c22345d58b8617520bfc47702fd02c602180b0896711cc259410b808a042a050c033014103ce01a80f2892b11c424a449988e21262258c473096112be23984ae895b11cc256418b806e062a0c9c0370325063e01b818e832300dc0c8431d80720c7218dc03906350c7e01c831e864300e419042ad8b920ab2157c5c9055d) (ReplayFast.packedGroup 6 0xe41b642ed85da13a47b5c13d1ec53da62f982d51bde3d9e5128f6585ba265a650c187194137be2f988b7116611c42c6856f1bde1724165813d1ec6138c0ee81df1d520c1c0138e6102d93aa624d8ea903153d8e10d82eb05653d8616f8e9a9ebf3a0437e87069ebb12d429546698a3619a2056c0ad07753d1e27e856109050de628a8f4682930de40a48443088a0fbc1bd802686f30fb41bc8440995b0f6c6564f4981de056a334c1970cd23d227adc51105863b727acc2c303a636827abc2bb03b6362c6958d269eab0aec2e6872319560b6c2bf8d2709aa36ca79dc72309aa3cea7a9c42f07ce1c127a8c35506613d3e28d84b71e8d36f61f38dbc9947147c65185e09cfb074c73e81ec9e9b0b240e98c991b423d2e331872c9b6736cc66e4e679cce34ac6f34f49896e3632737c20f057a39ba735c56f1cd517ae2e485ea991b16f46464f3f89ee3cfa76bc1171dad015e05f8056849304a41244e3d86a238f26d2c5c91b49369e0248da699a315fc6684f33869a3cca77bc0bb1ded3cae27b8f2a9e8f13dc2954edf85723b7a717c0d31c5d3d1608881729c37134470d4ce18a2a338274dc5111d3507c608c81f09dcf02e47734ddd88e2377276dc1151db53d0e08b80ea8c3702d430d4e87818e3a1a789c1271e253cd61aa8f34863b0d7c18e43b586aa0ed271bc1c91c6d3c0e0e18f029cab04a472a4e41851a3902387c5190e1d37de2cb8df69e8307140c644a38af6128a6e8c4f71ba1184e08786128e0315ec3804ca78bea329a757c34f1d5d03060608eca84430bc41104e8d86b23b0a729c58f1ca536be1a78dae87670d441d941bd82ee06f265dc037197533461728e8d19a132362358c8d19f93cf615b8f3c9e7f36cc74d4f3d85b235bc3814f3b99560a7279cc4cb099e386279bc597096534ee0e58d3a9e271054085409186363c4c18f408f818602c40478090895b16242564f3589560cca702c42f0839046e068811b1c093cce0dd81210c153b5e1fc8ed69e6303140584f1981923c620a6c1cd0299129e0658e3e876b129c1da833299f30e4c77e41a799f2069a797c0cb040536fe2e48dbe8287050c796c14119d53cae6db8ce599ca14b2794c47508e6155c2a5841b1e4f0d44199461d816e187417080aa9e4b14540fc4f2385d63732790c46b0a1e1bf263fc50918fd3c7e39d85e0872f0e5c1cd850b1d5d39a627a8e689d43156c7504f1d830630c25b6c0cf16d93c6e1a18303074e09aa77dcd471df53c661c980a09d7f3afc25e4f1786623bac19a4f1580f602d404c4f138a16125277cc3a71df13c461a98078826f04dc04c4f0f8c8205ca786c351076e0cc2785ccc51e131b1c21546ab8d56016a783c35707260c6a782ccc50c8a05ca781c4ab03513c061ad831e9dff0d5419a4ddd8426377277ec305069e0c6a77dc07d01313bc608b8ef08b2316447704ef9867a0c9a717c1111aba03e25b6c10f1c5e2db277bc3ab0c353bd603d80b501513bce1a983309de3033c76b426b880e0c9a132c26b04ca1572777c1c91965015e31086190d7218fc1e7805702e5164e2c985e89ddb0e3404c424981e608f4124855c9dd714942574ee9822e38c2773c3ab015138ce1ad8e329dcb07cc0534ee380de01dc050801f06351836016860c9dc3149c2f64703856e0b643814edf85b6075c2ee4edd8afe0b7c13f8d3d19b90c461fc83109db7100c07c41f181a208ac07441e783ce133c0f8448f891e09526acc11101a6357407b442781a2046c1fa80eb1ab2109a76cc1b102ea0612714c10f1c513b5e0b98cc301d50536065814c9dab0bdc5ba4ed3851a2f02768c04501ba2c4e09d8cea844f089c5ab8b95045a2c4a767cb0d02362d32114c229023203a25b6c0cf01ed2d4e5a98b6d16b92c3e08f81171635089e7678b17044e2c3a767c22904562d6a5a9c1b9036a2d4a766c24717812c1e01f803b160d3b2e04480b09ab703446ad4429822a100421480f8826f04dc0b94bc188e211dc5e04b4788fa2d1a764c11101f13b1e020803d16553b162a58557083d0ef605683bc9d8711c423a831e9d8311c42398c89171d3afe36a86089d7b09f417e4ebb84b62c82759c0351d652c7e5ae8b1f04562e6a75cc47108e62afc56484b715893ade238847300c6018426446278a9615141af86269783071c0c74b2f97822f242018b2e9d6b06fc0d34eb381ae022c6754c7f8ae6175a110c52718fd05f60be82209d63049c209810a9d5f0c1418f4ead882e10642ae4eab838206a2663c123198d36ae2598dab09593aa624d81c909253a9e2ce85a50ab93a960a784491d413a8e1b784449d43053c64082b28893156c2244e9f82623a761f2843e85db0bb463f4e9b8afe337231ec1c70325187e30f863c84ef163413b4e99887e180439c8ce89d2f36cc2ed470f88d61c3a74ac5271a053a4e6db8ce51d013a4639586e30a511126223837b0891360e2be8d829d1f16346f74c8f991e053c27782b29bdf17246f74e8d9a5a1cec66e4e8b85be3372744c4b70a1e3a02743c1c503fd3a16084841c9d07337426a829c9d0313ec2954e7f870a07b273ec6fd0cb139ee0e481929cf30d6c1904e778a220b6c70e4e75897e16e26b7cd6f05f939ce2e285931ce3084c2ae4e6f83ae0a7268ec3d11a391b8637087089cdb321466e4219843203bc1274e6b8a16))) (q (ReplayFast.packedGroup 6 0x331c0ac80951ede074c4c4c44d13113e8e46f82dd118d3e862b78ea89aa708546a94f9f8696182a7cec45101cd3e4e16282c711a53e360e981e88cf70d2c1e746178cf6185a7c2c27f050d39f601f803b03f5209e2a4854f0b7113be07385f30ac6114422684ef104e262243ec3c31e5513be277887d1f1e28dc43fc2eb0e4921f628a84f710fa21fc73e85cd0e561cb4371869306f2284e296882385fa0c041a581bb017e047478244ef904626242778f8f146d13be0a28ea309de27c447d82cb050e09fc4d7482792b22bc44b1482389ee14545098f850b9a1cac39686e30d260de429682fd06020d2c05f811d037604fc0b98ea30c86208c413860a9f0b0ad41638ae711dd284e28a84f7142621f443f8e7d0b9a1cac39686e30d260de429682fd06020d2c05f828105063c1273ec2c7123137d66958db69bbb148437c4d29827e34a211ac27f046935560c081e89a9f011c02484b299c30b740cb86f68d671acc1e74cc3859633ca143cdb71a120a1a578c1451d452b9e0a284ee916b353c0b9463580fa02ec09b40f79bea03da26dccc302e50f2e2858496850f0b1c17e40e781ce17cc7cf85f509b627541e58287116222d41be892b1f420adc31a870289b717cc1e582870bea039c7cf8f8d09b62b9c49581d70bea22c445a837d132e0b6431a82a10d7704c47514691832a338226dcf8d0be60f2c14385f501ce3e7c49581d7116222d41be899705b218d414e853709b518d628a82d903ae13ec3418cab0cbe332c371868b03d23dbc6fc852d0a560bf418081b7016a3c541a5811d1aa9136e6ee851505b224ac0eb84fb116e22cc1be85c11af604bc14e8a250a7a082c31a8f9309b61aec0c081e90cb2197c33186fd0d221c441b482fd060214b42958aab823a0d2c32446bb89f615c471a8251096a131c07881571ebe32b41b1839a89b724ac7c9858d0262145427d857115e2136c73e815889b7145427d83e301ca055c7c28aab06d21c847af84db0d7612d433185b903d2109423e83fa9f2704c428a84fb02ba39f621d80951cf918d62c68515125613ec2b884dd09c2142c5788f931bbe09440ab8f9d15560da47af84db096a12dc3018af70c6a07da7cec3d1073e3abc1dc4f9395e224ac0c08cbb1f2612d425b84af15ed3e362f985f501ce3e7c15c892a884311ac7c643cb8bea2be2143c5f50842039c2f98f9f13aa0a1c549437586ea1112143c2b709f222c445a899705b2145479e8703050a0a1c3418cab19961b8c3458df90a5a0c0405c83cb1e09377616c827d051a35bc1088a24884317d407385f31f3e3e942f98a931f46039c7cf85c7125615c454988b71166265c100851508422bc47ce858d1bba0fb409f8149030e111427083d89f3b0bcc5bb8f9c8843265c0eb82b915261704234851509f204fc22283631cfa1bf41c584209f3b075c15c85c1144a35ec7ce86829f4b0b647d04fa38be6112c5734ddf8ae2377a7d0c5f5132d3e7e2fa8a6a825f0b640ed82a082030a2c0788101025d3e76283865f1cfe1be27cdc46b0a321be27ccc3e70ab9336e13e8cda9f2f009418b8ea89f2b04c41514f9389f6120c37486db0cc61c2c0f484d50a553e4632f81ec9f1f04fc7514dcb8a2a332c37186f71b963a027c6c5810e2d3e2e66586e303ee14ac6e5c1951b9535be0ed8d6f0539193e32780088b1f148c2c784ae9f13035c079431b86b20c6a1cbc3b9073e0d3c1cb4635832a12ba24ac3810a590f6631a8f8909290c7e1ec831e9f130d6c18d4f8789f213d45454f8587a20dac1cd4f838572245a7bfc2dd06013d9628386f881cf17cc0734d118a263442277c443088a156c27782b0994315dc6504d49856613a427785ed0a9a111a65bc0951edd19a662e84391841039e07385f515f23d947c18af112563dfc4ea8571042a265c0e98669051a093465d82eb1c8119a64cb88b7116633cc5738571042a2bc4512866915ee11cc2c48dbf1a9204f472c82b10bd6138c27484ef1b563abc65b830b1a3a0cc27c1c5f512562be40738af11eca3dfc16589d49eff13d42b38f7703062bdc2c48f7f091237ac186830f096a2a4c4cb85151eb2196433186650e221bdc2968195078612bc7c0c4dd09ce0e527bfc6e90cc63d644cb4f7d86b20c7a347c5150a55039e7b280e718fe1a3a7bdc4bf1b3f16242574ca18a16124c65084949a0b061c013468f925622dc4598cf3027a367c5738d0507c61a3c4ea8e59116e22cc0ad815d08962a4c04e80ef01e20db401383171cd51a3e2b582c30d1d039e16580e69ef3016c35c83ce8d1f289413f820d05fa1a3c3378dcf1c2a2bdc0c08f678ade12fc6d88def892a12641a783050a160c6a073c2b508f23d9416788b511622be449589d51bde289407389969d7f0d2c75f4def85d637ba073c1d30a2a15ac27d827f041a0bf4348868f0cbe332c371866f1ede07a40fb852d0a5608d405e81b9032e0d2c0738ebe9ecb17cc7b285f51ecd3dd609580f29e3b0b0c78e4f658be63d927b4c4e7088d3d961678af91ed20b2c4958af113aa3d945128f75132d3dde27a84b71d121b846f54f75830613d42b385151eb2197433186db0e2204f4244852d1ec60c3418783c309c613bc1ca8a929ee30f0c1cf4f699ee23da27b9c045008605c27b8c2cf18fd3da67b485f31ecf34347b34f6f89f607b27b6c39f0736) (q (ReplayFast.packedGroup 6 0x342468f44a18a361282390c4690e4134ae2e08d2a840b14546e4803b0409405e632847d187107fe06181fea02b015c2f2501385760b6c6d9501192f211644b34fbf85be3efa390c5010e41403e288851f12e5403616f86f4a017147c17085e08cdb19b42f0500983a6322a6fbc595065e36ec6fb810706e5401e2be8fb89c1717842ef84d51c152986530840ea00b076c6ee4d0b88ae342a6d6c53b1b59400e28885e0a003074c792420583b60aec6c5820503f1372628a85bb09ea11a415d82d903b6362c39587230e5a332c37186f919561a4c6678df91b9e1a3c09782fd060206d405c83a50972381c08e8dc89fff08041638c569ffb3ff42f646bb8d7636da7fec13f1ed13fee28e84570bb53fe617785e892db144c28a896c9fe7338c66e4ca38e561b8c1bc4a5b86a60cd2524c58b0b7128c65248a5b1946329c5184ca394b617d46518ff29fef17d46b54ca38886296a532c2e11945296e52d8a648b270bc42c94a5b94923fdc2268a5a9fef29247c7845114613fd6106856b0e293fce2258a5a9d1715fc7454ff180f6029a7f3c56d0ba116a62d484110ab93e467c885489fb71b8c341460d819e18326facdf51af53e5e2858f969fa315f47ed4d618ace3582252c57b094913be27684ee9f0f13dc7c3470d8be23f422a4c2cf028a0ac42a48fe70e193f467f785d11fa2150c27385e49fdf137427085e50a9a1102335c1db0cd63332221c13f088507f633381fc9fdb0f0c1cd4fe580ea3f927f5c2d10ae91036020803d08193fa62848dcc9fcf13842eb4fe580da0f72004c6d500113f8e09f816a9fc3326c7eec1db0539344627c8d108b2b16547ee4233856e08ca6f4cc9b19ea37a2294c5110a513b6627c88f88c9f00bc3278ed884c700fc01e82629bd337a421f4fdf8b82147c0ed86f88aeb15d42ea46858b82075c27d86f889a734b439d86850c020f9422a85e309a610fa7eec32f084534c628e84570bc5110e22184450a8e34c27edc51d08b2178a7aac21105ca3d527ecccc702d53cb61918f2d0a59041609c810502d904ee04e813b02b90dc604e837107350c5e285836d062e009a091c12302153f3609f8fcc862f0c5c1ca4d058aee34127ebcf391b6507ae0e981ea9fa33f442e8418f81e601cc0c74fd58a223cfa7e9c1cb19793f462a384409f9f075c6684fcb827e0dd27b2c125021534ae0ed8fce991f075c1608fcb1a560a72224c3651ec907960a78449191d07860f081e50df132a66548d829bd714446c14d7789ea37ac6bb8da09c330b9c28f81db1c313f3e29083650df937761b48ddc9cdb147c7364fcd82ba0dd4060816e894b145c25247eb8582075c28287ea9f970b046ff4fc989ea1be209ac13f02693f1e05b81729f8b0b6c33f4d139906139c6894fc3829e04d2344c68908b53f0676f86589f7f14747d44d059b9a341211fc23f0ab934a61788d289f7b326c29e8c8a9ba7074c6e94fbb806e00d412946bb9a121aea6d5c32f0b2a14946d54fb985c23eca646c51719191bfe235851b032e1bfa2a0c5bd0a813d5679c8f549f6f0b3c6864fb589f614b27b3c5c119363d9a7d9c51f19b93ec628884f71b653ebe16187129d0733b425245419c36150438b8d2d0e6a3a0a70dc4d71c353eb613e87129f5705c40b6808d01613ea628282c71b653c8e09e8f229f4b04e40714fa3883e10741f483329f3b03040b541ff837e07fa7c8c14519013526177814f1a913d9e29e87148d770b1c35d40f7819e043c07b428b81ea102a127c21301e20a2c1274f6386b20c82796c3c30775373e28a852c9b9b00e401b849a9a0b34141ec4d4585de1362548c2f1021205c2544c12901e524662828db703a63e4439546fb8b32351235dc2dd05f913be2a5821b05d63d8c0a58d911e59136609e8dcc81cf11442268a8880af039c2b180570be613bc534891909b22a4218fc39b063e0e7226cc9291b6e1c8c65584d912521aec37d4af5995614f2548c45115212b66275855c89df24642f9805709de039a4c4c2eb1d4913be45688af0ac616ec6798145056a0b2c64081351252274c56c8db707c21ca47b184ee9233015c07385f3089a2b9231ac3d108c513be3378a23041a38546e7818103062bd47b38aee89b30b644ca40878b1615c410a8da51aa5015e27780e70b7617cc27b82bb0ac6173439587231956021c02b42a182de05b466380c102b1021e09f844506c6021c751845112c5021e16c81db0a2a14f437c405780ae039c2f984ef05b2262202bc0e709ee13bc15d85630b9a1cac66586e30e5a1a4c7ce89190e4632ac26c82a1010e015c31a8fa280af134c26c81f9060214b405b83a500ae02a248ccf9d01ce158c27785f312320aec27b85cd0e4632ac29e872b0b760a8437c8515118e18d627b85cd0e5a1a4c395865f0c6a0a1a7d1c5f3118d24660eb81db118d10862b185bb084118d60f68301023a18d2210c3e1084114f626b853d0539185e1448617013113be07385f309de246409f8ea308a228da530c0f5032a09ea48cc4ef0be6298422680e689df24642774f938b1a15c414685b892330b5439282d501ce13dc2f98563027a05b46e68cc71f261734395865f1f463d8c0e8891903da02540ac49198be6039c22689189f4717cc16a813d1b9a3e947d14fa786963c127d2c0e70ac613dc2f98f930b9a1cac32f82d502da) (ReplayFast.packedGroup 6 0x273a23fc47104fe0b3c3e04227844e2e7c23f835b05e51f064d288d3139635ec34189d30dc63a2223fc22700ee2e5423f87c104fe1efc49447c18ab213b41588b9508fe0f4c0a1447f808a011c5a8422780ee11c423f88a5002a017c6c987c101e6089a452c47f0f3f1e7c3df88d3057224a44d2479f85860adc3b9892911dd11fe0d6879f0ab206b4276847f0562229415d8958914b151426f85d7035a265a23fc54509be11fc2eb899691473aec59e447f80ee15641e982bb028625620d6c35b08e611dc0d688a305e62da40cb847f114a2e7c15c8924914b11cc23b835b035a228c1798b69032e01dc5cb827f139e22941688af6914b11cc1ad8477035a228c1798b6908e2065c5758f5708fd228e5b088a3132a22940cb847308e22bac2ac84ed056201dc16589cf124a275613f818316ad22962ac84ed11460ac415a847308ee0d6c0d6807708e22d8c13f82cf0596234c4e789cb13aa074c28d81f718ea199a451c47308ee0d6c0d6807711462d8c5b482a916ce0bec59e48a386b611cc45281971146050a5b0cb6108e6065c03b84ed16e209fc64089ce96c311cc23b835b035a2d825a8cb2904b62d9a54fc995171511fe518819712b101de687847f00ee152c2a28e8d0b6501de687847f0a96155c2388e8d1d863abc1ab8ea517962f0c5e3807708362f3c1ff83a7153d01de27284eb077101d603a8077052d127e5a48b3d093e2d425b7c347069a2ee2457c129115d2d7e23984771d5522963ed88a5032e1e7a23fc47708e2385c5af8b6f1a1e2f442d78ea508e211cc5ae8bbb17960fcc55f8ac5159611fc2878e9312112f462fa8b5e977b072c7974b6f9eee2d7e5c7847306b611dc0e581a91a1e11c45e88bbd16be2dbc23e8aeb1436065c4c6444188822d42687c1cf0b5a01c41048b8e925313b42ac892899cf0d6c276855908ee11d43ce894d0f3e0b5c4ac8ce7056531d62fe8d8a81cf039c53c427582d209d248cc2c712312f3623984771d692f160a182b297830d5c7614b479b02362a494c14305611b4623984771d6a387a220cb47167510ce27584df1a1d0d6e2388473088210cc6b485b10b5a0a341ad8bcd177a11c423983f318e910ce220828d1252152c2a284330da216cc2fa805708e62b2c4e08ac51c861cac3718f4f12ed1b462d78bc117a110ce147854b0ab2154423884730a8a2bac55f805717a2368c219842f1b4e2f1424f86d116dd2f067698b5f08fa3a345de44418a9615142208ec10bea2f02038c47108e601c403784c897831104534847308e212d4494805712122afc562856115df143c7494a6980ae2b2a220c54b09ca13ac2ab85590aa211cc2a285b50b7229a421984611b4e11041dc8aef1d4a2f3a577c05715332acc54c8453157529a62a58545085e16e24cac47108ee3d02494c99512523ddc2a5847108e615147e181c91d7124a64ca892913a63bbc53485590a8a0b2c12649959e8624a6111899517823ddc2388aef1252060c5af49959eee11c45778fc3096a26546bc89289d8316dc1b08ec09ddf3bbc7d58f771f87152c2a285b49f573eac1b085ab1d813eae2a58eef0a8a16dc7bbc05715913d0e14689d29e6f00047a14eef88e22bbc14689d3125207ec4ca4eb98b6e0d842644ea580ae3ae26f8c525065e3cda6bbc1d31aed35262178df0998315c47dd8cc09a7f0d7469f44a59a4a33b42524a3f885e118c51f80c502e134de1708c5e98eb2704562890915923ddc55f49df827a277a51fc42f08c638140b883b71f55277e175810902d922be1228296906f141480446ff806e3bba198c3531d62104c0118330838307040d246bb83a607e22f4c5e90dfe1aec7e18837115e2b5c22c8f11155122be1678ae6906f2be445788ad1f2120d641b8835004d25561e8839e8d771bfc2f489551d4a0bac511899513be274c2b2827f0d7624a24efc8af029e22b463a49558dfe277c22c8fc312a9277e7888af114da114454a495595e229fc2288aae91d734dc05446ff8bd229a47e58a3f08b204d452a45e98bd20bbc2ec8d490bd20bbc3868a67027e3a8c2f482ef0b7625546dc8a3105aa0bc44ef8a330a063f2c51f83650dfe23aa788c14506e917a62f485871ff917a62f685d90a9a17a46a4c057149517b60a78d490a9e156c2f64ea594d222bc4568ea48de7096c0cd460580923c42301c52105ae065c7ed86f30c06333a26ac2db1cdd07ee38186051eb107d60fd84d503e9333628d8ccca0430b040eb82e7203f147c39744d38afa134a6f4c27502ca09e2152c45507ca134c6f482a50e6613542f1501d86a20cd2802c5370b993f6e2c08cd695b3171c56c84468a830f842be854087db068c79b436f87da0fbc270836e9b6b0f8c6da4fc988d23f22687c09d07392bd62e085cd0e561c8c57a90048547343c1514f518e063f6c3474c9d83ae0b0416d872f8e5e3d4429b8c9c9ea33374299872e896713dc2e644af8a6e0a8a184c4b3095e0c247a84ccd85c633340cb8d7503ed406e2b881bd034a070412650198392063210ec21d03ba0aca37fc1d30dfd335e28c8cd69faf022c0134f998a3e0b842f14f698b8e3e6279dc2b90539372616d8f391fae3cec2e64d1f8e4617321e9c571006e00d412843bd87a60ef2640c13d1aa531d66408d5286df0dec1b78d04982330441fc8c748bdb3da42f64d099b6e)))) (q (q (ReplayFast.packedGroup 6 0x19f44348d7310821e9c588873319be15f44ef8808962321a4584c5fd1c8521066b9886910821ccc2fe84511c861eb2420c86919be15f4584845110812c264ef867d8cfa1e0e3c184510f112c1622887ac8cfb21a427b867d16070aec575c2e715d52bfe6b9877c95fb17f4259415f856a00d4019815f028a232257bcd431b1d2bbe6b987c295d7076c80f4ad985821cba434c85515b21e543e98aeb0e4632146558fb90afa21a46b987b915de277c3fc4aef85ce379a575cad90fa635cc3dc8c990ed12b663ca851f05d215fc2b18fa90ed12a7e1628db294fb0ebc30d4a258ade1262511c8890882206250fc76d064e1d824e3c27d168d26ae16f8d3d1ec1266e01b80390a16126a4aac57f05763d522f0cd3d0bc10896112871692531444295492598ca0e245f648df8a223a02306c03d0c19213e2888e8119c63d823e6c2cf0f451f0664c85cd05821e8a368c4691aa11ace27984fd09ee3734444468987123c52343c2d302c1193e1668d8688ff1efc109847e8c670c9420446238fea0c9c3fe45d78f9a0c9c3eb457389fa14143b0449f88d21bf432c8da08883142c2b78dcc884717d47f34395806600e44aa43278ae63fa2129c6871cdd07c62b882131f7506a678a83a90d6505d60628351076e0f72027ce2303e1012e03b8b21084601dc059835b061a13ac2ab847109be11dc2a2825302a2055c2eb844711463d040258b4b072a02e41c38b050d4e03bc0278a8b0d121102027cb45058a26ac22689a6809701dc211825308ee11c44518f411676054459880d30ab213b40ab82b1168a137c2a285d700960d6c186847301ca11041938b050106013c5a483030c4606a459e849f02ea28c415f864e835306a45de86d08c4711c4239847715d23ad424f404f80ee013c3ed83fd1c5a2d3a193c47708e23d041ad830d01ca11042ac815109da055c1588b4509be15142eb8473179a1a9c193849f01de28c44e382bf15d1094e211807706b6188c0aa8b0d07f22cfc03b8b45161a0d6c186855908e211dc2a28f4111be2cec12989251609188e311842300ee0d6c18685570ab211c423b80e30d4e2c1405c8b4b167e0d747a080e5088202cc21180330c6601dc586835b08e20fe44278b6d1a761f02311c8df00ee013c1ad8b4d161a2c141fb80cf017203ac5a586231d8a1f6c3168edb1691249611680b913762d2c072844091bf108c01985570ab2010c49286a6914701dc59f46a7806611dc23a88a288471a9c05a80bd00ee0d6c18684eb09be11cc21188df0fb62c8459f8b49169e03945e68407071a127c1ce8a7c91bf02f403b8b4a88472d2c2a58557160a0c9c21146a780ee2bf2344c1cd0066152c2ab847308ea24a477f8cb30256107a028c05300a21b5425e4633808e06a469d86d08113013c0298088864f0edc0c8c47308ea3c9a03bc20100ed03961af88de811303e431986a7064d01de0c8899b017e2e0c03b80430066022467580cd009e0d6c07283f916223acc5998a1f07420edc5c48b7f0872101c34480f8943f266c0c880b31d9503960c8899b00ee03d40218033011233ac27585570ab2137c2a280e516f2059c59980e3088e2e2421c815701de175c5ba89b9058a2ae2072ced501ca055c58840e581ea155c2ac80e51f4901de0218033011233ac2a585570ab2151403b8b250f3e2ccc56c8b89143e3ba431186370872036c081816913f20b5c5bc4a1f808600cc0448ceb00ee0fe41ad49d3835e06e44e949f19a8e189479b809893c70cf466249d5868233124e9c47108ee06345aa49cf835e11c423b818d16a5272e77d8606931b26344698ec6833311c423984c88007000c0cc49a5839e346a4cdc0bb15fd265608f811116592636020803f16d524f608e8b989253139427583b901810d6e1ad8bc11d1a118a492c0e302722c4a477c54b0a8a16e2306c10f0c1918c621c84070c61237e23884731911234e1368b5e914b2cbc45283ff08022caa452cbbf080e2cb23cfc04501ba1e7a451c0431bad089e02182268fb711cc23a901c8f3f11dc23a80331fad1c7605a8ff0890302fc0b9435b84022dea0d6c2df1279064605b8b0880ef2c9406a8b1080e301dc03882dd00e20b54673407786b625341ad87d90fb601c416a84ed0ab22f14728407186b611c40d68a1b00e228940c884b50ac211cc50f88df15de288a038c07706b606440d68471143611dc46f901900e2228c5aa407783220d6c0d687db08e2286c03b855908ee151446f9019049a266c3cf8d7083230d6c0d68473143e11c450d8191096e288a0c8c35b035a11c450d8bb70902289446f871d03222d74451c18305a2266a0c8c47108ee064416682f28e3b01dc1ad81ad0fb615642a28bb10f3e2a7c126448186b606b42388a1b09fa158445182b51b161cac3728f4709020604452835b08e2286c03b85590a8a2c7c38e899a914b0c341ad84eb09be055c581839d071a27c2451c35b035a1f643ed8bb1057624a44f141a988e611dc0df81a88f83228c5a0447f87a61efa113c03508ee11d404680d7004d06b60d6822708fe0b2c4638471131a01dc23b819113aa24ea23fc1ad08fe265c238898d0ac225646fa88c688ff089c16881ad00ee11c423b819108fe2d5c3e0898d0306231a3e0c47f08e201dc4e58473139e274c25b8b9b16e201c60388e3e88ff089c239847f04fe) (q (ReplayFast.packedGroup 6 0xcce1178033005207c4199881d0eda35e4220888c8667328c721422f80ce00a40f887990f2a1e142b285131d261d1a101c7f7096e1fd2019c03300ce080c0af8057105100ce0328033007201a41178207124908be0328069040e019c032806b06fa0f74635420384061e54289802903e21e642b283c51e561d1a101c3330a0e074c1b28221005207c410183c5115216ec64c872b1f3622642f98db88407141c0e9806500d2080c290836500d6019c1be83dd005207c401a8037170a301c61b8b81045e08b464584490e121cac29685cd11510cce0f887690eda0f1427c806500d6019c1be83dd005200d401b80390aca0ccc2e68383071a30ec1168c12870700d4019803717ae08b45ef4333878a13e42908ce4864f30e4606822d18ad019e033822182be22b40f888b30f3a00a4721872b0dc60de425a80370072088451288928443057c3ce81f11166390c395865f1eb21dca033c02903e2019c0328069040e0c9c3cc8221052e1f5c13f82dd18920bbc79e87fc864f00a41628587064e13dc721872d0d260ccc17e827f0a4e0884681877d1cce1f0a199c58705aa3b82193c58700521e541938f3d1d2a1fe2193c02904fe08843e942cd8b0e17cc39340298eee057c3df82cd04421e8416e8069001e069429387b903e21ef401485871d2a1e8c15d820504ca1ec47bd87b6859b1ea40058065016201a4103815f0f7e004403582cd17ee36e463783af0666319a166c15f00ae1eb20f1cc5717da078c61c426583b633320f8c15f04ca1e744568515059a329c41284ff03e217d42b68065006600e403485d5056a1dcc10181d317ca2df41c2849f1fd61efa132c5f51b72161c38685f5064e0034008806900d613246a483f10b0e325c2b685c30bca376426e84e50ba609942ae823b1b310b362fa8ca7064e172c0af806700ca003c034806b112a1e3c40985870e4e20cc44483dd078a164c6dc81a50bae081c4428197187d07c60af8825061e217a0afc1f10706173c0328069040e125c0af80370072188c6b982cd143e1d2427a87c11ea10b360f8838303b60a642e78497064e147c27d82b91dbe39dc32c870706c63dbc6e7838107860e641668812873300cc01c850d0731188e1c1829903e2173c170806500d2081c24b83270a3e057c2ec803700720bcc6198c590c461c1c32787610f12175a327c4f508fa1a3a311c38303e2147c6428edf0cf90e0e0f885cf05c201940348207092e147c0af85d9006e00e41c1864f1ae6188c3a782f30f8630cc62c8d0108fa33ba1c1c38303e20b840328069040e125c28f87490e9e1f1476e874b059e0bac62847c5856a1e9e2b687a68707125c2b68383056a1e9e2fa85d48707173c27d81f103a601940348207092e147c2de8033006e00e43e28c3117c2314c5b987c9030611f47af836307061e9c286839c8f93125c0328069040e07c42e787c505c23144193815f0c461ec47ad82eb0bad1f1624b815f0f921f1416786228f931f3424b47c583e201940348207092e00dc01c8d790f8317d480b45cf80ca01a41038497064e07c428f85bd006600dc01c88890f821fe432787b90ed20b0c0e985011af2060c80b8bdd186a30c424f85cf07060d8c1ce88188f83125c193888903e21f043dc81fb0ed11f060f8851f1ae61da43e9878985723f3a3a9c4f505c2147c6908ce319f9125e24b8065006600dc034820718721d4c5ee4497892e057c3e087bd0f121db23e0c06500d2081c0f88d370bb235cc6c482f28f13125c0af88a903e2147c2de8065006600e403481d309f6060c101888d18ca2fb45c6856f0eb6266c384881d0706322a24bc753092d1d6e01b80391b9a12642798f5c8ea7057c0328069040e1d6c42c8039006a300c3a983f318111d6e0328069040e057c42c875307ea1d6a3c1cd3902e51d6e01c83f918c51d4e0198037007216ac2d1846109320e7c446881d061e157e1c58c60892f057c0328035006600e4034820717aa2f941fc8858872b083c70c42cd83e2074c28f87a70fbe368417385dd0cb107c61ca849702be1e643ca85110e8e07c416687811f9e2bfa0f8c3950e8e1e5428884970ae200d401b81f1194a1df47e78780892f15c401a8037056a32943c082b90e8d0e563c4877702be1e64193878f00ca00d401b803900d2081c3a38183186a0fe45ff415f8f06125c0af82cb03e1057e0af855f10d214443978394879700dc01c83ca8e5f00cc01c887d073d0e564348749072a2c24399439582be1cbc3ad8ce9072a1d4a397c49713be1e0a24bc78302be157c43484f7092e1cbc6b98af70e9d1cbe3a3849790d213dc28884970f020b040eb8d850e5d125e3c1815f0abe21a427b8511006e00e43f58d730f461f047a6872b0fea1b8c2858f5d092d1e0e0af855f0f061f243e2874a8abf157c2b18561133621323e4c8690f06074c0af84f70a2200cc01c87c505c236dc1638f2b1f5233fc39583c30af21f4472d8f8a8f8b057c43484f70a2200cc01c8d010e6e1b8c7b8852c8f0721a428887890efa1d1c2b1857f05be3ea233ec7471a021d2a0afc78305c219f4434880902be08546c383d3056a09f43e2856313561f223e2c8690a223cfc143874a82bf1f144048869160a1594227880508a21f240af8fd4900b114442347c5901219f443488050f8a158c7ea82b5089a361c0af880c9013) (ReplayFast.packedGroup 6 0x21dc18c88570896206a242c839046200bc01888a7090e222c27a84850dbe3214375870f10d613143ea8583116215ec3a54487846220e417188a70a3215bc24385f3116215ec3a4886b0e861d2e7b08ffb0faa3d4c43b4487914e35b42d9886b0b0e163438788b10faa1bbc39a8f6085c70b8c44584b5107208c424386df0dd61c3c435858b098a1f54084874706aa3812262cd8d0f2d121e25a802f0062121c2b3885685c712d441c8231098a229c17187d50b1a160c458874710d61d263878ced19d11d1e0848fa28b0717cc2c942e38ade08c43a388b10be6161c01485b70ff61e5c13e821105c6160a3a3c231107214647b087438e6e1b8c397ce810ed5149e06c8f74880b0ba429343fb87fe10141fd46718f5e20c41078f9506e915d60178031096e1212118c7430e8e21cc397889b0cfa28c4017823111421d9444b81d705720ccc2888fc084631d0c3a388730e5e226c33e8a310aea1ed415b82310e921d922bac72f11361d2c2f7857484631cbc44d874710e61d2c63f88830e8619f4518802f006200b410782b7046219c43728c950ec91d2e3a1874710e61cbc44d867d146200bc01682b505a21ed43b2820f03ae1a044508749046219c432f8333112d1d26397889b04fa09fc3e7858d0ada17bc2da88971ad612d44418d770f211a060eb820f005600bc01684d505b61a0c340865f0cde07bc11b85331e711d1e397889b10a2112c65388148e5f21443b282c70e5e1ed43b28505005600bc6ff872b0cbe07bc0e881d7190228c2397c7650a0a00ac01782c919321cac32f81ef03a61e4227ec4fd1b16359c01780310ac212220f5c02b005e07aa393c2c505762672005c00b1a7d050e00581428c0b002c30246b3801637da33ec00b1f210c5e005831683cb002c0f240878016021a336c00b1985193e005898889df002c2774623801632822f6c00b1959052600581488bd7002c69d45d780163a822eac00b19e50536005814c8ba7002c76845cf801639aa2e1c00b0bd50fae00583ea8b7f002c6d240938016024a2d4c00b1b2916860058d5e8b1f002c699437380160dca1b6c00b06d915de0058cea8ae7002c65a40278016009a03cc00b00f1157e2b9838d0abd15ce5f4838717c9149e0cb8fdb19da3f421dcc3f106160ee227fc66d09651326005835d1a5d12be1c98ee2840b0b64102449f8b1616a20f8c04103e112662df8db482bf14140af4497817627c2247c0bb1e8911fe10a8cc0854b15f4152419986be0662184c4e706110ef61b583bc81d3043c07440298b0e00a2220c2ef0bd90f66288896c849f15c412743d38ae2370a1e5c5711b7d08662b88218873315c4739424d8ae209321c2c5711c6d08ce1078232870716fc6ee433389f607a2128c57707b108be1828e3c844322d477340e9819e03a2103c3071e01080e0fd84ab1b4d07ee2b8848e83e302fc4f141a58afa37220afc1d7058212bc2e6406b8ae20942034c4071c5d019e01589ca80cb0c0c19d8314807304ac07985711caa0d642d885a101220c1c12440378b1a16e201ac343069631e2019c4fb1f19004655f81fb12ed003e00580451ac900367588331076e03740b7400b8066002c2b880370072003c3c080110efa00343c784990e8e1e546bd84bf0d061e4c371850f0eb50036019800f0f0200443be800d0ac237d43a3400f801e0b6400682bb03b6002c2b886b300d6362c2e685370ac63f7434186e310aa213428a875a801f003c019874e801f00cc005800f05b20b74577400f80ca003416380350066002c007806900ce1fd42b08b4704fa0f4c10981a50ff2145474984b50b1e080a035c00b0e461cb46558693053a0bf4105827d07a5019e0e9800d058e14140058067050e173413e872307a632ac105829c80cf019400685630ac22132032c06705b20192033c0370072002c2b88499096a266c0e9800d058e141401985bb0ff21f7c28a875b1d261c2429a865b1cfe20da032c00b001a0b1c282806500ce37d42e687d30e5a084c3498ebd07a5019e01b8039001615c424c84b50a6e3f743418d73097e1bc43e98d8d1131019601b8039001615c424c84b5001a0b1c032403580660034005857102be00dc01c879d10020aec16c8773006a224c24c88ad096a019628a875b1d261c2429b8fe0806b057c3ce803310020b6400682bb0016088c01a89c708fd00d6006803302be20043ce8f570fb100ce6c4800a805317cc7fc400d801615c401a80371afa07c43fe800d05721db2006c1f10ffa00443eb8069001e06943cc815f1166099444e858f097e003445440119ae6002a006c06500d2081c0f8800b1ae6057c459888d00d201ac00684c90a4607c40af88b30b0e405442c400d83e21f5c034800f034a1e640af88b30b1e227425b81971881002e0f8800f00d200a41108033045e12d40058799115220741e5888d0eda12dc0fd889d0ffa163c17681a4801708bc25a8033006e00e4005800d144a204a006c22f00ca01a41038221006e00e4006400b845e12d40328069040e088401b80390796002c0068760801708bc25a83cb00ca01a41038221006e00e4005878f001b17cc80b400b8b7608bc25a83cb0ae600a4164800b0a2a1594397400b83a608bc25a83cb0016019c014800d001e004441a88890a42127c1b48f8f10e908be0198029045e0ccc3b48d791445))) (q (ReplayFast.packedGroup 6 0xd3e024834f00f110a6069842889b70494136810a81db045c26d80ec8b9f01044ea40dd81ba042a1b6c36d0b9d124e2b784928cfb15c4120855c8ceb09a47b240659c8e0192338c1bb1f3d19b60128ea88bcb17bc2b685870ba213742f2429d8582075c2829005053919860eb8ad8847f15c411f464f8a0a40822f8c6751a01002e021800a84d70cf413545d5892232ea24dc0cf1d91069610782b70aca069217fcd3505fe044408f840a82f311c424d8fa1004205e470645958afe15ec2be8a068aeb030c03c4549892239ea2a0c3d707aa01e2156c4e109ba010c02483c0802327044848011149d085e10b88e9055a247c266c2cf0f4d110e26685cc855b150410b88e90ec6152433e891e842f0ab44908217123a17d465388f509f2110c3d38913056a0d9c73b81db1181085e481891f089a085c48945499206085e2288f8f11e9063610b818c8a83244c2268902855b0ab42ec8540855b36e448d88c1055a152401488e88a9309942c988da8a83015c48142af841e0adc14e42ad855a23a415d82b7123e233c2f88fea855b0ad4157891f0be20ab2157c2c51a8a233a10fc06d052d01ae109828d00d5051e10f8147055d14660c0827d0499125628881d705b60ae476f84231c3a1c1c24a45178ad6083c2a041cf8392073c035450f8a2e1444648450989f21b8c24a86f88a0f034c09944fd88e215bc2ae420b8afa15ec4ef820b1f6e2b52262c27d032a37a2105c57b0afa277c17584fd098a086c2bc8533121a36dc395872d19961a4c09e897b041605ba27ec2c7121913162be857b13be0b844bd44a984260932156c2ef0559129605a88b50e39121e1738df2890b15bc2da442383ae14447e08f6e86ef0b641bb4409812a24621fdc53709650dde15d8af4820f165c2928d4f1be20cbc6f681a30386041c1f583771b760f041af80c51b3601e2083cded1be2070c0d1832f0b2e14946a786b308361654083812706e6002c1e04275895232ba105c0a305fa07d413e819504ea09e20f7c59b0a4d07ae27d81ea82bf082c0f7815f089a214a0afc15f046108e62c385b682bf113427b850f089e00bc016815f0aca0b1472184fd0e561ca4391884b0dc619bc642856f0472385413e87c707f612d4347878687f7163401b85b5085e17cc41f8d8310b90e3e015802f03cd057e22688030e8213dc287802b005e1eac1c782c7090e212c0f3850b0cb2197c331872b0e223a0429684b507860dc431180ef02be1fa4165814102b5057e65584f70b76075c0af843b1e410e3e226875686cb03241ee431986ae0f72128cfe508c507be105831903de21142b1802b0f1624643ae41ef84620d941c78f8f07f613f40f784230ac615943a0885d081205242f98fef004a061c12841ef890a00ac017850503ae36dc7a581ee890b1d5c22887508847212c228881088131eac22887a487f715ec28b82db07f6404c7d485030ea10fee67e8733193614dc2b1829d03ae1d5a1c7c7e908a23e3c3ee436586ca1d042288af10e7d0d96336836508a20e3c5788750871f00ac0178dff0e56197c0f3436580561d5c3d5856512321e1a18cc2b5058e0aec3ae873d0baa1d32171c2d91add082e118820b05c60c64653802f006200b421184e10a121d9c3a8875f0ace112c6b084b70eba1b7c373870d1906321437586bd0ee21d6469283fb0e010c663ab82e38f8a0b8c18c8ff710a600ac01781e70cba196433086db0d5e12141b28c8510620b34448857b1f721e3218ccca710050b8e1718ca70632205c3e285f5194e00ac017803103ce197436d838f1ad6204218cc44b0f4e00ac01782b5063210246b086e90cc6079a204c5f51fce138c6b588710a921fca18cc2b50a0e17d4015802f03ae07bc32e86590cc21b6c65586af1ac235ec6b585f510e2221c3e583651bc219c2171cca71fee3d8c2fa803118ca00ac0178031187a3a1c5f7420b8416229c21784250ed6215c43582310b020c6441c832505c6197433086bf0d5e10241b2845310363e3c43b42e389f60b8a18cc50f005600bc16688b106321cdc32f81e705861eec27d874505721fec33688771b061cdc32f82e383d61e5a105c23104160b8c42b4487890a1b84744448589ea15d2171c4870faa0b8c39b8ccb090a229a243c48710d60b344588517098a3e4c25a88a70ed63a043838edf0949131616688b10f761dac1618681094b277c3fd4487859a22c428b803106321cdc39a86e519961b8c33788a7071e222c24384b50e5d121e2b7802f005a12143ea8f93006e1eec13e856b04720b0c3b544858ed633843cb438f8ace39a218cc2cd11620b8c3ea87451a4a115467e887705b6193c3fd42e3859a22c4119c2df19f9082e118883905c6121418c886b04161f541c788570ade08cc24388b100ae161c2d9448785be3f42119c5810e6e1bc466b81970f2d082e41c8231090a0c6443583250b020b8c235802f0b1a3e4c3dd838f0ade16cc2dc85f304fa22c42de8ce908b21cd439984a50cde1afc0ca885707c215ac2078715046603d410587fb05d609ea1c7c88b096e229a18cc8a705c608c441c85190e8a11ac25b888b0ade35b42f988b10b7a15ec3a587370e661ab467a8365103636f442b887707c60da418c8457087e1f540988ff50f76021c3b586850ff50d96015803106ca13e41e2838e863315bc2c58f530e8e) (q (ReplayFast.packedGroup 6 0x107a287c50f19fa15ec741466d9a8219b466a4493897e124a3d8c05713811eb60848f9c835b0b6c0d6421f80de087a3bbc2e105be24b2319c2e10f12321c7d945818b0218ca192c55b07be0c942c086bf0dde1dda378c2e70de23f7223ec47d09791eae2de851f03a633da2dac4b50b691d2e1f2874a8f231e4456647a98f52115c22a8a9a8f532a8422c8acc8d9b0f9436647a5a022115422b89648f47015c55d47a185c23ecc6648cd88f3b02540f6479985aa1c943c94795832a3dea3c9c2e105be25123c8c90b13863d6c501478f80ae25da3c6cad112f23404501451b85ba146c6e9478b8a0a3e320bcc56f02f11e2617083008f0f02f47bc41ed89f6074c0f6428b997e1094145471f9cee14b404a83631fd9131609882d9025e1a0c6558ccb0d16333c26282fc8983076c1738e1c873f39241cf871f1a450cb6292832d098212b20b8c17101ba05ba261c57d141106862c484c303411e160ed82d91e4906b617081ac8a7b1a0c31d430999560b6429e8d2a8347068c184478185b61b8c66581db1b9e3f7c1d2c3a51e491df62b18561148d1dde5308fda84bf16140cb82dd04be3f6a3b9c5251b3d1dc613f8fae8edb0f843a347698b1215bc73a46cd86d21b323a3c56b0e8d1d9e2c282110e2d1d962b28fd48ec7158c809475d8eba30b23b0cc73183a096c62241a183423baa13bc21b04ed1d763ae8c548317071c0c5475f9e5e2ef4336c1cd0b7105e633681788ebb0bec62642f585ea309a30fcc5705ee317a1d3c3a70c3e381a3adc4bf0c451d6660883f307ea303a151c565041e0a8a3abc02101e51d461f283691d3101fe040807f0df11d3e2b88e708e9b158c2b0856513751d2e2888ca9087d1d1e10782b71ecd1d1624a82168e8713dc2888c9c8e83241c15c8a4c8e7f141464e429d993617f414e45c5852a1712398ccc71f390bd661482f518491cbe1008c568e3711a427a871a8e331134471470f816e22d4703438986b60d1c19d8bc283530e240d446f19a5a3c7a373c10905e51ab60518a908cf305c4154816a861f2a141878ada8c7b32ac31dc2d91fb9171614980788b3f2b3c24d45878d420caa298c63f0c8218b46a38e2b01f113fe0698ec8844302fc11044f98a2213fa01cce8d007106a619e81a8892b13e424a452f836218ea283c5151f15019e05d8066835302f40d44485898e39e21d3c0830a0d0c9e1a584bc863f0b8416d894e847f337c6718928847730b405f8c68821f071408741ab9cca14b20c6c4f509f6085a087c18d0325022e2f98731011503b61ae810e8117080404585f30b26048c07680c102a205aa076c5f31a0e137404585930246139c09581ab01da16c411d81530d5908ee1ae816b0016031426386f107ba007c18f40ed8be6341c2e284e50116161c2c98123035603b40a980d709ba04ac07985710b6a00e472a849303c61c3c10b40ed86ba341c27284e709ba161c2e2816b018a1bc41ee801f0e5e0c7a045c08b024e17cc2e285871bb2341c2cf816509ba13947308fe70ae200a438e40919c1e1c64050408b840217cc0488731018205ac04585b102aa1ab2045c5f301221cc4060816b02aa022c0d583931a0e137424986ad01da088c1d340ed8c7a097419380ec835717cc233408b8be6024404587310181022e2f980910356022c0b541ab8192119a087c0c507b902460b085870be6376468384e50dce15c433c85c503563914048828d047e01aa048c5870be6376468384e50dce15c433c81ab1c8a171408785710b620a4c12180910475043e2c385f31bb2341c27286e70ae219e40d58731040205640b380b506fa088c6dc8337021e393c0b9863f0c8218b46a386250a5e14c40748f1517e508fe11f8307090919e62e281270e7d06ae37385f30446341c26e8dd9035616c41218e351ec605640b38201074f097407641ab8dce17cc1008571044636e43988dd90b0e16d41b0859302b2059c23383dd00de06ac727810f016a05cc3218679189e1c546218da9051109ae1d3826a8e7f39842cf473d89ee339425944859efa38cc24246e78be6341c26e8fe70be637640ac816105520b4a120cd751bf1044e12081c91c7100d601a8f050dce044a1f8c30707e11cbe2b7850b1c6a036472a85b48aef3adc2bb471d85a6056a38ac1b318851c4613f8f3c84bb30341fc8c6481ef097407b470fa02e31c2386cd19026508ee2ae85b50476365a380c4ab04f106f60de8f168117022c05046f1816205aa24bc5651e55092e24b8f0e831b32e40c6824a8aef15642ab85768247035409146e7806a1b9c782409186b20c1c04846eb824e0372340c1cd0ae9043e340810e866f0d4c19b46e991920adc5318f1d11d91b9e1a3834118ed1a163428c2a8dcb13dc27d8ed88dc313dc748856509651b7e0c58e390dbd044e63e833b18f5043e0878bf902262ff22bbc0e30aed07c608e8648806b02fc0b986430c8a182c0f880348d03045c34046df88ee157235ec64d03091ace02381bf00f1046603d8ee6821f046408b810f182d15d602185748d5f011c03c46ad985e315c17d8c4e8a632f645f58be7080e126a05ac53117ea02d45ed468598960be462d4681823a04445fd4531817602dc5e9452f98162f545f88a7d1809132e29884cb0a5d16566278c2f05f2317a076cbf7185e303405b80ec8a53144429485951fe5) (ReplayFast.packedGroup 6 0x279c7918205135108e623a8a8305be15fc4ae88f30a3e08e47d440ed81da3f9421342398ac629c2102c8f319321c8c642872b1996197c7b5895d03a213a41708fb90a3e3d6410581f70f2a29ea045c299006e257453f856d040a2a0c2f7808b1bc208e44d4827d1e7908162c6856d0bea081427985d0840b15b410282b911e5081628a82d903b638842ee82fd0e0e09f42da868e806f28ac4ae8807150200dc53d820514fd00de54082651456257423b803704fa0a3479e89a888ef0aec25a8a7f06f21c241fdcc9b0bfa0fec31d40378ade00dc0458a830c9e23ca132ca2b057625740ed880b100e279c1088d270d0632ac66586e30d1611dc53f851509ee0b8c1328f7f0f0a0de42968281023a02dc75f447793ce25747ab8a2a88eb17cc045846488e71cb4349872b0cbe07a428c82fc835b39440d644718a0a1732223c5971dd510ce0988114866b394c2c8833485af13a42718d1d1d5e348a0d6c1ad05ad10a62b185611579109e186816a8847147c17085e085af253416b895887d725bc8038aac87973d844ed43c185762bac4b9439d824632e21ccc58b07d60ac21c4c2db056e145a1afc51509890d6e4a089431b5625221aac4b50dc100d601a854e86a300d433e4311806a1d3a187c0351d4d0c3601a8e62860700d429341ef806a07ba15fc0351ed10ace01a849e811f00d404742b1806a0f2a124c03504910aa601a8eac854700d41cc4227806a3a3a06fc03501bd036601a80d8840700d427841cf806a15720e4c7090a5906661708fa8832302fc7bc415786060caa0a1c6dd1e1104867dc8e8b1295045622a874a81d306e423e40e5857e0a8a071c51f098102d628f86f0815f147c3d040a185763f12038c51500e1024e15c84228123047c3c1407786aa080a039c5050cc101c616c8cce80df161c2fd404b81960d742f54047998e048c0b48e40806b0804023803508c22e3a01ac04b1146011c2398475085e296c5c785af1716274c5b88b3f023a00d40208b7e806b0d6c18680310069012e025804680bf116422a882e809716ac5c740478ab2118c023805f11de066403981c900963e240a9824c8097017c4778463033201842a2854b0b6e17d40238559039e050c025879f0d0d012e02f88ef08c606640e181af00963b143db87db0f6a01ba02fc4630a9615143af846300be04a40238f89051a174c76287db0f6a0454113847308ee3aac5838ecd02a202d423285ad16a61b1a02fc463177a017a037c7bd0d8d017e23184650b5a17d43de804708e611dc037816100be0b4c14682431d562cfc5a985d306b600c40258ec50fb626341c48f0480df11942d684630bea1ef4023835b0062152c2ab855108e211cc23b85450f3e012c76287db131a0e24452806f038e1b7c76982231d56273c3038f0b0c4a2c6c0748b2c80df011c3cf84631d8a1f6c1c481550c1a04f4374405f8552017a023c46306b60c342a584eb09be11dc23a8545008e02442db88ef033217d42f9835f00c201bc0e4807100ee055c1ce83dd014203bc01380af012502862ab84eb088e06640e181af01ca04841ad803108e611d4663804b1d8a387c3db8eff0f6a22945998f0b0f2210e45e440778ab2093403b409188c61f0c023809102ba09146638ec50fb616b41c4898d022a012c2fa82d3014206bc36340a189da156415987c30b5a118c023809102ba09146638ec50fb60e244c68ecd115e099c5a9875881231f0c2f985f5008e13b42ac8157056201dc14680ef0d4e0bcc0b7407789da1564158835b198e1f045d48b3716522eb41a283f30851011e23183c306b60c342a584eb0aae13b42ac847108e611dc23a8545008e16dc47781990bea17cc25a80e500c2073c0388447012210cc38e83d10aee009c1598f2905aa2ccc03b81030f520634294409188c615142a580470b6e056c2ab84eb088e17cc03888ef033215640e780e5096a17d41ad84ed08e211cc59980770872024419182d305660b546fe830f15690246231854b008e23bc2ab835f033201bc1ee815909ca11cc20d809080ef0d6c5e48d5b1639011e023828d08c613b46a986270be61ee2023c15908c60d6c18680c90f8616b402387db03220d441fe8ec50c6a003c46981af00ee2dbc1a28bca80ef1ef43df8b4d161a109c59840478f8616b42ab855906b617d40ad804701c6234c4e780cd0036152c1c4898d0a8a19b43de80a106fa1b1c03b8b7f06222c32050c46300eb0324050404787122634275846306b60c34272847708ea1a9c1e080750866009c0228047139e1d6203ac0c907ba13bc03a47c388c6189e2a5847108e615142d986271ad11ed63da835a8f83232470889a28eb3012c08a86c68c1b012c1ad830d17622c5c5ad8b290eb206e430646e98ab232c423888c90dd2268a08ac99502291b1e1ad80311e0a33145a686c7052d0486090893d16991ee63dc8070852f0fcc6ab405f8596050c030805f052d0aa62a5855902860aa46c847b985e606b43dc47bf80ee0d6c0188e0f160e3c12277c4ef05a51ef65878ece8f730d6c5da8b191ab62ce2090c121023e2d0208acb4d022a2c823dbc03f007a2c8a18fc31f12c60b6451b454f8ae2153c1098e628e2b1c5462747b586760d145df46798b3209e22e1c0b10cf1163e20f85430ab6170a1cdce570736163c15947018e0200da2a1c5430a8e))))) (q (q (q (ReplayFast.packedGroup 6 0x29144ef83ea81f704446ae80fa8733049c159438d83020cca075c7130e6e09f407540e583b603921b9c0d91511004e00983988097004c025436f80260e6a1b6c0130b1d0d96009875a86bb004c7e943378026171218bc0131ed90c46009836c8617004c2a042e380262692159c01309910abe009836e855b004c18b4249802634120f2c01303c9021e00980868357004c311414d802617b20a4c013029104ce00985d68143004c0a64079802611fa031c0131a35018600985be80bf004c2d0405d80260dca024c0131979009e0098026808b004c03c40438a2206aa009c013008601140b5401780ea056200ac50d0265004e00a85f500ba004a00ac049008a017c00a8e0510dd005600b844d002a210a00bc049008a381400b886480bf04f400b80610afa04c40098f7305aa017c1e8806308aa0f942ef873319ea10fc1b3882101421f82031c87b08fa203a02fc05f04920b6c050887b00c620ea124c7f10ea21f9a031c6cd1fa10186124806080bb01740318fe7194e0ab41ee42098b1212c2009c01300c3017403082090001097615c8e1c849317cc124424d841628c200ccedf0e0e237a009c5f30bea00641268049008a004c702844d1085004e2fa801900260924229836900860114674873319ea3a7c0b5424d80260da40218045116e005443788ab086605aa00cc5f50032005c43d40198bea004c0248043008a005c440816b026204f43f880191c0a219200cc4590141005e02180451fc5005602480451c09004e0218049077600540098017003220f441d824d105e20d40218049077620ac0218049077604d4416857d0ac6144427b90130fce1c943aa82d51f510936021804907761134415424980ae218a117c51d0e7d08b61e8839e845312d40534207855e349c14441fb85760b8c17e853715fa1a320cfcdab19f60cbc196819f0d5e03fc21841e3865e36c20e3c2c711c505f62be89c482cf1c9c4d6415583f6073a0a9c6830e6e382a099c51109f6075c76f82b901261c1c38f40f7837614aa075c65f0499019e28882db00ce3a02062c1d308ed02ae1008000813712441038350800703540858f130005019603280ea81130cf478240699cbe381a00dc3a1018100361df84fe80170ffc04840078c3a117a002c25b02223822000c001000a31b408f8c2e800b00040028c1b172230bc08e8117189e303406a8007000230bc08e8c4f000a306c08b8c0d01aa19d466382450c3d001e20a800388220922000c00518362e440068c6d024e30bc0038c2318de119c0b18bf7016e3f1c31f86410c3218940b28c5f0016037400083a1075e319c19b8ef30b2e0c2c18880030b2900060558ef5015207cc5f68001188605440aa826d181a315c1148c4e8017001460d80071846059462f8c2f001a31b4637816317ee3f1c31f86510c3202dc1fe8d6318ce0ebc05582e108bd001e61780051836119c6378439000e1c3c5fb816918be006c00581730c7e18dc32880db05b6117200dcc2f001a31b4003870f00362fda005cc2f07a2002a003c3a1001a31b4003801b885e001460d800d18da119c09380690216006c7984069800a306c0068c6d08ce03140b4835d008a16a42ca4007874200346368c6f087204c4617800518362fdc0b780831f8e0ebc31f8c670c6e18442098337066204cc24e825704e209a40038c430e2a066a006c42508c9002e05d80b717da383c5fb4005985e044401e8c6f08ca119c002800d17ee03140348c6500620224606812b02a2054c0058bed035e02ec247838d1e0a19041a3833b1a8e31c4633809b0dfe078a044c0cf1dae02ec0444069801a2fdc0b3806901ee167c606408d811a38ea0b3c3fd080e319c096c3051e1903de247808997da05540b3861e80d300345fb808d022204ac0a8800b17da06bc01580bb091e191471d8c67080e173c298848518e1003608880b71f8e18fc32086191a8e00345f6807b1e2a3bd4776837d075e319477e8c66801b04447e3863f0c5a02dc0a88c0d1de2184c12e840719f2319a002cc2301a630bc6378439000a2fb4247807d0e19001607a800507a23e72002cc2f184631bc1ae843906ca0e840028069074e319c1db8bf6800b034c08880b717ee05d463384070c6200140444003825a0d7400180b3017602dc24f857317da2fdc0e38c4302a205540b181671872303462b8c1b18be08b407b400386ba04e409e8b91045e306c0b2816318be31bc5fb849b0c7e18640be8c431dca07cc03d80ab17da0ebc0648c67001e00340d78257000505f626d826d02fa0aca24dc173022e187c0a98c0c845f04b409c80f3022230346378ef102e6097431f862d09360ff4203822f18cd127e05f80b718d6002c5fb448586fa07342428c65071a383c5f6448586fa1212241c1d30a0d11f62288848814f10bc52440038c32184400180a688f7033c1fc80ea88ef14142388f4b03d10e0e07a826084830b64120863a849b35541264067892a019a1bbc2bb03b60ddc29a8537070614f2213c5c10cd509960b786e702d508e610685bd0da23d6c10b420588f61c5a045c4830302377a033c51109f60ae40eb80931b820ccc17e852d060206dc1a5811d00cd00de01b8a810bea11d4541895d0a3e08144d4823914560adc76e808b13cd08e601b84cd1501081601b8feb150100de10285cb006d081623a8a830472) (q (ReplayFast.packedGroup 6 0x2c5d0833b08d6055c34a86d71686058c0b28b0b173a0ebc003406f86fa000c237846d01a217e47e38173012e2c2c7078b008017002c5b9404f88da11ac19f806e801f0c141da831d1e0612ac0bd83b30405002e5a1800b01aa2e4c02a800f02462c5403b8ba707321bac0d781c5166a013c5ac4077801601540078123162a000c1fa807706fa0e4c58080bb049501de00580d5172601540078123162a0fd406583190742037c36a8247175e024403b40df80aa048c58a80030c8e18a47e3811b1616058c59a4091962a2e4c23784690122389c5ac4077800611b4235842d0d821b14350864306523f1c5d1812d1615003e00580d51726003c03b8ba6801f049c1cc80a1035e07145d7800f16b103560e580d480ef002c1fe807701be0d345d780ff0141037e001842a81231244087407780161b2436a8247094e2eba031c34d0286091a005c06300160ff45a18ba5174e0d2405f8ba701222d0a005c077161600ec02a8123162a00b45a18ba500c62e9c1a480bf00162e4c001848b00063ccc3058baf036e06cc5ac807b8baa2d9203bcb4300162e4c0b4811080c72d0c0058b93174a015457d812706b201dc5d781cd0d02018c58580c7160201ec06f810a80f711b41fe841317562e8c08c8e5d1df101de09380bf00aa000c237846d03760d2c03b8b59038a01142ba80c716162c0401d802b072201ec0df85f7019a042a03bc1bb00aa00bc0df86eb02462cd458a804f809e08aa007c02f08d611a403b81bf00a21aa2005c12503960434007834f06b22e8c5a181cb001e0ce45d38ba5017e002c5d5410d974a030c0638b4316162c0403d800304422eaa02ac00303522d94139812504d22e740868ba100aa06bc0da8baf16e6018c06180c716862c2c58081f3094903561ab80cb001d0156139812500aa2e9c06a8349069a2e945d7819b81422dca06ac25708de11ac0d48b65033611a413980d50cae1b6432a8b15005a04345d08125007e000c30480b305c612f45d740d584e606a45b2825708de11ac23480d5198e39541118b5903623892086c27303522d940868b1501aa09b40d88e5516b1043602a8ba7068a09cc1348b9d03522d9412b800308de11ac1fb81770d3a1a7c32a862b033a07cc5858163021909ce0d48b6500aa2e9c12b846f08d62e4c0d9819b0ca61a641398b15062a2e841a28176862b2e4c0d48b650366095c237846b0336194c3268273162a08ac5ac8de300aa2e9c32b86d9048e15245d7422b88de11a4115818484e701545d38b9304ae11bc23581a916ca06cc0cd86570db2091c5d78afb04da2e84663826f8952163404d426d84ae11bc23581a916ca066c329869900aa2e9c236846904ab0d141f98314848f11ac23481bb069a12f20bbc46d08d20fdc18a41178d7a19da02ac055048e09bc5b2826d1726378c08b81bb036e151c5d78b5904aa05dc2ea848d0926069a137c247036606d45c985b1175d091e12b846f08d606a45b2819b0c2218fc5a182471616000c7e3424780aa058c0ad41a983522d0a0dfc41317460104001807706821aaa0d4c271173a09b40aac2f91725047e05f8ba516e606fc159411795f606cc0dd81b716ca2ebc5ac826f04e60552086ce31166901de236846b07fa104c5d183410655015602a810d1685015602a8b93024e2bec0d781b3037606dc5b98b65175e2d64159826f04e6331c04d836106a22e945d080450aea10440638b0b00ee2c040d48ba2821b331c02a8b9304ae11bc235810d0c22066c5b2827102230be45ce410d80aa12a409380030c7e2dcc0e282b309022e9202ac26904da3904663400388de11ac02a8b43022e04740888b1517262c9c001825704da331c5b2864b048d000e5a18111164e045c58a811d1726047c5d3810d15f6000a034c3af00d1091e23784690446091c0c28b5888ff12d4348447d83021e2a056c32f015a067a23cce03030911d605f8fa6818b047430b40118022329c062844d14d202aa15ec057015503164e0845f1596242416481830ad203144bb423788be2b2a008c47508f211f4008847f11f628dc15e81d71b420af410781830a0215a432e86db0cde12241fc823688ff11e423e844b002111f623e847f099a2a4a23fc44d14f111f6225845f089e2b2a23ac9af08962702239c57f0ee110ce219895708bf17d4055443392a2113422889531f1e253a218c4750be6344a133c2670951101e7dc89848003080400083bb0bea29da1ddc95b14ea0eec4d38e430e46321439586e309ee0edc53c8dcf1f720f0c2be803707ff10bc23143bb876e29e41dd8a2907fe3c8c4f243ff94ea0edc53c8f610e6e197c1db8a79077628a453a8c81059604f447881d102ba0b1c65b43fb8be60fae217846480c315c410a806119010f764ef8036877f15f405740198a2200621ddca7509ee2c0c4ad42c18582075c23b439f898e062471a4015956e00541cf8ab881d704747d3401581d629142f28abb12022adc24a801514e50e7e0758a4512021d0c1db8aba87370aec1fd40eb81d60e6c3d340eb957225bc4808ab70a0a074c1cd83bb0be62aec16382e1073e26e410a8473096614cc0758fb8873f3d6c1cf89f8877724047ff839b92de0edc55d851f056a0b3c1658ab91372240476e839b13f10ede10085f300010e9e2b28503153d0e7e480839b99321c8c6428cab09aa) (ReplayFast.packedGroup 6 0x79a048c1d303ae10cc0e981d1059624dc7ad8f6b009102361678432810716f46428dc50c1d01f616d82e1086501ee28887370e761b8c3498fb51046237a03bc2db0a2238842ee8e7706020bf4383836901ee0474295852d09720642037c0191dbe125415c8e211cee1c1c18082fd06d22aac7da40438afa11640214069830a079a032c2db04a5018e69e85de80b7056c398815c80b317cc7bb40558b320afa029c7410576071a028c27d056a0bec17a404f8486371c0bf404d85ea312417b8c4680970abc222401b80360e72024ca17007a0edc50d403d93f6012450c8563007a1c8c6db82168093329c26689eb0e8a277201ecc85007a0b844a3403d8a2233f466e8a150afa281409a8a0b1a1627cc05683d7033d00ee14a80f107a500e609e815c806b12dc11f4031823a11d2016c32f1c0900ae22683ba804717043b3401f8afe3efa00dc5550069003e2c48700801b1274287400b8a9a0c92004c5a303dd001e0ac824502b9001605f80888007000c0b080051742006c783801f0036001478c8ba0800700145d0801b06ae0024095800316020e4c0648ee30089000e0018053000a2e840038b2700162ebc1a08ba31dfa0df40068d470c82123c5a1400d8036026478a807d1616023459a400b80620022001c0030c222dcc004812b000a2e8400d8357000e2c9c235804b01960acc35981c50015000e006802b000e2c9c01e80030bf602ec5a1400d801204ac00d81af05662dca004cba7001a0024580400d80ca006c0028ba1000e2c9c67c815117462d0c59a833f001a00ea004c095001e2d640168095001e2d6401c80051742001c5938afb08de11ac5c9800900462ebc7198491004a0c1c1828113031e0e145d181cf04de0cfc01d82750d522d9432a86f2804701940018062801300ac0028ba1000e2c9c01e846f08da008c06680d71c662cd45d7807d0012091a01cc005174200b45c981bb036601ec5d7402d9caa035c0ae400f800a2e8400d8357001e06dc5b98b9301960d72007c0650006003c5d7834d00c62e4c784802b000a2e8400d8357000e2c9c01e8003198a02cc1ae8b72801f00b45c98b4300ca00ac00d80051742001c593803d00062bec05d804f01f62e8c12b825b001e2d92016c01b0252066a015c0051742006c0168b1500562c0401c80c9072611ac1188357095e0c840248768807303241ab812b095e011200dc0051742000c57d846b08d22e9402a8ba71686006c016802f009a08c458a8b590b12120432186a5064e2ebc2d3809b0605006e5d28b43017e01545d380051742001c593800308da2eac00d8b15019e05cc31f86410c8a1a84316864d0d6e09ac7648ba307fa014200dcba51686006c05f8005174201545d38007164e00f40018afb01ae05cc321803908ce2e4c2d58671175d01461828daf1dfa0e841be86490cf601645d78e330b62014200dcba5000e2c9c59a80d300362c2c041805a80372d0c0038b27166a2e9405f80051742000c26884d700de01f458080690c7238bc2408d5907fa18fc328801b174636bc5d583a10872117466880da80372e945a18003090218fc350846d08d60cf400d832880df001c59380d3007a11bc23685f900d319045a18ba50006120202ac055168501960038b2708022eaa02dc0b9000a2e840038b27007a000c237846d0bf2016c31783a1075203e45d183fd1b5d016e237846d11d501565d280bf00aa2c541fa80071de22c9a02acba5017e0d240028ba1000e2c9c00181730c7e1a8401d8ba31dfa0df432483a11b5e0ff4717853100ca2cd201dc46d08d6100c195400580762e9c234846d000a0952028cb9304562d6201dc46d08d200140188baf068e0c4c1c38ba508c22eca018c5ab176500165b98005068e2ebc1a18ba5068a2e9c34f862b000e2c9c00180a1025611ec58a400596861a5c3168007164e01545d3806f162a04ac01880bf023e01a45b98ba516ca2cd40258005172500c65b98007164e00f4001869f0062016c0d78055174e01bc58a812b0d2e1a841598ba500762c2c061860500a100ee02a8ba700de2c54095869b0c2a1a5c350803100ee2e8c01d80c70d122c0203bc46d08d60ea4194406f8d3e18ac0038b27000611ea034c0bb00cb054458040558d321b0c001829680a32e8c78d8baa80771a7c34e8007164e00f4001846b08d20d4c30281af00b602e45858b730d0201445d7400b96ca2e4c2978b58800f015401d8b3502ca2e745d5800b162a048c03483fd000e2e8a005c03b166a058c585800b174201945d383451686000c0bb86990c823f1a01dc00b174201945d38345168600ec58a83f702ee391c774403b80162e840328ba7068a0154001846b02460ff401d8b0b02d22e74037806980aa048c5a18afb198e15c4154823d02a900ee02a812307fa2eac0058ba100ca2e9c1a28b430062000c57d846f08da11a401d80b7198e088c2b880691746106420b82a906a208f45ac8b93036e11e2037c42b17461b04350815680cb049c02a806f01ba2cd45a18123162a042c066802300162e84001806517460cc41a983a10e1e2c2c0b48b9d028e0cd40d64065800611a41fc806480df2d0c0058ba100622bec236846b08d20ff4208841508262eac5d180410676055c35186a90d421a6436a863f0626001c59a8bb300de16ac58a8baf198e03a41a88b58800f))) (q (ReplayFast.packedGroup 6 0x2b0a05ec45f156102e622f89be816f117c48340b388be2932056c45f152d02a622f88568143117c169809b8b4a16742e38373027e056a04cc45f1f0500b6016842f19f637b407f846303860c2a04bc8d708be237422888d5089a3e3c46c405388be014a048c3e90a8e107479a8a48811b1664138841e80ef1da40d34051871a377a026c2cd1529011629281a1065a0ef4022404985ea013402882f918a100fe0018216807b049c186402387c2159c01140358af600d2019c03d0006024401f845f00ee00ca01fc45f000600f415a8091007e0124019403f85c2144466e80af0e6e00fc32f81eb012d012601e82b5000601243a985110a7615f4046808b0126186c120408d807a000c024820105c2023203bc2b50092074c3a984fb02be227c55380971b3a327c57080770499025e02482e109f6144466e823f0c661c4c39b84bb0972047432f86e303da1e1c7da4033807a0ad400187530a2200cc50e8f5b1f9e27341658a3080670ad402482e10a22162404b80330a4a372c39b8e8b0986337a019c04905c211a427d85110b7a27d47ad8f610afe3f3c4d589b30e6e1cd411f80af14820964158865f07be08140194097856a0b8427d809713ea3d6c2bf89ab136608fc13e85710451024601e82b5000601243a982e108d214442de80850e6e3a2c66f857d08be024450e89f51412025e67d847f1bd902460018753009200f424a82b50b7a144423480850e6e0b8466f857d08be022c10580030ea6012424a82e10b7a1444234803d056a021439b8cdf0afa117c0458201011b277c54e81a1059627140c9818305d630ca045ca411462041c52b408583a6197c28481ec807b117c00180490ea60b8427d8511011600f40428dcf0e0e32143328e8b02421bdc50e89f50afa065467d8a08810b000c024808b007a0b8427d83c3010a08fc2bf857d07fe2822042c0030092022c01e83c3000601243a982e10a22021439b8e8b024228744fa857d015a2822042c1d30a2216f46658fc91e4a02e404280a90c421ae41bf867a811701240e982e10a22006476f84950572388425c87070f120bf40f88fb48093074c170846909f614442de80491b9e1c243838c8b190a199480183ad1e4901260e982e108d213ec28885bd00921cdc80183a30756322c33386ba8093074c66583a50e4100f601e858d00061d4c17084fb0a22290455389df153a15f466e8737090613a4669403d80061d4c01e810713be28c201ec20100061d4c17084fb009200f425a89291af208fc38585330afa1b6c04589c4807b111c01e4049832a32ec0578ddf1e3a05f201ecd0d1461000e27d803d08be000c24a804914c6262c17081d3011a237c68884b5154a02445748c8d06ce2b9c56e40918ee637b40ca83bf15a5023622f803d000612540248a631316074c17084fb0a2216f43848707190a337c29c8ae719160d9c56e40498092000c24a803d011a0b846868432811b0b1c02482570006144404685330af615f4259873d1d263424143872b07860f3408e81bb0cbe0ffc1c788671d7d023616384fb0a220e9c66e8db30e6e1cec04d865f0dc61a4c0ea8fb505fa0c041c580f7023a0a2408b81e68093000c27d851100923d6c7b0857f05be1cdc39a823f0cbe1b8c3398fb506960f3404682c71faa01fc1c789ab0a6e07541c582830502098c04b408d800601247b087370dc6344427d857f05be08fc25a8ccb08be2a944c586f70a3606543b98ae88007117c27d8511000601247b0857f05be1cdc11f8ccb0dc612d47da83c300d22a2c02a86f70a36065457482090b12120c7578f8080d313ec2bf82df047e14447b087370dc63ed41a5873b0d261cd4339865f1eb60b1c7ea807f071e26ac180853703b207541418281017e098c3038d470c9a0264034405588be262a001c45f007a13ec046801912521c242fe80031316343402a4003811a006422f8002811b117c288808d05c2074c048873f01263b7c15c8e211116223c32c870700661e2417e8fb5036e02ec075409188be0234001c03d00063434531400383a600f427d85110b7a0b1c001809100aa28bc39587231f1e1be46428a59086e402a048c03d1a19023622f803d13161d0c2198ae7130211344b84055858e1df4238403d8a220ad402a803d011a01247ad8fcf13920b3c4d0408d88be023401e8055056a1444445888f05a601ec4ef8cdd0afa2b4a046c05505c2262c17082db011900f61688091007a02cc7b04091818615c402a8091056a144405e80b714c6006471084b501420bf2061c05505b60b2c53140bd93be02de02a8511016633742be82d115a502ce39d86930e66326c39b86e30cbe015416882cb111e019c531409b8a6a14cc03f84fb0a2216f466e823f0e6e1cec32f86e30df21a4c7b783331f6a02041c082fd060202f40dc80c480ff13ec28885bd109e26ac7b0857f05be0a0c39b87351b66197c37186730a6a14dc1c78f6f1f6a098c05e850900fe19c472540558b96024415a805505a6172409e809b0092086c17580ab0b1a35fc3a684b30e56197c7b7809502b2331c07982770b4a036204dcf5b1ec20b7c3d787b300f5015615a85710136015401e884f135612d4050c27d014d026e1658743056a13ec2888a530afa291c3be8e97089a116452c8fcb1479015610985710e86277c02a8a59089a291a04bc6070d7a) (q (ReplayFast.packedGroup 6 0x10c4226898515be29745078aa10c060fac56640238ade12fc71a8def09ba12b2005c0630046045c03b85f3046204940958de50e6633d4052800b018a112c07c83e30e6e1ac428f842f08c618d41e1812d06d210fc1d8813101460992052c0770be608c403181250256379439a8673001610bc2c580a5028e15fc0648061027a05a41c1836c819301dc2f98125014a051c122812a814b277c005407787d6002a031c023022e002c031812d08ae0fec0924063859a0494005842f00c6277c0838e850e0a08c4062811902260c8c1ef857b19fa37f439984b50e8e3e4c0b440638016008c08b82cd024a051c2bf806302d20834016811308d608cc39a84990189018e1668125028e002c2b883ff005a0f541eb8113066e029c25a85f10255008e09a800b8016008c1668124804701dc08b80230232018c098815105b6134c6e080c8804704f4031400b80c604c40a8812d0046049422c800b0ea2045a005c00b028a018a011c023028e0bb4005c12d00c604c40a8811900ee045c22983691d3a1b3c36986011a5a1ce40528125001605a4381812a8017008c0a382f102a20a8c0058e53022502962be851d05b6178a03bc13f00c7008c0a380630b060492031c07702a2018c22a8fcb022d018e03b837500ee08ac0118147022e0294175811900c6050c07c40638256147c0a883d10192080411d8062814b08ac0a8857d02de028c0958fb90a3e1cdc66586bb019101de095812d00ee0464115851d02a211642be85e30e6e332c06486bb014a018e0ed857d0bc61ccc64d8f3b0a7e17fc15c873b0d261cd435f878900c60bfc0b981b31a2e081a03bc51d02a211642be822b0bc61cd403b85bd0046051c175821b043a08045bb858d1c82384c13d8169018a062c66383e10ad630cc1128c0080ef06540a884590afa04ac2ff80c8804705440118123024a0bbc166812d04ae04f46a2821d02d2083413f812b0402097c16e8c490226070403b412382a216140118243022e1154095824505d2147c2f18737199604f412b80c90d76028c0ad812302d5091616580c908e605a2121c5bd00460a640a885850bd22bc409580f91e22147c7cc80c9040204b439b81d3170e1122011c24501f2090c0a881250496046412381690046045c0a1c44b0189008e172813f1f96012c062812d02863f4401187348497115422c81171f9604b2123c2e50dea161417282470e6509161218119024a05442c28f8f022e115412242478eda0312122c2e50bbe1ccc64d8d7b0191090e166812d023205442f98db90256180c089423d827e05ba11acfd902b103fe07f816c83d707ac21982e102a908c6092822b85c204aa0b3c167056e00aa102ccbb04cd0626282808705823e3429b863d0cb104e628180870612347a04fc0870e5d017e0c3818900be142c04f820502720562025c04b1c9908a61db8223843e02aa110c72d0e76324a099c2611c5204ca105c09705ba0b7c463408784160b141638087119a1134465421f80ae24220a0c1411e9108161ed809f062d021e10282b5027a3434640802780723964043815b09c613a40ef812301de05ac01380c11c1e348c1828d1c8417081415a8ae68413118c2d78466840b014c15d82c7089a239c2288f8f0055080e1e183fe83470b7c4ef8160810b1454042402388d2008a06dc1db05ce147c2ee40778a46179c2d68d9e80eb15bc03b402b8002036c2268a2d1f96036c101844d145a00ac4eb8a270292393409f854d00ea11140d18a3080eb15342a38037076e28dc67487350d7e116406d844d145a16043a48425096a01d2101c0db089a04d4516402b840600ac7e58a2c805700ac06d4203876e28dc513851d0afe095c06d843305d228cc10182b50002113451682f31f99080e1db8a3701b613dc6d981f18ac6000203ac5b900ea16ca093c5c71c9a3e3c7e5813f0a8e15341f7816d007a0944085401b824632e400d8127104d07be3d180aa8267083411a40a18eae052204dc5c9027a00f40b5407581360a4c14a85af0292118c00e814d00ea001e09f80068137026c05081ef02660bac10f813f07ce0fbc33a837503e211120f9c5bb1ba907c61bd85c283df02842e3809b061e0a9c392408b88be022a0b3c45f02cd07ae22f8d4a83b3117c53441d588be1f020e7c45f0dc9073622f8f868397117c6ce41c788be35320e2c45f1545070e22f87ba837f117c3cb41b988be21e20dbc45f10ed06d622f879a8363117c3ea41af88be207a0d4c45f10b5069e22f8a1c8343117c4f0419f88be28420cec45f1411066e22f89868327117c4c8419188be24e20c7c45f12fd061622f886c82ff117c52b417d88be1ffa0bdc45f0ff505de22f8a5e82d3117c4e8416388be25d20b0c45f1295057e22f89f482bb117c4b5415788be265a0aac45f14d5054622f8ad6828f117c510414388be2bb2096c45f155104ae22f89928253117c549412588be2be2090c45f1255047e22f876e8237117c3b5411988be299a08bc45f15c5044e22f8af28223117c169410f88be2662086c45f11a103ee22f8a6e81f3117c54740eb88be2582074c45f150d037e22f89ee81bb117c4d640db88be28d206cc45f1519035e22f88f881ab117c46240d388be245a068c45f1221033e22f88fc819b117c47640cb88be248a064c45f124d031e22f89fe818b117c56340c388be) (ReplayFast.packedGroup 6 0x6424a80931c36388418082fd0cb21c1c05d811d00ce14b433886830696066c35a8781079d00d628881d709f604fc222836304b9001600983b70242001406981351f1e03447e581cf01ae033c1e28042800b013c04b8013051a03540ed83b70426048405b82d500be00140c68217006a032c0228195040a01c415a86671996038c0a98c9b087a04ba022c58d04f21bec07e80d1008a1c6c1b480ce800b0edc00980d502420b5402a8005056a1bb43778c9b0e6a18ec29d8cde80bf112c06b40058026163406a81db076e084c090851105aa142c1cf8055056a036c710835f0e0e0c0417e805f000a02741b8815901e2053202fc50b051a16341098021020603bc13c806b00be01d2002c11d023e046c0d58365096a032c265857b0946001425040558a160e7c1468ddf049e086409d8187029a0ab2027c3b70532095c1794013876e004c11183b70026021c05582d5053a1c2434684f700ae218442e830105fa047405285150d1e373c07b84748027144416a807309ee004c2b180870a2201cc27b8aeb1b6615f404482031179004e14c805315d622ea001c00b005201fc100800313be079402a8157034603540b0819b09f615fc7ad8c5d0b1619a411f819108ae01e40a582ab096a08540ae80131bda013a02ac00313be00a4005808700aa231c1058119012d015603f84d90016000c4ef80ab014a144403f81e5027a087403483ff0eee0f0c24b400380aa000c02ec0a501550156014815701aa000c0c7807f001613ec392819b1bd6136439b81910cbe1b8c7ad82c311be058425a8f6b03a2138c0f48da1030238d402a40038016144427b8087013e017449988bd0aca390c7ad8e930e56250c25a865f1ed6074427181e91b42060471a800280bb01fc04f813d043a0524043800b09ee14442be80f91d2e017422a88be81f315942b1893080bb002c055857d00fe04f410e8149010e13dc2888fa91e563a5c1e184550f4a118c0b687990b46040c7b5822700ba13a41dc409f89b201fe04f82eb05aa002c07c82cb0226021c573813d190239640e8810700fe04667ea85631175044e04f82d500160bac0b08e9b0e6e1b8c07c82cb042a035446f8ae7096a066c09e8c8100c639640b184e903be406c2258d9f01d6064c0d58e8900a903e604f82eb05aa002c07c82b5022606d40df816101aa045e03d8e9a8227144408981170efe1dec496807b0aca337c795857d07860ffc4a141179d363d6c3ba877900f5044e45c8765012d03e609e8e590016027c17582d515ce01a40b081911eb60352034c08701f20df40838fd50aca158403488b8820f1dfc3bd8097128a01ec6f58d0b19fa0d6a07cc08701f22514227893e81f33f542b28935089e24ba04fc02905d60b5407c802902ae0b2c052809e81f3055c4a688c701f224ea027c571009e029a07cc5651f0903b61618190806b13d401a407f810e01fa064c087084503162f987b0814b17cc3c74089810e1cf203bc08719fd018e165814080b30b640fd404d8be6076201dc2cb007500362888cfd0e6e1b8c66581f7099e07d40518f2d001901060208088803f15fc11c400b803e018c4fe805913be013400f800b1e4626f45578973201e24142b2857d03310136026807680c7013400f80631591020e1e882ad05ad018e02c8063001604f404182cb0402021c62a8439183d020e00f89bd05be002c043857f00c6007c2b2820d0106029439a866f0ce604ca052c01f201e3372041c0870b760f9422a8cf101061cd4391844280b3007c525801f009a2b240528a9500b2002c217863514ea140c1e04059803e292c0268063003e002c5648aaf010e0b6c22a867f087624144b9900f00b10136052801f00990296052801f12090296052801f12e502960318369003e14840528aaf08a601660058505003e080404380c5159201642c98029170e27f42138a4a818b15f428282e11f5214d43d540a583a614840318369003e002c2dd80a5137a159416482010156016464c891908ee115c3958b8703c10296005850500c6007c2c5837700c2292a03bc01f1591018e052801f155e002c0438077018a0a642f48063003e11040a78ac9201a0b7c11087330cc617f46c58abd12e60dd400f8a950016021c03184051582008c23e8904818b031403b8063003e002c09f8a4b08622b24025842912a903160528077003e002c5578a4b137a06942188ac8814b007c09a801480c7018c03bc01f0029018e00f89fd00c6007c6948ac880c7007c482800b10fe292c1178fcb1529007e031801f0016158c04382bd014a17343918c8500ee3f2c09a8f8f10fe03142be8ce91f7225a2062c00b153600dc52a813912f901de00580870ac617343918c85018a032403b891515422b3411789df14b90326005844d19d22a82062c00b010e158c2e68723190a03e406280c901d903e600580870b9a1c8c4ef810700fa33fc51880db131d03b60058acd089e00da064c0c900150316005856307a2118c1ff8435008a08b404a80c5019311342be8406818b002c487891912f9029600580a51f1e3742052c00b0a0a245403bc44d0015007e03b85c71f9604fc09a8f8f1c9a151c2a6801f00ae11940768466803f002c2b1845113da29b400f88f680ef002c226800b0ac62b945078915001615fc16f8fa90a3e2612031c00b0be600a42c982cd1b72)))) (q (q (ReplayFast.packedGroup 6 0x9c25987290cde00241db89c1140238540c0800703de004455f80030a2615bc0118ac503e60f7c7008ab307fe162c217841b07860d546f74009810e009c2598723190a1cac3718003000e13dc7b08ce9001200346858945140610bc00b4009810e12cc39686930e4632ac642872b0dc6332c28983a109ee00346d984f900ee342c29d8579006a0a645818009006e1e94098842f0e0a04243d685470aa6156c702815906e6003a01ac513010e13dc02283791b9e39f418082fd078e0f241d581bb023a3c9478281d11ed61fba013c3b70ac6159401a8027133e27043a188ca806b00ec14c8003006a0da42b285630a6a14cc1db84f71382232c22b87ab008900d62b18031800e0052017cb0312f1000e00383b7000607bc017808709ee259c0068aeb009228ec1e1803b07fe26c42b28034805f001c1db800303de00c40174017802e373a017c00d010e13dc0178077006a277c016803793062bac518400d801a01f201ac08709661cb4349872b0dc6144427b8db309f215f422d89790ca2373c180863f05fa0474240402f810e12cc3918c851ec21e4c4a28fb3005e15f4016878c8063158c00a402f810e13dc7ea80771419005e1e1846280130b6c14f4003802e000c055800904020b8402483c307fe00ec09e844f089a00bc22a866905d626dc47f8f5b13ed00be1708049010e13dc53280c909f204742998649069608fa004c0170076000c1db800908c614541e1802f011215944da4009827a172401d8229001203140ac8565081100be1e8804c802f005c02e80170a2a021c27b80ab045200d41cd82d900b200dc0c486670d1a1c2407b802f1cfa0c04018852a806b0edc01a4017810e13dc03e804b15d601241e183ff002e23843f287e3147201ec6f5401789ee021c575844f00020dac00b80950e3207b448c80470cb1012e02287430095013622780008097113445d40498a2213dc6e780890e0e011e2998e6c808b000c219403b800a136201bc51509ee0a740e4402b821228fa012c32d1b6212fc0de80228003009400083b7025100961db8001000e039a000c00b004a0004006c2e100050006000800d0ac600dc003802a806f1134006402b804a00340438fd51f6227a42be83dc804b0094015800d0bb200ec01b81090002158c00583ff1c0a144427b8a3f02ea0b541328131010e36b4809403b801600ac000800d09ee14442be8762804b00ac0068025012e07c44aa402580560094172800d0422323c0004025801a14140158b03127d003606b800701d203ac006802b004a00dc22a857d035e121c39b87330e76197c3718c9b0d26019c005400d804a00dc2be800d01be086c00382eb1a1a03a407582b501ae11542ff81951f5a384a012c0eb004a037400680df0212277c01581671e7a0e5413e857b085e381406c8dfb0a86003a012c00d01be084c005804501d6277c01582e703b6009415a8e2105fa001466d4025801a037c00589df0056011407581db01ae0ae476f865900a100362bf82df007600dc09a80e9008a003407d80251a61003601d8037005a036400580eb05be065c00640458a22002a01dc2df000e03a401d813d008a0844015403b800e03a422a900d0e6e332c16f80d701d6147c35d84730146037401d816e808b04c409e82a500550096005842f0e6e1b8c23183c31f6a035a010c0870d7603b200ec087012e0b0c08740179c920e5a003c135029200740038fcb027e05b40b580c101620564036803b0141001e00b8fcb0b8e3e3c0a48431027e3934012801d0042119c23184450a8e1534779831b09c20d8c273803d07da21fc022823d1f9a0a84051808f01820ad41248159000e011c005819507b2073402481eb004e114418f404997c6308402484330b82012c39a87331f7a075c14d88bb1186035421088bc80971a14052838b19fa257a024c0490b82076c7de81fc8093157c01540459c9a15342e3801708c6151c01e887f1f9604fc022803b00b5011601d8110802f3f2c0a4801d1e6208f40b28ea30292007400b8cc700770014005403985220a3c185401b800a0554066817b02fa068428881c709f615fc745823f0e6e1b8c7da807b056a0f0c25a815507fe05fc0e381a1024e118c1048177086a006c024845502e207fc3b0402789ee00141008027015600e4614803b0a2a0e6c58180590e12087c430885d01ee047429684751d0100ee4bb8743117500e616d82d90149009e21980ab000a021c01381ad006a1fa44ec88e30fda045a013ccbf1c82042401a88e3032a0efc52140058ae20b541db80050026009c179843301560a3401d80350fd2014c47187ed007214cc03d8fb8807700d42b1828d0ae2021c01cc51509ee16ec16a8fb109f212cc29c857d0e561cb466586e30d2624a429684b5014e23941808919010a3bdc800402785d63204165813d004d00d602b8a4e80270edc0028013006a0bac64082cb0076018c01c810b03be077409e816b1c1e020c0604035876e001401a801304020b54066817b02fa0bcc219817f0066084c2c6828d0afa3ee4057807b032a0ad46f4875d0096010e22a8176802700d4217858b00c2118c06682f3086600cc109828d1f26042433c808d0202131c1858090800b004c0028035809a02aa002c00500260b5401a80430a22075c27d806e808714440eb84fb05aa06dc0dc80991dbe) (q (ReplayFast.packedGroup 5 0x168c2128003000a015c00383ff00221cec349873319361cd435f87370dc6197c1f0857d081a019c00a80f5007a102c2e48042802b000c05583b7000a015c003800f07fe004439d86930e6e1b8c32f87331936019c231859b0b46005416f8f5b0032006c00440198e6e332c288803b0136070c051802100f5005639d86930e6e1b8c32f87331936019c0d881a1027a00ec0b6801d05aa01ea008c5111ec20062007c0ab000e001402b851100060f0c0078fb50e0e32147b08011002a00660cf8d830339005600280570a220f0c7da87071dbe0054022401782ee360c0bf40158786001402b85111f6a1c1c6428461000e000c019900b1f7207140e580390ed100461e185111f6a1c1c6428f611dbe1994384865b09f616f41fe801105aa400c66e8cfd0a72011401981d303f21bf41d6801513be022a00ac1a703c6057a008c1050056068409e803b043a03fc0b7801d021e03cc0ac80951c1e0e4c0f38311030600fa007c0ab000e001402b800301a6003c22b80cf07a2112c000400f801e034400380d307c60f0c00a844b002200041e880ce802b14ec2bf809713be00ac06680d50026075405a401186d214442ed87370e6a1ccc358867319ea0ec421f80a3026205ac0b780f502120b54009809704c20432007c00701a60f0c288857d1b06115422587370e6a000435886bf07a2033c1b483b1022a028c098816b02de03d40098d15046a331c1fa83f307263052004c17d02f603340ea807a800b0014001800f017202b41db8237002202f400380150a26360c0d480a90011004600880b3005208dc4ef80b71eb6031a008c513056e083c008823702c61c4412086ad018d004610782b7000e005422b80b502c5003e001800501720b3411b800f017a00b406180b71eb6019406389df0165003e003801500060b3411b8511035202a400280b91b06002605b82c3001a01ea002c003007602cc00280ad059a08dc16d8511035202a405b805309f6075c76f80191c421c1c5094005800600ec05b8053006200ec05981d709f60da473b83b7046d000e04380070006009c2598723190a002401d800f000a005403e8d0a800b11340018087004e12cc3918c85001e33a4004803b000e13dc0028011005600bc52840119ec20f2c3a18096801f0edc00381ef089a001c1db81ef001200ec00184f7149e0ddc4bb400980120edc00381ef0022005c55f89c1001e000c1b48087004e12cc39186cb0e561b8c32f83a1089e00042858023026225dc04384f706ee373c52783c305d60dbc3ce8908804713dc01189df149e03944bb402395662a6474e401780120af2007c3b70012001c0f7844d010e) (ReplayFast.packedGroup 3 0x35642f082ff081e0a1402040098156003c1ff8007000a015c001801104ae163400a80090b9204f401d82eb04363dac022800d040230a461084e30066316c05f8d5902f213f460c80e107e1005627d851105b63b7c04982b903ae125434587071c3a0bf41808fb50102047405f813680130044055800f07fe001c00280570a22000c00b817f02ee1cdc39a83e10afa115437186bf1d0212d4004801305163e4a004c0050156015c2888003000e003c1ff8017001a0022008c0030156001402b8007001e0ffc008873b0d261ccc64d87370dc6197c23185a30b3600640c28067002a05fc2e4803c803302ac00784630b36))) (q (ReplayFast.packedGroup 2 0xffc004800701a6000410082eb185202fc0084001807604342b5813d0a2203446c18735089600041f185bd012e007c6ed8edd0ade3e5c06582b50b12009402d40118012000c01d810d027a001405580570a22001c069800f07fe03446c1873b0d261cd435f857d08aa0f8c08d825705d634341008c21056a) (q (ReplayFast.packedGroup 1 0xe24086801305b6001c069845504023172000c0050156015c00680030156001c00480d3001e0ffc002805700020bac1008c5b0156000c0028057001e) (ReplayFast.packedGroup 0 0x58003001202ac00783ff01a2001402b8001019a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21691 : (runProg 6 (evenMask 217) (s21691,get4 s21691 0) p21691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4191 := (m.poolC true [22, 25] [2] 0 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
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
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h15 h24 h32 h46 h64 h78 h79 h86 h87 h96 h106 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21691 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4418,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R Z5472 u106 106),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1230 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2196,(R Z7109 u24 24),Z2196,Z2196⟩,Z3337⟩,⟨⟨(R u1 Z182 1),Z4648,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u32 Z1399 32),Z5678,(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2581,Z3593⟩,⟨⟨Z529,(R (R Z5149 u86 86) u106 106),Z529,Z529⟩,⟨(R (R u32 (R Z1630 u24 24) 32) u64 64),Z5989,(R (R u32 (R Z1630 u24 24) 32) u64 64),(R (R u32 (R Z1630 u24 24) 32) u64 64)⟩,(R u53 Z2760 53),Z3806⟩,⟨⟨Z864,(R Z5286 u87 87),Z864,Z864⟩,⟨Z1928,(R Z6469 u24 24),Z1928,Z1928⟩,(R u57 Z3013 57),(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1282,(R Z5504 u120 120),Z1282,Z1282⟩,⟨(R Z2240 u111 111),(R Z7334 u24 24),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3390⟩,⟨⟨(R Z277 u86 86),Z4705,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1471,(R Z5728 u120 120),Z1471,Z1471⟩,Z2634,Z3642⟩,⟨⟨(R u4 Z566 4),(R Z5182 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1764 u106 106),(R Z6174 u80 80),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u53 Z2822 53),Z3868⟩,⟨⟨Z952,Z5334,Z952,Z952⟩,⟨Z1977,Z6537,Z1977,Z1977⟩,(R u124 Z3088 124),Z4254⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4554 u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1322,Z5540,Z1322,Z1322⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7576 u24 24),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3470⟩,⟨⟨(R u68 Z361 68),(R (R Z5067 u86 86) u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1509,(R (R Z5779 u106 106) u120 120),Z1509,Z1509⟩,(R u124 Z2700 124),Z3725⟩,⟨⟨(R u78 Z631 78),(R Z5211 u87 87),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u4 Z1828 4),(R Z6306 u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2929 57),(R Z3934 u106 106)⟩,⟨⟨(R u68 Z1004 68),(R Z5381 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2029 u111 111),(R Z6642 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 (R u53 Z3123 53) 57),Z4312⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4587 u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1364,Z5565,Z1364,Z1364⟩,⟨(R u112 Z2497 112),(R Z7661 u24 24),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3533⟩,⟨⟨(R u65 Z428 65),(R Z5104 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1562 32),Z5830,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u117 Z2740 117),Z3776⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R Z5256 u87 87),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨(R u68 Z1864 68),(R Z6402 u24 24),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2951 57),(R Z4166 u86 86)⟩,⟨⟨Z1082,Z5429,Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z6819 u24 24),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3235 u64 64),Z4376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4478,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5479,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2210,(R Z7113 u24 24),Z2210,Z2210⟩,Z3352⟩,⟨⟨(R u65 Z202 65),(R Z4678 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1418 u60 60),Z5686,(R Z1418 u60 60),(R Z1418 u60 60)⟩,Z2585,Z3613⟩,⟨⟨(R u79 Z538 79),(R (R Z5156 u86 86) u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u65 Z1698 65),(R Z6054 u24 24),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2784 117),Z3827⟩,⟨⟨Z905,(R Z5291 u87 87),Z905,Z905⟩,⟨Z1937,(R (R Z6482 u24 24) u111 111),Z1937,Z1937⟩,(R u124 (R u121 Z3027 121) 124),(R (R Z4214 u87 87) u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4514 u106 106),Z35,Z35⟩,⟨Z1300,(R Z5522 u106 106),Z1300,Z1300⟩,⟨(R Z2266 u60 60),(R (R Z7425 u24 24) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3418⟩,⟨⟨(R Z303 u15 15),(R Z4714 u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1476,(R Z5748 u120 120),Z1476,Z1476⟩,Z2648,Z3649⟩,⟨⟨(R u68 Z586 68),(R (R Z5189 u86 86) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1788,Z6194,Z1788,Z1788⟩,(R Z2880 u64 64),Z3876⟩,⟨⟨Z967,Z5354,Z967,Z967⟩,⟨Z1984,Z6550,Z1984,Z1984⟩,(R u124 Z3094 124),Z4270⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4560 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1330,(R Z5546 u106 106),Z1330,Z1330⟩,⟨(R Z2347 u111 111),(R Z7634 u24 24),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3475⟩,⟨⟨(R u68 Z373 68),(R Z5074 u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1518,(R (R Z5785 u106 106) u120 120),Z1518,Z1518⟩,(R Z2715 u120 120),Z3730⟩,⟨⟨(R u79 Z638 79),(R Z5217 u87 87),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u4 Z1836 4),(R Z6322 u80 80),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2934 121),(R Z4126 u86 86)⟩,⟨⟨(R u68 Z1012 68),Z5406,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2040,(R Z6678 u111 111),Z2040,Z2040⟩,(R u121 (R u117 Z3149 117) 121),(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4606 u120 120),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1373,(R Z5583 u120 120),Z1373,Z1373⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7675 u24 24) u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3539⟩,⟨⟨(R Z461 u14 14),(R Z5109 u86 86),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1571,Z5855,Z1571,Z1571⟩,(R u117 Z2745 117),Z3783⟩,⟨⟨(R u79 Z748 79),(R (R Z5264 u87 87) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u53 Z1885 53),Z6414,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z2955 57),(R (R Z4174 u86 86) u120 120)⟩,⟨⟨(R Z1098 u24 24),Z5446,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u121 Z2123 121),(R Z6823 u24 24),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3260 u111 111),(R Z4381 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4489,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1248 57),Z5486,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2219,Z7132,Z2219,Z2219⟩,Z3359⟩,⟨⟨(R u65 Z214 65),Z4689,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u124 Z1430 124),(R Z5704 u120 120),(R u124 Z1430 124),(R u124 Z1430 124)⟩,Z2602,Z3617⟩,⟨⟨(R u4 Z551 4),(R Z5163 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1734,(R Z6122 u24 24),Z1734,Z1734⟩,(R u53 Z2808 53),Z3832⟩,⟨⟨(R Z915 u86 86),(R Z5305 u87 87),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1962,(R (R Z6492 u24 24) u64 64),Z1962,Z1962⟩,(R u121 Z3037 121),(R Z4233 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4529,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1309,Z5527,Z1309,Z1309⟩,⟨(R u124 Z2278 124),(R Z7502 u24 24),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3425⟩,⟨⟨(R Z330 u87 87),Z4729,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1498,(R Z5759 u106 106),Z1498,Z1498⟩,Z2663,Z3684⟩,⟨⟨Z599,(R (R Z5198 u87 87) u106 106),Z599,Z599⟩,⟨Z1813,(R Z6234 u80 80),Z1813,Z1813⟩,(R (R Z2885 u24 24) u64 64),Z3881⟩,⟨⟨(R u4 Z973 4),Z5365,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2001,Z6562,Z2001,Z2001⟩,(R u124 Z3098 124),Z4290⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4569 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1338,Z5551,Z1338,Z1338⟩,⟨(R u46 Z2365 46),(R Z7643 u24 24),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3498⟩,⟨⟨(R u1 Z392 1),(R Z5086 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u78 Z1545 78),Z5795,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u53 Z2726 53),Z3739⟩,⟨⟨(R u78 Z683 78),(R (R Z5225 u87 87) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u68 Z1851 68),(R Z6342 u80 80),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u121 Z2939 121),(R Z4141 u86 86)⟩,⟨⟨Z1023,(R Z5413 u120 120),Z1023,Z1023⟩,⟨(R u112 Z2058 112),(R Z6710 u64 64),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3205 u110 110),Z4350⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4625,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1384,(R Z5663 u106 106),Z1384,Z1384⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7687 u24 24) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3568⟩,⟨⟨(R u78 Z478 78),(R (R Z5128 u86 86) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u79 Z1598 79),Z5862,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u117 Z2752 117),Z3789⟩,⟨⟨(R (R (R u79 Z756 79) u80 80) u111 111),(R (R Z5271 u87 87) u106 106),(R (R (R u79 Z756 79) u80 80) u111 111),(R (R (R u79 Z756 79) u80 80) u111 111)⟩,⟨(R u117 Z1907 117),(R Z6450 u24 24),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u124 (R u121 Z2976 121) 124),(R Z4185 u86 86)⟩,⟨⟨(R Z1102 u24 24),Z5453,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2131 u106 106),(R Z6889 u24 24),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u112 Z3293 112),Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4498 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1271 121),Z5497,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2235,(R Z7229 u24 24),Z2235,Z2235⟩,Z3382⟩,⟨⟨(R Z250 u14 14),(R Z4694 u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1447,(R Z5716 u106 106),Z1447,Z1447⟩,Z2610,Z3633⟩,⟨⟨(R u4 Z560 4),(R Z5171 u86 86),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1750,Z6134,Z1750,Z1750⟩,(R u53 Z2818 53),Z3841⟩,⟨⟨Z938,Z5325,Z938,Z938⟩,⟨Z1973,Z6514,Z1973,Z1973⟩,(R u121 Z3041 121),(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4545,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1314,Z5533,Z1314,Z1314⟩,⟨(R u46 Z2299 46),(R (R Z7511 u24 24) u64 64),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3443⟩,⟨⟨(R u4 Z341 4),(R (R Z5057 u86 86) u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1502 32),(R Z5766 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,Z2678,Z3696⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z5206 u87 87),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1818,Z6258,Z1818,Z1818⟩,(R u57 Z2920 57),Z3885⟩,⟨⟨(R u4 Z986 4),(R Z5374 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2024 u111 111),Z6610,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u124 Z3102 124),(R Z4298 u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4582 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1343,Z5560,Z1343,Z1343⟩,⟨Z2418,(R Z7652 u24 24),Z2418,Z2418⟩,Z3527⟩,⟨⟨(R u65 Z421 65),(R Z5094 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1555 32),(R Z5813 u120 120),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u53 Z2735 53),Z3756⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R Z5234 u87 87),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u68 Z1859 68),Z6361,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2943 121),(R Z4153 u86 86)⟩,⟨⟨(R u53 Z1033 53),(R Z5421 u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u112 Z2067 112),(R Z6752 u24 24),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3211,Z4366⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4643,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1391,(R Z5671 u106 106),Z1391,Z1391⟩,⟨Z2560,Z7801,Z2560,Z2560⟩,Z3583⟩,⟨⟨(R Z515 u15 15),(R Z5136 u86 86),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1612 32),(R Z5871 u120 120),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u53 Z2756 53),Z3799⟩,⟨⟨(R u65 Z845 65),(R Z5277 u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1914 117),(R Z6458 u24 24),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2999,(R Z4191 u87 87)⟩,⟨⟨(R Z1153 u24 24),(R Z5465 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u46 Z2154 46),(R Z7038 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,Z3319,(R Z4406 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4473 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z1231 u86 86) u87 87) u120 120),Z5473,(R (R (R Z1231 u86 86) u87 87) u120 120),(R (R (R Z1231 u86 86) u87 87) u120 120)⟩,⟨Z2198,(R Z7110 u24 24),Z2198,Z2198⟩,Z3339⟩,⟨⟨(R u1 Z186 1),Z4673,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1400 32),Z5679,(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2582,Z3594⟩,⟨⟨(R u79 Z531 79),(R (R Z5151 u86 86) u106 106),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u1 Z1663 1),Z6022,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2761 53),Z3809⟩,⟨⟨Z882,(R Z5287 u87 87),Z882,Z882⟩,⟨Z1931,(R Z6470 u24 24),Z1931,Z1931⟩,(R u57 Z3014 57),(R Z4206 u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1288,(R Z5505 u120 120),Z1288,Z1288⟩,⟨(R Z2241 u111 111),(R (R Z7342 u24 24) u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3412⟩,⟨⟨Z281,Z4706,Z281,Z281⟩,⟨Z1472,Z5730,Z1472,Z1472⟩,Z2635,Z3644⟩,⟨⟨(R u68 Z574 68),(R Z5185 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,(R u117 Z2843 117),Z3873⟩,⟨⟨Z958,Z5338,Z958,Z958⟩,⟨Z1979,Z6541,Z1979,Z1979⟩,(R u124 Z3090 124),Z4258⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4556 u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1325,(R Z5542 u106 106),Z1325,Z1325⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7577 u24 24) u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3471⟩,⟨⟨(R u68 Z366 68),(R (R Z5068 u86 86) u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1511 32),(R Z5781 u106 106),(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u124 Z2701 124),Z3726⟩,⟨⟨(R u78 Z633 78),(R Z5213 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u4 Z1831 4),(R Z6309 u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z2930 121),Z3954⟩,⟨⟨(R u68 Z1006 68),Z5382,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,Z6646,Z2030,Z2030⟩,(R u121 (R u117 Z3136 117) 121),Z4314⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4588 u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1367,Z5575,Z1367,Z1367⟩,⟨(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112),(R Z7662 u24 24),(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u110 110) u111 111) 112)⟩,Z3534⟩,⟨⟨Z436,(R (R Z5105 u86 86) u106 106),Z436,Z436⟩,⟨Z1564,(R Z5833 u120 120),Z1564,Z1564⟩,(R u117 Z2741 117),Z3778⟩,⟨⟨(R u79 Z742 79),(R Z5257 u87 87),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6406,Z1871,Z1871⟩,(R u57 Z2952 57),(R Z4168 u86 86)⟩,⟨⟨Z1093,Z5430,Z1093,Z1093⟩,⟨(R u57 Z2089 57),(R Z6820 u24 24),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3237,Z4377⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4479,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,Z5482,Z1235,Z1235⟩,⟨Z2212,(R (R Z7115 u24 24) u111 111),Z2212,Z2212⟩,Z3353⟩,⟨⟨(R u65 Z206 65),Z4685,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1423,Z5696,Z1423,Z1423⟩,Z2598,Z3614⟩,⟨⟨Z543,(R Z5157 u86 86),Z543,Z543⟩,⟨(R u65 Z1700 65),Z6061,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2785 117),Z3828⟩,⟨⟨(R Z911 u86 86),(R Z5301 u87 87),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u46 Z1939 46),(R Z6486 u24 24),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u124 (R u121 Z3028 121) 124),(R Z4221 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4516 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1302,Z5523,Z1302,Z1302⟩,⟨(R (R Z2267 u48 48) u60 60),(R (R Z7428 u24 24) u80 80),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,Z3420⟩,⟨⟨(R Z306 u15 15),(R Z4716 u120 120),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1481,Z5752,Z1481,Z1481⟩,Z2649,Z3651⟩,⟨⟨(R u68 Z587 68),(R Z5192 u86 86),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1789,Z6206,Z1789,Z1789⟩,(R (R Z2881 u24 24) u64 64),Z3877⟩,⟨⟨(R Z968 u87 87),Z5355,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1986,(R Z6557 u111 111),Z1986,Z1986⟩,(R u124 Z3095 124),(R Z4273 u106 106)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4565 u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1335,(R (R Z5547 u106 106) u120 120),Z1335,Z1335⟩,⟨(R u46 Z2353 46),(R Z7637 u24 24),(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3488⟩,⟨⟨(R u68 Z379 68),(R (R Z5078 u86 86) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u78 Z1532 78),(R Z5788 u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,(R u53 Z2721 53),Z3733⟩,⟨⟨(R u79 Z639 79),(R Z5220 u87 87),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u4 Z1837 4),(R Z6326 u80 80),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z2936 121),(R Z4130 u86 86)⟩,⟨⟨(R u68 Z1013 68),Z5407,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2042,Z6682,Z2042,Z2042⟩,Z3158,Z4345⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4613,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1374,Z5586,Z1374,Z1374⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7677 u24 24) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3540⟩,⟨⟨(R Z462 u14 14),(R (R Z5111 u86 86) u120 120),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u79 Z1591 79),Z5856,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R u117 Z2747 117),Z3784⟩,⟨⟨(R (R (R u79 Z753 79) u80 80) u111 111),(R Z5266 u87 87),(R (R (R u79 Z753 79) u80 80) u111 111),(R (R (R u79 Z753 79) u80 80) u111 111)⟩,⟨(R u117 Z1900 117),Z6422,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2956 57),(R Z4181 u86 86)⟩,⟨⟨(R Z1099 u24 24),Z5448,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u121 Z2125 121),(R (R Z6826 u24 24) u111 111),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3261 u111 111),(R Z4382 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4490,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u121 Z1265 121),Z5487,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2224,Z7146,Z2224,Z2224⟩,Z3373⟩,⟨⟨Z225,Z4690,Z225,Z225⟩,⟨(R u124 Z1435 124),Z5707,(R u124 Z1435 124),(R u124 Z1435 124)⟩,Z2607,Z3619⟩,⟨⟨(R u4 Z554 4),(R Z5166 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1735,Z6126,Z1735,Z1735⟩,(R u53 Z2809 53),Z3833⟩,⟨⟨(R Z916 u86 86),(R (R Z5308 u87 87) u120 120),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1963,Z6493,Z1963,Z1963⟩,(R u121 Z3038 121),(R Z4234 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4530,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1310,(R Z5528 u120 120),Z1310,Z1310⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z7503 u24 24),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,Z3427⟩,⟨⟨Z334,Z4730,Z334,Z334⟩,⟨Z1499,(R Z5760 u106 106),Z1499,Z1499⟩,Z2665,Z3690⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5199 u87 87),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1814,(R Z6246 u24 24),Z1814,Z1814⟩,(R u57 Z2914 57),Z3882⟩,⟨⟨(R u4 Z978 4),Z5371,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2004,(R Z6565 u64 64),Z2004,Z2004⟩,(R u124 Z3099 124),Z4291⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4573 u106 106) u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1339,Z5553,Z1339,Z1339⟩,⟨Z2412,(R Z7644 u24 24),Z2412,Z2412⟩,Z3500⟩,⟨⟨(R u1 Z398 1),(R Z5087 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5805,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,(R u53 Z2728 53),Z3741⟩,⟨⟨(R u78 Z684 78),(R Z5227 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u68 Z1853 68),Z6350,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u121 Z2940 121),(R Z4146 u86 86)⟩,⟨⟨(R u53 Z1027 53),(R Z5414 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2060,(R Z6719 u24 24),Z2060,Z2060⟩,Z3206,(R Z4354 u120 120)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4629,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1387,(R Z5664 u106 106),Z1387,Z1387⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7702 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3575⟩,⟨⟨(R Z490 u106 106),(R Z5129 u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5864 u120 120),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,Z2753,Z3792⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z5273 u87 87) u106 106) u120 120),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u117 Z1909 117),(R Z6453 u24 24),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 Z2977 121),(R Z4186 u86 86)⟩,⟨⟨Z1146,Z5458,Z1146,Z1146⟩,⟨(R u46 Z2147 46),(R Z6905 u24 24),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u124 (R u112 Z3296 112) 124),Z4397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1274 121),Z5498,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2236 u111 111),(R (R Z7237 u24 24) u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3384⟩,⟨⟨(R Z254 u14 14),Z4701,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1464,(R Z5721 u120 120),Z1464,Z1464⟩,Z2611,Z3635⟩,⟨⟨(R u4 Z561 4),(R Z5178 u86 86),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1760 u106 106),Z6150,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u53 Z2819 53),Z3854⟩,⟨⟨Z941,Z5326,Z941,Z941⟩,⟨(R Z1974 u110 110),Z6526,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u124 Z3084 124),(R Z4247 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4548,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1315,Z5534,Z1315,Z1315⟩,⟨(R u46 Z2304 46),Z7540,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3445⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5063 u86 86) u87 87) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u32 Z1504 32),(R Z5767 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,Z2679,Z3712⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5207 u87 87),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u4 Z1822 4),(R Z6294 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2922 57),Z3886⟩,⟨⟨(R u4 Z990 4),(R Z5376 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2025 u111 111),Z6622,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 (R u53 Z3110 53) 57),Z4305⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4583 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1349,Z5561,Z1349,Z1349⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7654 u24 24),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3528⟩,⟨⟨(R u65 Z422 65),(R Z5096 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1557 32),Z5823,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u53 Z2736 53),Z3757⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z5248 u87 87) u106 106),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u68 Z1860 68),Z6362,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2944 121),(R Z4154 u86 86)⟩,⟨⟨(R u53 Z1038 53),Z5423,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u112 Z2071 112),(R (R Z6781 u24 24) u80 80),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z3232 u64 64),Z4368⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4644,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1393,Z5674,Z1393,Z1393⟩,⟨Z2575,Z7806,Z2575,Z2575⟩,Z3586⟩,⟨⟨(R Z518 u15 15),(R Z5137 u86 86),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1618 32),Z5914,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u53 Z2757 53),Z3800⟩,⟨⟨(R u65 Z849 65),(R Z5280 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1917 117),(R Z6462 u24 24),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u57 Z3010 57),(R Z4193 u87 87)⟩,⟨⟨(R Z1154 u24 24),(R Z5467 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2160,Z7042,Z2160,Z2160⟩,Z3325,Z4413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4474 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),Z5475,(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120),(R (R (R (R Z1232 u86 86) u87 87) u96 96) u120 120)⟩,⟨Z2200,(R Z7111 u24 24),Z2200,Z2200⟩,Z3341⟩,⟨⟨(R u1 Z188 1),Z4674,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u32 Z1405 32),Z5682,(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2583,Z3595⟩,⟨⟨(R u79 Z532 79),(R (R (R Z5153 u86 86) u106 106) u120 120),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u65 Z1689 65),(R Z6042 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2762 53),Z3823⟩,⟨⟨Z888,(R (R Z5288 u87 87) u120 120),Z888,Z888⟩,⟨(R u46 Z1933 46),(R Z6471 u24 24),(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u57 Z3015 57),(R Z4210 u87 87)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4510,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1296,Z5508,Z1296,Z1296⟩,⟨Z2242,(R (R Z7423 u24 24) u80 80),Z2242,Z2242⟩,Z3413⟩,⟨⟨Z291,Z4708,Z291,Z291⟩,⟨Z1473,Z5741,Z1473,Z1473⟩,Z2639,Z3645⟩,⟨⟨(R u68 Z580 68),(R Z5186 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1782,(R Z6186 u24 24),Z1782,Z1782⟩,(R u117 Z2844 117),Z3874⟩,⟨⟨(R Z964 u87 87),Z5339,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1981,Z6545,Z1981,Z1981⟩,(R u124 Z3091 124),Z4265⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4557 u106 106),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1326,(R Z5543 u106 106),Z1326,Z1326⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7602 u111 111),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3472⟩,⟨⟨(R u68 Z367 68),(R (R Z5071 u86 86) u87 87),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u32 Z1513 32),(R Z5782 u106 106),(R u32 Z1513 32),(R u32 Z1513 32)⟩,(R u124 Z2706 124),Z3727⟩,⟨⟨(R u78 Z635 78),(R Z5214 u87 87),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u4 Z1833 4),(R Z6310 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2932 121),Z3966⟩,⟨⟨(R u68 Z1008 68),Z5388,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2033,(R Z6650 u64 64),Z2033,Z2033⟩,(R u121 (R u117 Z3142 117) 121),Z4322⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4592,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1368,Z5579,Z1368,Z1368⟩,⟨(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112),(R (R Z7666 u24 24) u64 64),(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2503 u80 80) u110 110) u111 111) 112)⟩,Z3536⟩,⟨⟨Z440,(R Z5106 u86 86),Z440,Z440⟩,⟨Z1566,(R Z5834 u120 120),Z1566,Z1566⟩,(R u117 Z2742 117),Z3780⟩,⟨⟨(R u79 Z743 79),(R Z5259 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u53 Z1874 53),Z6409,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2953 57),(R Z4169 u86 86)⟩,⟨⟨Z1095,(R Z5444 u106 106),Z1095,Z1095⟩,⟨(R u57 Z2095 57),(R Z6821 u24 24),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z3258 u111 111),Z4379⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4482,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1239 57),Z5483,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2213,(R (R Z7117 u24 24) u64 64),Z2213,Z2213⟩,Z3355⟩,⟨⟨(R u65 Z212 65),Z4686,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u124 Z1424 124),Z5700,(R u124 Z1424 124),(R u124 Z1424 124)⟩,Z2599,Z3615⟩,⟨⟨Z546,(R Z5160 u86 86),Z546,Z546⟩,⟨Z1712,(R Z6110 u80 80),Z1712,Z1712⟩,(R u117 Z2787 117),Z3829⟩,⟨⟨(R Z913 u86 86),(R Z5302 u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u46 Z1942 46),(R (R Z6489 u24 24) u64 64),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u124 (R u121 Z3029 121) 124),(R Z4229 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4520,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1305,Z5524,Z1305,Z1305⟩,⟨(R (R Z2268 u48 48) u60 60),(R (R (R Z7431 u24 24) u80 80) u111 111),(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,Z3422⟩,⟨⟨(R u79 Z316 79),(R Z4718 u120 120),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1495,(R Z5753 u106 106),Z1495,Z1495⟩,Z2660,Z3675⟩,⟨⟨(R u68 Z592 68),(R Z5193 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1797,Z6214,Z1797,Z1797⟩,(R (R Z2883 u24 24) u64 64),Z3879⟩,⟨⟨(R Z969 u87 87),Z5361,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1992,(R Z6558 u111 111),Z1992,Z1992⟩,(R u124 Z3096 124),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4566 u106 106),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1336,(R Z5549 u106 106),Z1336,Z1336⟩,⟨(R u46 Z2354 46),(R (R Z7640 u24 24) u111 111),(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3489⟩,⟨⟨Z387,(R Z5080 u86 86),Z387,Z387⟩,⟨Z1533,(R Z5792 u120 120),Z1533,Z1533⟩,(R u53 Z2722 53),Z3735⟩,⟨⟨(R u79 Z640 79),(R Z5221 u87 87),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u4 Z1838 4),(R Z6330 u80 80),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2937 121),(R Z4133 u86 86)⟩,⟨⟨(R u68 Z1015 68),Z5410,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2046,(R Z6686 u64 64),Z2046,Z2046⟩,(R Z3180 u64 64),Z4346⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4615,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1375,(R Z5659 u120 120),Z1375,Z1375⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7681 u24 24) u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3543⟩,⟨⟨(R Z466 u14 14),(R Z5113 u86 86),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1592,(R Z5858 u120 120),Z1592,Z1592⟩,(R u117 Z2748 117),Z3786⟩,⟨⟨(R (R (R u79 Z754 79) u80 80) u111 111),(R Z5267 u87 87),(R (R (R u79 Z754 79) u80 80) u111 111),(R (R (R u79 Z754 79) u80 80) u111 111)⟩,⟨(R u117 Z1903 117),Z6442,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u124 (R u121 Z2973 121) 124),(R Z4182 u86 86)⟩,⟨⟨(R Z1100 u24 24),(R Z5450 u120 120),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u121 Z2126 121),(R (R Z6828 u24 24) u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3263 u111 111),(R Z4383 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4493,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 Z1268 121),Z5494,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2225,(R Z7149 u111 111),Z2225,Z2225⟩,Z3375⟩,⟨⟨Z228,Z4692,Z228,Z228⟩,⟨(R u124 Z1436 124),(R (R Z5713 u106 106) u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2608,Z3620⟩,⟨⟨(R u4 Z555 4),(R (R Z5168 u86 86) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1736,Z6129,Z1736,Z1736⟩,(R u53 Z2810 53),Z3835⟩,⟨⟨Z917,(R (R Z5309 u87 87) u120 120),Z917,Z917⟩,⟨(R Z1971 u110 110),Z6494,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z3039 121),(R (R Z4238 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4538 u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1311,Z5530,Z1311,Z1311⟩,⟨(R u124 (R u112 Z2287 112) 124),(R Z7504 u24 24),(R u124 (R u112 Z2287 112) 124),(R u124 (R u112 Z2287 112) 124)⟩,Z3430⟩,⟨⟨(R u4 Z335 4),Z4731,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1500,(R Z5763 u106 106),Z1500,Z1500⟩,Z2666,Z3691⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5200 u87 87),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1815,Z6253,Z1815,Z1815⟩,(R u57 Z2916 57),Z3883⟩,⟨⟨(R u4 Z980 4),Z5372,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2009,Z6582,Z2009,Z2009⟩,(R u124 Z3100 124),Z4293⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4574 u106 106) u120 120),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1340,(R Z5555 u120 120),Z1340,Z1340⟩,⟨Z2413,(R (R Z7649 u24 24) u111 111),Z2413,Z2413⟩,Z3505⟩,⟨⟨(R u65 Z415 65),(R Z5090 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1553,Z5809,Z1553,Z1553⟩,(R u53 Z2729 53),Z3750⟩,⟨⟨(R u78 Z686 78),(R (R Z5231 u87 87) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u68 Z1854 68),(R Z6354 u24 24),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2941 121),(R Z4148 u86 86)⟩,⟨⟨(R u53 Z1030 53),Z5417,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u112 Z2061 112),(R Z6736 u24 24),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3207 u110 110),Z4361⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4634 u120 120),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1389,(R (R Z5668 u106 106) u120 120),Z1389,Z1389⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7743,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3577⟩,⟨⟨Z493,(R Z5132 u86 86),Z493,Z493⟩,⟨(R u32 Z1607 32),(R Z5865 u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u53 Z2754 53),Z3795⟩,⟨⟨(R u1 Z814 1),(R (R Z5275 u87 87) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1911 117),(R Z6454 u24 24),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u121 Z2979 121),(R Z4189 u87 87)⟩,⟨⟨(R Z1150 u24 24),Z5462,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u46 Z2149 46),(R (R Z6934 u24 24) u80 80),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u124 (R u112 Z3302 112) 124),Z4398⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1279 121),Z5501,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2237 u111 111),(R Z7262 u111 111),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3385⟩,⟨⟨(R u78 Z263 78),Z4702,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1469,Z5723,Z1469,Z1469⟩,Z2613,Z3639⟩,⟨⟨(R u4 Z563 4),(R (R Z5179 u86 86) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1761,(R Z6158 u111 111),Z1761,Z1761⟩,(R u53 Z2820 53),Z3861⟩,⟨⟨Z943,Z5328,Z943,Z943⟩,⟨(R Z1975 u110 110),Z6533,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u124 Z3085 124),(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4552,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1317,Z5536,Z1317,Z1317⟩,⟨Z2310,(R Z7545 u64 64),Z2310,Z2310⟩,Z3446⟩,⟨⟨(R u4 Z347 4),(R (R Z5064 u86 86) u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1505,(R (R Z5775 u106 106) u120 120),Z1505,Z1505⟩,(R Z2690 u60 60),Z3713⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z5208 u87 87),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u4 Z1825 4),(R Z6298 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z2927 57),(R Z3902 u86 86)⟩,⟨⟨(R u68 Z999 68),(R (R Z5378 u106 106) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2027 u111 111),(R Z6626 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 (R u53 Z3116 53) 57),Z4306⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4585 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1358,(R Z5562 u120 120),Z1358,Z1358⟩,⟨(R (R Z2425 u15 15) u48 48),(R (R Z7657 u24 24) u111 111),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3530⟩,⟨⟨(R u65 Z424 65),(R Z5100 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1558 32),Z5826,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u117 Z2737 117),Z3763⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R Z5249 u87 87),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨(R u68 Z1862 68),Z6394,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2945 121),(R Z4157 u86 86)⟩,⟨⟨(R u117 Z1067 117),Z5425,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2079 u120 120),(R Z6794 u24 24),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3233 u64 64),Z4373⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4645,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1394,Z5675,Z1394,Z1394⟩,⟨Z2576,Z7821,Z2576,Z2576⟩,Z3589⟩,⟨⟨(R u79 Z525 79),(R Z5146 u86 86),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R u32 (R Z1628 u24 24) 32) u64 64),(R Z5970 u80 80),(R (R u32 (R Z1628 u24 24) 32) u64 64),(R (R u32 (R Z1628 u24 24) 32) u64 64)⟩,(R u53 Z2758 53),Z3801⟩,⟨⟨(R u65 Z851 65),(R (R Z5281 u87 87) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z6463 u24 24),Z1924,Z1924⟩,(R u57 Z3011 57),(R Z4194 u87 87)⟩,⟨⟨Z1155,(R (R Z5469 u106 106) u120 120),Z1155,Z1155⟩,⟨Z2189,(R Z7071 u80 80),Z2189,Z2189⟩,Z3331,Z4414⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4477,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),Z5476,(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2207,(R Z7112 u24 24),Z2207,Z2207⟩,Z3351⟩,⟨⟨(R u1 Z193 1),(R Z4677 u120 120),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u32 Z1406 32),Z5685,(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2584,Z3596⟩,⟨⟨Z535,(R (R Z5155 u86 86) u106 106),Z535,Z535⟩,⟨(R u65 Z1694 65),Z6050,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2763 53),Z3826⟩,⟨⟨Z899,(R Z5290 u87 87),Z899,Z899⟩,⟨(R u46 Z1935 46),(R (R Z6481 u24 24) u111 111),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u124 (R u121 Z3026 121) 124),(R (R Z4213 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4511,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1299,Z5521,Z1299,Z1299⟩,⟨(R Z2264 u48 48),(R (R Z7424 u24 24) u80 80),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3417⟩,⟨⟨(R Z302 u15 15),(R Z4713 u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1474,Z5745,Z1474,Z1474⟩,Z2645,Z3647⟩,⟨⟨(R u68 Z581 68),(R (R Z5188 u86 86) u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1787,Z6193,Z1787,Z1787⟩,(R u117 Z2846 117),Z3875⟩,⟨⟨(R Z966 u87 87),(R Z5353 u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1982,Z6549,Z1982,Z1982⟩,(R u124 Z3092 124),Z4266⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4558 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1328,(R Z5545 u106 106),Z1328,Z1328⟩,⟨(R Z2346 u110 110),(R Z7633 u24 24),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3473⟩,⟨⟨(R u68 Z372 68),(R (R Z5072 u86 86) u87 87),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1515 32),(R (R Z5784 u106 106) u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u124 Z2707 124),Z3729⟩,⟨⟨(R u79 Z637 79),(R Z5216 u87 87),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u4 Z1834 4),(R Z6318 u80 80),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z2933 121),(R (R Z4122 u86 86) u87 87)⟩,⟨⟨(R u68 Z1010 68),Z5403,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2036,Z6666,Z2036,Z2036⟩,(R u121 (R u117 Z3148 117) 121),(R Z4329 u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4599,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1372,(R Z5582 u120 120),Z1372,Z1372⟩,⟨(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112),(R (R Z7672 u24 24) u64 64),(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u110 110) u111 111) 112)⟩,Z3538⟩,⟨⟨Z456,(R Z5107 u86 86),Z456,Z456⟩,⟨Z1568,Z5837,Z1568,Z1568⟩,(R u117 Z2744 117),Z3782⟩,⟨⟨(R u79 Z745 79),(R Z5260 u87 87),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u53 Z1879 53),Z6410,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2954 57),(R (R Z4173 u86 86) u120 120)⟩,⟨⟨(R Z1097 u24 24),Z5445,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u121 Z2121 121),(R Z6822 u24 24),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3259,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4484,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1242 57),(R Z5484 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2215,Z7129,Z2215,Z2215⟩,Z3357⟩,⟨⟨(R u65 Z213 65),Z4687,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u124 Z1429 124),(R Z5703 u120 120),(R u124 Z1429 124),(R u124 Z1429 124)⟩,Z2601,Z3616⟩,⟨⟨(R u4 Z548 4),(R (R Z5161 u86 86) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1729,Z6114,Z1729,Z1729⟩,(R u53 Z2807 53),Z3830⟩,⟨⟨Z914,(R (R Z5303 u87 87) u120 120),Z914,Z914⟩,⟨Z1947,(R (R Z6490 u24 24) u64 64),Z1947,Z1947⟩,(R u121 Z3036 121),(R Z4230 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4524,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1308,Z5526,Z1308,Z1308⟩,⟨(R u124 (R u112 Z2274 112) 124),(R (R (R Z7433 u24 24) u64 64) u80 80),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,Z3424⟩,⟨⟨(R u79 Z322 79),(R Z4720 u120 120),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1496,(R (R Z5757 u106 106) u120 120),Z1496,Z1496⟩,Z2661,Z3677⟩,⟨⟨(R Z595 u80 80),(R Z5196 u87 87),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1808,(R Z6222 u111 111),Z1808,Z1808⟩,(R (R Z2884 u24 24) u64 64),Z3880⟩,⟨⟨Z970,Z5362,Z970,Z970⟩,⟨Z1995,Z6561,Z1995,Z1995⟩,(R u124 Z3097 124),Z4289⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4568 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1337,(R Z5550 u106 106),Z1337,Z1337⟩,⟨(R u46 Z2356 46),(R (R Z7642 u24 24) u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3495⟩,⟨⟨(R u1 Z389 1),(R Z5082 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u78 Z1536 78),Z5794,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R u53 Z2725 53),Z3737⟩,⟨⟨(R u79 Z641 79),(R Z5223 u87 87),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u68 Z1848 68),(R (R Z6338 u80 80) u111 111),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 Z2938 121),(R Z4134 u86 86)⟩,⟨⟨(R u68 Z1016 68),Z5411,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2052 u48 48),(R Z6702 u111 111),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3199,Z4349⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4616,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1381,Z5661,Z1381,Z1381⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R (R Z7686 u24 24) u64 64) u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3566⟩,⟨⟨(R u78 Z472 78),(R Z5114 u86 86),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u79 Z1595 79),(R Z5859 u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u117 Z2751 117),Z3787⟩,⟨⟨(R (R (R u79 Z755 79) u80 80) u111 111),(R (R Z5269 u87 87) u106 106),(R (R (R u79 Z755 79) u80 80) u111 111),(R (R (R u79 Z755 79) u80 80) u111 111)⟩,⟨(R u117 Z1905 117),(R Z6446 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u124 (R u121 Z2974 121) 124),(R Z4183 u86 86)⟩,⟨⟨Z1101,Z5452,Z1101,Z1101⟩,⟨(R u121 Z2128 121),(R Z6862 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u124 Z3291 124),Z4389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4497 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u121 Z1270 121),(R Z5495 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2230,(R Z7191 u80 80),Z2230,Z2230⟩,Z3378⟩,⟨⟨Z232,(R Z4693 u120 120),Z232,Z232⟩,⟨(R Z1441 u96 96),(R Z5715 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2609,Z3632⟩,⟨⟨(R u4 Z557 4),(R Z5170 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1744,Z6130,Z1744,Z1744⟩,(R u53 Z2817 53),Z3837⟩,⟨⟨Z935,(R Z5312 u87 87),Z935,Z935⟩,⟨(R Z1972 u110 110),Z6498,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z3040 121),(R Z4245 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4540 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1313,Z5531,Z1313,Z1313⟩,⟨(R u46 Z2297 46),(R Z7506 u24 24),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3441⟩,⟨⟨(R u4 Z339 4),Z4732,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1501 32),(R (R Z5764 u106 106) u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2667,Z3692⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5202 u87 87),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1816,Z6254,Z1816,Z1816⟩,(R u57 Z2918 57),Z3884⟩,⟨⟨(R u4 Z984 4),(R Z5373 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2010,Z6594,Z2010,Z2010⟩,(R u124 Z3101 124),Z4294⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4581 u106 106),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1341,Z5557,Z1341,Z1341⟩,⟨Z2415,(R (R Z7651 u24 24) u64 64),Z2415,Z2415⟩,Z3506⟩,⟨⟨(R u65 Z418 65),(R (R Z5092 u86 86) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1554 32),(R Z5812 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R u53 Z2732 53),Z3753⟩,⟨⟨(R u78 Z695 78),(R Z5233 u87 87),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u68 Z1857 68),Z6358,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2942 121),(R (R Z4149 u86 86) u106 106)⟩,⟨⟨(R u53 Z1032 53),Z5419,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u112 Z2065 112),Z6742,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R Z3209 u110 110),Z4362⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4641,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1390,(R Z5670 u106 106),Z1390,Z1390⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7797,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3582⟩,⟨⟨(R Z514 u15 15),(R (R Z5134 u86 86) u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1609 32),Z5868,(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u53 Z2755 53),Z3797⟩,⟨⟨(R u65 Z840 65),(R (R Z5276 u87 87) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1913 117),(R Z6457 u24 24),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2981 121),(R Z4190 u87 87)⟩,⟨⟨(R Z1151 u24 24),(R Z5464 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2151,(R (R Z6981 u24 24) u64 64),Z2151,Z2151⟩,Z3317,Z4402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4507,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1280 121),Z5502,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u111 111),(R Z7333 u24 24),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3386⟩,⟨⟨(R u78 Z269 78),Z4703,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1470,Z5724,Z1470,Z1470⟩,Z2623,Z3641⟩,⟨⟨(R u4 Z564 4),(R Z5181 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1762 u106 106),Z6162,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u53 Z2821 53),Z3866⟩,⟨⟨Z947,(R Z5330 u106 106),Z947,Z947⟩,⟨(R Z1976 u110 110),Z6534,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u124 Z3086 124),(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4553 u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1319,(R Z5538 u120 120),Z1319,Z1319⟩,⟨Z2321,(R Z7572 u24 24),Z2321,Z2321⟩,Z3469⟩,⟨⟨(R u4 Z352 4),(R (R Z5065 u86 86) u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1507,(R Z5778 u106 106),Z1507,Z1507⟩,(R u124 Z2694 124),Z3719⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z5210 u87 87),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u4 Z1827 4),(R (R Z6302 u24 24) u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2928 57),Z3926⟩,⟨⟨(R u68 Z1002 68),(R Z5380 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2028 u111 111),Z6634,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u57 (R u53 Z3122 53) 57),Z4310⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4586 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1363,Z5564,Z1363,Z1363⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z7659 u24 24) u64 64),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3531⟩,⟨⟨(R u65 Z427 65),(R Z5101 u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 Z1560 32),(R Z5828 u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u117 Z2738 117),Z3775⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5253 u87 87),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u68 Z1863 68),(R Z6398 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2946,(R Z4165 u86 86)⟩,⟨⟨(R u117 Z1069 117),(R Z5427 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2083,Z6800,Z2083,Z2083⟩,(R Z3234 u64 64),Z4374⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4647,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u32 Z1395 32),(R Z5676 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2580,Z3591⟩,⟨⟨(R u79 Z526 79),(R (R Z5148 u86 86) u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5982 u24 24),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u53 Z2759 53),Z3803⟩,⟨⟨Z859,(R Z5283 u87 87),Z859,Z859⟩,⟨(R u46 Z1926 46),(R Z6466 u24 24),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u57 Z3012 57),(R Z4195 u87 87)⟩,⟨⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5471 u106 106),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2194,(R Z7083 u24 24),Z2194,Z2194⟩,Z3335,Z4415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21691 ok21691)
