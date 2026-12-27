import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s39440 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277079) (lf 140750106181670) (lf 90117)) (node (lf 3288670245) (lf 1026922978548154426) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 9372081009808703979598) (lf 13893198019) (lf 13893198019)) (node (lf 15638241449) (lf 990868890009632780) (lf 15638241449) (lf 15638241449))) (node (node (lf 1384593) (lf 3227975) (lf 999920076172542044) (lf 1384593)) (node (lf 11142328842320922066958) (lf 16912449543) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14027448465) (lf 124806381305870) (lf 14027448465) (lf 14027448465)) (node (lf 17114718415) (lf 122058407919630) (lf 17114718415) (lf 17114718415))) (node (node (lf 1243006692703223812) (lf 3473779) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 466997) (lf 9371756731943835041836) (lf 466997) (lf 466997)) (node (lf 1549304248486510616) (lf 124807321747488) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2072821) (lf 6789140491931134230550) (lf 2072821) (lf 2072821))) (node (node (lf 52228882882575) (lf 11543830572) (lf 52228882882575) (lf 52228882882575)) (node (lf 13624729795) (lf 113261777895476) (lf 13624729795) (lf 13624729795)) (node (lf 1144036915530088654) (lf 140749837197368) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 1711436586065756252) (lf 140752253059098) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1138823) (lf 3162407) (lf 104466222546992) (lf 1138823)) (node (lf 8560118009301034123428) (lf 1026932874287022156) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827939109294114947084) (lf 139652607492186) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 811051) (lf 104466222252044) (lf 811051) (lf 811051))) (node (node (lf 9887652990688889487364) (lf 3424599) (lf 1153040265150922822) (lf 9887652990688889487364)) (node (lf 3288719377) (lf 1117019160351539302) (lf 3288719377) (lf 3288719377)) (node (lf 14698569875) (lf 124806381305876) (lf 14698569875) (lf 14698569875)) (node (lf 17248886961) (lf 12750897172) (lf 17248886961) (lf 17248886961))) (node (node (lf 963857191877664902) (lf 3506557) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 136351858360472) (lf 9298086849239174463532) (lf 136351858360472) (lf 136351858360472)) (node (lf 104576584825608357357961290) (lf 1022424878559035428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114800375) (lf 1153018271696814102) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805829785) (lf 927837189676056622) (lf 10805829785) (lf 10805829785)) (node (lf 1630279) (lf 138550545711156) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280644) (lf 124809469460574) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304358953183) (lf 8560172043696106668064) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1155205) (lf 3260721) (lf 1153040263674527792) (lf 1155205)) (node (lf 24741897609229) (lf 981902375571374166) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707800064226900869260) (lf 9298276032309361573990) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 103364159520782) (lf 1663147) (lf 1663147))) (node (node (lf 81605370723237347941498886) (lf 3195229) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959840803) (lf 6862999530218191224862) (lf 3959840803) (lf 3959840803)) (node (lf 48934106587159) (lf 828744801452490774) (lf 48934106587159) (lf 48934106587159)) (node (lf 811091) (lf 140749836845076) (lf 811091) (lf 811091))) (node (node (lf 12416458905) (lf 837756401169678366) (lf 12416458905) (lf 12416458905)) (node (lf 1126003273486450858) (lf 9371972904725949218860) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 191323345494106) (lf 1022431475763118118) (lf 191323345494106) (lf 191323345494106)) (node (lf 141303956299961) (lf 1044939577221775382) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 88255274414891845003001860) (lf 1144009971790233646) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 126456320278586) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 140752723673156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260675) (lf 855785095276462116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 335889) (lf 3506491) (lf 1153035866164822072) (lf 335889)) (node (lf 103915460010125) (lf 1026940570734198874) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 124807187365900) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484301) (lf 140748226035726) (lf 16980484301) (lf 16980484301))) (node (node (lf 14026940557) (lf 3178857) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 125354929586206) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 12617277466) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859795) (lf 140752387293204) (lf 1859795) (lf 1859795))) (node (node (lf 14832607373) (lf 810742499852582956) (lf 14832607373) (lf 14832607373)) (node (lf 105015844126878) (lf 125356003328046) (lf 105015844126878) (lf 105015844126878)) (node (lf 52232909873183) (lf 1022439173015715888) (lf 52232909873183) (lf 52232909873183)) (node (lf 9445854497302812229816) (lf 990879885126008858) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3154436131) (lf 1035926879402246196) (lf 3154436131) (lf 3154436131)) (node (lf 15638012103) (lf 9150611993433217990732) (lf 15638012103) (lf 15638012103)) (node (lf 66527500755017) (lf 140754334449752) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326221) (lf 6789194543922755797030) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155655) (lf 3277083) (lf 1153029267886997542) (lf 155655)) (node (lf 7046832169) (lf 1116994971229945914) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 126458199326806) (lf 14698504331) (lf 14698504331)) (node (lf 16712016041) (lf 846759202713157644) (lf 16712016041) (lf 16712016041))) (node (node (lf 1646761) (lf 3440973) (lf 140753059151976) (lf 1646761)) (node (lf 131403519221927) (lf 17046683655) (lf 131403519221927) (lf 131403519221927)) (node (lf 1728595) (lf 15235268622) (lf 1728595) (lf 1728595)) (node (lf 16040927441) (lf 140750642249742) (lf 16040927441) (lf 16040927441))) (node (node (lf 1237015) (lf 3408249) (lf 1237015) (lf 1237015)) (node (lf 991289) (lf 8043618180232095678508) (lf 991289) (lf 991289)) (node (lf 14564384969) (lf 1022435873407041568) (lf 14564384969) (lf 14564384969)) (node (lf 2007221) (lf 1153011674626949142) (lf 2007221) (lf 2007221))) (node (node (lf 122606352326807) (lf 1116987274514333740) (lf 122606352326807) (lf 122606352326807)) (node (lf 55530505183301) (lf 117659824472116) (lf 55530505183301) (lf 55530505183301)) (node (lf 1144036915261587614) (lf 12752224355) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 9445872513900345131228) (lf 6789194540624220913696) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1204363) (lf 3375405) (lf 972880885416919088) (lf 1204363)) (node (lf 3959808043) (lf 1144026464598868044) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 126459138850916) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941731) (lf 1044939576550686732) (lf 1941731) (lf 1941731))) (node (node (lf 11610988683) (lf 3178841) (lf 1153049061244076102) (lf 11610988683)) (node (lf 11879702701) (lf 1144040758115811430) (lf 11879702701) (lf 11879702701)) (node (lf 14832836805) (lf 124807723646996) (lf 14832836805) (lf 14832836805)) (node (lf 1153052362330144944) (lf 104464610787348) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 2214797335) (lf 3408255) (lf 2214797335) (lf 2214797335)) (node (lf 1414197357163462698) (lf 9298122878036193493036) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 104576584825607806998102042) (lf 1044959919126413348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783959) (lf 7674674279463350894614) (lf 17114783959) (lf 17114783959))) (node (node (lf 11208532131) (lf 981880385204600878) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 9371981916323250487348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644037) (lf 17181728956) (lf 134705812644037) (lf 134705812644037)) (node (lf 140204310257855) (lf 8191291205416773091360) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 122887) (lf 3424565) (lf 104466222612536) (lf 122887)) (node (lf 11068532859376786292748) (lf 14362402902) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1695823) (lf 124805710831654) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 140747554865166) (lf 7315693645) (lf 7315693645))) (node (node (lf 1140973581) (lf 3514795) (lf 1140973581) (lf 1140973581)) (node (lf 12148170899) (lf 9297969747952281223198) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 1022425977131155478) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023669) (lf 127555966140436) (lf 2023669) (lf 2023669))) (node (node (lf 50029859659795) (lf 981871589245796382) (lf 50029859659795) (lf 50029859659795)) (node (lf 139100906021045) (lf 9372062976718496792620) (lf 139100906021045) (lf 139100906021045)) (node (lf 1810651) (lf 140752723427366) (lf 1810651) (lf 1810651)) (node (lf 141303956283625) (lf 1153030366324899862) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 99517413499043) (lf 918833288956182580) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 9371972912422530613306) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288199) (lf 1022438074980466758) (lf 135805324288199) (lf 135805324288199)) (node (lf 3547567) (lf 104466222448676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 598057) (lf 3408193) (lf 1153043562746331192) (lf 598057)) (node (lf 8707655931444491223180) (lf 1144034161046044762) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065200842) (lf 1022431474018287628) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 7449927759) (lf 140748628738062) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 1098981675520925874) (lf 139648580960286) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135804653068439) (lf 124808529051674) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 103364159553558) (lf 2007157) (lf 2007157))) (node (node (lf 14765490316) (lf 837764092583575559) (lf 14765490316) (lf 14765490316)) (node (lf 139650795946142) (lf 139649654702126) (lf 139650795946142) (lf 139650795946142)) (node (lf 69825364418591) (lf 140754334122032) (lf 69825364418591) (lf 69825364418591)) (node (lf 2056315) (lf 999895880608120858) (lf 2056315) (lf 2056315))) (node (node (lf 127005338443943) (lf 1135006071204577332) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564335817) (lf 119860592590926) (lf 14564335817) (lf 14564335817)) (node (lf 108807751456828358694338600) (lf 140754334498910) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260687) (lf 8560081975002093977638) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548875) (lf 3244321) (lf 8191345251910836518950) (lf 548875)) (node (lf 12416524455) (lf 1144016568994218042) (lf 12416524455) (lf 12416524455)) (node (lf 42336231399437) (lf 9371972927815693402198) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007725) (lf 7674566187574735667212) (lf 1007725) (lf 1007725))) (node (node (lf 1812045835) (lf 3490127) (lf 140751448555600) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 1117018060839911524) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761491) (lf 124809468690446) (lf 1761491) (lf 1761491)) (node (lf 16040730801) (lf 140751984590862) (lf 16040730801) (lf 16040730801))) (node (node (lf 5838725143) (lf 3506553) (lf 5838725143) (lf 5838725143)) (node (lf 8120639541) (lf 7600977387255553949740) (lf 8120639541) (lf 8120639541)) (node (lf 136903762043033) (lf 140752723378208) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121147479) (lf 7305658333195195957270) (lf 8121147479) (lf 8121147479))) (node (node (lf 122056529404054) (lf 1144008871808172037) (lf 122056529404054) (lf 122056529404054)) (node (lf 13490495683) (lf 119858847760436) (lf 13490495683) (lf 13490495683)) (node (lf 811043) (lf 108864268427334) (lf 811043) (lf 811043)) (node (lf 9335178535360133824700) (lf 855785095008026656) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1597587) (lf 3522861) (lf 140750106263600) (lf 1597587)) (node (lf 11611234443) (lf 13825515598) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 136354877866086) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 1153035863212032012) (lf 1958115) (lf 1958115))) (node (node (lf 13758505101) (lf 3293529) (lf 1153049062452035672) (lf 13758505101)) (node (lf 11879686289) (lf 1144050653720461432) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269854691524) (lf 124809468690452) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1153051262549885104) (lf 999890383049900052) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 3825410069) (lf 3539327) (lf 3825410069) (lf 3825410069)) (node (lf 11585104749883086422042) (lf 9150566939844758159404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224371956933029675210) (lf 1022418281623388198) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66527500640313) (lf 104466222333974) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013854883) (lf 1026916381478387758) (lf 12013854883) (lf 12013854883)) (node (lf 127008023060679) (lf 112162668904506) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041039229124) (lf 124809469476958) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 9445881521099197104318) (lf 855775199671664676) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1237127) (lf 3408183) (lf 936853188446388280) (lf 1237127)) (node (lf 97318390292621) (lf 1135024762768031830) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104501263) (lf 1022399588180606988) (lf 52232104501263) (lf 52232104501263)) (node (lf 7315497005) (lf 120952453283854) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214731789) (lf 3457381) (lf 2214731789) (lf 2214731789)) (node (lf 1482805) (lf 9298077834343338311710) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 1044959918186889238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007219) (lf 127556100358164) (lf 2007219) (lf 2007219))) (node (node (lf 10404224882845061103626) (lf 1035914784774340638) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 139100905971885) (lf 102266258800686) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810637) (lf 124807187660848) (lf 1810637) (lf 1810637)) (node (lf 136905641238713) (lf 8560280124589605617686) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 125906229502117) (lf 12080021509) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973286981) (lf 119860458373196) (lf 5973286981) (lf 5973286981)) (node (lf 135805189808295) (lf 140754334302278) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227913) (lf 140750240383012) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1253511) (lf 3424579) (lf 17181425852) (lf 1253511)) (node (lf 1433647) (lf 15301927012) (lf 1433647) (lf 1433647)) (node (lf 44535523155985) (lf 140752723214348) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449731119) (lf 140749299908622) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 3441003) (lf 5570207763) (lf 5570207763)) (node (lf 3825524759) (lf 95669054717996) (lf 3825524759) (lf 3825524759)) (node (lf 9076798002144061571222) (lf 17181728794) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 999881586956779542) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022454287) (lf 927836090164428844) (lf 18144022454287) (lf 18144022454287)) (node (lf 21475229728) (lf 102266661453876) (lf 21475229728) (lf 21475229728)) (node (lf 122610245099679) (lf 124807321944120) (lf 122610245099679) (lf 122610245099679)) (node (lf 1007675) (lf 999900278654697498) (lf 1007675) (lf 1007675))) (node (node (lf 1035920284480454790) (lf 1144013270459334708) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302231115) (lf 126457662455886) (lf 5302231115) (lf 5302231115)) (node (lf 136904835916005) (lf 103363488366604) (lf 136904835916005) (lf 136904835916005)) (node (lf 3195157) (lf 7231952430489609371686) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 855785096081768496) (lf 1138821)) (node (lf 15637749925) (lf 13691297868) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 125358956118106) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007727) (lf 1153018271025725452) (lf 1007727) (lf 1007727))) (node (node (lf 13624254603) (lf 3260753) (lf 8191291225207982391364) (lf 13624254603)) (node (lf 1071961176664260774) (lf 1144039658134208517) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14698602707) (lf 124804636262420) (lf 14698602707) (lf 14698602707)) (node (lf 17248919761) (lf 140753058463758) (lf 17248919761) (lf 17248919761))) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716906541208) (lf 9150503889449974857772) (lf 101716906541208) (lf 101716906541208)) (node (lf 1794139) (lf 1022418281489170468) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 855780696290361366) (lf 1040503) (lf 1040503))) (node (node (lf 1318945) (lf 810743599498428462) (lf 1318945) (lf 1318945)) (node (lf 13758963909) (lf 9371927873127721943092) (lf 13758963909) (lf 13758963909)) (node (lf 1859747) (lf 118759873077336) (lf 1859747) (lf 1859747)) (node (lf 1720444884832141406) (lf 999902482107449376) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 106501) (lf 3457327) (lf 140750240481328) (lf 106501)) (node (lf 12550758563) (lf 1035941173053407310) (lf 12550758563) (lf 12550758563)) (node (lf 130305886822541) (lf 139654620758136) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859787) (lf 17180033038) (lf 1859787) (lf 1859787))) (node (node (lf 43432789811215) (lf 3440987) (lf 43432789811215) (lf 43432789811215)) (node (lf 3959857203) (lf 6641602572536254922782) (lf 3959857203) (lf 3959857203)) (node (lf 134155184259268) (lf 124804636295190) (lf 134155184259268) (lf 134155184259268)) (node (lf 958515) (lf 999895880608120852) (lf 958515) (lf 958515))) (node (node (lf 5973155865) (lf 774706006386376734) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276715) (lf 126455380754476) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126021967331868874) (lf 124807321796646) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 13872496543862660726840) (lf 140750106050582) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 55528894308389) (lf 1116988374025961518) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 117660227125306) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003074083391570215076) (lf 1022431477776384068) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17249067257) (lf 855780697229885476) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 335879) (lf 3359035) (lf 7969885253729721565240) (lf 335879)) (node (lf 130304007577765) (lf 1144031962157006934) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 1022408384273760268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941677) (lf 104464342319118) (lf 1941677) (lf 1941677))) (node (node (lf 5436088337) (lf 3424615) (lf 5436088337) (lf 5436088337)) (node (lf 93091568007182266614972436) (lf 9150512888952648220702) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110881991) (lf 124805575901210) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023603) (lf 999913472794427412) (lf 2023603) (lf 2023603))) (node (node (lf 10404369013426299748362) (lf 1144001175697211422) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015911243935) (lf 117659421818926) (lf 105015911243935) (lf 105015911243935)) (node (lf 52232909938767) (lf 1022424879364341808) (lf 52232909938767) (lf 52232909938767)) (node (lf 141303956054201) (lf 1153049058022850582) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8412526040113556504708) (lf 1026919680013271092) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159881) (lf 136353133035596) (lf 7047159881) (lf 7047159881)) (node (lf 9076843046387410583718) (lf 140752723771472) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178765) (lf 8191345250811324891172) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253509) (lf 3260741) (lf 999913479102775376) (lf 1253509)) (node (lf 25841409253391) (lf 16644087928) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513254010118275088) (lf 15233925134) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1958063) (lf 936849882931986446) (lf 1958063) (lf 1958063))) (node (node (lf 12013723795) (lf 3482023) (lf 12013723795) (lf 12013723795)) (node (lf 11437512781245633052694) (lf 7527082324569524437036) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1777753) (lf 1022413883174158368) (lf 1777753) (lf 1777753)) (node (lf 16712114405) (lf 855771900197208086) (lf 16712114405) (lf 16712114405))) (node (node (lf 52229017165839) (lf 981879285827190828) (lf 52229017165839) (lf 52229017165839)) (node (lf 4765294659) (lf 112162266251316) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 1022435875017654328) (lf 140202699579599) (lf 140202699579599)) (node (lf 2056379) (lf 108864402407450) (lf 2056379) (lf 2056379))) (node (node (lf 2751782949) (lf 12482723845) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 8486529207877977800782) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 140746883710988) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326229) (lf 1153022670817132582) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 882809991709884454) (lf 155653)) (node (lf 3825541157) (lf 1026922978682372154) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 119861129461846) (lf 14698537163) (lf 14698537163)) (node (lf 136904835899593) (lf 999876089398591500) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1646737) (lf 3260743) (lf 140752253845596) (lf 1646737)) (node (lf 97318524510375) (lf 16912539772) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027432137) (lf 124806918242318) (lf 14027432137) (lf 14027432137)) (node (lf 17114718383) (lf 17181409294) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182836929063844724740) (lf 3539315) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825639465) (lf 7527109346167288709164) (lf 3825639465) (lf 3825639465)) (node (lf 12691900403601495359512) (lf 1022424878290599968) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980549813) (lf 846766899965755414) (lf 16980549813) (lf 16980549813))) (node (node (lf 10551960966121102983182) (lf 1026915281966759980) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 14161600707) (lf 8412643138097551884340) (lf 14161600707) (lf 14161600707)) (node (lf 1004422578034032798) (lf 140752723574840) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 1711436586065690716) (lf 140752387293210) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1204359) (lf 3211559) (lf 882808892869345328) (lf 1204359)) (node (lf 1400875) (lf 1035940073541779532) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 9371972930014716657754) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 614443) (lf 999902480765272076) (lf 614443) (lf 614443))) (node (node (lf 9887797105876965343236) (lf 3473751) (lf 8191345269503022563398) (lf 9887797105876965343236)) (node (lf 3288703017) (lf 1117019160485757030) (lf 3288703017) (lf 3288703017)) (node (lf 14832836819) (lf 124806918242324) (lf 14832836819) (lf 14832836819)) (node (lf 15638077617) (lf 828750296124751892) (lf 15638077617) (lf 15638077617))) (node (node (lf 963857191810515078) (lf 3539325) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1116994424494424216) (lf 117659287601196) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 104576584825608357357961242) (lf 1022425978070679588) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130791) (lf 846777895082197014) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829777) (lf 927837189810274350) (lf 10805829777) (lf 10805829777)) (node (lf 47834058006599) (lf 139650057355316) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280612) (lf 127555966140515) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304358953151) (lf 8191246169420499304480) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1351813) (lf 3309873) (lf 1153042462697816112) (lf 1351813)) (node (lf 26941055082509) (lf 14362001413) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 9372081023002843512934) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023323630321834) (lf 104463671148558) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 81605370723245044590043142) (lf 3244381) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 3959840787) (lf 7600869293167915466782) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 103364160151574) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 12752224276) (lf 811059) (lf 811059))) (node (node (lf 14563942553) (lf 918821194462494750) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078634) (lf 9298194935630231552044) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 191323345494092) (lf 1022435873809694758) (lf 191323345494092) (lf 191323345494092)) (node (lf 136905775456473) (lf 140750240268310) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88255274414894044227608580) (lf 1144009971924451374) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489704943750) (lf 136351925076026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563297027211302) (lf 140754334285892) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3416479) (lf 7305739405685070168100) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598033) (lf 3522875) (lf 8191327247407931654200) (lf 598033)) (node (lf 130303739076749) (lf 1026940570868416602) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 124807321583628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484269) (lf 990882084149297166) (lf 16980484269) (lf 16980484269))) (node (node (lf 11879587985) (lf 3211625) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 126454441230366) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 15235252250) (lf 135804250415255) (lf 135804250415255)) (node (lf 1859763) (lf 140753058463764) (lf 1859763) (lf 1859763))) (node (node (lf 12617777292) (lf 810742499986800684) (lf 12617777292) (lf 12617777292)) (node (lf 139650796044462) (lf 126455514972206) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364451359) (lf 1044959919931719728) (lf 69825364451359) (lf 69825364451359)) (node (lf 9187586568371679461560) (lf 999887084514967578) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6912598055) (lf 1116991672560844852) (lf 6912598055) (lf 6912598055)) (node (lf 14027399365) (lf 9371972922318135263308) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738633) (lf 140754334482524) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162383) (lf 846773498109362214) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286727) (lf 3408159) (lf 1153030367398641702) (lf 286727)) (node (lf 7046897705) (lf 1135009369605242938) (lf 7046897705) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 136353804124246) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9150634525732254580904) (lf 855766401967898636) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793767374980) (lf 3457357) (lf 140750643249220) (lf 7379454317793767374980)) (node (lf 131404458762415) (lf 17046757502) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 124807723646990) (lf 6107619411) (lf 6107619411)) (node (lf 16040927409) (lf 999907975236206606) (lf 16040927409) (lf 16040927409))) (node (node (lf 47830836387863) (lf 3424633) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639529) (lf 102266124582956) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 1022438072430329888) (lf 16711885015) (lf 16711885015)) (node (lf 2023543) (lf 6789149499130388987926) (lf 2023543) (lf 2023543))) (node (node (lf 122608365609119) (lf 1116987274648551468) (lf 122608365609119) (lf 122608365609119)) (node (lf 11953832472922519257092) (lf 9150548929844295155764) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 827491) (lf 15235268796) (lf 827491) (lf 827491)) (node (lf 9445872513900345131196) (lf 846773497706709024) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1335435) (lf 3391789) (lf 990895283926433840) (lf 1335435)) (node (lf 11745468587) (lf 963883579015348302) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849485) (lf 136354743648356) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056429) (lf 8191237151226128269324) (lf 2056429) (lf 2056429))) (node (node (lf 13758472331) (lf 3211609) (lf 8191345275000580702288) (lf 13758472331)) (node (lf 11879702697) (lf 1144040758250029158) (lf 11879702697) (lf 11879702697)) (node (lf 16443482329) (lf 124807857881108) (lf 16443482329) (lf 16443482329)) (node (lf 1071986469257216176) (lf 990882084149297172) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 3825410071) (lf 3441023) (lf 3825410071) (lf 3825410071)) (node (lf 1414197357163462682) (lf 9371909854331165917228) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 122610379350227) (lf 140752723410980) (lf 122610379350227) (lf 122610379350227)) (node (lf 16577781975) (lf 7969822184643240591382) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476967587) (lf 981880385338818606) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 9298276004821570879540) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134705812644005) (lf 17181925564) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099734106334) (lf 1153035864554209312) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 188423) (lf 3473717) (lf 999902483718062136) (lf 188423)) (node (lf 11068532857727317475340) (lf 1035945570965700694) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232238784583) (lf 16845865059) (lf 52232238784583) (lf 52232238784583)) (node (lf 7315693613) (lf 87963077918734) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731791) (lf 3375461) (lf 2214731791) (lf 2214731791)) (node (lf 12550824099) (lf 9371756724247253647390) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 1022431474689376278) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056437) (lf 17181409300) (lf 2056437) (lf 2056437))) (node (node (lf 50031738740763) (lf 10604290078) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 9372080991117006307372) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 140754334040102) (lf 14832853197) (lf 14832853197)) (node (lf 141303956283609) (lf 8191291199919214952470) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 125905692565667) (lf 918833289090400308) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973286983) (lf 9372080998813587701818) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288167) (lf 1022439174492110918) (lf 135805324288167) (lf 135805324288167)) (node (lf 3383707) (lf 999902482375884836) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869320014184452) (lf 3440961) (lf 107764891746372) (lf 79791760605869320014184452)) (node (lf 8707709976289488486540) (lf 1144034161180262490) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978771065200838) (lf 1022438071088152588) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 7449927727) (lf 103365904564238) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 3342697) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319140) (lf 6862972516317008347180) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 135804116066455) (lf 124809065988122) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389599349) (lf 104463671181334) (lf 8389599349) (lf 8389599349))) (node (node (lf 120958896832652) (lf 837764097751072812) (lf 120958896832652) (lf 120958896832652)) (node (lf 3825606689) (lf 9371972905825460846638) (lf 3825606689) (lf 3825606689)) (node (lf 69825364353055) (lf 103366441852984) (lf 69825364353055) (lf 69825364353055)) (node (lf 1024123) (lf 140749299908634) (lf 1024123) (lf 1024123))) (node (node (lf 127005338427555) (lf 1144013269854748677) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638077641) (lf 8412697195586731589710) (lf 15638077641) (lf 15638077641)) (node (lf 13282196222757367775272) (lf 140753059471464) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3293455) (lf 1153018272770555942) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 1153042462026727462) (lf 548883)) (node (lf 15637749927) (lf 963882479369502796) (lf 15637749927) (lf 15637749927)) (node (lf 51132458688525) (lf 9150621006130030886998) (lf 51132458688525) (lf 51132458688525)) (node (lf 893003) (lf 8191093036038052151308) (lf 893003) (lf 893003))) (node (node (lf 1812062219) (lf 3178833) (lf 140752253861980) (lf 1812062219)) (node (lf 1071953480082866342) (lf 1117018060974129252) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1794259) (lf 127558583386126) (lf 1794259) (lf 1794259)) (node (lf 17248919785) (lf 999920069864292366) (lf 17248919785) (lf 17248919785))) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120639513) (lf 112161729380396) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 140754333990944) (lf 16711885001) (lf 16711885001)) (node (lf 991351) (lf 8191102048734865047574) (lf 991351) (lf 991351))) (node (node (lf 999903581619609750) (lf 1144008872278605868) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 13758931139) (lf 8412697181293080428596) (lf 13758931139) (lf 13758931139)) (node (lf 1876195) (lf 124807858847814) (lf 1876195) (lf 1876195)) (node (lf 2089087) (lf 8191183119025716002848) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3359023) (lf 891817191635730480) (lf 1597603)) (node (lf 11745452195) (lf 13825531982) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301325) (lf 138553901154406) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056431) (lf 8191345237617185357836) (lf 2056431) (lf 2056431))) (node (node (lf 13758734477) (lf 3342681) (lf 8560289170271767347292) (lf 13758734477)) (node (lf 797232803100295312) (lf 1144050653854679160) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 120960776290500) (lf 127558583386132) (lf 120960776290500) (lf 120960776290500)) (node (lf 974965) (lf 140748628738068) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 94566925828103) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559987) (lf 9298140892434703007788) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126021967399051474) (lf 828753599156125734) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 13872496543863466164312) (lf 882808891124514838) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8338730055520019054755) (lf 1026916381612605486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118211393151171) (lf 9298077849736501100602) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229092) (lf 127558584090728) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9408965512754617893054) (lf 1153012775078117412) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1368199) (lf 3424567) (lf 999903583229689912) (lf 1368199)) (node (lf 95119232770189) (lf 1135024762902249558) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465414) (lf 124803965206540) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941733) (lf 122052099129358) (lf 1941733) (lf 1941733))) (node (node (lf 3288473613) (lf 3539301) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 113260301500446) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 140752723296278) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056439) (lf 17181425684) (lf 2056439) (lf 2056439))) (node (node (lf 10404368998033136959498) (lf 1116979577932939294) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16980091061) (lf 9371783754641110941742) (lf 16980091061) (lf 16980091061)) (node (lf 2072797) (lf 138001327194160) (lf 2072797) (lf 2072797)) (node (lf 136905641107641) (lf 1153042460952985622) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6641602578041397330052) (lf 12080685108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7047028805) (lf 9298140910026889052236) (lf 7047028805) (lf 7047028805)) (node (lf 9076870068535266394310) (lf 1022435876628267088) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260681) (lf 8117459195324550135844) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1384583) (lf 3178821) (lf 999906882033008708) (lf 1384583)) (node (lf 26941189349391) (lf 15435874309) (lf 26941189349391) (lf 26941189349391)) (node (lf 12396576851988690042896) (lf 140754333827084) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1958119) (lf 103366441500686) (lf 1958119) (lf 1958119))) (node (node (lf 1812127763) (lf 3457387) (lf 1812127763) (lf 1812127763)) (node (lf 1396146674166186006) (lf 9150368781461153497132) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 9076770979996205891734) (lf 17181925402) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566517) (lf 140747554897942) (lf 8389566517) (lf 8389566517))) (node (node (lf 52229017165851) (lf 927836090298646572) (lf 52229017165851) (lf 52229017165851)) (node (lf 175925618933792) (lf 9371783757939645825076) (lf 175925618933792) (lf 175925618933792)) (node (lf 140202699612367) (lf 1022424879901212728) (lf 140202699612367) (lf 140202699612367)) (node (lf 2072827) (lf 140749836845082) (lf 2072827) (lf 2072827))) (node (node (lf 1035923583082487942) (lf 918836587491065914) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5167996995) (lf 136353267253326) (lf 5167996995) (lf 5167996995)) (node (lf 16712016103) (lf 104462999994380) (lf 16712016103) (lf 16712016103)) (node (lf 3227925) (lf 7305739406784581795878) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 8191183127821809025072) (lf 1204357)) (node (lf 12416589993) (lf 13690830855) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 126458467762266) (lf 51132458639373) (lf 51132458639373)) (node (lf 909387) (lf 855785093665849356) (lf 909387) (lf 909387))) (node (node (lf 111062084059275) (lf 3342673) (lf 8191345268403510935620) (lf 111062084059275)) (node (lf 1450033) (lf 1144039658604183652) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 15233925140) (lf 14430134467) (lf 14430134467)) (node (lf 17248919729) (lf 720658405899026452) (lf 17248919729) (lf 17248919729))) (node (node (lf 711652314142883974) (lf 3416479) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136351858458792) (lf 9298077842039919706156) (lf 136351858458792) (lf 136351858458792)) (node (lf 52233044189211) (lf 103365099675684) (lf 52233044189211) (lf 52233044189211)) (node (lf 7986798679) (lf 7231916392896497319958) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846489) (lf 837765197128482862) (lf 2214846489) (lf 2214846489)) (node (lf 15369576645) (lf 125356405981236) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 124809066807384) (lf 1876069) (lf 1876069)) (node (lf 1720444884832075870) (lf 140750106132512) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 172037) (lf 3522863) (lf 1153029268558086192) (lf 172037)) (node (lf 12550758539) (lf 1117005966346223694) (lf 12550758539) (lf 12550758539)) (node (lf 130306960629901) (lf 139654889193596) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859755) (lf 82465117093902) (lf 1859755) (lf 1859755))) (node (node (lf 43433863667727) (lf 3473755) (lf 43433863667727) (lf 43433863667727)) (node (lf 3557187603) (lf 94568603549726) (lf 3557187603) (lf 3557187603)) (node (lf 134155184308420) (lf 1022405086409916438) (lf 134155184308420) (lf 134155184308420)) (node (lf 974947) (lf 140749299908628) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 783713205641134110) (lf 10805780631) (lf 10805780631)) (node (lf 9224227824150620029098) (lf 136350985551916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 138001461329958) (lf 1810525) (lf 1810525)) (node (lf 13872496542763149099064) (lf 891817189890899990) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 55528894341157) (lf 1116988374160179246) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 119859250413626) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1022435875822960708) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 8117360116132747804708) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 598023) (lf 3391803) (lf 8191246182614638837816) (lf 598023)) (node (lf 103915728511117) (lf 14630469637) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300615) (lf 1022413881831981068) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980484325) (lf 936836688792256526) (lf 16980484325) (lf 16980484325))) (node (node (lf 5436219409) (lf 3457383) (lf 5436219409) (lf 5436219409)) (node (lf 11363716797751741415444) (lf 9298086841542593069086) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 135804653084887) (lf 124805710135322) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056419) (lf 140751447654420) (lf 2056419) (lf 2056419))) (node (node (lf 12684894349) (lf 1144001175831429150) (lf 12684894349) (lf 12684894349)) (node (lf 140200551866543) (lf 9150548926545760272430) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451415) (lf 1022425978875985968) (lf 69825364451415) (lf 69825364451415)) (node (lf 136904835801273) (lf 828750296124751898) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8412526040113757855876) (lf 1026919677798285319) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512069) (lf 138552156323916) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 140754334384208) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195149) (lf 8560280132286187012132) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384581) (lf 3342661) (lf 140751448539216) (lf 1384581)) (node (lf 61026049777679) (lf 16644104312) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448525) (lf 124805307432974) (lf 14027448525) (lf 14027448525)) (node (lf 17114718439) (lf 999900278654697486) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (node (lf 1396180759429300246) (lf 8043591158634331406380) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 66526426882121) (lf 1022418281220735008) (lf 66526426882121) (lf 66526426882121)) (node (lf 2040053) (lf 8117288050842128351254) (lf 2040053) (lf 2040053))) (node (node (lf 17044242358287) (lf 11543085061) (lf 17044242358287) (lf 17044242358287)) (node (lf 97322144410151951708749891) (lf 8412634130898297126964) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 122609976598687) (lf 999900278990553144) (lf 122609976598687) (lf 122609976598687)) (node (lf 2072701) (lf 122058542137370) (lf 2072701) (lf 2072701))) (node (node (lf 3288670247) (lf 12483338298) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 9150611994532729618510) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915945) (lf 738667307118788620) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162391) (lf 104466222465062) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 548869) (lf 3195163) (lf 936853187238428710) (lf 548869)) (node (lf 7046766629) (lf 1035930177802911802) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 9298140915524447191126) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 140746883760140) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1384601) (lf 3293511) (lf 1044957171957956702) (lf 1384601)) (node (lf 105015240155307) (lf 17046683653) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432081) (lf 12617277454) (lf 14027432081) (lf 14027432081)) (node (lf 16040714415) (lf 122058542137358) (lf 16040714415) (lf 16040714415))) (node (node (lf 1243022085866012676) (lf 3252619) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8120639541) (lf 7600896322462261133356) (lf 8120639541) (lf 8120639541)) (node (lf 12691900403601495359512) (lf 1022425977802244128) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2007269) (lf 855774099220496406) (lf 2007269) (lf 2007269))) (node (node (lf 10551960965571011592206) (lf 1035922481221517356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8338874188302428700867) (lf 8486430114392524308532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915530088606) (lf 140749837393976) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 14020088513050675347548) (lf 6789149504627947126816) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1335431) (lf 3227943) (lf 891816092124102704) (lf 1335431)) (node (lf 3154485291) (lf 1117004866834595916) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301387) (lf 9298276025712291807322) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 140750105968652) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 1153042464174211142) (lf 81000834017446539126980612)) (node (lf 3288702993) (lf 1135033558861054054) (lf 3288702993) (lf 3288702993)) (node (lf 14564352197) (lf 12617277460) (lf 14564352197) (lf 14564352197)) (node (lf 17248690353) (lf 140748226035732) (lf 17248690353) (lf 17248690353))) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8486466138791496826924) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 1022431475628900388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130775) (lf 855785094336938006) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521290481808) (lf 963865986695086126) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 9371972909123995729972) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598678076771388835266596) (lf 127558584074344) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304358756543) (lf 8560181050895361425440) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1613957) (lf 3375413) (lf 1153043562209460272) (lf 1613957)) (node (lf 59926403915789) (lf 14362386518) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 9372081032898448162936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 990874387567788046) (lf 1941613) (lf 1941613))) (node (node (lf 81605370723245044522893318) (lf 3342685) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12550840499) (lf 98966650126366) (lf 12550840499) (lf 12550840499)) (node (lf 52232775720983) (lf 124807187447830) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 107764756545556) (lf 679987) (lf 679987))) (node (node (lf 14564139161) (lf 927828393717252126) (lf 14564139161) (lf 14564139161)) (node (lf 103916399665325) (lf 9371981911925203976236) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853197) (lf 1022439172344627238) (lf 14832853197) (lf 14832853197)) (node (lf 136905775456441) (lf 8117450180428713984022) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 99517145063587) (lf 837768495663366196) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646665) (lf 138550948364346) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 1022431477910601798) (lf 131407277777095) (lf 131407277777095)) (node (lf 3482023) (lf 8560118002699601379364) (lf 3482023) (lf 3482023)))) (node (node (node (lf 335897) (lf 3350935) (lf 1153040264211398712) (lf 335897)) (node (lf 6936768500368374268044) (lf 1035947770123173978) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999913480378728646) (lf 1022424876948422668) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 15906480301) (lf 140748494503950) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027071633) (lf 3228009) (lf 14027071633) (lf 14027071633)) (node (lf 846777897163571364) (lf 136350046027806) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 118211661586583) (lf 124807723647002) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 720658405899059222) (lf 1728691) (lf 1728691))) (node (node (lf 14765260940) (lf 837764092583575557) (lf 14765260940) (lf 14765260940)) (node (lf 139650796044446) (lf 136351119769646) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825364418639) (lf 140749300326448) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445854497302006923448) (lf 140748226035738) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 88859811084653856798556166) (lf 1116991671687872519) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270277) (lf 117661569302606) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738601) (lf 1044959923018727518) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211535) (lf 855780697364103206) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548871) (lf 3178785) (lf 1153035864956862502) (lf 548871)) (node (lf 11342766245) (lf 1135009369739460666) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 138552827412566) (lf 1679437) (lf 1679437)) (node (lf 909421) (lf 1153003977374351372) (lf 909421) (lf 909421))) (node (node (lf 1138699) (lf 3440975) (lf 999907981678854214) (lf 1138699)) (node (lf 105015105904807) (lf 1035953267547095140) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107586627) (lf 124807857881102) (lf 6107586627) (lf 6107586627)) (node (lf 17248936145) (lf 140750776483854) (lf 17248936145) (lf 17248936145))) (node (node (lf 5838675991) (lf 3449251) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 8486340038001930223660) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 1022439171941974048) (lf 14564384921) (lf 14564384921)) (node (lf 8523817079) (lf 846767999477399574) (lf 8523817079) (lf 8523817079))) (node (node (lf 122608365592727) (lf 1135001673023848492) (lf 122608365592727) (lf 122608365592727)) (node (lf 11953940559313576148996) (lf 9298122882434240004148) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 843875) (lf 107764756799556) (lf 843875) (lf 843875)) (node (lf 9445872513900345000124) (lf 1153018272367902752) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597579) (lf 3440941) (lf 999902483181191216) (lf 1597579)) (node (lf 11611234467) (lf 981897977524863054) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301381) (lf 138553766936676) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 1153030365653811212) (lf 1941707) (lf 1941707))) (node (node (lf 112711552835723) (lf 3227993) (lf 1153043564356943952) (lf 112711552835723)) (node (lf 11879702673) (lf 1135043454465704056) (lf 11879702673) (lf 11879702673)) (node (lf 16443449541) (lf 124808529051668) (lf 16443449541) (lf 16443449541)) (node (lf 1153052362329948336) (lf 140748494503956) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 5972893719) (lf 3473791) (lf 5972893719) (lf 5972893719)) (node (lf 1414197357163397146) (lf 119858310889516) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 122610379350219) (lf 140754334023716) (lf 122610379350219) (lf 122610379350219)) (node (lf 2039929) (lf 8191183113528157863958) (lf 2039929) (lf 2039929))) (node (node (lf 12013838499) (lf 11678031918) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 9372062981116543303732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108474179749) (lf 124807724646468) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445881521099734106302) (lf 1153043561135718432) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 319495) (lf 3522869) (lf 140750106329144) (lf 319495)) (node (lf 97318390292645) (lf 1035945571099918422) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535523106831) (lf 124803965108236) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 101158828064782) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473615) (lf 3391845) (lf 3288473615) (lf 3288473615)) (node (lf 12550824083) (lf 102265185058846) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 1022435872735952918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007267) (lf 108864402407444) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707987) (lf 10604306462) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091067) (lf 98967723868206) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 1022418282294476848) (lf 16980353243) (lf 16980353243)) (node (lf 141303956283577) (lf 1153035863883120662) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 125906229436579) (lf 927840488210939956) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028807) (lf 113263388508236) (lf 7047028807) (lf 7047028807)) (node (lf 128108608413863) (lf 1044959921408114758) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178761) (lf 140750106165284) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1106053) (lf 3522881) (lf 108864403374150) (lf 1106053)) (node (lf 8707709974640019669132) (lf 15301640197) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770998051014) (lf 1022439170599796748) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8523735119) (lf 990888681219162126) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 3359083) (lf 1812111379) (lf 1812111379)) (node (lf 1098981675319574692) (lf 7527055302971760164908) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061571270) (lf 124809468690458) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131109) (lf 936831191234068502) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 918828890909671468) (lf 1302559) (lf 1302559)) (node (lf 21475295280) (lf 9298276001523035996206) (lf 21475295280) (lf 21475295280)) (node (lf 122610245099727) (lf 124807187726392) (lf 122610245099727) (lf 122610245099727)) (node (lf 1040507) (lf 103366441500698) (lf 1040507) (lf 1040507))) (node (node (lf 783718705347707014) (lf 1144013270325116980) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15638143177) (lf 9298140911126400680014) (lf 15638143177) (lf 15638143177)) (node (lf 13282196222757233557544) (lf 140754334580840) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3326223) (lf 846777896155938854) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548899) (lf 3326241) (lf 1153043561538371622) (lf 548899)) (node (lf 11879653541) (lf 981896878013235276) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 9298194958719975735382) (lf 51132727140421) (lf 51132727140421)) (node (lf 892971) (lf 6789194529629104635916) (lf 892971) (lf 892971))) (node (node (lf 2885902347) (lf 3211601) (lf 140753059168360) (lf 2885902347)) (node (lf 1071961176731410602) (lf 1135032459349426276) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1728707) (lf 17181728782) (lf 1728707) (lf 1728707)) (node (lf 15906709713) (lf 140752253059086) (lf 15906709713) (lf 15906709713))) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (node (lf 136901614280873) (lf 8412634126500250615852) (lf 136901614280873) (lf 136901614280873)) (node (lf 16711884953) (lf 1022408385884373028) (lf 16711884953) (lf 16711884953)) (node (lf 8523800679) (lf 1153012774138593302) (lf 8523800679) (lf 8523800679))) (node (node (lf 122058542678175) (lf 1144008872412823596) (lf 122058542678175) (lf 122058542678175)) (node (lf 125907840311491) (lf 8486484157588052852788) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 114361826566224) (lf 1892579) (lf 1892579)) (node (lf 14093884496544902529118) (lf 1153022670414479392) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 990896383438061616) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 1026933973664432206) (lf 12550791339) (lf 12550791339)) (node (lf 130306155323533) (lf 139653412798566) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958091) (lf 1153043559793541132) (lf 1958091) (lf 1958091))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 1153049062720471132) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1144052852743716988) (lf 1466419) (lf 1466419)) (node (lf 134155184308434) (lf 17181728788) (lf 134155184308434) (lf 134155184308434)) (node (lf 958563) (lf 103365904564244) (lf 958563) (lf 958563))) (node (node (lf 3825475609) (lf 117656670355463) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559979) (lf 9371927868729675431980) (lf 105016045559979) (lf 105016045559979)) (node (lf 1126021967399051466) (lf 103365233893414) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 13872496543863466164280) (lf 999902481436360726) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1351717) (lf 1035923580733145134) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 113262180548666) (lf 127007486173379) (lf 127007486173379)) (node (lf 8707908163813707907236) (lf 17181925566) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304359002361) (lf 6789194542823244169252) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1630343) (lf 3473719) (lf 140750240546872) (lf 1630343)) (node (lf 103915728511141) (lf 1144031961552699397) (lf 103915728511141) (lf 103915728511141)) (node (lf 100948774286038799349235726) (lf 1022405085738827788) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2072813) (lf 17180082190) (lf 2072813) (lf 2072813))) (node (node (lf 5435957261) (lf 3359079) (lf 5435957261) (lf 5435957261)) (node (lf 11363716797751741530148) (lf 8412643126002923978782) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122610110882003) (lf 140754333909014) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 140750642249748) (lf 2023651) (lf 2023651))) (node (node (lf 10404369013426501148690) (lf 1116979578067157022) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16980091053) (lf 112161863598126) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 124807321878576) (lf 16980353229) (lf 16980353229)) (node (lf 141303956185305) (lf 8560289131788860375062) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8412490009117514285188) (lf 12080021511) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973352521) (lf 125358016593996) (lf 5973352521) (lf 5973352521)) (node (lf 9076870068535266394278) (lf 1022439175163199568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293449) (lf 8191291207615796346916) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1646727) (lf 3195205) (lf 140750643232836) (lf 1646727)) (node (lf 26941189316623) (lf 15436128358) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396576851988690042896) (lf 15233875982) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089199) (lf 104465953128462) (lf 2089199) (lf 2089199))) (node (node (lf 5570224147) (lf 3539307) (lf 5570224147) (lf 5570224147)) (node (lf 1396180759429398566) (lf 9297942734051098345516) (lf 1396180759429398566) (lf 1396180759429398566)) (node (lf 9076798002144061472918) (lf 1022407286104293408) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852564533) (lf 6789122477532624715798) (lf 7852564533) (lf 7852564533))) (node (node (lf 18144022421519) (lf 963864887183458348) (lf 18144022421519) (lf 18144022421519)) (node (lf 175925618933792) (lf 7600977391653600460852) (lf 175925618933792) (lf 175925618933792)) (node (lf 122610245034143) (lf 1022425979412856888) (lf 122610245034143) (lf 122610245034143)) (node (lf 2089211) (lf 122058407919642) (lf 2089211) (lf 2089211))) (node (node (lf 1035923583015338118) (lf 927843786880041018) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107537483) (lf 138552290541646) (lf 6107537483) (lf 6107537483)) (node (lf 15638257865) (lf 936825693675831308) (lf 15638257865) (lf 15638257865)) (node (lf 3277077) (lf 8191183122324250886182) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 8560118009296671146032) (lf 1335429)) (node (lf 15637815465) (lf 13691314252) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 136354072559706) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909355) (lf 8191183108030599725068) (lf 909355) (lf 909355))) (node (node (lf 1155085) (lf 3359063) (lf 1153042464039993412) (lf 1155085)) (node (lf 3288719405) (lf 1144039658134208519) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 124805307432980) (lf 14430134419) (lf 14430134419)) (node (lf 15906513073) (lf 828744798566531092) (lf 15906513073) (lf 15906513073))) (node (node (lf 7895918115861830975622) (lf 3441021) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136351858458776) (lf 9371864818334892130348) (lf 136351858458776) (lf 136351858458776)) (node (lf 52232909905947) (lf 124807187562532) (lf 52232909905947) (lf 52232909905947)) (node (lf 974951) (lf 7674638250666331865110) (lf 974951) (lf 974951))) (node (node (lf 2214846481) (lf 837765197262700590) (lf 2214846481) (lf 2214846481)) (node (lf 15369609413) (lf 126455917625396) (lf 15369609413) (lf 15369609413)) (node (lf 64328477483045) (lf 124809335242844) (lf 64328477483045) (lf 64328477483045)) (node (lf 14093884496544902529118) (lf 999903581619077152) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 303109) (lf 3211569) (lf 1153030368069730352) (lf 303109)) (node (lf 6862972516324592599178) (lf 1135020364855738446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854109071898132676) (lf 9371981942711529554020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056395) (lf 720658405899026446) (lf 2056395) (lf 2056395))) (node (node (lf 81604190059559036492267526) (lf 3490139) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 483379) (lf 6641611579735509680158) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 1022407285433204758) (lf 1761367) (lf 1761367)) (node (lf 974931) (lf 104465953128468) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 810734803405406238) (lf 12416393367) (lf 12416393367)) (node (lf 1126004373065261234) (lf 138550008840236) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 68725718605901) (lf 1022424878693253158) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956300009) (lf 936853186164686870) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88253503491431971867082756) (lf 1135002772535476270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 9298140900131284402234) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 1022439174357893188) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304291885304) (lf 8560081973902582349860) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 204805) (lf 3440955) (lf 1153030368606601272) (lf 204805)) (node (lf 130304812916909) (lf 14630821978) (lf 130304812916909) (lf 130304812916909)) (node (lf 122609573945547) (lf 1022418279878557708) (lf 122609573945547) (lf 122609573945547)) (node (lf 15906676941) (lf 990879885126008846) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715085) (lf 3506535) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447603) (lf 117658348077086) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110881943) (lf 124806381305882) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 999920069864292372) (lf 2056403) (lf 2056403))) (node (node (lf 14832377997) (lf 783720902088310828) (lf 14832377997) (lf 14832377997)) (node (lf 140200551866527) (lf 9298122879135705120814) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909938719) (lf 1022431476434206768) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445854497302812360920) (lf 103364830691354) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1368103) (lf 1026919680147488820) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 139651667968076) (lf 14027399367) (lf 14027399367)) (node (lf 1908841) (lf 1022439175700070488) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 1153042461892509732) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646725) (lf 3162439) (lf 999917877149286488) (lf 1646725)) (node (lf 11142328842871013457958) (lf 16912449541) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 114912858316945) (lf 124805575901198) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 140749836845070) (lf 16040911055) (lf 16040911055))) (node (node (lf 115460667523219) (lf 3391859) (lf 115460667523219) (lf 115460667523219)) (node (lf 1396180759026647062) (lf 98967589650476) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 66526426882073) (lf 103364831240224) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114357) (lf 8191075027137100775446) (lf 16712114357) (lf 16712114357))) (node (node (lf 52228882915351) (lf 11543814188) (lf 52228882915351) (lf 52228882915351)) (node (lf 13356277955) (lf 9371864822732938641460) (lf 13356277955) (lf 13356277955)) (node (lf 140202699579551) (lf 1022439173552586808) (lf 140202699579551) (lf 140202699579551)) (node (lf 14020088513050675347548) (lf 127556100358170) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 3825541159) (lf 12482723847) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 9150621001731984375886) (lf 14698520779) (lf 14698520779)) (node (lf 16712016101) (lf 103363488415756) (lf 16712016101) (lf 16712016101)) (node (lf 3211543) (lf 999902482510102566) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 90119) (lf 3244315) (lf 140750240399398) (lf 90119)) (node (lf 3825606697) (lf 1116994971095728186) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 125358687682646) (lf 14698504387) (lf 14698504387)) (node (lf 16712016073) (lf 6493929530858903093260) (lf 16712016073) (lf 16712016073))) (node (node (lf 1646745) (lf 3342663) (lf 140752388063326) (lf 1646745)) (node (lf 105015240155303) (lf 17046741118) (lf 105015240155303) (lf 105015240155303)) (node (lf 941365585509941392) (lf 15235252238) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248936169) (lf 17181425678) (lf 17248936169) (lf 17248936169))) (node (node (lf 1243022086067363844) (lf 3375481) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 466985) (lf 7896044227642150830124) (lf 466985) (lf 466985)) (node (lf 1549304248486395928) (lf 1022431475360464928) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16443547829) (lf 8117306065240637866006) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282391) (lf 1035922481355735084) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 9150512901047276126260) (lf 1613893) (lf 1613893)) (node (lf 1144036915530023070) (lf 140754334187576) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 141304224522429) (lf 7305658338692754096160) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597575) (lf 3309863) (lf 936852088397889584) (lf 1597575)) (node (lf 3959791659) (lf 1135019265344110668) (lf 3959791659) (lf 3959791659)) (node (lf 114912724082829) (lf 9372081016405773746266) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958125) (lf 891817189219811340) (lf 1958125) (lf 1958125))) (node (node (lf 9887797121270329483268) (lf 3539287) (lf 1153043563685855302) (lf 9887797121270329483268)) (node (lf 11215841098488869093392) (lf 1135033558995271782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832787653) (lf 15235252244) (lf 14832787653) (lf 14832787653)) (node (lf 1153052362330144976) (lf 103365099159572) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1677910037) (lf 3383707) (lf 1677910037) (lf 1677910037)) (node (lf 32439015923739) (lf 9150548925446248644652) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584816600607743361050) (lf 1022435873675477028) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17114783975) (lf 7305739397988488773654) (lf 17114783975) (lf 17114783975))) (node (node (lf 2617548835) (lf 963865986829303854) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 9298194940028278063156) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132933) (lf 17181409379) (lf 130307766132933) (lf 130307766132933)) (node (lf 140204310388927) (lf 1153030366995988512) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1105927) (lf 3391797) (lf 1153049059767681072) (lf 1105927)) (node (lf 11068532859376786292772) (lf 14362001415) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8707854109071898083468) (lf 124805308178464) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501029) (lf 999881586956746766) (lf 8389501029) (lf 8389501029))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 9150395795362336374814) (lf 12148170915) (lf 12148170915)) (node (lf 48934106488855) (lf 1022424877619511318) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395718072385586) (lf 114361826410516) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 972878685320454294) (lf 963857190736281630) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107381) (lf 9298276000423524368428) (lf 12685107381) (lf 12685107381)) (node (lf 16980353243) (lf 1044959919260631078) (lf 16980353243) (lf 16980353243)) (node (lf 136905775325369) (lf 8191246163922941165590) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 125905424130211) (lf 837768495797583924) (lf 125905424130211) (lf 125905424130211)) (node (lf 4899528773) (lf 139650460008506) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777063) (lf 1022435875957178438) (lf 131407277777063) (lf 131407277777063)) (node (lf 3514795) (lf 1153022670682914852) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598041) (lf 3375425) (lf 8191345261806441168952) (lf 598041)) (node (lf 8707709976289488486564) (lf 1117012563415990362) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074416656582) (lf 1022425976460066828) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523735143) (lf 999890383049900046) (lf 8523735143) (lf 8523735143))) (node (node (lf 14027202705) (lf 3260777) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 138549069316126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 124807857881114) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 828744798566563862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14765490336) (lf 837764097616855084) (lf 14765490336) (lf 14765490336)) (node (lf 1144019321196232862) (lf 138550143057966) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 52232641437727) (lf 140752723509296) (lf 52232641437727) (lf 52232641437727)) (node (lf 9445854496202495295672) (lf 103365904564250) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 127004935774371) (lf 1135006071070359604) (lf 127004935774371) (lf 127004935774371)) (node (lf 15638012101) (lf 9298122896727891165262) (lf 15638012101) (lf 15638012101)) (node (lf 13282128667113555558440) (lf 140752387334238) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3244303) (lf 8117360117232259432486) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 155659) (lf 3211553) (lf 1153040263003439142) (lf 155659)) (node (lf 11879653543) (lf 1144016568860000314) (lf 11879653543) (lf 11879653543)) (node (lf 51132458688581) (lf 139652339056726) (lf 51132458688581) (lf 51132458688581)) (node (lf 893027) (lf 792710503452590092) (lf 893027) (lf 893027))) (node (node (lf 1006739467) (lf 3457359) (lf 140750777466950) (lf 1006739467)) (node (lf 855780697969082534) (lf 1035953267681312868) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 6107586579) (lf 124808529051662) (lf 6107586579) (lf 6107586579)) (node (lf 17248936113) (lf 140751447654414) (lf 17248936113) (lf 17248936113))) (node (node (lf 2080563219) (lf 3473785) (lf 2080563219) (lf 2080563219)) (node (lf 3825639449) (lf 9150422824656682041388) (lf 3825639449) (lf 3825639449)) (node (lf 136903762043081) (lf 1044959918857977888) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147495) (lf 855775198732140566) (lf 8121147495) (lf 8121147495))) (node (node (lf 104464343359638) (lf 1135001673158066220) (lf 104464343359638) (lf 104464343359638)) (node (lf 11953940561512800755716) (lf 9371909858729212428340) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811075) (lf 124807724630084) (lf 811075) (lf 811075)) (node (lf 9445872513899808129212) (lf 846777895753285664) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1335443) (lf 3457325) (lf 1044938479454978096) (lf 1335443)) (node (lf 12550774955) (lf 13825064965) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323589) (lf 139653278580836) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 8191291194421656813580) (lf 1941675) (lf 1941675))) (node (node (lf 11611021453) (lf 3277145) (lf 1153042465382170712) (lf 11611021453)) (node (lf 11879686313) (lf 1135043454599921784) (lf 11879686313) (lf 11879686313)) (node (lf 16443482309) (lf 124809065988116) (lf 16443482309) (lf 16443482309)) (node (lf 1153052362061512880) (lf 104464745021460) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 2214797333) (lf 3506559) (lf 2214797333) (lf 2214797333)) (node (lf 11585104749883086422042) (lf 8486484153190006341676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066955) (lf 1022413883576811558) (lf 122610245066955) (lf 122610245066955)) (node (lf 66528305946681) (lf 1153022669743390742) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 11476983971) (lf 11678048302) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 9372080995515052818484) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307497435301) (lf 124808529952848) (lf 130307497435301) (lf 130307497435301)) (node (lf 9445881521099733975230) (lf 6789149506826970382372) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 581639) (lf 3359031) (lf 891817192172601400) (lf 581639)) (node (lf 103915728511147) (lf 1117010364392734806) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232238784527) (lf 124803965157388) (lf 52232238784527) (lf 52232238784527)) (node (lf 8389500973) (lf 12750897166) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957263) (lf 3424613) (lf 5435957263) (lf 5435957263)) (node (lf 837768498751226002) (lf 112160789856286) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 103367511432038939215151126) (lf 1022439171270885398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007251) (lf 114361960628244) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707979) (lf 1026907585519583262) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058221) (lf 9371756733043346669614) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 103365904982064) (lf 16980353229) (lf 16980353229)) (node (lf 136905641238745) (lf 8191345243114743496726) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517413531813) (lf 963869285229969460) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436416069) (lf 117661435084876) (lf 5436416069) (lf 5436416069)) (node (lf 131407143297191) (lf 140752723689542) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211529) (lf 891817190830424100) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1187975) (lf 3547567) (lf 127556101046376) (lf 1187975)) (node (lf 8707709976289488437388) (lf 15301910628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 1044959917515800588) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 999895880608120846) (lf 8523735087) (lf 8523735087))) (node (node (lf 3422724115) (lf 3391851) (lf 3422724115) (lf 3422724115)) (node (lf 1098981675520925860) (lf 7895990184446622285868) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8191327264458147414166) (lf 127558583386138) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131061) (lf 990874387567820822) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454295) (lf 918828891043889196) (lf 18144022454295) (lf 18144022454295)) (node (lf 21475295264) (lf 9372080992216517935150) (lf 21475295264) (lf 21475295264)) (node (lf 140202699612375) (lf 104465953480760) (lf 140202699612375) (lf 140202699612375)) (node (lf 1007707) (lf 104465953128474) (lf 1007707) (lf 1007707))) (node (node (lf 8486285992611741450374) (lf 1144013269854748679) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 125358150811726) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 720652908340822028) (lf 15638257893) (lf 15638257893)) (node (lf 3178773) (lf 855785095410679846) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 846777896827027504) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 13690830853) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 9372081014206750490710) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 846773496364531724) (lf 909411) (lf 909411))) (node (node (lf 11476770955) (lf 3244369) (lf 1153030369411907652) (lf 11476770955)) (node (lf 1071961176731410598) (lf 1135032459483644004) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1728659) (lf 17181925390) (lf 1728659) (lf 1728659)) (node (lf 15906709681) (lf 140752387293198) (lf 15906709681) (lf 15906709681))) (node (node (lf 118208171548823) (lf 3375485) (lf 118208171548823) (lf 118208171548823)) (node (lf 136901614280857) (lf 8486421102795223040044) (lf 136901614280857) (lf 136901614280857)) (node (lf 1117012018962432152) (lf 1022413883442593828) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800663) (lf 846773497035620374) (lf 8523800663) (lf 8523800663))) (node (node (lf 122058542669974) (lf 810743599364210734) (lf 122058542669974) (lf 122058542669974)) (node (lf 15369543875) (lf 9298140896832749518900) (lf 15369543875) (lf 15369543875)) (node (lf 1859779) (lf 124808529936464) (lf 1859779) (lf 1859779)) (node (lf 1720444884832141422) (lf 104466222415904) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1089541) (lf 3440943) (lf 1044939578966605872) (lf 1089541)) (node (lf 11745452171) (lf 1026933973798649934) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 138555109113976) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958059) (lf 12750848014) (lf 1958059) (lf 1958059))) (node (node (lf 25840603766799) (lf 3391835) (lf 25840603766799) (lf 25840603766799)) (node (lf 434227) (lf 1144052852877934716) (lf 434227) (lf 434227)) (node (lf 134154915823812) (lf 17181925396) (lf 134154915823812) (lf 134154915823812)) (node (lf 958547) (lf 104465416192020) (lf 958547) (lf 958547))) (node (node (lf 5972959257) (lf 1089543) (lf 5972959257) (lf 5972959257)) (node (lf 103916399648939) (lf 125355869110316) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126020867820241098) (lf 124807187578918) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 13872496543863466033208) (lf 1044938477710147606) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 29140078338083) (lf 1035923580867362862) (lf 29140078338083) (lf 29140078338083)) (node (lf 127008023044291) (lf 9298086856935755857978) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003056068993060733092) (lf 1022425980218163268) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17249067261) (lf 846773497975144484) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 204807) (lf 3522871) (lf 7674737348549831868472) (lf 204807)) (node (lf 97318390243469) (lf 1144031962022789206) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 1022407284762116108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941709) (lf 828750296124751886) (lf 1941709) (lf 1941709))) (node (node (lf 3288604689) (lf 3408231) (lf 3288604689) (lf 3288604689)) (node (lf 11363716797751741530132) (lf 8486430102297896402974) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441748167) (lf 124805307432986) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 140750776483860) (lf 2023635) (lf 2023635))) (node (node (lf 10404369013426501148682) (lf 1134993976576671774) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1135011022429913260) (lf 113261375242286) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1826911) (lf 138001461411888) (lf 1826911) (lf 1826911)) (node (lf 141303956185273) (lf 1153043560464629782) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8412526037914533249156) (lf 12080701492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 126457528238156) (lf 7047094345) (lf 7047094345)) (node (lf 8781695141208057757862) (lf 1044959922079203408) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326217) (lf 1153035864822644772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187973) (lf 3227973) (lf 140750777450566) (lf 1187973)) (node (lf 61026184060943) (lf 15436144742) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513254010252492816) (lf 124804636262414) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1958095) (lf 891813885987192846) (lf 1958095) (lf 1958095))) (node (node (lf 5570256915) (lf 3285391) (lf 5570256915) (lf 5570256915)) (node (lf 1396180759429398550) (lf 9371729710346070769708) (lf 1396180759429398550) (lf 1396180759429398550)) (node (lf 9076798001593970114710) (lf 1022408385615937568) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 846764700942467094) (lf 16980582645) (lf 16980582645))) (node (node (lf 52229017165847) (lf 963864887317676076) (lf 52229017165847) (lf 52229017165847)) (node (lf 1597507) (lf 8043699249423435006004) (lf 1597507) (lf 1597507)) (node (lf 140202699612319) (lf 1022431476971077688) (lf 140202699612319) (lf 140202699612319)) (node (lf 2056411) (lf 17181409306) (lf 2056411) (lf 2056411))) (node (node (lf 1384489) (lf 981886982274367546) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 139651802185806) (lf 6107553867) (lf 6107553867)) (node (lf 15638257833) (lf 990868890009583628) (lf 15638257833) (lf 15638257833)) (node (lf 3293461) (lf 8560118003799113007142) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1153022671488221232) (lf 1597573)) (node (lf 15637881001) (lf 1026932874152804428) (lf 15637881001) (lf 15637881001)) (node (lf 100344827885064449117683724) (lf 138553095848026) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 811083) (lf 1153022669072302092) (lf 811083) (lf 811083))) (node (node (lf 42334217707533) (lf 3408215) (lf 1153035867104346182) (lf 42334217707533)) (node (lf 3288719401) (lf 1144039658738401380) (lf 3288719401) (lf 3288719401)) (node (lf 14698569923) (lf 124805710135316) (lf 14698569923) (lf 14698569923)) (node (lf 17248886993) (lf 104463671148564) (lf 17248886993) (lf 17248886993))) (node (node (lf 963853893275631750) (lf 3473789) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1116994424494424216) (lf 113261241024556) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232909840411) (lf 138001327095844) (lf 52232909840411) (lf 52232909840411)) (node (lf 974935) (lf 8191147084731138834454) (lf 974935) (lf 974935))) (node (node (lf 1297054836638023696) (lf 918829990421299246) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8412634141899923931268) (lf 136351522422836) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139018789) (lf 122058407960670) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358953199) (lf 7305793446681575456800) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 565253) (lf 3244337) (lf 1153035865627951152) (lf 565253)) (node (lf 1417261) (lf 1144027564110495822) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 9372081021903331885156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056363) (lf 828744798566531086) (lf 2056363) (lf 2056363))) (node (node (lf 81605370651179753903570950) (lf 3539291) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 417827) (lf 95668115193886) (lf 417827) (lf 417827)) (node (lf 52232775721043) (lf 1022408384944848918) (lf 52232775721043) (lf 52232775721043)) (node (lf 974899) (lf 999900278654697492) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 837756401035460638) (lf 14563877015) (lf 14563877015)) (node (lf 1126004373065261226) (lf 139649520484396) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 191321265094732) (lf 1022425978204897318) (lf 191321265094732) (lf 191321265094732)) (node (lf 141303956299993) (lf 999903580947988502) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88255274378863047984037892) (lf 1135002772669693998) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 125356808634426) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108203214782563847118798918) (lf 1044959921273897028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162371) (lf 1153018272636338212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204817) (lf 3473723) (lf 8191291218610912624696) (lf 204817)) (node (lf 130304007577741) (lf 14630838362) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609573945543) (lf 103363489062924) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906676909) (lf 999887084514967566) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456909) (lf 3539303) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 119857371365406) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 124806918242330) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056371) (lf 140752253059092) (lf 2056371) (lf 2056371))) (node (node (lf 14832607393) (lf 783720902222528556) (lf 14832607393) (lf 14832607393)) (node (lf 140200551768223) (lf 119858445107246) (lf 140200551768223) (lf 140200551768223)) (node (lf 69825364451407) (lf 1022435874480783408) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445854497302812360888) (lf 104464342319130) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3154452519) (lf 1035926879268028468) (lf 3154452519) (lf 3154452519)) (node (lf 14564270279) (lf 8486529206778466173004) (lf 14564270279) (lf 14564270279)) (node (lf 66527500755045) (lf 1044959922616074328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3260685) (lf 1153043561404153892) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1253521) (lf 3211591) (lf 140751985410136) (lf 1253521)) (node (lf 11142328842871013457934) (lf 16912523388) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 14027448521) (lf 124805710135310) (lf 14027448521) (lf 14027448521)) (node (lf 16040911023) (lf 12752224270) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182836929063844724740) (lf 3424627) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 9297969755648862617644) (lf 1515577) (lf 1515577)) (node (lf 1549287205854838808) (lf 124807187529760) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16980549861) (lf 1153009475603660822) (lf 16980549861) (lf 16980549861))) (node (node (lf 52228882915343) (lf 11543085063) (lf 52228882915343) (lf 52228882915343)) (node (lf 13624713411) (lf 8043708256622689763380) (lf 13624713411) (lf 13624713411)) (node (lf 140202699514015) (lf 1044959920468590648) (lf 140202699514015) (lf 140202699514015)) (node (lf 1711436586065756268) (lf 999920069864292378) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7046766631) (lf 12483354682) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 9298194954321929224270) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 104463000043532) (lf 15638241481) (lf 15638241481)) (node (lf 3227927) (lf 1044938478783889446) (lf 3227927) (lf 3227927)))))))
set_option maxRecDepth 524288 in
private def p39440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9c40dc905103548ae54d8a9f0115487e36d86330ef21b2c2fe921f0d5216cc12a8356a2571dd48955229855a0d8a913d0c506d94896496920323e1488e0a2808aa443157c5f3521f8db61b4c37e85fd0ebe0b842d9521d844e0cb290dc2a9243319e414a52118ee6154c85f44bb865a484429444b389661b3c25d5217a3ea14dc32184a1093e08c41168034a42b0e0c1be84b0a1ab0d2c86a5213859a0b2c8c3519d8eea1a0c8ce521190c621bc45f520f8ee246da8f9c71f23e5437e3b9870121bd483607181a49143243445050b7892642da448c8c91121482e0a2821b2413039c045520790de218a902c855240723e446d48398c4a20e442f5201853a09fa8ffc3b90ba547f6492885923f71db43cb86bf065147e68838916a2bf1dc48af51178ee2052c864832b0c46445a8c2c77906b61a0c3218409080e46141a151658b1a45928fbc7150cce1e528c2c2cb230947d631c86e10a6d47ce08882fca3e30e942df51ef872600d28f6c21b064547ae23d8466a3d30a741b851e787ce022a8f2c3fd0926151429b51e38ef242ec1a090bd05960b348c551e1869a1de42a98655217d200e4898802a3bf454c03550bb8ef2190411c823b2175477624584cea3b7173430547cb8f9620a28ecc6570d4d23ce4798624a3af19d43d551d58cf20a428e9c7290f5546263b587170f3124663bc86e505960b348c485388f871f0c48c51798ede0fd43269178a3a31bc48e7c7cb122e1dfa8e6c2350c85472e1fc8468a3931b4437284b4a38b19948e251c789f212d28e2c0b304d522d649388b48f371db43cd51c38ef208ec1a051c18e02154c3c651bf8cda1e6a8dec76b0c9e0a743c191bb86e246e648c891b10d146de38c8798a36b1c0425a51b3892a125c01a51b18ef20d743d951af843a0aca27ac779230113be27a86d709dd46b633791ab8eda1c643cb51a98cee190a8d3c405080200d28d2c83b23471db438a86670f2d170e2c685c2a343165433e83b90e56176a8bdc3f922f5467e3db87aca33b0d6c3d6519b842608342d951998b2a16640f75197a1a21e52476c7cb11da1892477c62504fa23bc48d8834a32b189448b892711d922f632c8fa104ce0aa40f747c78f8e22f28c9c64d0a7a46462af876d231e1df448b87cb116a249487b518f8abe0fdc336876d0d661adc3ca91030a41463648d88b6a31710248c4c4070069461e1ff83fb0069440e88188b6a30b0b3401a5169a2d224aa8c1c5970b3200d28c0c4990ae214e28bfc7170aca1e52445c8f9111545f624884f2a2f7199489c517992521f0c45b89250f96245c29e877d0d6e14828bbc76d0f2d45d62c986ff0cb616ca8b9c779068545c60d881f4a2df08d41ac8294a2db08d414a516b816609a241dd15b12491f263e4883a8f8b1db43e24837906e45a648688d8a2cf08a413e431d863a18928b2c3a50b851f1611287c4a2c7189445d883991f223ca3e2c79d125a1f1441c829d04f94586059826ca2bf0af419447958eda1e528aec8b522b7249c48b515991f220e28abc83911f224b28aac1ed0cfe07c28a9c8f70fa5171e1be83bc8513014c2e3828903dd45460228099085202d2177c043041a06a40eb42e585ca1b44177514f80a6083c14381eca29b1fc48a5c915101d055e24c853282ab055c0078154a2930b1419d51478db21b9427644d589aa136c37351458b9a0f8489745cf8b2a173c32151438e0e0ba28a0c1a903a944fe38482e8a27b01541c083f9077544ee22e84869f4b164c2cb839e9f43083c10682669f3f3e7c7d283c71f413e7e1e683d31f3d44e63bc822f0c8544be029912ea26f014c108808aa26b0d843418364a26708ac332913187fa190a897c1f100660efa896c05507c2022a895c77906c944a62ca87750e4e1b9a893c32106321bf4176512582b60bb2891c83d2243245440c511d841a447288fc1410349447602981a903e121f6029820f03e50cc6489887c830b0cc40c2885b1236202a88dc76b2232149419588b50d721f2c48b8784a2331dac42c88610f961f1c48b88bd0a46149435b86130f09060e05d8182a22f1b14293511587d6022a889d10f0f0a444648b87cb10b223ec19486210d8d443e3078615221b1b1c194910b91fe243442e51098d0a11b2883c92710b144163b682bd0e320cc48738796a2071f0c49450b9a17214e286dc58b0dea192c86d510186020dba87fc2c505d943763b9835521b943f62c985b0a1f706d414d8246a1f31ddc1fe8536a1ef1db433683f70f2a1af4290486d8f9221b287ac3e50eb943ce0a58330a1e31e0c30a83288adb1ddc24c856d080614c2877c777093215b42018538a1db0744875c593073a16e2874c6f30c9e1dfa871c76d21d143663b690e30f96245c86c885b0f8624a4874c7990f361acc306877ea1b30cac35c90d8a1cf24a4872c91b10b5438e3b68859124a0cac35f8798a1c30ae419450df8aa61e2286ec5530f21436e0dd85a4a1b30cb430a877ea1af1db445a88b70f961f0c48b89290efa18343ca50d5845e0cfa869c76d0cde08943cb90d18c4a24a418ec91b11dd0c6e18e80850635433e375864d0efd433616581f0a1971bbc1888736a1931dbc0a5832ca18f0a74337836d0f2e431643390c3924e2492860c64f0f0542fe3808790a17b14dc3728340a17714dc85cc49f094200d285bc5470a61) (ReplayFast.packedGroup 6 0x344c06c8a631bc204dc28283c124ad14166ed8de107aa112425e8505115a241444b84791ba2495a6f1c13d011537462e38dc3082e10546398de302c236aa531cddb14c6325c92b844f09b237a2531cddb08921ddc3ba83c11ba2112c5315259850e07ba6f6d23d1a961d826c3c8a90ff7244c3fd4d4b828237b266ac6330c7a01542338d4b0eb6335492b8d8691fb246c47e86c6a4af376c6e8844d192d361e36e805100aa1b4c2798a2b1bc2131c6e84cd580a233523bec1c30f3a20642ee92291b0e1b2c37886470b161da436e84b7096a0e1c29d85a1119e243448e877c8fa71f4c0354be7833e2f9c3ff525591561fc648a87f0a4a714f45ee525187a2141a924c06b014248fe92087ce9b0f1a8c3ad924901ca361c91f8d68a4931d6c35186092491493e29e8a1ca493361c6b48d4b0116050c91fc36b1a25352e02980511b0e33541788d4aa47303ac089522fa45e2fdc2ac8c0ea45f156c2af8be4974f308442dcbe90aca300a3cec8190c1248a436986330d961e743568ba70ec22a0c42d922f0da61b2c3b087770eea120491c485b8da61b2c3b0885b090248be28a808a90b71b4c36587610a16216a8a5c13f02351f6e8a587daa44b0efc236522185ee34ee4958bb7921a214a5d3c8190eb618cc3ce86ad0be618240e19229244a34ec038924b176e07c40198ba70b361b74365847b24414896319879d0d5a120403788190eb617cc3049229174f36d43ba86dd0da618fc319877924960d9414981f100660ef491284ed174d48963bb87750dba1b4c0c684f30b0148861cf84b69a7718fc319808b226e0a4c69d4d1f8dea23fe48688ff0d8d211e48d8846980b24144564bed92261f8a5f3c90510212ede31f863305252e9e6f4885b8eee1dd442d8c271802156460b485b90b64884602485b8ab615945f6479d903217cc30485dd038648a43ba86d30ef21b2c351923f0ec248bc5f38317027a1e7415492488f3b166c0ed879d0ef20d5c5a18d1f174d1e762c587690dba1b4c31e86330ef21e74912885b176d1e7638a866709e61e7427852258e2a199c23484670f3b155c1d0879d22d216fa5dbc77906ae2e3468f8b2890b71c5433392250f3a24b449488f91236236c42d91f1176e2c84926c22722bd48962b28bf497cf18242f986d30d961d8491786a30bba162c3bb87690dba18f4319924b055a022c8968051154e13cc23386670e2a2f9c9128a52a4971dd43bc924986c636d269dc7750ef20d8c5538d3b137d491e8f89245a406217a917d2450eea2dbc6218ab7245d49163ba8ab70ef2166c15682a901162d2c18b835703b62ebc68fc1bb1a3d48fe3ba923f187548963ce92251479490e44a9241922a1f6a5f3c5572482156c2af846917cd49062ab8c050aca11a45f6523f8eee307c40c86a30be61824914863d0c6630cc28a923f0aae157c2348bf4a47f2a0c04582ad16ce0ac459e87150cce078c3e2523d828637b6071808a9033070c91486db0da618cc36586a90d4e1d7c40c821b01ce48fc6f6808b226e01542ea923d154d37b602180451bda34b42cf8dc2a47f0a6c36986f10c8e1b2c3af82ff0ed20db48dc877ea47b37b46a585bd1ba134ee0f18d3aa4531b4c31986cb0c0e1a9c1f4875ca43f03940454cf3815e09aa0e1c1c31b55206636986cb0eba05143af41c38da61b2c0e18761245220640a18d12903348a436586d303861d7c3038609243e30b46898cf30c7a18cc3568ddb1032038c045912d1ba2119c64b844d146d48a636586d303861d7c90f86331b0e48a491e923f0d5a206436986cb0ec21d7c30486070be61ddc3ba850b183229c4603808b0ab637a42c086df0c7a18cc3bc86cb00de0ac42338357077e0bac01981d4a47f1a8c1b58d6899e733cc91b523d8d961b4c0e1923b8a2a1d82914c6d30d96070c3b085150d961b4c0e1875f243e1dd43bc8d870c0e1824915836b1ad248a46da52398a16298e2c08de894c3298c530808aa46f29bc538808aa45f078c3ba877906c648ba91ad1210f9d48be0f98d3a97bf439442841c3838617cc303921f0ef22f7c9178d690d46206491a83570552095469681f910fa352a91ac31705c234b40fc8d4b226e0ab443e522f83f608046a58d2d05c20bba679c7770eea12042428bef185e2f548c98c1897bf070c3ad8607243e2f7c6798d1302be48ba679cd6901ae378409b86330d5a48bc65b803b1bc21b7436584b7008a10b41cf837d1ba2013c1e58cf300d603b43e9c7d3020223dc3fa515380d6454c457522f8dba1b2c25a4bdf83861d6c36e86cb17be058425a4bdfa43e070c35188190eb637846ed829b0be6181c17f863d0e5a31cc06a8bdf245e110c206923302be344a919c3d5026e141c23c9231915a241444b522f81aa00e41ea839f06fa37440278cb7026648b603587d311ee22bc2834bdf98e6376c3ba863d0882370c20b8bdf17c6489c8d148199bb618f402280410882370c6398417143d070e36986330d961cb435486a70eba086c07383e9028a37b4916823f04b609546398d2d0072081491785ed11c6245440c81c305a20c62917c3cd07a637446e18055008a022a916c21b0ef20d5c15982d105c232dc69682051b6a00ec13887750ef20d94143816d192e352c0d3922d038231cc40c815b122a344c40780cb025e067a916c0490072023c06480bd0382)) (q (ReplayFast.packedGroup 6 0x1b6022877d00f201dc03d807d246e29fc2c588d9247e0d0c0e188db0e42370c1af91d70cf2252c036863b050a474435485dd1a5a15cc2b789fb12fa29d45188a45249a1c74334924680db29fc46c923f0686070c022877d00da249446d872123ae370c1af894b00f219e403b8041138a1b8c3218f010a5a06940b24f01929634b6696897c938b1bf402182eb05fe25f4696856f13f6291415e89c52499214e429885c9a5b155c52e807900ee01044fd81a5249a052c0b2853b2231271642e871f0222214e486885305ed236e3b580450efa283c54d88db132524963b589d9138a258446dc6470de2473c926434391b629fc46c806d139a49fc022877d13b2191c37883430e4646944ef434394fe070c46c806d139a49fc11a876b008a1df44ec86f10c8e1dfc48b8927124a34b41a1807900f61b4418c875f234617cc4ef4d2da346277c2ca91d0939b1c848ce406d85a2236491f806d139a0d5c6d449cd80da1b542ca8a7f0de60b4446c923f008a1df403c807b233a0c64696406d85a2236491f807900f601b41ab83191f8d212e425882f91f220ba036ca7f05a2236403c807b063201b403c82d100f60c64936406d8de648fc022877d06b20d6c92287230e4a47f400d807900da046c02189cd1326256452b83010376044478052458de648fc022877d23a234b669691fd953649d44c14d2d939a34b28e8c6790be617541439270939b1bcc32391a5008627344c24fc780863f3476582d3209934b60218993139b0c040dd8fc691b3273446c4aa9976e24724e6c06d00f646642ca8d49135a078c53a48d994fe01143be81c31a5a273446c879300da007403d81ed06c649dc8038aa90cde1dac38c81e30f2e2a34492864723a1236e1a388daa00719dc35448d9939a01143be806d003a01ec0f6927700da01ec00e81ed11b22aa64d889b5139f191c37891a491b31dac02188d913be1bf416288db0e320bac1a282ff218e261246dc0430dfa43fa46cd1a3125a23e446d87150cde078c46c9001068e27624e6d25f00da01ec00e81ed24ee01143be8aa90e42475c33a8dc306c233542bf818b135a01b403e801f077e01ec00e81ed14ea078c4e680770082006400e807b00fa40041a78165056608f435691fd0c8527364e789cd074a402a554c06d00f600740f68043008a270454d8aa906c6283c2c5866b0e3a078c8018fb10452167c8af92450b81497e021925f13a549fe02189ed24bf1bf49254d2d94fe01143be806d003a01ec0f692771a5a497c93f50c5a18a0dba93fc79300f20b4403d831906c649b61809054a4bf01e4168807b0632497a933c80302a1497e036807b003a07b4379925f136226d432391a4a4bf1dac38c8301209a431c7fc81e306962612696c06d00f600740f69277008a1df403c80770386497c696872123ae370c0c581a49a5b01e4168807b063201b400e81ed13822a6c46fcaa9056e0c042c5866b0e3a078c69682f50bba215c2e0886f11bd497e036807b003a07b493b807905a20c6453f81c324ce49b41b189c124be2aa293ec1e31fdd49b639091d71b860d8466a857f00da01f400f83bf00f20b4403d831924da26d44d289a106020e9482e526d8de60104936878124f714ec0b2526d922e49b44938a0510b249e6114915e8f031dac3c0526d923a2434429871d03c648d2870c22921c1499e03d80450efa01dc0e18769056649b439091d70cea370c35680410032007c933833502ca190c296845d084a102a936d26d153549de2f987231a25093e1278642a4eb193c8d28a8ca4e7077414d827ca4e317cc937c6730d5149b603b807b0566010c4e08993053a06ec7df51fd884a121a8adc77f22b647f2935d26b20dd422e84a859f2115223e47c888ea4d7167c83552698ab61e52933c04102c5473e8e78858a4cb248c436836ca34b1dac8d2877e89af135c373526383ba0a42468c1bb11a120b60dd882ca4c30ae416a525f83c60c047f7525da40a48d292dc49309711da602080430ed1495e021924b858a0d1c17648d18c96162c37a82b70602168c16a88d111f2212a91fc04100860aa41158268905b1bd42c5864b053a08942d18247119e24344164819853a206291ac2b706020bd2914c6370d59442e37284b6a013456442f4ff1a2161b1a419c92710653ece0fc8d469bdb48fc0354de18696282a3b4c22f0ed1376e03b807b0565370e33a87ac9a5b010c0228faf1fee167c7f84d138ce6175266ac57d23ad31ce883886691b3162c02180451f6617042cf90089033089413e48158926152425c477d8b261df23f1c8d9121a22323bec6f90bfa16c23b4c34b04d9070e0e18041008a18f43be8441008201143b48a188efb070c0208043103218fc35182690d461df23e8c50b09d91df64be804100861df23cec8f911a11df66b48d2d048631ca3b4cddb1b86105c63946d38092244c3f180be8d9724143e8806a8a0b226c0cf88651029070e28286cb2452206430486330efa1ab40e1879d19aa17743b486df0da61d6c6f086330d5a344c154924a9bd301ac91a81bc9bc31bc4323858b05d606d42d1877f1ba3233c486891c9a271de41ab8daa94c71f8c48988ad901a067a369cddb0d961b4c6f68d1301b21cb46f083d5026e11dc44b8905115a141a282c6cb0da648a440c86090c661df43568cd51bda17cc39684491bb6) (q (ReplayFast.packedGroup 6 0x122c29e91cf87ea14828dbc21503b5467e1fb8520a30b0fd429251618e0a0e7487e511384520cba887c72121ef1a043d5488d911a228426644658c6a1192807d00f0b7a4282879c37d077d43c63df87c0a1c31ddc90b50c7846a461225dc771097506163b88184a1831dac88950bd8ed643c285cc5932489397601091ce917b014c45e4d4b8eee42e2308c611221d33563b690c68b63164c2d8492781b248ca48dc71b23e11f1633787c4922b1de485e49138abe43da486c77121e5242e3bb8e5c920b1dc48704903809648e2480c77519a923ee029925891f3086c6a548f78ee2487247ac76b218123ce09e831891e319948b048e78eea467a472c76d236d0cb63b8832c8b43162c2d045bf8b1a16fa0dfc03d037d070601e81c0837b00f40de438b807e0e2a1c6c03f0719029601c80a4814300e405040a38072028a053c039014d044e0258112820700ec08140bd809202f2060c049018102fe02480be818b012406240c38092030a0f2c04d03c9041e01d8106871f00fc1c7410580760412080c03b02010ea602783a88757013c1d543a7809e0e9a1d6c04f07591e663b687988b8316342e0482b923620aa466c91b11991f5e49387d691ab249c46a489d924e2272427c927109d005e47b801690f323dc43c481d91ee20723efc8f70fbd232647b88e6908323dc42047e991ee1fa244cc8f71131220e47b8882910324144724877920a21da412c90510491ffe48287fe8fe724143f9486f920a220242bc86f10ad2136437884c906321bc41848a591922292475c8f911e50dee486837a919f24344854849921a2122462c90d119d219643288c490f7219443d48e990ca23aa459c8651165226e432889a910f219444348c7918e23a2421c8c71085209e4638826903f231c40f48c1922a230243ac91510e9201648a88048f7f244c3df482192262082363c9030d8d21c648086c68faf23ec363462591ea18923eac8f10c490dee438837a80d71f5c03547cf8faa01aa3e6c7cf00d51f063e6806a802f1f0400b48b78ac6052c19586c50eda0cb431186bf0c3a1e54494891b116e14a28dfc76d237d0ca63b8832886571dc4195432f8ee20cba3c2c76b0f091e0e3b58782a19f1dac86745258ede1492294c76f0a5114863b785208a471dbc29145278ede149a2d1c58b0b4516962c585a4a5070154941528580aa4a128a5c05122950d0e3ba83429b871dd46e14d138b2a344a767c47b1d9d281632b8a0483871dcc0e150d58ef2435290dc22b2435475e3ba91d6a3a71dd48e9517180a645c2144c20f051145560299154a17f1dcc85f51c18ee647028cdc5932335171e02a85c6a2df1a148b7517f8cda45fa8c0c7772301055e3bb8156a2931de48a45141841a45028a2c213228907b602981ec83df014c0f741f180a607c20fac05303e90efe02a83be878701541e143bd80aa0ef21ddc05507750f0602a83c08f5f1dd43d747ad8eea1eb23d8c7750f611eae3ba87aa8f671dd43d941f380a607ca0eac04303a9433602990cc8a6b1ddc29a45338eee14ca29cc7770a7114c63bb85308a6f1ddc29b50b78eee42da3c6c7730f1906ce2cc81b2870b165c1c245db8b2a176a08ec0510239047e028811e82470144091412180a2048205ac0410169046e028811a8b67164c2d945b78b2616da2ecc5950bb1175e2ca85d68bab16542ea45d38b2a174a0e9c04303a5076e02181da83af010c0eb41d9808607621cfc045073d0cee3bc833a867b1de419e433f8ef20cfa1a0c779068143a63b590e88b6b164c2da45b98b2616e23c8c7730f211e3e3b9878e8f171dcc3c547898ee61e225dec76b1779309e3b58c26a3cb1ddc8f24e37808638da3bec6530ef948fe32c923ea3eb1ddc8fa519980a646627d2c0451f491efe3df801681ff01ac07f87f10f9d4a561788f20a5270efc2cb83830dcd4a4637380fd25154a3e31d823b04721b9c946c49b093a00d2945c63b0c72026c8c152899fc6405c1788f16a50f3e6c826836b20613f0e018802908153ebe18088d103763f0c2de8faea50b116c941c38107794a0636686d50eb949fe0298292977b1dbc3b88bbca4ef1be42c985b30ebe085c78052758df217f43ae526d8c9606ec123525f983e158c5734c278ede1db461351ff8e4a19dc2ca85f323fd491e02a84eea48b166431d81d704d148ee37d923aa46f41a41b58faca44b3a1c13a9006a1eb2fd42b28c0c8b631be487a85b0a3fb1c9437d91d18a161d828e7c02d080a48928adc50b09dd422e24884b68ecf2fd42af8c1e8ecb1d9436487669fa3101404d4fc7827e04f43b04f618db21b44780c75d0ebe3bee0a283189d9f19dc8e54e5d8df6124c3734e3780e600940eb4d2d9c6e3b3c2268ecc946b3d8477d817b1cb9281633b847b0d59271633b860708fe1a9a492c76b239d236e2c6866b0e3a078c2e048d98cde21663b5915a8f971f2c42c48638de2191c3bfc76b0efd1e5e2ca927686871c846e1406d91b248fc33c8a7f0ed601143be81c3068601b446d8a011306089c38c915f10c621bc49891a30f2e2a3433685950be61c8c2ea9271146a1a9c2e9828308b6173a46dca7f00da236491f83430c8e1bc4492876b0c8e1bc43bf8917124e21640218045234a3f4446d85f32115249691f876b0efe245c4938859234a236c2ca872323a1236e4c2924d1409) (ReplayFast.packedGroup 6 0x1b9a9c0c3f90d0a4e02a36c8870fd9111e06780a30fba21bc22683a6887f03ac081443b888e18b421f442b887610ac321447581b211d2a35c2cb04720d02a34c3c706f20404a24838aa8cf16f40f25465827a084418f5463807203543e0442f8b4e10bc1cf54618b92137c1df469581a200e402580eb0fa51a2634a86890c85517e3ab8322a8bb1d6c1f6860b0b72516e3ad94598ca6182aa2bc7070b7111ae1bc838a88cb119423554318cf61eca421c7cf10860a9a40bd431102d1f861c5887b0fc151560428516a58b0fac1f48089010e4b1419050b180fe145a807d00f2161514e24994518a9214ca989c54b2625513e1f083c0a89b1a048e5544b8d921b5c25a47b18d060d7c3d853818cca4e02a24c87b0ff1511e0a18516a88b04cca0f5443a20e5106433836e8da7024c369543f879a1b2aa1ec62d0c82099aa1dc7030f2110d621384350c8550e628b86fb0e461b9aa1bc4a5095a1b9aa1ac12701d60604080942f017d50ce164831ea86320840f2542f8fe61f9aa16c0eb020150ae0d681d6a85316ac0eb5427a82a06f2a12c4e1023d508e2e4860aa8431d6c18f541f81da0402a0ec45f09ce0eeaa0dc90328331ff4a0bc7f10201505640f87f6a813023ca045413a4821f92a08c103278a044aa07c2c90069503604780c0a81302fca0487e4a81703cc0a981130ffe201aa04d241014547ee861910723f5501e3b8940511d6217c49691faa80b1aec3619403a2ee50068738328a7ff100c2ba8538a7fb08bc958834b058a0b2c135826d27f708540eb53c3a34e4f0a9fcc70905d20bb49fbc21703a94fd615b830105a94fce0c593f181c6447a8f3c04523cd4fbe47a8911a3f24932452c8a512214fb62ad9302a7d71c248d984b6a7d3156c60c53e78c1a45da9f2c71f27c70af486053e18d7e0ca29efc093017d4f76337822910b14f6e1ea8dd68a0b371c6a185bd1bbd11d62828474a7b330e42ef8c2ea7af04f419053d581fa00d29e9c087064143ce1ed90f2a7a3233c49553cf834e06f29e6c25703a94f2e2a884b4a60f0d04983833ca79308bc19f53c7827604829e2c7f10ff94f0e33e8642a78319bc3ca53bf82f639629dec84905ad0d263818349058a1e2c3178340a77745cc1668122a77346e488053b7846a4dd29dac20523bd4ece3758780a7630cf419f86d90c6e1eb29d7c7df0fe94eb615c832aa7571c343cc53a982221c7c9d25119829644629d3c64d0f054e9618093a3856e0bda9d0c22504fd4e7e11a9172a73b08bc1a5833aa73724bc490879b0f3218343598784a733044417b5397836a0e1c2dc53958e121b9a9c9c67d0e560ee42e9539183761bd42d1538f856e23fa9c6c623065d4e2e35f8794a71319bc3cd5387845224329c2c6150f094e0e115826aa70308ac321537f81a2029a9bec1bb05a94dee341835b0f654de60e882eca6ef0d1c984c2c526124dca9bac34722914dce1a3934ca6e31b8c1a0536f8cf6176a9b6c3090e6d4dae8d38642a6d31e1441d8798a6cf4a3c1a053658e561b9a9b1c70721f94b7e37c92dea6c3187c290535f8de64d763278784a6b71c8c2ed5359874211629a7c2b70de64d3a9abc1d10b654d560f1827ca6a71cac2ea535183c6236c902d20505e94d3e2c6871d11fd4d36162833ca6971c2425b534984760cfa876c70521d94d1e3798780a68b233c39b427f817619c413f53438c1e1e129a0c7d7122d4cfe36587e6a67b0bc439b51dd82221c7c8ee533b87ee02ec3388456a6730af41955119a2320caa99bc13f02414cd642686c6a6670fe42c15331842207ca997c08303494cb638484b4a65712d425993298e0a0e7a993c6230a514c9614e836ca647124425a532182820c8298fc0b302d54c7616282e8a63715ac8df52b186964ac298cc13b02354c5e0e893158cbe16e2989c3fd25e14c46467885ca61f12e40a183e50a2d4c361fe854b0a6d4c2e16286e6a6130d04983c23506d14c1618882d6a6071c3437590d6a603191c3788784a5ff15543c852fd845e452297dc23925f308ec8d952f78392099a97ac14101154b7e39192dea5370ff494d52f38e4e19ec3d552f18cca02cc22152ef8c9e1dfa86bd0d70a42184c30d878510761e52976c86f112d4bae3068794a5d3430c290861b0f294b7e2f885d30bb2189c33f919b25be07b2973c4f90e654b9646385e6a5c7124c25852e190761dfa96fc1a90b654b760ee83a10bb54b6e1be83baa5b3151424992d7873a12e28f7c2c723de12e296ac77f25a747e419552d1817639f2967c49109614b3608d84f29f4f3eac7d3844d1cc14b2e10981eca59321dc1c752c7a31a1482962c75d0dfa0c62961c38b10f601aa960c65b0dfe1e2295fc34d06c94af637685a08c07154421e45b18c0616c295dc8fd12514ae611a8298a56f1f0c48452b5827a046a90ec6f724394ace37685df0e694ac61178340a55f0d1c1a052ad84360c6246ec6fb0eb922461fb848b11ae23748c68891114a14a422c817b09a54aae14a8297046607c2954c53b0a414a9e26688a111714a9611a833aa47348e42925237a46e4112951c403092614e2950c683253f1c843d5529d87fa1514298529b8a8a14d294cc68323a54a5e3268784a2c319748b052178cc21c0490b52598dd64916326853d23e248e68ae8784a4671a048e9521d8cc2485e2aa8788a3e3)))) (q (q (ReplayFast.packedGroup 6 0x55e60769577826655d60809255a4aa13fa997c143265e511aab9c1f9034e0702ab8c21f042e16caab7c4910a1655b637d84b6aad7049c075817d283545360cf914d020144560739114aad300fc1e891deaacf024c05e5565898e3342ab1cd5106d635b2aafc63b2abd5526aa48d6caac3032c647555f84da553c135555d993a04cc68450dd8cc61b3486e5545882e035405355438b7a2e127d9d5431b7e0f3c6eb4d29aa8a3ecc694555b826e04bc65755599f4207c2aabc7f502015556021804104d9554e068955181220282aa7c5930b324feaaa6c0db019a323aaa5c54f073d552665382d31a39551e176831aaa8b08140ff8d14aa870f5c1e98db89bd3069c6f455418b7a364aa9fc4492a1154eea9d87ccaa7b034406c8c68aa771fc40834d63aa76358c0fd8d46aa7708240ff8d2eaa370f7ca8d55399002044aa9bccab098e3262a9ac08100fe0c8aa99c08701120c8aa98c47109c9361e0898d8709fd1f6e068809102de02843ed819eaa5f164c2ca821f0c16021c19154fd8b261664a7e552da20e2112a95cd771ae6105c62e552999be33641698c9aaa4f167c68155258252044aa91c6d50dc216542cb84f309e2117c1de552186222deaa8fc5930b3208640eb4fa5a42e3e92a8ec0770102038407390b8aa3716542cb84d9077d54668728328a4bb1c7446d81e324b9545e216951587c60e7aa89c2af043e1aa2a88cd2919660b4c6bf550f9afe0dac6b1550d9a32167c6b9550b83c634e2a84c0e1090d541e41087c0aa0b159456955038ad62f92a7ec21703ad51ce37a859f05a9216e3c9922f10b551966888d8306d6359a6eecdcb1bba131c667535785521aa28edc7b723ad3a261aa8c738dfe1e421b8d24d18e60dc2732c70726ad27962ad8bb889d70f848ed40598096016472444e5a2a613fa02dc6270c5e0a5202ccc97192a013c0268e8d1cd213942e685d11d1201643ae875f09c251ca02ccc95192e0134734804f1d1a13942e88e8928de0164a128e9080b327942cd84eb009a39a4a328e7d192a325c0278e8d09ca1744744946f0b9a3a642dd805b00b21cc42f488c9115e541ca84811e93cb13ac0268e6928ca39f40278e8d09ca173474c82ef1cca53f44f28e90aa0306c416754fd809a39a464a8c97009e3a3427285d11d1251bca124e89809e3a340268e6909ca173474c85d109d6325c64a86d10df61c14a3282ef1cfa3994a7e8e91286e3a24a818e38a9f30bbca7b912f8cbe43f2272c04d1cd2013c7468c97192a53e40f8802f03625404272912f023d54060278e8d009a39a4a7c81f1005e5094748911d1cca13ac37d870528ca39f4a7e8e9907c2182aa7ec6fb13cb1cc44f282d31c71509609f9424a9f3013c7468089010a53e474884e1077e00c408f54f9809a39a41088e7d04263a6427584f90e621d9418089e489d7013c74694fd192a325c38484e509c253e473084eb1d0d53f60268e69009e3a34a7e9501027a04fc8978e7d1d2217343988e98a9fb0b4400480572a02542471c94fd11555406a828709009a39a40278e8d192e3254a80550980ae016c09f85071d21541e0278e8d00ae016c25e84e10a063a42a82c04f1d1a0f7c1ed80870e1212dc2488497023d476e10991daaa070b4c2cf89daaa03047c018946f0ba20efa275c13b030e048408d80f909cb139427586e6a9f301347349501009e3a340d881f129f2540c9eb8e7caa070dac738914f1d0d540610782111ce20dac73e54ff901e53f63f88102a25f021c042912ea9f708440f854f98b9a17443ae54f78352074a19dc2cb04720cea965c5db2596174aa7ac5b9043243f21cac65d072a16e2a79c66504d9388e7118fcb048640b2a78c0df01ce1102a77c7410e9a1b9aa76c65729d7121406e8442a9d31a743488642a9cf01440cb54e39232538a3fbc5eb118e1fdaa72c3930879538ea70917292331b9448c54e18c8208e411d8d4aa9bf122c294534591ca0c249a2892aa8bf087c0a0945ea9bb085c0ed54b78f2e49c4a6d820f296d536e33985f30d4d53662ca872b2729535e25b843709694e562489394a9ab4b843ca46b183764cd2357c6b10c4e1aba48dc58d1235534e8fa8642a9a31e148ae919ea99f1a042bf91b0a99b0adc38f87d6a99715bc3d954c9827a0482a63d2b70e6d235646a8916923314e42048918a98b0ee439584eca4d31c5c93454c38f861dfaa60c54f217d52fe49588cf0e65503e1168231281d52f6903893122ed43ae38290eaa977085415954b985920bb2a5bc0e7056552d68bb861d065149861889260a96717bc33986a6a7a34f448bb54b186220ae447e89090e694cd69fa82b7266952be10c81daa95b0adc3eb54ab8dae12543ae94a987ce0e7a846c3a52119529e0a593aca94b0c2492694a398e60db29cbc88b105e10749cb8246a943089c194549f873a1df2a4ec1a903d9526e10f8320a5f31b94a3592f9068143b633290eca9330ff4203839ea92f0e4c1c2547d853651f2a4ac5ad096d524e0e8865f04cd52464668734a91f124428b48cd919a2422a46c143291703940d25489a18645daa43c2c905d15216137826b039208c401a54838926152499654818dae1d8aa3fc6f30efd51f60da8266a8f7126498653578cbe4d5aa3cc0f901f651de3a787430dcd51d616981bca8e704f43a9874728e3047ca37c0fb01f2) (q (ReplayFast.packedGroup 6 0x16ac3e65601898e012c18180e90fde1fd419887fb23be16ae1d3957f017239aa281d4d91d6a00bc1f68503204650ccb0085ab03ad58062cd8379024e012c01d830300d621ec1c654d987960f1c8148503204550ce011801b018e022c92ac1430b9757647c545ab85920fb40148023003600bc6a88d5323661c24a3b82e92c1253643054503805e16b40eb82c9286644fa181c5ab1e2e140c80b820b205e172c1f083ed204a40a475a830324a950a60a195908b97140c2e585d1859244fa2e5c023003600bc01491b31d6a140c80b820b205e080c7db81fd1fc607dc0eb94290b5a12dc0f88503202e080c7db820b205e16b4811859b03fa3f8c03485bb0b9a17c48128379071a3d9c439887b06621fe41d595a3097a511c7c545c9805e08ac0f645039d6a07dc28185c9063205047c59601205117260fb8503028a172c18f450383ee00bc281902f03fe3f8c0f882051f6e008c00d8029236601940748d511aa60b4416482df29b23ad42e88103204a1fe445985c9292b0c1c81445c98b563c5c03480652c29140e011801b005e00a48d981f7006235446a98eb50a0640941f0960f1fc607e47db96110e120b7c2e4874528c252543055611a842075ca1494948a0716ac78b81f72c220b44a109029098e07dca10902900d20194074831b0e5a140ca0b88aaac2316ac78b806900ca07dc07481030ff222ccb089023286640a4b0ac4c709fd50ce1f38d53028a1d6cb0484ad284250cc17694d92c2716b4305561181d2019408187f510f216ac78b806903ee354c1bc9255071a40a42cd81450eb658241f694210c1650cca6c5255898e01a40329255087d50860a29420ab1b0eacac6838cac1f17340f854ffa9fe067ab06c1450641582e1f083beac1305141f68516abff040475a512f83a644bc0eb45cb8eb240c22d5c1f70b56405c09e95ff063116ae0fb802f1aa2354c0fe820304163f8c7db902f03e2172ca3787090b55581e3a9946eabff04f4aff80fb03ee35446a996091fc607e4b038fb6ac1304f4b04902f2bfe03e40fb8d511aa6172cb029126ac1357fc07d81f71aa2354c102820b1f6e405c09e960785be1c8c19055ff83ee00bcaff902f03fe580aaffc2d11d6a01a4032806103ee03a46a88d532c0e51bc38386fd0c160f841f583e7204a409c81181030fea21e42358415082e40ac70b815d2bfe3e2ab03c0f903ee1b24174813d0e8a0c82b02c0fb005e51bc16f9428ac0707c47f15601826603a403095ffa29a39acafec1711ecd57ee0758127097a506aafcc431090d57de07581270fe60402afac0d5082e028aaf9c189024157c604880a2abdf04bc0bb95ceabdb1ca42bc958aabd70f241d34be7825205bc5f381128957087c04543079ece12ac78b83072bd305ec73555e58a9250d62498536860f50d47b384ab1e2e03cc18395e5018e039406e90271cd6385c04995e7014650243ec8449089e200c81681530a32160aaf3c419082e40ac2549022abcb50d418395e382860692a1ac307286a40b40c59020a86b0c1c0b68f6709563c5c07995e302ba3ad470b8127012204043f787fb1006240c0a98559286a39aaaf1c16d1ece12ac78b80f32056146c75a812702021fbc4018153012639aa255c307028612ac70b80dd2bba0692aefc41528d157760c39020abb7084418c44ab860e050c6a88d53013a05a425484ab0aa2408caee816d031240b473595df204e0fa4ae395b9023e19dc018946f2bb651e4ad786a92bc318b423655df8192105c2279408abbb050c09055cd811e032405f5435819250d2ae2c5fd0ca61aa2183c1671f160c1cae6902d02da12ac2a485851ece5734816816d1aa2354c0b78f1720421ea409f84a3a8de0472183cf8b2b8a059c2548eb5204657642519027079e0c1aaebc08906410c1e7c58307229a03a4075811f1e2d0c1e09f81451e2e405c02580eb060e1f4a251cf8b02ce576475a803b0952408c25184ab2b8a0fa4aee95d71e2e012c07581010fe2578428b8145202e4a1c34f83072bbd578608087f1007635446a995e10eb61d6481783d30fa607dc1028fb70e8e1b9c16f8f60abc3405c94383070eaa577e3e683d3205d57767c595d91d6a5714074914cabb704fca37873f0a2d57660658e6aabaf04fc08f55d5828a44daae9c51706871ee41a155d18eb61d5494355cf81d64532ae6c1731ecd256e249853292b3256c4ac808aab97087c19155c98fe6041aae3c3e90a2d57160978eb4aa7f032c3f381712a7e4f7aae1c04f287d570600d802301150b8e00c802101150b7e17182df0dcd56fe03f8083291d56f603f808105ba0c62addc04b024e1f4aadcc3e901ca121aadbc37f073d56d647e88d70b8556ce1f48797077956c61f4845f09b20eeaad7c7250e460efaad6c2df03ad56ae10f860aab532f5460c853d1859569e0bb9524ab4b19f42ea55a3825e507a04bc0970132190aad0c5ad073d567e2278179017d53de10694f6ab3b113405f559b82f609d405e559982f64f7a3e9c03b0fa5565e01d813307aa1f4aacac3790b7a0ea2052c08f082e0292ac9c49109ed564602080dd0115563e1c5958d90ea21faac5c6810f655626375877eab0f15e49bd52338af248caac2c7190602489c8bb558381da51a2ac0c7ef020155fe2638112884f03842138099016955f6076957b85a6040a2d5c5ab05dd) (ReplayFast.packedGroup 6 0xf94811946907ae0c0c07487d289d705b47b38e6b019e024c22695c30fce02fa223c1591e2e012c052902f063e409c1eb8143022a3ad401d83030046006c1ef808b018e477c3fa941f1ecd05660a180311aa2354c07d80f902b240941ef850282b30294817831f204e0f5c0a181151d6a0c0c07480230036013c0ac902307ca58440454159809e3d9c1eb803b0606056470b809101aa37b4afa41599ece0564ac141159d6a0494033812f024e04cc0988f8b1e2e40a480b8f67022a385c0488447204611ac8128379071e409c18fc3e9063d11ae6a88d5307be13841f996070a2d111e07c8d511aa60f94a1b83f38e8e138c28b438f882e1f84afa41159d6a04cc814812f1f16019c09280a5205e008c017959107be0f941f490252046409c1bc811502b2563c1bc959507523f8c2dd81f082b31054b0e4115889a39aa052ceb500460454052812f02663e2c2d59028814b0454a1180a51f6e3ad401d830301d2008c00d8159071e40a41f685ab1f160fcc0458517018e038425e8e6b204e57f4a0c89031e2e13847b3902501260f2499f959c87e7008c2d58f8b07da508c01d830301d200bc09f81451e2e405c16981030fde1fd45f687fb2c2a4094944943303da477c1388e6b2bfa030c1d18902871f056408a94231d6a0c0c074801b02021fd443c8501088e10341f9902307a255a4235838f204a166c89684eb0b9604ec0a09288888f3ad4a1181150a0203a408087f5103a13e418185a7204e565c06c8f8b02ba40ac22383e107ce4094aef9022888f0454014815d016a029422384b28b4f029408a8eb52846140401480b501d204043fa881d09f20c0c1f58447204655a4259815d0b95111e018839f0b36169c2234501860603a406380e12b2e409a223cfb7060608fc13381bf0b92069c7f143f381d2508c1818431204e565c120c0cf1cd5056608a802302b240a42d595d082b303a475a81010ff222cc39681150062056481183e70a0e14041e583d5097a4094813960b086217c41cf41599d6a03a408087f911661cb492841159d6a508c70b8159048240a409983f301d204043fa830300620454b0b87d32b2e55a41e59027204640942d483bb08f60e7a1f9c30301d20f141f588750fa5045670b8eb502b2090481486d10d9e0fccae0811501f90fce074813302021fd4a1183030062031cacb9569204e408c2d48485073d0906a11830301d2008c00d83ed0e9e12b481182411e2e049c08087ef0ff60fcc0458517018e12f43e983c7079e409481384d9063e40b4ad38f8a87e7049c18181432c323e2c81283c70d2909061f69423060603a4011801b027e022c06382410fa60f1c812837b89c2145a120cf670122006c1f68023027e022c033812f02623e2c80b831f2c0258248138e6b097a13848128379088d056675a8d511aa60564093813302623c5c814901728f2586ca3741599c2e585c70b80e91d6a04043fa87df0fde200ca1180a51f6e00ec18180290046006c01780311a9e1f4c1e29143081a50a427c959707a20f2c8119025073e46cc25a85a70a763d9cb0780911fc602840d382450482005c1f9841d272e222442f837b091a457c0ac54299d6a385c8a1942301d20c0c3e983c502021fbc3fd90292852408caf384a9204e0c7c0b55429878a03a40188d511aa60f1c1e79025204e518418f95b128de3e2c8168f172c2a569c3ad84bd2c110e2620683c50b360e241cf9022a28703a408087f50fbe028c0488f668b570fb4a14426f8e5a0c6a132c2650c5e09ba052ceb5014a3c5cb02942328723e2c09d9143060603a4011801b0b561f4c81180c7011644b41f59025204e51a6a3480d5082a385cb0ec15d205558166a88d53026604c4814901728f25814b0dc4e32c11508e01794228b57029478b94391f1604ec8a18eb5060603a40118d511aa616ac8f39025018e536602787d2a8733ad40979143060603a401794232bb21f4aa11c04f009a4094b078fe2a4ab0c0c07487d3009239aa8a1c0a51e2e03e407d80311aa2354c1e294d9204a16ac81183d1205204fc281c4e128720efa052ceb51aa2354c28190250b56408c05283d1205203a401883cf204e56c481683e1063e3e2c0bb8063024e453218fc14301ca5702052cd531aa2140c81285ab20460f8475a8127009600ec1818023005e00c4a11946124aa01fc06387c10d961fec3ee831f2c2a3e2cac880e51c2e409c73580a5047e074c0ea82c922850c7e0148023003600bc6a88d530eb6582494682df063d4956093804b00760c0c00d912d2c32200492a91deac33050c7c581452c2b0f8408480e90062585481684d9077e173494456158212569c25e91452511508e6a98d510a0640942d58eb5024e012c084830301d2006ca119615225a051c3e9961902ba12cab0cce172c2f03247355615824e012c18180e92c23031c3e95423824e012c18180e928461f4ab00c07f2b22039470b8417204d508e00d80c7225a05042e553eb8052008c00d802f27d516ae1f080290046006c01785ad2366075c1648709227e1b9c3a294228a073ad4093804b00760c0c07480290046006c017803129b2140c81485ab20460f9c2d695a12366075c1688709020612d4a6b87f5085a385c8ef887581aa409a2d5c4c7024e012c01d830301d200bc1bc9601087e0b440eb859b071a21cc43a83310ff6))) (q (ReplayFast.packedGroup 6 0xf9cb0954618986112c1d345d98e5617629b1c1d326c60752a1cc1a7037d50ce37c85b2a85319dc35594278c5a11a2a11c68508cd50662d681d6a82f082c43bc1390d950e2e32c86aa801b00fc43b86cb001a0e2a9cbc6370c8211b299fc2d3020d4c2e0b89566a56f189c31b8266a5131fcca0f5115843a445292ac70506f517162e28461077949461638034a43f00cc0ea514381ce121a882c67707f2195c32150eb85722414858d52d05ad107632683f50a7a1072817c13b243d40a615e82fd17be0ca2813c7b923ad40963bc930aa0471a0c1af87ac9fc70c4443192b72565385e16382c9234d15562aa943a9aa70fc420e4c738d9e1b5c3b04297810642c2147c2970c6e0a3a43dc78d0dee1c0c5cf48798cb631ca281c1cb036514068c186fb06fa1b9c165803488d7247c3ce85a487e71baca6a430384524412120c6730ba50456093942c81f7139c08e40a59aa2354c0528089010a090478b8115097a03ec81485010a2d03ee18183cb01f64092181c46b014a0fcc75a830301d204043e987f9009a22cc7f185070422084c80b8731205d11ae735811504823c5c0658f8b014a12f404295dd02410e2692095f0822b0454814846b204a03ec1f98eb501d255d21bdc6530b650456235902504823c5c0528085011200c46a88d530a0503ee1208f1701f202940428089006235446a980fb205e0f641e990292046138428b95af286d03ee01882411e2e03ec07c8115204e018c1f98eb51ece0294040830301d200a41098219043e3f8c7db901705a60dec81481030fea1f7c40e93cf2ae608fc1c495f107a2385c811843101690dee1208f1701f203ec0528085011235446a9947706f511ae1208f1701f203ec0528085011235446a9846b07960f1c1e69029204640bca3b84ad0a2e138ca37446b9d6a02942358fe30422405c1068fb705a6013c1f9803b1ece0c0cabe87ef0fea0cc48ef887b205a43ac1d3801506f2408c43c8e6aa1d71144735487b9d6a0fcc052846b1fc608347db8211202e3d9cabe82411e2e3ad401d8303009e0fcc3fa91df2bb23e2c0c490ea88d711ac73544eb847e0762235c2411e2e11ac27580cb2bba3e2a275c16d04823c5c7b3804f07e63ad401d83030d961f9c9ef845120420634816446b88d611247b3804f07e63ad401d80a5060643ac7c595fd01961b2c03587dd0fce21ec27550eb814a169e0428081034911ae1f98eb501d2169c00a846b074d169e02783f31d6a00ec7b380a50606169c1d683a70b7a0de481790230432087c7db901705a621e48ef87f52af921e61f98eb5014a020418180e90052033c06490271c2e10c405a8103047e509a2d3c3f31d6a03a4235d41710fd0fce1208f171d6a3d9c0528085011235446a9806700be04cc0989029202e084423583f3043e3f8c812946f205e16f43a98517097a13748168e6b02fe024c22880bf28da0eb2120c879048212f42d39494a0570eecad283be8b4f169c7b3488988320c1e04783068b4f0904262902d098e409401880a5011212f41dd845f204e0f5473584490b4e012c084830302f64f7c3f386cb007a3edc10b820d251109061208eb48b93032470b42419112405c1209029025a17247c580e9205605b4a0d502b814a020488f4efb8cba43aa120c241202e222609585c91f160294042808101d206940b681130ffa1fc4aff43078192028a120c5c91f16090408480a5010203a4810911f02da062c735830710f2044a183c029005e006c01180a5060e4a347b38093205a084407480310ffa200440287e902a6146c815815d01fa385c36c82c9019213dc18d80bf089256ca120d027048221e60938eb48483090475a481384a6190a2e5c44b2bd5090601d804b014a0c0c07488130482172c8ef87fd07ae1fc48178219043e3edcabd9016902703a4aab45cb920657a47b345c99ece03a40b795250ffa1fc4ad18eb489d7024c040808902b2409c243840d0146385c218902306f20f1c1c5431f87be022a0acc0932b3904561e283d7079240bc8128d511aa60f3c1ea9023205212b4a3086e6814b3ad418f80a5205e056481483d9022a495218fc0c71026008c00d831f011604ec2e5431f863e409406380a5205e045475a803b0606021c2e4902701b23e2c27581a48b93021c18f9025014a40bc0ac902907b2045475a80e9005e0f8c81183792b020cc443c85c9075521e60ac902910260c7c81280c7098640b473580cb1f1621d60c481a4863f172c40980c702760c7cae04813814a40bc0ac902907b2045475a830301d200c478b804b0fa6204c25e84c5098e40b481285a78b4e0c7e1ee831e902704043fc88b307b213fa3f0c88700d517262dd85bd2c05169e1dd845f063f09048134159814a40bc2d3902707ae05647c580d9063e40941ef81151d6a00ec18180310b920eec2248f671cd60124afe933f27bd172606c84e109b23c5c816804b02ee16a68ef8813033d169e0ac831f204a0454052902f1cd60f7c7b38f8b0196012475a803b0606058c0b38433095254fc81183d30d95140e07d80f90a050c7e0ac8f8b2bb20c7a280d031088f1d2c39f946e863f013c18180a5205e0f3408a8eb50076477c3fa80e902060b441808efb202d056608a80a5205e3ad418180230036050c18f902707ae056478b804b088e4094280808b018e03a4add450181d2) (q (ReplayFast.packedGroup 6 0xfe497856ed8c9a2f52b75c18f0f4a0642b74c35f0afe562a1dbc3b725955b9e98896d0adcb0a74ac756e3ada252b448352a586b64a92a56c71329595b8633d85d2a8870c44a218904ada71ca434196d2adbf15f43d954318afe50c2b69c57d2da55b7602280430b715b6e1ae9372adb31ca427656d786ba4352b6ac6832da70d7c3d956d18e264db27c9cf930f4a5b3e7c88e7502ea3c92b66c1a904d1534e3bb823529a55b2e11a92aead07193c977829d044a5a0c48f56c98b1a19a41fb88eaad8f194c35590fba1f616cab62c91d25dd21364268922ad8719e41b456c181ae5afe10485a8ad7b0c24ad3836d0bba0a6c35551118ed60af438f861122221dfab5dd1072d655ae68c596b78c721b9a37ec7250dfa0b1494792aea8fb51f41b6518b858e462ab5ad2510dcd5ace31086c306515ac62ee82ff0ec55abe0208164a9031b3ca4052af858a4aba9ccc71f27315ab61ac833ead571c8c2e956a98da21b643b156a7a3f24bbab52c3f111d53a4e0bd8e9290830a9c4208800ad4719c447556a186020b5ab4fc1b5048d5a7602980550bb55a6e3208268a7c71c4c9f15699900a0542b4bc0bb1ce95a561fa842083df06a40f7550782120bea15fc2f705f60afc026950703c953fe27c873694c7298c05f4b0d81da04bca7f4b05960e2c349c98b04906f163441b569390d60db2119c237046600d2b48c771057a493438f8ff0ad1f08a4196568da8120922b45d24d2622569ab44c58d0cd223aab43c66911d95a161a787068aab19842aa5683905e0922a51d4a32bfd20de38d88fe8b8309f441b85c083930b1c0e456818cf61c9c2ea567f8f4a05e4816567d8ee222e445f88ff240e1884197566f8f4a59ba448c3a51122246a0e4c22d039159ee316864104d959e6021804104c959de408819eaceb07742ea567387f2110a9bcc0b108751c1e3839378a76f0d649db51318cae44c29c7c713271d59c63958d12acdf02ec2b08e7aacdb021403f82b2acd7037c05a56698ca223aab33c21b056559961bf840aab7756ec79a81791c8156ee0bb81751d013e4eadd8f931dea060472b55bbab763cb40bc8e3ea5fb0d1497e5663810201fc1904bab86120c045d5566186b608d419f565fa9c224641a0565da2e618dc32087b32cb71b5c29c5659885210e4321565786b64e7ab2ac58d0e3a078ca4a5653909e241ab28d2b505d1593e10d8320ac9b1c8c2ea514986b24522b25c5dd036a16cab24c30906022eb21dbc055076e00d2b23c6350a71418e8318f2b09964162b22d19b03e1590e3098526a9eb16e4a7a81d2ac83480c2e1563f8ad24622b1ec68508d158ee11a835922e558e62b18798a4d349a4245855b258f4b1c49456378cb21ab2b1ac229057a58ce0f182f504fa58c68ac8854a4e719cc35592731a254bde11692f6a29308d48a4562f8cf20aa432c86a904ce1774b16c1b52c5158ae38c90c3220e45dc30e915eac53191c37885a2a3171b94164918b0a71589e38686eb10d2219c3e190c327ce1dfa250c49f0a6614d425084090069127e24f84070a6158961fe80b30cca1112ad3c7132b4d588eaa382e6aba300cc1c195d0839307240d95621858a4ac2b0fc659045e099ab0ec1bb2bfe54b6a969260ac370a74112926cac330c0482456178452585643191f922bd584e0f1920511b7177c46d56118efe245c883871922be1874b01560f845e19647d0560b8456196432156098ac6052c3cd87990c3a186c35e84baac0f0f841dd54f3a1d220ec9c453fb8cca53cc9fd826aa4730fd429e9238ac0b20c44915603a5c245dab00d47f23f22412affc2b9294157f618287130e6956d62c695b4a78716549e153678ef24d9a868c76d21a1573e09495cea68b1c349a2514d825e4532a55c4a5295522462b08890a51f1de4947529380aa4a4aa5ec71929790e561a78394a82f0f64a0b4be781e62f9a1f9c70d07e5566e049959aabd327945dd469582521a52a2ec21f28b9579e29591e2a80b185ca0252d98e0a4b6285cc6292171574633d95d0a8c30f2ca30533f82624cfa817c051205d55f6098957c82b3033c0ac559d819e5672acfc0cf2b3d55fe096957e8fb704a43ed55138cb2544aaefc12f020150260649408a8cf07fca335475840651d2a2dc3ed28b54ace38792b2aa7f04fca9f5469843251a2a0cc219283110be1f5842e8b8b0f842e2455586a61552aeec1432b8d56b610b95aca843087ca1055a187ce5682aecc2132c1d561e3949586a79f07e49e7551d8c525472744c65b1d11557e314955e923719a448d54b38ca652caa0ec3dd28395036064940ca79b08549e64903824e240a480c729120123ee10788fa91cf19d4473549d841a527202cc04900b150c63939430a62f1c1c98b54c18cc2530296dc3db25b54a161ee9284838718ac0e145c787b6171a8a0c043228152f6a5e915eaba31c9c96550d18b1a43448d155bb82ea05dc73d525185924942ad9d213068156c697091aaab4f0c2439a52618dde4982acac3d92aed56461fe90e0ab1f528c482558385524e0a99dc56126751e3e1aa878eab03481c4918780a04f1c8481348f18346068404543958e0e07444788395046208b4a5c8034aaf7183430a9402a447086c9115575873e00b405a5567842a074aa9fc4e3023d525647e885105e916de38285b6a8f30f7422f83c0a8d3) (ReplayFast.packedGroup 6 0xc1437795ff2bfa0bdc17a873707b207fc09684ff116222a445587fb0fe2045416c97af06064e1c0a681128a83307c2a0892921ca24ac5db8713057a0c2492682f705ea0774bdf80f50926152459e8c0d04560444573895b0a6e18d4bec81668a83307c4958bb70f261cb415e83252c1215241b287bd0e26424c2a088c31da61fcc184811505ed5efe39687930f7a0c941b197bf0a92124c384948309720f9428b81452f795f660c58298a6af196433c9356afaf598c88f57bf8e5a5efabeac17b28155f4e33b8466afa3152442057ad919e5eb2973c70522c20e742ee92e709614dae33b936a9b0f04b46c342fd809a012c17e538da71a14a2be7c1a928315a9632696a4af9b162c324878caf970e7c25c478d8ee219bc11488ea8e071c0c3c657c98af65312be3c6ef2bf95f161fa90d2af87233cb8a57a587ca12e2881d7a50abe440aa2dc21f28b55f063428292af7f0c6cbdec30920a95eee14b9150af5f069cbd757238b8e13cab04c5492e8503d607a97232f562e84b0482bd0e265c545db80f52f560c2417b962b10ce0dbc094836d01ae0bd40fd829b0e5a1e4c3de8a8114fa233c113924d297a481c33389311866483cb8b8177185a067c37688112da2569c1ec86caac130d3c59e48b7916e439cb0457b986120bdabdbc22b0cf20aa414857b5a40e24c443087c70916156c3ca861b0a515ece33c8292af63171c25b57ab8e261bacbd157238dde5eaa40bc1a7102e070207ac35301e912fe2a3895a81eb12fc07a86ef2e4512fe15e87132e2a2edc07a86ef06120bdc084924d240e24c4907910710ce0dbc0bb81990aae0d4c25f48418926100c29b44bf83222b1207ac2bd0e265c54467940509121c0407a83050e6e13e42a984b486a3035c42040f581ea1c4c15e94052e2a233c5db97b106a225fc4bd84beaf631c4c15e94052e2a233c5db89d513a212fe184962b2da2569c17b82f510ce0f640ff84c1025a0db41b780d709c903d69269207220e24c4433920f0e260af4a029715119e2edc18496d12b4e0dbc17b83d9097e04a40bb80f51b0d5ebe413881f03ca4acc0df57ada38e1cdabd5c713057a5014b8a88cf176e212418295fd05ae1cdc17b80eb07b21304abb57a9aeda217abd3c3b909ed5e96336855f0f295e8e15e971aaf4318b431a86a8af3f1cac33f85d484b3093412c86428baf19cc2eb579da5b6175a1d8c5f50e5619cc1d885d2860719bc181579b81560ffc22153a3860a4e8abccc22f05655e5eabd96028a63100c298579584525d8242bc85705ed4d962ca9364af2719cc39585ef0ba55c1e15b8b90acb715cc201965b2e0d5e4607c8122af1f1964354578d87d65422bb0d76106515e2e9269761a3f21e12b8bc6732ec14f9e9f3860f0c2e5c5c3c257898c6a0a4abc3c1dd05e959d633d87272ce94bfe42482d48cc3198497f57858b164d04980578380a2063abc0c045008211129ded3bd12394d9624c9364aeff06ec7e0577d844e52f2bbdc217256e544abbcc1e310ba2edc17a52ab81024aaa9b0c91d122e23fc45a9360aeef51bc0915641ac82228a9c2d0e50f864e141945775851e084c95557618ca65d82bb9c3eb090d5dc6114975eaedf08aca49576d8ee2089cb34c3f12cd13fc610981f28c3f188c30f8ff112194f9e3b588fd11fe24a448e93e6aed715dca715769857a052cb3e576785721c34a01c66f0452500aa1dc35328755d962ab8798aec723fc45c8520aec317bc354575f8ce20fc447656a387ee5a8a87ec65321f95d7632c8268a7cf4f9c3c254b5a186441ca5a575b8cda15ac3ca57598cb209aababc5df27212366113864f11b15d562ad8adcac4b152cb12575385724d04a3f57518d9a164c8a082e68f5f1ca481187aeae975d2cb81562f845658baba7d07f21121cc4826574d8dfe16caba5c6352e7144d639486e68f5f1ebc89a9702ae8b100cba257498caa1edc3c45747836a0b52ba2c5750a695d0e2b88156ae8319b4b84573f86221c3466a573d8ca2501ab9dc6750f654d56112829d26a95ce624c856f0a7113d616292af260e190427a57378a9a0d04b9ac6410a6d5cce3379708a80f19b41f89406ae63193cb0854cb8d06532ab97d1b926495cb614e94a4a9971ca4a65572b821213c2b94c58b17a95c9e3379602a7430a749d048ef8b1a19ac0f188eeae4b19543c8572386aa2bf2b90c5ef27255a7eb4f82e6ae3f15a460156e586225b92b8ec5872095170e0f185c2a80b1db4a02571baaf65842b80c77121ca5c02b8cc66f22ed4f669ec8c34aa0b15a456f5503aa0615a4a825503aa062b72b88c66f2e215c5ea448916a2671ddc33c9132a207440c8cf571590ba5c52a02d4050d8e23fc9039715925652d2a02c62128095c3eb879713ae2615ac2b18be8ae2730842b08bf6ae2319b45ab5581ab022412b87cae915be157c569570d8cf24732b85c55f17695c263279602ac1719e4b055687841e0aca24dc58d07ee5a1a119c4f109de1b74370849d0936015411947af8e5215bc3d757078ae643dab82c57d0f5d5c0e2b791d2acbb15dc1ae965cae035acc47e56ff8e5215f48d856fd869e4712119c2330c8559ce32b847b2ce5472e33a857f08f6472ab7dcb5f2df30b141a392a4adef598cb3356f588f60fe422056f38d4a11028e2c2a904564712b78c3f70296158425d56ef88f6))))) (q (q (q (ReplayFast.packedGroup 6 0x224638d8890b03715748f858198c8e534287bc57f21ed605e1da92caaf471c64bd1572fae5e4bbab47d68f23f25622c0ac6970c85604e1d984f6a4cf499c3f758118cae5c32c07c3092c4e0dba58ac6570cb22c52c06d66d24195fee1fb97fa8b631be42d8580b8bfa1aba2d8c6750e4216c2c04c463300f0f7c1df58058e4a1d8a905c7bb2fd916c632985fd2b8a49d42d886a724161d7a679c65919e5431686293aab0074ebc08a58018e0a592abffc399096512ae1f584aaaffb0c443778734aff719b493457f988064422bfbc65521bf1edc86f50b7880615d485b57f58afe443abf9c49327fd5fc63868794afdf1c142d946038ca60fe41ce847b0c055fb632a90deafd7050c04583df07d21192bf0c4910a1613c2be6c6ab0d5e19543de4283841e06bc14181ecaf5b1c843d9577b911e11626f4c1f91bd15d1e04780bcae2f01348ef56e58242046c392946ead771bdc3c456ad869656cab25c6ef1092233c9fa964b2f8d03fe09980ed01fd0d4632b8350887b0fe423d843c8f231e442a690baad17005c4048150ab6708d4b5655258cae58ec37192132e19503e332822f069602cc1ce95b308894f8e38482eca63b03c48a652ffa6be06ec97f891ca38f157492250fb868e308e384931c94d311ec33b91d894af122c2ac919e94ab58a46e89300883b0f441ea841c93df0e7425940039b0e000c27249918ab24912383c6532e2e17bc87d43038a76471a17ec4b3092a0e7a0e8c34f262e07443838397281d03de18186eb0ef60c9407b836301ea0af4389872d06125a9cbf197e510a221a448482fd05ee0bd41b7836d2b4e04a406b81fb07b227ac52a831b13de264457b87cf2c2e5de49724a558f7a41524f7c34f1d8527ae07587d2860703dc07a82bd0e260c244f586ef0dda0c0c4f797e914a90c0ebed8baf060630fa4f5c30901ee03d415e89eb13de5fa452a97cd2c3a4934b4596e510ba1774ba38b6a94ab03d45a7972d160127be07a8b6f2e5a2d2a4f5c72d01ea03dc18487132fb619645b792792ef221748838c43119e219c33995a706da177414d83518f7a1aa207bd7ad0dd609c407a82bd064a1c4c18497e52d4e03dcbf1885110d2242417b82f506da569c0ee81fb07b227bc1b7812901ae0a9c421883f000626444f587ff2f6e0d441b284c102da044a1a8c6eb057a1dc438986110efe247448b96bb271d03de37596a72fca13e413880f5290603dc1a88a552222122c59a8a6914d65dec6114a5594ae2964595977b18210d4637596a72fca0c2407a82bd0ee21c4c2c58863123a248c5db88cf11fe21b417e82f705ea569c1b7836d025213040fd83d901ae295442140f78dd65a9cbf284f906120af438984bd09224cb429d93e325a64e1407b885110d20bdc17a836f06da05bca9281fb06a15a9eb53924ca92708ac154834f29255eb607a97eb2f5a1bbc5d157df87ea23aabd6d7df2fc219e42a997db2fda1224bd697ccafdb1c0432a8789061203d415e87132e022144434890905ea5af40ee869f181e5fb42c697cd2f5a30d436b8d12afdb03d4b488b3eafd703d461d97e986a61502bf3c48b22215d1e8ba88492e8d21e62a98878afcb1bacb6889092fc743943e1915f0c2a1dfabbdc22b03a147061a991c0aed70abcbbd481783f2205ababc64b2ead5d463719750ae6f0d34b9b449b8ede126ab86c7792e195c161ae976aa2631ddc898559b819a566a9b2c77726c95bd63949704ab5b195cb7a53918c964e4248ac1ad2b591e462a6834d06821b443c88914a3df1b448f7450180aa1402befd7df2fc1074632f834f262e07441368707072e02a492857e181ea30eabefd7df0aa61244bd6c3090e021c4cbd657df81ea5f7659f97db8aa60d5433190beafab17bc8b057cd81ea2cfabd6d24d2f5a2172466c64b0bbe4e4446692b2aef30af4bbc9278907308a441c9278a6a30fa424343039cca0d3c2ee85ef18864d441818b6e8f1f198c3c756e18e4e5b82bdfc47b08c55e2e327978a8c1f183ca3f56dd8cb65b72bd7c07b008601e419082e48b6b17bc2da47918c5a1e42bd5c0932fa9235698088d511b55e9e3ba87290dce13dc8a3813f28de046a4f7c713009a012c4f7830505f150460759410af3f08a419452d3a5a61e02bb7c2a906c557f639597a685b30f646c340f585b203d42a0c7010a814e362a6974291570774be042d9af561c4c16c88ab0612483c8bb866d2e3203d43c9872d057a1ef492f816d2e2a58ac5db886705ee0dbc1b68e8301ae030c3f387f3022a3b2a9c3c3d909c922ae38982d922ee19b4bd588aaa5532edcb8a48abafa22fd2181c2a92edd0b6616c80f5060615062a9972486071c0416cd7ab0a8224ac16c88ab125243949268c0d0ab6122c8c688cf01ea2a0c53f8b3d060613e49c386ed185a0e543838bdb0dca0fd4954932ca70f1c4c15e9404a1270df41cf48c3a1ca46349c648ab81ea1e4c396831b061222a63de904c8ff75e7c1b142d9897a150449490e5231a24ac4678bb7125a1e7407a8713057a124416c8309249a0bdc17a810917421c2459e830309f204b4996934b279614ec1c38bdb07ea1fecad385dd07b207fc73284ff185a22c4be686492f5e16923fdc6b70dda148461685570e0e1b64278430386121c4cb6887390dda17747328c2c85b324a4872892b119e2edc4248713057a) (q (ReplayFast.packedGroup 6 0x126a804c58b0c8e4654431432d872a14ec1968ae5124a202c5ec80a517865f9c60596d309222d94b0b8c2b0cc31c1496b4395865a2b94492880b17b202945e190090f020e5448b8c0b220e1982804c0a517861bcc3788b9f185643b49f78b3a865b02945e190090f8e052c1969117240e248c3c087830d6e590a196c0a51786052c492880b17b2444c59d832d173e0ae437993ad25aa2174323884918563bec0da93f4a22714ec0528bc3029624944058bd9044e193c47b911310be481c615882f12463bec3bf81b50d6e092cb78809d2ce62fca360c6c10d6a1aec36190c0901714f432683f520121f1c0528bc310162b940a585270d6e1b1496a480ba38a202a1cac48b0729471629e864d014a2f0c35c86f30de22e7c615927d1676089c194920712461e0a405c53d0c9a02945e18785122e441c40586c50916302cb69979f16c9202e32680a5178614f43c28917220e0e546058661ada649e45b24395814a4f945e1432d869e05b41ca8c1d065a47145b24395ac4a4c4c1f1854b069e02cca41816b288e1434a45432d8e120d3c3308c3714f229ec1ca8c2b014a2f0c114814b10160cb2b08cae52e8a2fcab03c5950b26182aaddc64d0a7a5a52931c8e50ad615a45f9856d181524960528bc3124a185430694bd1871249661c80a51786498c30e8667124a19b46188bf3057a1c648af9405240e1bc4491893118561e0c87197210a76302c2ad8569183a5d14572547d8de25842931cc39014a2f0c42c9263122e30e4052962b1785498e0528bc3044e2cec1148b6528fe498aa00c22710b32164a3e86b9280151f68bb86b310b149f653d8a7903a1483ebed8b3aa013483c61b97db2011483e43080a51786457c0528bc304522d948048921241e498e5cf949310c630aa907c615124251fa80bc6490de214f43c2500990c22cec052924d17853e46052920f178517562ed85d50702581a7c5d27903c6402413e48e78e1252740f6821105cd0d2610c81d483e70b2c11c9172814b07cc59d8a7b14f202941a4823506b258ec19f86d9058a2e7c473834d186e1ef487497052daa5b4ca928917183a155c6058bd9116a47c2473c349014a58ec1628b9f06020c6c1ac905486932d941a488e7187219bc0f98b3b053a5614a3e48e7814a5b6c5cf831b014a0d740f98b3b16ca0a74180901911ce1c9c618887d24f9239e18088e7186e22a6379972e86932d940f98b3b053a02941a4835d067a4084162966d23da58645cf434983e62cec14e8c390cde0d24ac28b9e869330e4337871903e62cec14e82250e120b141a48c370c9e45dc66a892d05fe20bcb4f4349858a0cf43848c39014a1c640f98b3b053a0894b92982b19aa24b417f882f05ce06d41238651308d02967c880a505fe0c046118b9e814b3e4480b833d03e62cec454966116ca0a741a48ae524c6598cb3380a52cfe3e2a931cae506923e44454901724c62e7c384833d1f1e521cb2895baa4c70b4418d8f6d1f1e05c4739501783e62cec4548f912cc22d9414e834915ca0b341628b9f06360c047b690171f1e59b40b7811b1e453e46454834915ca07cc59d8347173e0c6c15b8301069a30dcb7b8b65046a0d6c3418f9121d224744918bb710da0db414d8f6f02de498c17956f7868e2e7c1a68c370de607cc59d91bd86025cba454c8a9237a51f61a38b9ea37b22a461c8ae503e62cec168830106365bdc3de91bd1ee605cca3e56f7869a22a61a48ae50ef229ec53c946b260e1b8c16682c5173e0c6c180904911523db47c783390f2219540b9936b2e390d260f98b3b03320d249bb8b9f23c246f6c288c36869346f461b834d06922e7c18d83010f6e41328dec19903e62cecc288b9f0e120b14b7c8347255e2d9411d829d237a60cc29d9165290e5bdc0525851a20246e487451e98cde47a4c19886729131acca44584f84863c12c26c70905da0ba410b9320b0970c045cf567fab764ad408d966d250e59fc73555bbab761e94c22cf3902ea3a0a1a4c7b7069123be112829d11dd45963848a7b14f21bc461582ed039a00d48d99164a8fb07cc59d8c370c9e0d1c5cf86f325c223928b2c3970971435e33491649fdb156c38b90d683e761141a5877b28fa30ac32f9621173e08bc18d8301115241241ad81f30e4e17bc32f8d13293a5fba0f9cb651862078c0f98feca8fb0d2ca3e582b86b260aac24c84927e951f61179621173e0c0437a97db186e1964431891d12462124436947d27e9611e2a78bd8b08b5f6c61b49258d8a1adc30e860d124a0ca2c21c6c50d7a1adcb8d5841922e1dfac1fc70900860baac1ed1f92f3d5efe1fc97be83e73e840f94de9809a37a28ecc67523b1607e0a5981eac8f591c3d9583ba67260e638982bd06125ee40b7836eb06f122c0a58528b06b19948b5511391ee202e8fc88628307052c1fb81831016463487285290d8a444ac19d2ef237247a2965c6732595560e32c9582aee31dc4bb84425884a1a9a8a1c6a722861aa2c18d03b0b3e3efac17c67708c54ba645a92e8ae6b5cd4957582da2f22392c15d1ad16c960a6112831cb04f468c5e058258f8e4e6a9f0c79b0f3218749f058238aee5b52c10c2292d45607e29186c5223149ae30586ae9f9349ac7e4538b8eda19b41f888eb10be24b49c58328ac835904269510d8eda0af488652dda5ba134ac0ec83b10c5) (ReplayFast.packedGroup 6 0x49944315527aa4e33d2b7bc63b0c5209a415482af23315bc661f81bb1695494e9298c20ad7301f403a86d50dc21b8c36d86cd2521359e6958d67048631c2b5bc18703495ad66958d8305a632d2b4fc21323315a5636a86e10dc61b6c3668187252159fea878d0eace71b8c36682eaaac7558c67f56618b26166412a965d842a0752b2dc6e10d9a59461f284b4ac8f04bc06886cb23be1f743fa80a12c87003caef4d019ae235541b58d00ac630facb035625975a2e942ef8ba8ac2318bc31b86a8abc3038cb3355b58c9e5622718d03f1fae090c71854278c4e509aa80c491236951469de8784a80f142c3ae53ed89164fb29f3c6070c12022a856c6272bc1427e7478451213d429e85690a7089a3a5a9f2d64b12554e2e3948499222529ee2018a7aa6cb01c403a90270a2e4c4e394849122254c3633b805507f247aa96bc66d2fe14b061d28bc08cf719ec393969ca4fb19dc316845d0d4d498eb1e854d2211496e2f996aaa41f193cc14520187be50942708031077546f6112864f0cde1db429e83f511ea247c48b88eb21861aecb8c518b844a48028b2c7192469444e028805509ed435e15b93e6a1a31bcc8de508dacba1b64372964694c7023c5314f8b8832113ca04431f80aa0c7a744c1e3065a235c8729278987319043179780850347ccb188280986f0c941b04c3183ba0a623e5c9050f96586a615c55102d530761c384b2981719ac7c54bf3844e2f6633788589787199c113865121a12d9618d9054967714f494b4ae582e23a120abc49302ad29ee340846c865f156c24597b511860cbc492c9290c3a1e5243dc5ef2e9915361ee83be872b1ae43bf432d8e36435a052c32d183a02942a590f9065a124c60e40a5865a307424980a482af100c2b98538814b0e5461b80a517862f64326854d173e51fc48b9107124a0cb460e927916ca21ecc1186c90db2055a43dc395186e02945e18bd90c9a15345cf947f124621b437982b9124a0cb460e8ae525aa21ec605856f06364404180817102e639ea43dc395186e02945e18bd90c9a15345cf947f123a2edc15c92d682af0e5461b8157124a0cb460e85490eee47d429987a10dcd1536384854d069e2cec1ca8c37065a30740528bc32d4e1524889454d865a3074249832d183a1534203887a8a9b0cb460e8157072a30dc492854d0f4229e453d878f10f7152429b478f8e121ddc31c84092d6915362a68ae514f229ec1968c1d02ae0e5461b89250f1e302c43d86d70f461c9c29c8c310806101c5f983c30ace423243dca7914f60cb460e918b0e12124c423c7772d6e14e23c7c7090eee12642b787292d725ce22a6c32d183a152453c8a7b065a30741ca8c37124a15dc8c580a517865d0c2508533181600ac017848922ca44421cac32d183a15341ca8b9f0caa50ea1cad20f072a2f640ab80a5178657fc90389310f1e0cb460e88e50aae4a6a1cac32d183a15341ca86510c922cec7448c2a872b483c1968c1d0a9a055c0528bc3044e57fc9038931072a1e3e3db8c38872b0cb460e80a51786501c931961082af0cb460e80a51786055c61b854d0f1e4b0459d8c2b0c960e5437a95ff0376217c3ce85a5070e1c0492d4395865a30740ab8c370a9a2e7c1a9887a82af0cb460e8549072a0cb460e927d0c6a211c5cf870902ae0d3c492970329064cbc0b34847a4fa0e545728847167602945e195ff10ba2edc15c832d183a18d4492970318164b5e088871f06020bda423c32d183a49f431a839515ca2494b818c0b014a2f0c37982b9065a307420183fd0c6a190431681110e3e0c0417b885121ca211c48293f516ca06d4154935704d25e34356527d865a50d460e51c5af7605920abcb3b0c9e02945e18227072a0cb460e8157092647120abc32d183a02945e18a7b14f212642b68157261a14dc5f985570ade2f642038409187249449b2938b0b1a30c28e2c32d183a02945e1822714f629e498685330a6e2f64201840708122fcc2c49251225230c48af858d0cd25ea2889c32d183a47d43bb8a7b14f21bcc3788b9f1856520c249895b0a6e12e420384090736494426a829723890e561968c1d14f629e41ca86e9222630dc37986f1173e30ac2a49483092658240e882970a6e12e41cd91c5a2a2511c0b25113872a1ba41968c1d0a9a19543c44395865a30741ca8b9f222630dc2a6870386a61c0a889c925065a30740528bc30aee596c3d892f317e62d9461882bd0ce21c740f191132e96302a889c32d183a02945e18771074a56d42449450872b0cb460e80a517860e5461c85770f624bcc5b28c3106023e4638e9778872b0cb460e80a517861e4c4928c370a9a4e343c7974518162cec5f995ff21ce45fa196c0a517860e5461c911318160cb461b87731f22155c2af8bf30e025f6c2a9849116765c941a98b9f2bfe481c49891c5234630c28e2c5950e560ee433e95fd0dce176ca379500a32b10142364f91814a2f0c1ca8c39065a30dc38097db0aa65c9459d8353173e57fc90389311f21444e1968c37241e02945e183951872156c1968c371f2224a487295ff2fd22e7a1cac32d186e19541ca50df8ac21492405c7012e91126e2459690872b0cb486f8c36865b29ec53c892510162f641ca853b065a1ba437986f1173e30ac32e839d1df612e40e684972366461c0558444864f122c3b88837064e))) (q (ReplayFast.packedGroup 6 0x2bde139827716922d4c1a38af70b262dac07f859903b2147c5a74b5396920d2c13b4b4984e616745b7859316d61bc413b80ff06c62d4c6b88301169e5a9c1a78af68b3b09dc1a9859d21ba2cfa2cec59321ba03fc2cc81d90b3a34641398ba3169235c413b851f16e62e6414d92bf06b2528c5e44b9981fe35fc31886290d521eec9ec4b738c6218ec5a2829301fe60a25a4cb6b03762bda2cec5530c521b342ce8788968b16542cc8b41842607c213bc27301fe35b46c5827726e21b34314878b21ba03fc318863b0dc60d8c2ce82e72ea2617c149459d8f76592213bd3711682167466280ff0b2616542cc836502da061c671956319fe321c04988fb019634dc05e87e7103609dc5d28baf16e6553c3788d1d2d4e4f3a2cecb4101fe35b431d86e30b2618a42ca85990d9a0bc469b81f1223a084c7d082e71a3a36945808ba5175e2dcc2ce96a6968303fc1808d6c966b32fc66885bd199109de37186cd05d109ce138827306c6362c2ca859904e207d413983631a72078c07f8d7106022ea413b8353188509de2ca859904e207d413983631a72164c0f18c3d2c2e3722139c63b0dc609cc1a0966104ee078c2ca8593187a1b8c31d834101fe0d1c9588ba9168a147e18081bb1a3109de371863b068209cc14d85950b3209c40fa80ff0b2634c4180834d068e4ac45808ba9174a2ebc112866b04fa616441a427384e616540f180ff0c7609dc6a68301255e2ea213bc59503c603fc13a829d168a58845d48301190509ce2ca859904e207d469c8d2f06d216542cc827103ea336c62480ff1a621b5437086e30b261b34184830106d60a746a48cf7031631fc6a2884704e609dc59a90dd2c422e945d78b990a3e402259acb4916822cd43dd851f20122d2a6e4cbc103c62d4a2aac0872bad0bb60438089063103fe07f82ed010e0224c2d831885db03fc17686e10b26165c3668fa52a96155418d87590969155617680ff0b26165c2aa839e81ff03fc61d48d19b923712216c42d1a090d4622485c681ff2344318862901fe0d4435387590f790d462c9859705da03fc1f2839f1516011446886310c52121491186a90eb20d4207fc8d101fe37ac94093d881ff0bb42c9859701fe0f6c1cf8551124f1b8436684b48a0b14141ec83d71ba514169ed8dde81ff03fc2ca8c3481ff0c7c46886e10d9a141407f84b50796013c3de872d15160c7c46895411a520bb431886e30c52545c3558dc90436249c043912702be10b409b80d90a0e2a148a94927808a164c2cb839f11f21034493842caa2f164c2cb95169b93375c2de8d40885b33dc2de8d0e81ff0bb446886310dc2164c31485970d9a03fc044821b073e10b435540ff91a21ef43968a8b05da011437085930b2e1b34c3880ff073e10346e4842d885a12d26e4c6310c521aac6e288f9124e341207fd5411a4600f418f8d3f009a23446e683d91a520bb4371808707c60e6418c8dc524a60b446e49127195605846338ce701aa03fac38d871010e520c18c58718dc2164c2cb86cd073e151425a586fb0de37aaaa0c6d50dc61b34176987107ca1b6c2ca8217028a0c8428592932a820c7c4688deb1a92373c2de8c34b0e355042c9821705da234436a86e10b2e1b343ae8321010e61b69e5839eaa83085cae085990b26075486e94fd036a0bb41c387bd062e5504bbc8c3b08d7191c378846b26015de637086cd0a7612d2aa0c5990b26085c0ea94fd05c20bb418f88d10b2a2a7c61e977907b655046d2586b87a60f646dd55c1828a1d64190431f8b2a1664a7d42ed8dc21b34176831f096e1d64c3587bca58b0ef46db4aab9b6e167c691431f85da234431486310d52598435380e704361b54962859330ae0514a85922a85db615c46886310c520bb418f83e90d4d0c7e0a2986d11a218c431485950b32165c36682ed0d4e1aa43c5821b01ce593c0f895c105c601b401a831f155661be6a485bd1b9d0bb60a286e30d9a1d6418d8321042e0bb2c36c8d10dc61b346f598570eb2051418d8321042e1ef4176986b8f0e5d2abbcc6290c765554318808b05620e2cbbc826693872aac0f189c2aa83550469b55278eb20c6aa85cdeb1b82167c69553d3aa4e343a9b8c63b26e123469e987570b2a166410f81f10bba1b542c986cd2a162a1c5458c2f30d64f9c18b8fc72a3e2e8c4688b3f05524f52c35c6310c760ab41495869827a570495a550bb0d216542cc821f03e2542ac34c5dd06c618ec2ca92af30d1542e61a950b16d161a65d18c3524ba2da29e9c595043e164c9e9860ab0cf20c4125586587da6182c31c21f2c61618610e9606a7b3164c2ca93d8b0bf164c2cc965cb0bb0c44ac7585ba1ba1b8c2c9859906a64fe2c2cc7c310c5614e2c98595043e614ac2bc6e10d9a12dac2acc611b1e105c6cb585387ce182ac28d2531875611e62a8cf9048633d266eccdd19be0dac66b4fe38e1e3f8ac19ccb918f205d466b4cd999b233741218c52a7ab1b8431d86e30c5216642cb826901524f52c15c0a904d960a63508d82b047083c8cc57f18dc61b341758356af7745cc1ab57b59a9a34641218c5c9a2f080c1038d16a1bf0fdc86f578d8daa1b343b1869f0ec15e0669885bd1ae95de6021863b0c5209ac0e780e101155d36218839eae971b8436684b8ae4b16542cb84e1077d5c7668a859f1a795c162c98c2ea4cb) (q (ReplayFast.packedGroup 6 0x40c3fa87df1ab230f463290dd84863e827d2cce501da00546b981311b82040c3fa87df0b26166460081d91ab208fc7d08c6504c2363a7d0c09101a602826e0cce5002a35cc61f813100761b5437086e30db6164c2cc86cd05a634846c780431802547c71b81d905de09846ac8dbf047e34f463280d3009a55443ee86cb1f424a42624c36b1b821a946ac4c3f8416081c6df86a31ab120f610495c2802b20f400a8ce501da1fc4082483d802a49046728c4918ca20f461f8d58907b034c41e9550987f30fc68182d11b7b05049564c49987a340c61fcce5002a2f2e3f895a290ff057425c483d8b26166411f824327ee3482411c0ed179502de0678c8a802b0c7c3fe803b1a7a013441e8cc7024e31246de87cd002a36e406a882318c9005600a8d3d107a331c0938c49007601343fe8dbd0f9a031c0758c3f0ffa0fa41ee8dbb1b6e55fc05b8c8a802b34f441e8cc7024e312401d804d0ffa36f43e680c71f4a319441180151b71208e37185930b32036c06c8d591a06086c9e6815b0282449a00ac7fd107a36f46638d3d104621fc61f83e907ba0fac6dd8db71b7e131ca3385bd002a0eaa61fcd3d107a331c0938c49007601343fe8dbd0f9a03ac36a86e30db6165436690dd1b76548c9498db72afe4afc61f8d58a1bb34f441e8cc7024e312401d804d0ffa36f43e688e30daa1b8c36d85950d9a05149408dbf21ba12f49498db70b7a145c39685eaa1bb0514481816d257e474c6ac4dbd998e16542cb83c521ba2ebc9408dbf079a36dc1de83bf08be12f46de8c8b0302240a940c21f0eb658c25d7c3c50daa1b8c36d85950d9a2ebc6dd4fa59a7a20f466381271892013401d86d50dc61b6c2ca86cd25023e940438145028236ec68180d10f9a43745d7c3cb2a462eba940c7e50106031c3e690dd01ca322c68181752e8d43762c9859527b636e27d2c83d198e3e946ac8c8b01a61f949e797469f4b20f466387e5191603249409746907b20f463293d9191520f63f28dad21ba20f46ac8fa5078a01f4962821b027a0c64b2780511a7a0134411803b0b2616649e68d21034e07e40f293e71b7e16f46db83df07ba36ec6dc813327aa1f329ecc7e51b5a437441e8d591f4a0f1409e964f1a7a013401d80c92e8e05b4090850f1b7604cc9ec4fa5a58a086c09e805130d2022c0b681870082340c6458c651f4a5d1a962c5950b2e020c07380df191636e4632940d08921134962483d8c6218ec14d82931079474e06b81a51a0520f661f8d3d03f643746d6813d009a20f401d91d328e6528c3e6812f2d6e340aa51c29b027a01441e28fa11b7e087c3ab808b008601046b382a6a8e736b469e804d0076164c2ca94730f9a0f147d095ab1b7d51ce31d812f1a06061c1b092af0635474e09e8081064234f46d6813d007618c4a398dbf1f4245ac09781331a0636ec0c3875902420da426e91d2a8e71d5c6e050dd9a7a43746ac827519154f6e1ea8fb31b761d6cad550dd9b5a086c47982d121ba4f6c3d28dc0a7b7086c81393d6a1bb09c41b4816d21ba340c6728fa516194f6662487cca7ab1b8c2c985990d9a036406a8d0318ca4f348924c4983f607fc6ac8c491b7d4f3e0b681a51a0605bc67252bf99164a060b6817527e2340a8b5c04d03fe1f328a9c0e305e2331c6b88daca1bb061c6d64fa58196322a7d0c3c530d60f346e4d7251b6d35c609d96b698931a846e04c43878a61847d94c3f81ae034c6818c65187b056c6c74c018dc61b34b3082e92a9d2f2e0978102975f4a4c6db4ba98196035c6404b738c7618a4c154b6f8bbe02925a9c17518f120fe5d485ed82de05c463b459d8c6218ec0298298852318ec371917284ef328c1b58ca084e716542cc820f03e103fe13b85ed01fe0c045a940ff8b2609cc13b859d052217b441f82a92cc20a6c07f836d1a3221a45a98c2f0f86218cb78483f85362dac5b7926506020d1c5a745ed84ee0a442ce82730b2620fc2f64af78de25a9a41fd66101fe59ca2f6c29b06ae0aa45b58b6f169e0c0493242918b3a09dc07f86310c761b8c57b927f0bda2ebc41f829116e60a4c1b280ff0b2a44745a2967f2fe2061c9ea4bc98dc658ea41fc83f16e717b413b8b53868e2e8a41fc2770b3a2bdc2f68b730bba03fc36a86310c76164c31485950d9a0d5cb1287630d560fa45a9883e975f60fc4f64b7381fe1b8c3668b7305d52ea665d817b18f52dce31d86310b2a2d4e88e82928bdb167413b80ff0b26166416885ed16a630fc5e5834b03b2147c5a54b5396e61b545a980ff0d9a16745d487630c6218a435583e90de60adc31d85930b2e0c04b828863123a21249fa9473036a06ec6b9839f22d62cfa5d4c7bd173318c431486a896a717745b942918c6218ec1488b451b652206314806c8bdb2bdc2f68b52909b1544243483f8c76164c314859704d20584059839f2e9517b607f83011b060c9407f83011ae20d946a685dd05a2167413b8357047e03dc31d863115ee09cc36a86e30db6164c31485950b2e1b343de87630d5648fc1f4850b252620fc37985ed1ae60e7c0598c3504d24474bc0483f81fe35d431d863124fe18e42ca8c43182e5e041d2911d18024f540c691088bdb0f4c1048301056e5f8c434836f01ae0a9c41f88810bda218c426947296e72bdc5a9c3010c7618c407f8d7f168a0a4a5a4c2272ec1) (ReplayFast.packedGroup 6 0x2241f28dc70266057c9458ce701d2507c67287f5047e1f7c05040c38c6218e437085930b2a165c36685c707b611a41cf80c1aa364f2a02fc6310c721b842c985950b2e1b346e285c707b643cc234839f2a36139c2068ccb195a535c08a8c690fea1f7c1834013802a004c1d680c300be375c1e683a11b5e32b431c863108ce1b8c2ca85990d9a030447d88d1085a35dc6008d2505d60b4c5c2442d8b2a28e4071804511f20f9437086cd096a0574b4a911e8183375c0248d5d2a9a0824060842d1ba604cc06287d3199603a40c392b4885b050431c85930c52165c1f284a9085903066eb82090c72164c314859701820f942548143085b0e7c22180c501ba5adc66540c19aee375c36a85930b2a1b346e987630e622ff45b78bfa80bf1b842c985970d9a0f8ca8b80e5073e103402f940902da2fe202fcc8b18de017c0608c5a818b049c4f540c1819a0f8c645804518a6030462895990fce1fcc41b40c198a6024c10480cd079a03940248051205e04ec94580e9189e1f4c0988c5d226e085c62c8c5704ea069c0609467104e1faa02fcc8b18de0f8c0228c53012610b4062805f017e1f9c3f9883718a2014447c8c5d0262313a062cc8b2a2e31ac0728045018a09c4c118c590b7a318c6b88c53085a024c36a86e10dc61b6c2ca86cd18a21f64636818b12a24a423ecc51b0996502a062cc8b008a314c2168093018a1f9c3f9883718a2014494580e90202313a216c0e502f6318c6b88c508187030c06480cd0fb2322c3518c5a8187164c2cb83e7073e103421687dd0fce0c1c3ec951701ca322c3518c5b10ee030c0b686e10d9a2fe60d28887828612d243bc27104ea5a7c62c442d8b26165c1f3839f081a10b40b694090fb2322c34f8c70906f0454627442d885a023c04987d91916314a216c42d0b26165c1f3839f081a1b542ca80c10fca490405187d901ca1a7c88f81a5010a48ec30547d998d2056c6cb442d8b26165c1f3839f04e25a7c2168d4104ea357410e8d0308d718e4314844301ba4bc4159442d84e25a7c64586a3085a00e462c827518b510b623580e504e25a7c0248d2f0a7e34c4103842d2bc6350a29fc0e5223d11ae072804904ea1a8c235911f1a9911ae0fe842d2bc6357a216c3cb10ed0eb62c985971a0e0f8c645839f18aa103401c808f0192028ca0487dd0fb205b45f680c104e20eb4b4f8cf704ea1a8c67c43ad8fe621bc0248d0f079a327408a8cbb075a33ec098820b0d950eb618f8d0f079a0e8421683ad01df12f4a6440139952005429f8d0b08de18e41d0863108ce340c2c985950b32165c2a8839f0112004c0778bf88027164c2cb801508de18e41d0863108ce14fc6548d0b0aa20e7c0448c9d0aa612a46818d0f1a12311c06780490b2a16640098bff01df07c42164013826600ec1e486f1260211ac48e82052b2e01ac00980f101de221c1d488372bd5340e2c9859707ce331e2a8839e995314fc00a8639074218c42378467019e012402286d50c76164c31485990b2e331c46084a902be152404d8ccd073e01d4041808701120f9cb5c803501d2339411f826b241a5adc0b6811903121ecc07f8ca9011e0284a09959c99cb164c2ca859903aa329c6728d272b2e07c46944ce59b3636941029596999b15444604cc782ba056c6ce453f88de005429d853f19ae23040ad8ce291271b842c985970d9a224a460c6390b2618a42cb84432cb60e7a44ac4dd0b0514fe29d86e10b26165c366853f081a224eb28839e8a7f0e841e480cf08e6224c5f68159019e11cc0bf88951182225c3f986390c6211bc233977902da14ec31c85930c52165c1f2839f088614fc0a4814b199a056c41f8d0d193a137408094c9198d333631d86e306822ed2663c13119f51b4e06786310c7216542e390f3089211a423984e7112620fc3694ca990b631b2645c5930b2e0f8cba64c6581fe1b5437085950b8e13dc42d4c499baa11346e54c3d9bba30f426184c5199130f66e384cb19992f4e22784511b892ece1ef972495a32f4c5d9814b15a1005600a8ca8975f1b543708b4580a20154279454d8af21ef2139cc1b17ae14f461940b78b2a165c2a64015816e00546b98207040635646008d20816f09cc6dc80151ae604c45d78cc701d630f46328c49020602dc5a24c49802a35cc2c9859905a20b4c6908d8f04c2076261ecbaf198e03ac1398db9002a35cc09886310c5203545a2810305a20b4c6908c012a3e1aaa5a2c04b002a35cc098803b0fea477c7d982f1168a34f25d7c2731b7202dc61e87f5175e00546b981310076164c2cc8c8b1ab231246908ce501da040c16882ef2a3e07646c78d3d1b7e08fc130916b18ca49047d04c49987a1fd400a8c491ae5322e00a8d7318023484624d57d19c930f61398db9016e09cc6dc8baf002a35cc098803b0daa1b348ef804f1b6e30f41ef83e11b7636fc3b18c3f8e62029261ec03b04e636e45d780151ae604c48ef804f1b6e00242ca8597077e5c9425e95771b752ebe1e283d5079237246dd4273802a35cc098803b0dc61b3461f8ce501da09cc16882eb05d2040c60087ef0fea35645f68c8b009203348ef859306d6340c6d680e5175e5adc663834f2b36450469e4baf828604ec5d74273802a35cc1398c491a0509ce00a8d73187a454c1398d3c987b3e946908ce501da00546b981311b82)))) (q (q (ReplayFast.packedGroup 6 0x4c097805100aa13ac23a850581d645342f68b5288eb005400284a9112610340098cc918ee32e41e4847489d7004c28f8c8f199605d4ae7405f879a477a002c927002a340c00284eb03fe017c18f8d63063e34a4b308d3689d7017c002887729fa0b846d24005800a32bc009955b00be13ac4378015124e545c6e980d90a0a28e21c4c3890f99001602f8015124e545c28284eb10de004c09b85930b2e0014206839f106e23044d986cb09ca204425e8b6f2a6e067c0b694c896df21bc09b89b3245a1cb43e687f1020e0b44a9948c1924e0054a8b850509d6001420688370b26165c1cf808900be21bc0098161194e04dc01d8999018a48b465c872d27ad10de28f8012800b005449395170026147c49380152a2e141421b84eb000a230400a9517195a32ac2268c749183249c00a95170a0a017c275886f002604dc01d806b113611e446049ebac86028a4d9c03b0072313a437c31f10b5001600981370b2620dc4608473112e1fcc6028507000a32acad18ce6800b21bcae180050752177c53648c1802604dc00a95171b8a013c6748999195920de00a951700260364a9e81611b2d13ae00a89b3124d10de0098137002a249ca8b85930b2a165c6eb80d9086e171c1ed90f308920e7c25e840d118110de6e6804f0026005449395171bae036409b8505196600ec5b7405f802a249ca8b85050026164c2cb883709d6017c4f58dd718de036421b8cb3073e00ec1ed8dcd009e2dbe3e687f12b4633ba4f5c015124e13ac02f8013106e545c28285930b2e27ac6bb8c5d1946036421b803b073e0f6c6ba804f0f9a1fc4ad18cde93d7249c00a84eb0daa1b343b18013106e545c28289eb187e374c65780d914731f4c0768cea93d700542c985970dc21b349e5839f07b61b543b1804f187e371a4ccc0ed0fa513ae31d85930c5216542cc81f709d60824105820503fe353468c8d3103aa5984aac44eb83ee16542cc8d7f03fa07c46a3405f8026034401c86d50d9a1d8c41b8015124e545c28285950b32017c6bf80a51966543c1888db3020e23ec3fa97171a8d017e00a89272a2e13ac00980d10daa1b343b188370a0a26cc6ba80a51946266402f44eb8daa1b343b184eb187e32ba275c0130daa1b343b18837002a249ca8b8505136630fc2758dc69367164c2cb83db198d13ae105801301a200e42c98599009e570c3e687dd0fe2577c083933f001e0b4469384eb0141266607694d891a3087c8f3447582e211d2460c3d508e648c427f415982e2056244ac36b18b90eb60b783ac910f035c0688c5a90ef0c7c694485b809e013469f4837826e04d46bc482783ee4664694451f81b2558223ac44d08e910b66ef95651b9903fe6ae836b1aed030e1e680d3018903060fa822080bf33ac677873119bd004e21688770026005402f815f190d017e07f91f5008a017c1ed80c31916030207fc6e10d9a221a02fc05f0a3e069402286d50c6218e437086e30db61b34643815b2d2a4a449458119031232443d9846d10b603fa28fc5930b2e020c413442d802a004c41b8877085a0f9c2cb8593073e12a40a18755288e31d428f84bd034a32240c3818b18ee31e4ab58c9090ef004c63d48758eae614a41bc0131929209e1cf851f8c7218a4a75446ba1e6119a216c3e70dc2164c2cb86cd30d9075e31486310d4d017e2ca8053191a324c63f85bd14ed004e00a801300be00540eb85950892171c5e98c490dc2164c2cb86cd085a12d42a8815d073e5ae4041808710e910b62ca84490b8e2f4c62486e10c52164c2cb83e5073e18e425484430dc614dc21680fd01ba050c02285992f3600d4039805308d606940a1818b0afa574a235c6310c76164c2ca85810b0e142cbec860b08d65f320ebc0150c721b84a8b85370dc2545c36684b5104e0f8c22481430b2a171c36a81d70aae319427b90270a2d075e37095170d9a12d44138449191616542e38045106e05a403985930b32147c0eb87eb869e075228fc6e10d9a12d40728143034a014c03984490a3e4a0469487eb03160c8428583430b011fae0248ccf0fd6372c6588de501920f34062451f81ca050c0d280530a3e062c6678d7d05e2351228fc6e30d9a0bac36a80e5028606940b680730a3e42e435186a50ebe577425e8cd3196a5ad42cec1272821147e2ce805300e60acc28f8d5504ea34e228fc59312be26cc28f8998906f1b8436680450daa1b8c36d9290904f0f8c0728c8b2a2e01440a180450c721b8429b928b104e04640d24827889210b402881430a2e409c07f81a52d2a36c4224885a8fd7319c2288c6c885b062444a43ad81e6361a02fc5950892171c682844d1a0e322ca8b81648027005437085930b2a165c366801300be34142e383db073e10341d68c8b08be31546869409030232ecb9293ca875b164c2cb83db073e165487985c70c6218e437086cd08d2546c2738cbb29ae103462a83070fba57dc64e405f802a164c2cb805f07c6322c1cf840d075a319ca04816d01ca10b4664813b034910b618387dd0fe6045465543ad87c6322ca8b80450183015436a86e10dc61b6c36684b52e4a4a4202fc0150c6218e437085930b2a165c366805f07ce0e7c1d685c7018211a21d6c01500be340c1d688c080bf030c02f83ad82b6364a02fc0c31956017c0678049008a164c2cb8c67011e33341cf889300ea) (q (ReplayFast.packedGroup 6 0x29fc40a816b008a24fc2a484b2927f01e403e84f90a2e5b4ca65895306b65f9449f4b538a8e12e2528c16b1296205403c804500fa5b4c28b85530965205640a835f068520560b5894a8f6b011440a45238c9a48e20b5ca510a4605ac29d87b5014a27ec51c8a7e969305fc0bd8efc9557397c0be8e3c94a3154c0b54a39857a1bac9c292d310a221a4c1c4a1386120c044f1416b82da148c3da807900ee0104022807b00fa12cc1908a13034a145c24884b90e0248fc1ab816a94270114384983f13d71b9425c48f78d921b5c25c47b580f2011403e87b526f622fe36486d70e52145c25b47b586b601149cf86d122161b648ce835b046a1a0c03c807b00fa145c26c8299052a433435096e08a471c8429187b92339148e4fd85230f6a01e403b816d034a0114ab788bf14ba291453f82bd0aba5abc29d9118917f011437d881491033d7c9df8ef88a47011437d87752542205452e89fb008a55bc0b685830aae148c440814b02da155c03c8077034a28e44f588bf240e4ce2440d21711024e044be4523829605b403c8077034a0114ab788f710c21f1c50992171556607c291848b14a12aae0b6807900ee069451cc04124f5284e022956f008249ec4f5c5230a4a122c1fa8a12936738041218eaa924f280443b8a0a9183191c32789829137193c5a448958b1623b4414926c912728c42b28a4490ff21fc52e48878f765aea43fc55f146121de37f96dc8cc70d54331487585725e5a331c22b0cc6555241ec0530c8218d414c4837906e158c2b58a2c906f25142af894890230f6c849480d859a58ea3f6d4750da75054abe45ed8e121d3418d45e18af253120acc159086e1784007816119fd17863708159000a0e1c366887e89d7351c1788d7e82b313ac06480d5191e056427580d3019232020acc4eb0192056228fc005070e167cb8e950d05e232f2282c005070e615a275c005070e1b8436684b9086e31540af8c60886f10dc28f447580c6018440f88c72ae60c142f444379752032c0acc6a51929011e0028387155616f4b8e40158e320af4197401386f20e9a007c005070e5d2a002c013008e04bc01d800f002a00142548893081a0564645888708ea13ac282880f102210dc62d883d18cd14160098015000a12a40ac8c8b001e221c023812f112610340cf816d0bc21fc421b8101022a141407492b518a117860098047025e005400281591916003c44384eb08ea177401d85930b2a17b418f8d6310de1f341e68dcf0eb202942f185e1185113ae0ac8015000a12a427588928bdb004c0238015000a12a40ac8c8b001e224c20681990a0a11cc66e4505801e004c44a8c5a88eb004c0ac800f033211d4282869f28c9141623a8013001e543a23ac013002a001425481591916011c449840d250211d2221c4f70a2d10de92087f113d505663148631001e1aac002801502b21d6cc294159886e004c023812f0076003c00a800507ca18c42c986290b2a1ab43aa94690c1607dc10981590b8e216c22187f30d9614141e48d77267e3492282c0471a464cfc6ba4443886e004c0078015000a12a4449840d112e110c23c83c91ab60dac6ba44438026003c07f41598c7218c423380050c7218c4a8d8468808f00540098047001e3284314863106d6328c65a88750d55011e00a80051916004c254819902c9003e00a80050952224c1f280450c7218a40ac844301ce1a8c0078cb30a0a32ac023820b03fe328caea8c9e808f004c0078015000a011c651813502b2313c06880390c5212a4449863908861a8c659840d2b861f74af88c9a808f004c0ac8015000a003c62780d100720f9431484a9112618e422186a31966039c2068045244631d4028804700aa0c1c64c8cab0fba04a4a1f400f82b2004c00780d101963132007c013025e005400283e50c5212a4449863902b2110c35180e7008a003c3ee87f3020e0454168954f0bda54446688051244517b600a8005001e1f743f98505002604bc08382d12a9e12a4449803b0c5218e40ac84430d4a373c69582052b85141600a80050c5212a4449863902b2110c275c5950bd9003e3148015000a12a4449863902b2110c2ca84eb001e141463385ed88f6171a282c4eb001e004c00a800507ca12a4449840d08e60c1c28295ef18ee5c946734505800a3234a8d8c9089d7005400286290952224c31c815908861a8c206801308eb31bc2398cee801f013c009812f007618a400a80050952224c31c81590886039c20683e5008a0f3423a80c50f9a1f4c3f8800f020e028c1688c512a9e014462b9223267e317223ac629002a001425488930c72056422180e707ca0114105820503fe11d462e95d518b111d600a80050952224c2068013060e4dfc11f985f18f911ce06895a306a34ebcaf84159802a322c009851f002a322c00284a911261034009819908ea32b464d8c7502e205643f68bed113620340cf806708e61b4c2268caa82b3004c0b880150b2a05649ef8351195511d606f85990b264f3400a8c8b000a0f94009804508ea488c27585050bda32e42cc8593279a005400280df008a0f949119529191633a437186cd05d618c431c8595027e5c940458467043a083c66d8ce719de1134aa145ed81da05c48a64505802604bc00a800507ca320c63c8c8f18fa31dc1019725191a013c1e4899889d7004c084850488eb) (ReplayFast.packedGroup 6 0x376c4d6829d044a19bc1f9876d00865cfc37b87150f6a1dcc43b865510662a44550864b0f9606ec2ca8673112a281c7db8fb907de0cd432148338caa21dc11f80191bb6010c3dd94b71f7e06ec54647b5955a2a9444987972c360774414883310311bde4d686252e7e0fccb8c892d125220bc872961b120a249c37b889315591bde43b8a91069a103a312c9ad07e6189437b87b52fb625f23dac98d155a59e432c829b2aaa5ebc11789e730ba282a37bc62507e6103c4c696790cb20a6c03695550d421a9437b822f14151bde20789ad0cde0fcc00c801d008601ec37b89e705ca07b417f87970e3258d455246f7935a08a433783f305722414a01885f0e161c548ac92731549103e32a86f7081d18964d6866f07e618944c687b5119708a4a5e47b587e63782312c3550c49109621291428c4b0d4c4b08655135a00643da89890f7652dc4c2862523451ed64d6835312c21c34b8c862592524394482834d12cd104e32a87092f5e103e3dd878a849719342c581bb0496436c207935f123e20bc4e988ea881f103c20d98670c49092e32688cb11a623144768831123a092c209935e87e729e446c899f121e252c00c80451306265c4ae89b112da43a448f879d272217743da89a923260fcc4d089a52ade4e4c4dc975713691ed600c895d132e43a448e88cf003201143da85490df612cc4dc84f92195260e48789f713e6260a4fbc8d913e62dbc52e49f394de218a4e9c41104952366487801914f224bc46c895d1362266c378973091b3243c4a58a79125e193433788d913062804112885891b3243c4a5892f0c9a1bc446c93dd12cd2366378858b0e12193446c87b50e325f144fb490f8086274c384890f068a43fa487c9d3008a4c5c32c894b0c9a0064487899b140219bc37895b0921f252c326834f008a4c5c00c9555121e088c5ec89b093a7267c4d6894b0c9a1dfc48b8a191461267e37886f314b925b600c80450e1a1c5c4dc956f1349252e4fd8bfb1296274c4e4896d14f2287c3238019133e19bc02080432c0227cc1178269053656124d6c0191359274e4e986470a9d274e4e986f314964b845224a4b80820114ad6870d0e2e1c54052956f003e01f41dd8a4b17fb19cc92d4bfb93f6006402180451296515c5fd899f143e25b43788647121e0d149ee89f297f7010c022894b0ef601044be834f2f5e59e4b3d96f300d92fe61148bd893f72fe43848043249627ec327822717b200640208045133e56b442c866d13412fe64e98a7900321bcc5b789b125de06ec5e9d84912392dbe8748a6f922e430c8d64a5d94f227622dac6530b69291600c8041008a5c648bb899f0cda56b44d04a318cde27ec11491fa943319643b445b5808601142da495383c645924a5c6570cb225b249fc0450efa1e5c546492f8e12495a487c0432cf20b9414d82ff24c9221e32a888682d723948618844803305ac00c8a6e917f45940ee879680330064022877c912701143be8a94818b012c06246638e4617cc3ae416b9126011400c956f02d62914331853b260229fc45f89531432243c52e83f5091614843e3892f11c9198e02280192ade29140b587190df612cc25c84f90912124c4878663113e24a42668a31074219fc92d46638cc6218c53f4663a1ca01040b48663069a24fc4be489380320114ab7816b16de252c0b58045003255bc4494b6f82d6295648b90c311c9224e48797f3112528c60b5801f00fa0efc5188557121e5fe4449494b948a15a44a5490f921e2912518c8e502d524fe92689fa921f156c52e487f8f2e26122d1c71922190fce2ad924480330fcc00c8a18803706ec52a4019803229742a780a5127e254c53f849302d628c491f80f512fa27ec00d89290f864c04874853b2e6a274a00dc16b0cda1c348bb40198a9e192405286ed02d61c342c583f30eda006400f851907ea006c27c85a310fe102c518866d25ae464c496892b14fe19e432a88eb119e1dcc11187330c86177c2ca8a748b4701e403e854f014a006c28b849109f21924376816b0e1a2dbc399890f1212241c3ce87c32186168c59d8a7f0e022f4c53a85950e5648fc07a897d13f606ec81289d297a7468c0b54b6f8bba177c9c98a7480371bb40b58045096614ec5b78a3117a64a5c9f68917148a430c24884b70d92006c8d18a74803701e400d83b92f924b325e9c16b008a12cc29d83f50e1a29fc38084b709121244522855b0a422ea63e3892f0f312dbe02284b30a760fd4336919324d229fc52287012115153e53c8a6e8a8b0c241b643f382d619e491f80a500820114ad6854f00863bec53f88c1146219b42a28b8518721b34898887f07e5151629d8545232229722a7c079008a01f4380854f16dd2e1603c804500fa2dbe2598b53a91e12e253cc043008a1c14528c6530b71254e24980450e022d4a49fc54900f2011403e84b30ada145a45fc7bb242d05ae0b58a86902b162c68f416b82d624fc40a88bf2dd2252a45fc079008a01f445f493f902a29e45b786d702d624fc2ab96d5129524fe5288a7f0dd6011403c881500fa2dbc2488517096614ec49f8043148a29744a992591df628625b7cb6f102a05ac03c804500fa12dc28b96d312952dbe49f8a5114fe20540b58079008a01f436486e90e0a252cb6996d50a2e155c259853b12a7291452e8a3114de122cc0c493f94a2))) (q (ReplayFast.packedGroup 6 0x520cb9b92b113ae2a0c8748980912b0154028850b10ff1c942794457826e04d439b40b987e211c405c845690ef009c03a859b073e21dc27c850b014a1bb443f88938e1a52fcbad487f80aa014c2ee85df0bae29da43bc49900aa014497186c909e5207e4a6856b10ee20b440f48778ad6014443b8e4702de394a419c587151620dc4a68a5f14660fdc416881f237e24ac49488cf231a20cc43bc05500a205d4421cf47089a3d2a419ca5f129a015402980511cce391c0b785290d6e1af42458a4909de456c27c933d014920b6038806f0349207e02a8fa91cbe11347d147e387ce0e7430547d1834e1fb2175c70905d516d606587f1101e16d23e7c4dd266d1f2ea9a81a48ed31d343a0946e89d304f408d812109d251ba00fc65717fa1e5c2ca81c324e2536c00f8283227a53a234ac5f724dd12ae00484aa8beb07ec025812d07b2210a0dec3cd03790e2601c8388822705bc08943a78fd2220c05f8011074d16fe1bc83c7071916de1e7803f01b204d43e645b582f2067a2a7c4910e4a1f4227bc5bf0fc6114a273c0090dae1d74639821f25e9126e3428359257107ae00486850e560ee42ed9109232a07ac8d3928d023213da209c6fb096910464678bb70e260c14be382f50bba59d21f9c7250df6501a174c0090dbe484c8e642c3856e0c1431242c1819a034c6fb424591e64f5c38496e4837b00f49da41b98e1252e2081c237013501f672b8f8504ea3e2203dc8b5220e445a036c00901ce4454911875e808b194c2fe9432808700240288de280831384a128031077d00de00485510e120ba4a4386e523dd007e32b8673090617d4353401d807e105c1e792c2803349e48fc90ce8013002400c8043008a00dc00e82451361007601b8019003a26e400f86f10b1606e44cd83f3068601b481383610cb215f42bb895d134a126c4d4401d803e1bc400c803700f600740f681b913361f2cbf189092b4d00de01b81b90012104c0208966806f002401b804180fa0fca01bc41307e606e400c801d00f600dc4c48343204e07b41b0857d0afe21fc4ba8e8912e100de0208413126600da020c01f0012010c022864528ae230201bc01f0dd608a4209800905a2010401b80432b125a3c48e891712461044467910710da0a8414f8329056a1afc16082c3307e0bfc1b787350e6e0f6409b91df0f9e1f343fa881f2482040c0de95531bf5104e53c8019047e376c14e801f0372104c50092650612281c03d8019003a07b41f981b906861ee48138361031a4a547f5441394f2089414e801f0c9e006400e807b082256244318a9103da1ed449f44118012245c491910710da0ca41b682b505fe60fa122c65328ad06e6497800880fb1964036834f2f5d01b620987b900d901e6379979480ef39d413a8fee803f104c53f400980ee104c00489e70ed600644cb824513da011400f89e30efa1ee42f989d900da277c37886570cb21a5c33589c912c2089414e96832012104481d401f8012104c4f380790012104c4f386eb003e139cac440798c8e297203bc0090826279c0dc89d900ee61644844077882600244f3807713c606e44ec86f1003e569a03bc4130012007c00c8997048a27b43dc806d0cb2376c4b0829d208d007e122800913da00644cb8413008601142ee81b913b2007c4f187b900da19646ed8961053a60c200fc0090bba06e44ec824513da006400e807b0bbe277c0f696808013104c122801900f201dc03d807d003e0c8c00489c1156a2ac4188854f0bba06e4915882d10c6264c48b8659220e24143b48a0e8a9f0914558854f153616d444981b88a9f104c1228ab50de6218c273c91d119e569a0dcc043008a16da004c01f00f601e41918833001229e45488a13003200244dc882d131219644318917220e24143b48a0680131bcc03d807d0622153c2cd864710c6247c48e89230f3a2124467886d10ee17743058735272258a42d0873b0d7e1c440dc83d105ae139c350836f026600dc0048041006e385406b893709c900260689647000e002405093af2bbd139e431892310da010401b8e1f25e60dbc34a96471e5e013c49a84e720b921de188854f10c6247446792b310ee29d2449c07b00fa29e43054833882620cc53c8a949067007c2098aad06221bbc03d8079064600644de88331416241442e88cf08264acc55288770bba569a43bc7270032007403d81ed1a2520ce2098019137a20b450c898c905b0064021823f053a06ec6ed8fb4803f0114ab786fb0efa091400c807900ee007400f807b00fa07b418c8797077e20cc41688df245520b603d84130f721c840368f010cb2177403d8019003a07b443b882d24ba24fa43bc07b003200740f6925d10fd20ce03d8019003a07b43cb80450efa104c1228043138226c44da87b91f5e01b432c895c8f97091400c89c10bba177cb4089b48f6b08a460544138aa6482c20946f78aa61e22312c6f526f9104e3808b8487e70914543427d8c962252122c9ad0c4a09143869719053a24c44368544848b1bdc4d68625053a089433783f30e325c64496915904fa1ed412289e306a6104a122c3f3135a1bdc31282250cde0a7438c9719125a456413e87b5231608fc00c8ddb0082010c02287bb1f7e3aec81d8e191aca335412280c9011e04c48698411014657243ee47b583ba2ab43cb81e315491bde312823f0032) (q (ReplayFast.packedGroup 6 0x5d472942a7a2460a9a666c6f32f45332e2ee8cc98e1a5ff2663c407081200d265ec2c703a932ee7ab94c920d132e62bb945299671a1414a4caf85720ca23c7c4070f1d32a610484e499430e1c0024c7b98f64cb264dc07f063123f615b876f0916044447e88512749326686593112759324e0ea82e699230b3419e45c38cd6170a647c3050e261cda645c1ed0422084c3af4c898e320af4b15957b190f245c3c14c818432087c175493789020ab440fc81f0d59129e2a98937094e30ea63bc2ff05d5140e3789244894f14ec2a985510912129c2a48c27126e31dc2818c8117ba2f1c617864d0b161bc4643891d057a23fa640cbdd178e19346438917220e32045d19317249a2cfa640c6f305724302281c9370a9230842a88bdd151629d42a98c3b0c9a320463b84a70dca14ec643891d122e21245db88b514ae2fdc9578a6f256245cc5d18161167e1bcc15b83011fa2189491a93f513ce30bc0ee81b50a05321e3c18c3a990324dc6404c8387a20e32640c491181d31de49b84910e3e303a5d4c195032e068408f493799022ea463b8549094e12442448551014a14ec49b8b890de61c6486b49378e2e1df464186f1126e3fb4b834c819902124463b80a50e322ea425385510a9214ec3be8c832602245c86197192c7e260c472855b2bd22d7c9db8ade990730645ea93e922f21e62640cc77014a2ea4253849119021df46034c81892229244c18c7b177131feb4e8aa29753154c2a88549092212245d44c7b868e29ba5d4c53b181a1c5c63e8ba918f531e62f790fc98ef15242a98c770aa212242488c0d18fa14ec63c8929231a31ea63ec55b183d31ee60f91cf17b531e63868c1f0ab61e6263bc549092231dc601870d0dca15442a4853b18f65c645af8c79273e0d64a82879898f71bac49487c3252e2f4263cc54901ea2eea63bc6eb0e1a124437284890aa214ec98193ed0ac62b745e79297122e430c07a8bb92c765c645ac46ffaf4a12d22dcc50b0149140e28181b30c5e0cd42dc86ff06ad140e116850298eb0d04a3586e3059a2a9230bc61b0c2e5d8a635c0f302f6054a634c05303521282632c03b025e035c3e04c638316483262dc6c50655133627c84cc98a3409c05247e5ad321f920f7c20d03dd313604b80b4989308741078d12988f1b5c996446b87f211aca784c398ede5f7a605c5fd0d4d30161fa926897ff1c843b04bfb8bfa39925ecc21706312e168bb892921ca1f0c3c086b9217926e61a389b8935326a448d45a58c8e218c6e8803d007e1bc42d2488d806606acb2c839e848b04f40c3824488a71c6c1d286690ab20fdc245888d08a50026004969496df00249f3478f80121e3a478c00911e12c5600494e08b6300242d84ab580125492558c0092fd51e460048790955b0024a0741d180120742552c00926d50ede00483b695430024a714a9b8012597a119c00904651bf600486fc894300242504a95801240ba548c0091c2d2a360049250950f00249114a7f80125642280c0090a0129ee004911494f30024a424a7580124bea537c00925f12466004891894bb0024af34a4b80124f0a522c00926cd28d6004928c946300248f74a1f80124a3a50cc0092521284e004928a941f002491e48f9801223e2505c0092425281e00490ba9403002487049fb8012431a4fbc00923c527ce00491a693db00248c349e7801246ca4f1c0092305277e0048d4a93b3002489b49d3801244b201ac0090069022e004808a9393078c4d649c19c4a090c7e649bd8cea5b0a4dcd37112b923aebe388eb120d26d63ba91349363002436f82cd059608bc9b549ad865a26a68b4917e934b162c37a82b711f926863d28f24933f1b8436b86dd0d9e5dda4cdc00907d248223e5c1410f95092e3b5824a80f30ae403c49978ed6483a197c717065d264e01e8de8931b1c4cbdc49898ede60824c2c6f325fd24de3788936837b013c0de41eb8af607aa4c1c64728f9175631a85d4912319a4448497d8aba477221fc127087d004e1e3801282071014081404187be01024bac0cb261525c61ae908c92db15cc53d496781925d1a4b0c65316292576384902485cf1c24173494b8ade4e2a49fc6ef2dc524de3b59784926b1dbc9b044f5868e13d2499c71d2c2524be3849124924f1dacb52490f8de65602476c76f2d4523ae37794ac803b1bbc9c740118d9e52aa006c00907da087491e4007882e00343ee80a3000e004400e48df8302049c07584cb074e54e246cc7c321ca0ae4a3f86150651111632f8705073a3bec0e584b9015b00241ce84972366461c0568444912b1c5cb8d45d980aa176423288950b0a100cbe948c19ea605ec74a4895918217642b68a8b00aa207c2328557129a297c50e8677112a14f454190bf069a22dc4ff489591a629dc38a866707ea2534038806f00a21e540d2892b125212445db918d112a149429080a50d8a28d40b797b891a71cacb4e48c1a61a176243bc4910a16104a419c05500a21c94285917c903f189c31684668bb32a2c419894d1466207c2c4849923ca287443b8a71112a0294386975b125624a446787c3118213e42ec8a831126432c4eb48938cb650ea2ecc4f90e1a5d6c49588cf125a1264336805500a61bac44987370bba176453b858d0622275cb9a8e6513fe5db44c048c189322254052805500a213cc36c80f513fe) (ReplayFast.packedGroup 6 0x34453143b78e560eda280c7790a013f7e71a82431fbd382ec278e0aa04b12642b785329fff11947ff846900aa2a42804c6330c7a11b2802c7292dbd3ffe23284d71cb718e431884689c97392c72d4f558af611927a3ccd116593bfe7a38f550b7a3c4a635c09318d5237e1e688de86a303541a848418b0a21042c448f7ab5e0df447b4d0b9a162cfa719c055006a279c1be84b8882b10548558e33082e426a717d5b710224422715cc0727d230ba20dc5970b2a18e43189808882b106c71584151c5d106e20c841b21313a76a9f8190998f033c0648e2e959752740fa82c705cd076e10a81da9593331ca1a4ac1977614f45e24abd80aa56941da8e9c957330bc59f8c351f5e2e8a172cacb15722b245608bf31579076e17281da9de73bfc779816f02e63d5a7fbce5d0169356e6ad909f214d3fbe06780db1ce103060ec80c09dff3bfc7d681811cc13fb61158f1a9fd7034c06a903e9f7b3ef48054ef39de605dc7c14fe9b08a3e6a7ecc8112b6e119a7eac02f03e13efe06580d11bf13ef61788f489f6f2d9c5af853d16a93eae16e83569bbf377c7d54fa983c625427d2c3fd26653e8e09381311e5d3e8636686e30dc2286241fc83f30653e2625484409f0b3e140b34f87825204d47974f8582ca02cc1ab4f8185e241527bec1fd1ffd3d9e180958e9ecb39ac7b3817b1e2d378650e8a830a7a297a460c8c11f0135d603a80710a2d352e6f08d4b1caa05d47794d4b82e205bc7244cbd8bf6022a1ffc3ff01350b96172913e992327b46a58e9a86770cec6488d7485cb32f417249e38dc61b844f14f63845a277a7a8ca8d227d399e3d2888084bb0624906424f84ba093a72dce5b1cce3ed4102901c9e970224a2a4f459f3e33ec6af8c9c9a83546c6a0449f841e349a12fc493093e4a6cbe5425184a2097c3214df58c5218ec1354ddd9bba37d279ec6f3173d0f061ef83c08e770f941cf47398e721acc39d4f1d80ee406278dc6830525204e13188129e2318b4b4d4f07902212e274dc03513ce0e1272fc16504b6059a4ccc12f1331394e897942b1ca537d66fa8e5f1d35396e7338e5a9bf700ec01e80391bf52b6e23283df15b53c069e99847166d3bf618480a49de3414479e82f120093bb67a28f510b3e3c1a76ccacf1db22b7a772d66b1b1e4c524f5c6d113d53b6629e8ae693c703f44f14eabab4604547764ea381ae453271dc1791c753a760d880349c5b124425c4adb8d022b6623483bf88ca10041df4ad7809638b256ac45120ad2b0e56d8ad715b22b0c7f18ad49d1f05bc0bb8f7a9c2703b48a64865815e022a2a1c7f910ca150a6ddc3d30b3e384c6dd4e67841208041038e4b1f8937760978ddc9cbf04ac7514e5b9c9638f20d6c1ad03b2394e2cc86e69c9707dca7c81fa9c7b080c1058fbc9c5b013c0268f109c3f014c107808a9c2f39c47b5817b1e41385678d84171e39384e96487dc9c1f57349ef8e0e9c232a3407e4e03807654ea700d42f12e937de047959e9baf03646eb4df5826204bc0938ef49bdf0f3c1c64d6585c602d2440c8811ac937a67be805f1ef1379637897e68fb305f43ec4de39bc6379406a80cf1bdd379670880c91cb5378e06880d9019637d26f0cf651cc205ec77f4ddf9d1e05d47a64ddd826a04a474e4ddb8dca45840ea82ea9baf032c74741bd820e06f43fa4dd387ce0df440885f10779374610f93209b970514a4d4dc980e20c826e2c67f2d39370611b82929b7f01541ed808a99431c249f58ca128dd36be0298dae9b77090c0534db9879a03126dbd2db077636ce1c184b89b630f640624daf951a00d40d493e2888f167c1218b3680bf013c02f411d888e04722dbc7f10b6d10f632b843c9a1334245d14dadabf6145a6cec903278a04526cdc3df09c20e3e09f851686f30f3c1bc838e9b2f1e943de4d938c5218e42204a738b7a29ca6c7c2572cd5361e027804d1f0d35e60c3912b048907ee6bc8d87041207ec7fb4d879af23f840ff901c9af307f410582071fd135dea2485be9aeb4d2401a4d738e5613ca186c30d05ee04b439b4d659dd63d7c0ba8e4e910322040b8816f1c852d265558b4902de05cc72348df88a2237a555cd6516922aaa6b2ce4b1dca06047b144c38986112c5f240a1b00602826afc1310fa535763d5818b0f59356e853844f08963a326accdf9089a38b26aace39089a3b5a003c3cf000d352e1c980348503078c2b383a50501351624592a714ad0e56113864f072a0ca26a1c14b116a441c99390c88b631ee42d8401582960052255c14101ca12aa174c6e305d12fce3278bf28c47124428484b6850302ec33891f305022154311977a89631b4437284b09a8318e431884669a7f0f6409b84e49a7b16b490f95a09a7303841f195f8851306a4144805307ce16b48a0825913da56da697c76b2ea5225615c86f311292d260b88b489a4f06c40f84d2582222c8a66ed29319ba0efa685cd0b1659348e5ac855b16bd34866828ae9181e15746104d1f9a3e348469182d31db2106476e4d23a0ce106482f4d219faa10647ec4d1f9c0638741698e1290a70af438c88532671343e0298213011506b60d681d89a17156c5914d099722156c5c44d059a0a5c7c56f4d058ac65d52681c59f166d33be39297e099d70774672c71905e92e9e9178ba699bb00c401982ce99a3157c58f4ccf9de2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f2c8398e231a05110632b8f7b088103f624e82cd01f94b4e01a8a353025488622793de8007012c0014b87801e135226bc4df09ad17e61808b868a2317e4b26450f8a22143c0454cbd8e3248848d545f98bf232f2966c0a5174603d45b852c987aa1392962d56f0b8e153a961c35d06852e2e1848b8a970f0c245c34c9b8102326a95fd65909654aee2fe96c6a03b160480e52a9856e0c049024255808a0954ae24b158aea100c9ff8677254e1b8458a8642a32f1c3418882b9296a51021e1c3c10785323e3778c8e8edb1db43378225232d302e3298c0aa54f015467652a1a35e1a9a94ad71922ae2062948c58d0cd630e2947c58d056e078c1809494a51b1bac3798b8aa42b1bacb9743c3a42a0f0a945c66b26a930c614e8225048d0cb69018c310659311647a93b3274e2c625d6c6eb175a1bcc622528181ea2c6271dc58d1c7549f623283e1210149ce38492728bf719f41d785f92d55079e39185fb03ce569293dc6d7096d49de0f485fb2c9949ce7038760898304f4a3841cb8dd61302056cefb25ce072c056526f8e1a5c62260c2bd09825f92888d1072d665dc2056c6650159130688897e3098221444c6526daf524932928c6ef2961104615b84108cbb197492852058e3e078c902832ca4d7122425a525d8cfa593292dc6d90ec12f26b3e8528956b1f1c49093a6907b2f241ac9811107a2ad28b1c3f722c6295a291c6f30a45492e5e4880d06b2492cb86525786023352925c1f3249549461ce870529e9492e2048407107a00d291fd07f1e7213148434389874a0e226eac05b1ba948f637580a4a4770af49548ce4a4731f0c915523183ba5eda915c8630efe193c59b5191872e4642697c6f31a5d488e37986f117351ce617a81dd2d02177439c521f98662d9c909c3091f21483e11a9798a4130c0415b9654a3eb4c0461751f38cf20aa4b1b51ef90c630ba8f6d16f0936014c84951eb90c62efa8f1c8f30321211e37086d5108d06c60d88c8aa3bb08e416581b2a36b1b948da48478dc6211a7c4d4ed0cae3e228e9d62b0602510205bc631016e11b2840c62d0c6a1a9a80ecba7210118f6319863d08d13f1636c875e9ebb27cc74d4e3da4fa5f4a0fdce3d03f63f14100901c9b67601c8798db29def3d740be8ef6a39b3be47af424f849e1a7414282b2a37f1c24bbb41fb841207ea6c9c005070e364a8daca7522e5026e11d809a85fb0bf48da4ffd811202147fe4601842e074a2ffc6010bfe022a8d9c1ab2cb9466604880931bf140aea358339047603f401a4ffd93b240aa1dfc3bf233250a27bdc62d0c6a1aaa1dfc67708d250a42f983be87ff08dc1ff4e859d0a3dec0bd8f3e9be7034c0668df295cb40b474082751ff9298e5728f7a8ea305e453147458ea21d143734ef982fa3be26c7cd8f04ae00acab34f638eee100c7b1910ca353037c1288c4ca34f3a1479f81751f394656adb9194a3330f8423250afaa06303c574856717ed429632396ec83b7095c0ed4f53a15e3d4c26390a4a32b204467647498e921cf437351918c5e53d262ec64f18b9463e3178292a30f1bb439a5183a952545435550bf8caa42fa8bec493096945a615c9700a2b71bec97151538cce45063279400872b43943e183949c0f0c5c703513dad520b9a89bd11d03560a3c11e51358d9e1b5c3ae512f96de1d72241c4850906022a892c68d224908b61168034a25b124c4208532a25708248ef51278926104a3f2c0f30fc9449634c912381c2313288cc6f129a9445e32c822f18eb1de463a511581ee2f127acc68d1eb1443632c91a8a21754b49d650ff8c5a18d435650f9800a0e1c6958d492d6a542cab94fff8e521c243408ffea1c319dc8f550d781ee2eea708ce111921433607b8bc6a1930bbcbc9911ca18f30bc07a8bbea17b5c2c5dd50b98ce642e285dc2d304862be285cccb124d52f86a908be0a1571c3415c97c321952b065608bb09eff19d4b1b4f5b828a47b2749cf4f1d263dfa7acc6990c853c567a48f590b7a3c52773c6572f3613da6eac6792eea1aa26e6cee71c9a05d47ad4d0d87da0fa43554ced8cee11b2658c3ed07d21aba636c00507a60f1c6e64473800a31b46868cb119da375420b84729afb236443491009ac335841b58d7ca14f0154232509f859a0cdc552509b8cea5bfa84cc3f51785424e15582ad0115423615782b10115415e38c9102a0a346b48d18b629f6b17f493b4e59905e586a71dc76d0e2a4aec8fb4e15a20e5e7a703c3150115244e8c78781122e22d4861891298bb191c59b4c5998ba314c6278c570fa23162547d86f151d259e183941312cd2b262a48ac8999f050c9064b498d0608d424f829885c7142428682e2850b0a141458642942705fc72c411980a204645094aab9c2a381a481cb491556333c0bb8e3a900345041a782ee874f240c1d3880083f7081410581fb05de3ed2089c0f30225411e24c90f893631b8c4d8400781aa001a531c12f14c52ab62a88aac95974cc4565425d827609726e4c0731b9140ee3b796c89cb7038ca5d49378cf224da089c1290225060e2b081829a83350472d4e3d840e38f243dc65510f534f610c8d3c94ff07e4a1c4a318cee5efa4b8c57712e1000e09680028beb00f42fa406d87d201b232fc65f14fd13de3728a30871319a427b40d181a20e2243ac6f310e940be379945094c7) (q (ReplayFast.packedGroup 6 0x11c3528da902c2147c371804701ce002436a86310c721b8436d86cd0a0a154429c4047808e057428f86d50db609747d040478aa6011c004851f151e075c6cb8d8a966b002400283870dc6164c1738cf130aa2f846b64a8f8d4236a22fcc0090dc64f8c275cf5b0a09011e2a9851f008e0346b30816114321b8c1758009000a0e1c62181d709d6365c3de823f2dee002c6468c590a0a546c0688a8f027e13743e7811f0afe03a46f185f91abe34b2547c00b000a00fc0ac8ddd083737b420d40d1800a0e1c67d8cdf2a5604d40684a1980126194282404782c2147c10d804703ae570428249dd98aa314c62784371331011e18f966100126194350933d008d211e004831a8fdb039c1f48a868a734d4450c84dd08cd147e2a9850500121b5437086e30db61b3428f815d0a71147e28280090a3e1fb472b884700da37d405489e280db1b8c2c9859900da0762423c5050c5218c43f686ab1a1a211c28f863b04ce06f497c9563001205142a68516908f2e643f6c51f0a0a00242c9859507da56acab145399cae286228fc0090a0a1b5437086e30db61b3472b8161143113ae004863b0dc6365cbdd441b99d23162005c04d001634c468a8c9f0fda336a0fdc21b00121b5437086e30db61b349eb8a1883f3111c62b406d9a9a44fa023c0051bb231c40fc80068013003c282800900aa014c02881fb0dc6164c2ca806d0eb21d540af913f1c6e55244ee89e1008e13ac59a406d883636a2004c00f03f6002436a86cd108e050c28f86a500d9147e28f81fb0a721664371913f0b260574aaf81d9108e2a3c3aa81bc951f14e46d448478a3e5e34004451f8a722a3c2824009801e14e40fd850502861b5431886e30d9a05746308d01227e3004aa4920d0012147c42387b31b42142c6844d0183f6144c47c4c6183f6057454785990c7618a413585930dc644fc0ec85b6951f1d646d445b78dc644fcaaf8d93000a0e1c6a88ca71a3a3184c2a90bb1ad9147e36a86db0a3d14e620d800e8a3f06247d0441b82be07ee0fd85390b6e141420d87550a3e2a3a678c0051a3a167c6d2451f80a60144371859318020bacaa489dd0a3e3692646cc8d041607fc6984c8d9afe07f46a34a8f8a72106c352850508361d5400283871f6616dc29c81fb2ade144c28a85950b2e601c6468c012a92424c67f8ca7104e10dc09a8e0290df00141c385930b2a542c54745b78a72164c2cc81fb0dc616dc9f193cd02c516de29c8505028a4ab229cc505083607ec3ac9562883736a40fdc00f0daa1b34437841b03f61a8c352875e83f716dc3dc863903f6141420d850b0b6e1d5429c87eb0102154405b93508fd700141c386d50dc21b6c2c985990d9a1fac72945398b6e141420d86390dc207ec29c81610eaa142c4378005070e18ec2c9862904d23c046b080b7174d07ee2db85050eaa142c43787b902c216542cb98070a9216146468c6d0c6218ec2c981fb10020a4c68092af19e13406318863b0b262004149859903b20d2c678c3631a0107ee0b68cf9000a00fc1c3863b0dc6164c31482eb03f609a478081350b5116de4379464883721bc36a86cd0b6e1d7c3dc85050a1618e4370816119e214e420d8ba708e533c62a48d410b0131be002838701da26647a24135825e04d465145b790de14143aa85b70c6218a460086ac8b6f21bc28287550b2a165c2859807191a00146888dd91a5632d46788d83040616dcabe4c578c7618a41348005070e164c98b486f8a0a1d6c22387590b2a165c18f850b1a52601c4378c6d02b2315a633c6f52489315e6888cb5133233c20dec1bd1aa1111e00283870daa1b8436d85930d9a085c1708e52837b00142c98c611a3a111c6d240a7800a00fc4378d370f9a49040de80a701a233620decc57189e319c0de8c6e99f310dc67c80d318a9371e2c1835d0b0133a600295512a8a33a26a6c005070e18a42cc821726c534de6e3800483f334ac0fc8d48932734ac4c98d489a3334744c98d369a2f353468b82011a313236027804919194cfe2c985992a3e0d3c1a4533daab655726a6cd171a9932fe026804b197d4cce12b94baa64f029453885df14ed4c5ea858d67166d395e31886291cad4c3e3188629261e1aa298ac07500e6581a987d8630d594c2e33a92f49b37124c987917c88cf04fc6cd95c708cd4c0e87f97d2a5ff1a2cc0a46958c5e06bc34a4e5789ba395a976c9e70969411e2c390470b112b1e1808309158d3bd632994f49caf34341c74e3f8cee190c22e86ac9b9b373471f8e5702f63bd271fc17102de38fa1d4c3c907524bb423b52fb80560084014823115493e068038f811e854be62199508a5eb1abca2c86ac9b8f0f1c1e88dc6a5e71ab435786730c152e1e3808b872a014bc610c90fd03b14b9ead683f921e6438293dc6c924f54afe00792bea5c71c349e88736a5c307fc02f522987e617cc39284912ade142cb914ed5807600fc76a521986b208d490c43bd8d5e1ab41f086730779451e4c4885ea0cf0e7438284b6a0331b4424897b1228d404680890668d2b1a540f64fb98c5e48a27d8c677284e1ab2782ceb720320b4c7dc4e9f9d3e0b4c78282f11f613a7e74f82f11d5d114622893de8d2b1a540fa4f7d84163df2842c1af2d9940467a782f1202110a62149664a0e72d5c5af855f16d13f2e2ff91609c471b942794d03a10a) (ReplayFast.packedGroup 6 0x13a232fc0050ed1190e002981084b3001412c463b800a26d231cc0052dc918c600297a68c5300145524619800a45ea30bc0052e1917e600291328b6f00148984599800a582a2cbc0052209025e002809685bf001416f4595800a53a22c9c00527291536002946e885700142154539800a51da28fc005286d10d600284348a0b001448544f7800a27ea26ac00509a913ae002913889cf0014321447d800a1b9a23cc6b70f0911ce38481cd14a111ae49a8784888f0f5c0ff84e4886f18bc31b86a6885b0e5c0ea40a78d8a029a214cc89304d109639a8ca90e6d106e32986aa879f00145ca895d17810e9eb34891e86931bcc3788b7a863f1c44184811125ba0bea03dc07b190d07266d781c8861b001416294ef18450b9677b817302ee3ba20ecd1a703b247347478eea85230a441728a131ebd0b960b981791c9d0a465318f9c85071b4492d4007879e001a13bd2f103a509a61808b8a84bb19bc94a424d9c7a11920fdcecf2329003e2a8800e83f30a0c34a41f58ef22c520ecc1731df1075e32c89b08133026421441bd8cfe49da0acc24d236504d6389830c823319e495c41078c5a109207fc0d31b75035638f88fc81a311f423540b78c32185a053c71b2c8101b636784e68027152c32f400f859213da005c6d9157900262ac8d44800f105c06a95f5248611e2002c00f0aa6001400586e10daa001c0048075288e444c0098047905a15f43de40138dc2001436a800b000e002403a944722264c54037805500a618c431485510026121c2bd86a927e23004437401380260012005c553000a002c004807100de01d400385170aa2011c036854d090d01b6002800b00ea002400380710a2e154402393150c6218a4355806d0f4a593c0688d8a80db0024002800700e201d42a885170f7a011e25e8009262a0154636805102b201bc03a8013090e11246888cd3192a373c65a8175074d004e004931503ad001e00380048017002402a80510daa1b848898d75187a2922003c009262a015402885930b2a2ebc52493270859001600580050026011c0af806d1802001c6d4406d8012155447c40479432002e005863b0c52004c135806d001618ec314801304d6001437185930b320d249f180470d3e517c2db404780161b8c31d8629002609ac2cc859306924f8c004930f0a3d004e0ae80048017057c002c047000a004c50c8da9014e3004003c6a51b262cd2002c013143200141c386e30b26598405382eb000e1e1ca8596b51735001e00996610dc6029c175800b008e28640048005070e16542cc8357052223ec64680b70d4a310c282800704ba3152003cc8d001210dc09a80071766041c77e8ca2800f10dc002803f197e27748ef80070fea3aac65640b7800a00fc6888deb1a9243e421b813507a644848b540a78026011c0fd400b802659840238005047e029c50c800b0d4a5bdc6888deb2d6a10dc09a83d31325002e00980472cc2029c50c823f0012001401f838718860aa4b7b882718b2002c12e8437026a106a053c01300120d3c27540478026011c36a86310c721b8c2c986290b2a166436693cd01be05849f19371014e02dcaa480ff0d4a10cc3d5878b0a0a0fa49a88ced1fee2ecc286883f0322424c17240ff8026164c2cc93cd02c228640048005070e310c05b95490dc64f8c2c98cff1a3a329c6718cf11ada10dc10189db133102de00981610b2616649e685f8814f1b8c00985930b324f340b08a1927c6002431d8595047e2dcc4f18505176631b445e8f5b014e335c64e8cf519f61f4467b40a7aa9210dc09a8d18802718ec31480ff0026029c135806d80da06f2053c0132ac6004c07f86310c52029c0368217015202bc4f185051a1a010a053c63b0c52004c133863101fe1aac21980e10dc64f8c02380090c721654a9992f919da3fdc282850d176620fc6538dad1989004e0fa80b7014e058467c86290c6203fc35580090b26166440087eb03b2358c044808105a214142a88f4b090e12f422481f918da216c0098135023107e636a86db063d004e002803f18da216c3e08e030662004c65541f583f21e1c00487bd016e029c0b08cf9008e03fc00283870daa1b8c36d85930b2a166478082eb1a2e04d41ab937b03ea141413b831f020f001401f8c6d10b61f343f8941f2a52041a05bc0a702c233e437086290c6203fc3558009000a0e1c36a863b0db6164c366823f069e09a472982ef2a3a392c04485050aa23d2c24384bd089202dc18fcbb31f4102de636885b13ba02dc08cccd718de327205bc005007e04d436587c10fba0cc4aa9801319cd029e0b08cf90c5218c407f804703f21e1c3558009000a0e1c36a86390c76164c2cb844704d23c043de973b108e0b441a38473063e4f5c6b18089010214e408c8ffd016e3d2c243933d081a029a29cc31f0c763c6c1b0447382c21b5436d8fa081ff00242c9859501fe086430583ed0a0903fe07f95630dc64f8c004952e81ff00240fc869f0b2a011c00283870c761b8c31486cd0f0e058499f82690a0a11cc1f6945d2c0e0bac1098f4b01fe611cbda8cd902e600243de835721362b1a07fcd17000a316412e8135000e03fa12ec0051a0e327467d8131000d07e66d4825d02c207e4a32425d84ba002437198632c62320410c81610a3f18ec31482692d6a359c57e425d8c6218a435640478a3e))) (q (ReplayFast.packedGroup 6 0x11bc0648f8d02a63c840ad8f6b1c3202447f5841901461f743f98842819303247b541df81b2573a064cac3089e384c75d40bf9ce23dac0648f8d1d7604bc05f8f2118aa16d4822818d207102fe75d80ed01923e3404980cb02da31643f38807017e05440ef8bcb0ff9077e4ba82290ce203240768f8d025e00ec04980cb0092044c15e8f6710461fd40ef91672a3220d20efc4bd0892077c0f091df002e0f141d18377077640f2630c13d2bb5316e3f387f32b4531663f98c55819231547c6497581923e344ba87e70fe6315262bce710892117c9ef8fef207d3156ad18eba98a702443ec4c4d826e2e661ec85a8819340c475d8b99208a03247384b99831640e2444c1531e4203ac75d41539ed604ec81c81871ae2522c81f8e7101ba386444487dd02a5222675d8d692072061c2d38245203e04c49444153911226f482140c99ed6024c076816d0346056c0af8e19208603247c5851b207e054c40388090fe61fa43ef94451c1e0c1c8208449081a4d4256ac3eb1a1d2b0e0658e7093b71c2426b49bd82be40c2421c1151d75188e22f92da89d73c8426289dc898700cca0c444f9ed605c4738444b8cfe194caba437f8cb20012136cfef244109ae10f89d2828f11fc93e410785620aa432c97db155a310c117834b21aa4ac4a358a6f18ea1b445648147137a0da42758107096e333c9a8914b02c602a401a8ee5070209b43d285830d4e188c286826a84db1b64154946b25960da4626902712062b1c561825184a239ec82f844d20b509461288e77089639e2128c44f15a9041e32c90d50562051c4de84eb05520da41a5946b229e310c56492b10db208bc63a97db155a08fc12880992cca0dfc84684872b6e09b40b18169011a04ec2d895a127e2333c0838d131b2e171c80c8efd1086276c7958f2909863c9a4edc9db15ba05f40c08e4c93b7276c83148439e5a39ec70e8ebf198e02821c8c8431c8d051e621834b28d62b2486a82af0cb208bc63a92b10ef25b5c6298251211a23c40a384a91cbd09461a5946b18860e441cd803501524ff20a3c6d90342058c04c82510d1e2e6418d8147022e06345d38efd20d1314eb6b90d5069651ac8a78c4315924ac43688659045e31d453797db096e314c0d0813f0a1a16040c84c53a11a4ab43118513023e16045d387bd202a3d5c1789068955b0d2ca358aac989f021c9064c4da04e0c6a621c2cd25612ab6117834b01662ab49fd4c3d92aa293c4488a6698030da44de82928b831c742e0468b8d1609425f0c0df26652ece2859804975f2d04a7d876297331b44409875c835344740d491552d55170633581e30b812e5673482f11c911cbe17b872f099d2e2e2ea95e496e715348a54b35855208ac3ba85990f72409c33a86ad08ba3c6c0f8803300564214059840a96373f1c2514a5183962942189c45706260dba58cd3112ff91d462278750848f193c9779605048d2c56028924695b34ad4b544abd8a9a048a552c56716ad212eb0d884b0c491be614e91bd2d19103e1b490d486ab0d5420745f1a536152c82344d9a20e052c62d8d4288f30ad423e8779056e0af45b8438b8df21c942f892df09b21d7207bc0f70af615c42be855718420e2c61d80a50aa621da1c5c2bd17ee0fdc05284910b720e2c37d8ba30de60c0423c9339249a32bc0a7861528fe247c48e8917111621245db88b505ae104cab793cb0a760e1c5ee85211aa6108c35e847101420bda23cc6f310ba481c424892327ea06d40228413185e14ec980438b97ee12441fb8709265a4f2c29d8bdd0c9a0e2c43092070f8e248c23c852087171c2424893cb26960af45458725249a0ca4bcf8b3f04462da41a781d105525d6433c8811015e34e41c584f3022e2dba41cc771107108062f78d1329ee0dea07bc57d01ed06fe58d8b1903962c0a0d3c4990f1e46020bbd0ab09f20ae4377926b2809043e38c86f3056e0c04547817725de218c3bf860d22ee32f44958931021e21245db886d27ea0b5c8b291010402069c0df94152bbd05de38c891d122e248c5db90c310da4e94472817722012a3e18086f32b0a0db430694c310d1264e09180f91325298e38c972694a308a48af910710ce21744678bb7057a151437597e52b4e04d4150829f270d28d639286fb092211f250cd72b1319284e245855d1a8527ee912903890cb1bcc9de90e884d7423432c822f0696587c135821910c9278e0a590d8845b08c411649dd825a03aca0d49db898e131482d49b59f720a4a234c67708d1001e0478006936319dc56c4009874a00224ccc7092c450a1614286ac9327532489f495d8cb213aa173d66d2cba593c17349358b161bd406a490b86120adc16b888d021e55da47ec563305920fe329883e91f70c044c248bd83ae4ac2446c713274521be3928a351371216e9408b02908f1244b6c483f8446139a2cad20f0b29209e0a5911a800b001497d4689800a1a22409c00525fd20060028e3e89af001426b44c1800a13023f5c00523511f460028f62849f00141274745800a1d123e6c005237d1d26002874884a30014128478b800a448a3b4c0051eb11b9e002910c8dc70014a7746e1800a449236dc005213d0a1600282848947001425146d5800a51c2367c00510250476002811c8d9b00146bc4289800a0a22122c00504891a56002888c8cff001462644e9800a) (q (ReplayFast.packedGroup 6 0x2db43da8c4086e72bd43da8b42837f0dcc20c82bd0afe409c4a68019137a0c24a5281bf0b660db457a886921ca5e7a1b9c4190afe0064b74835f0e1606540cc8373061226f21b9c2bd06e621ac5db82f70212065a20cc94d083226f45d88309003216ca4b2c199032916ce1b691b9219d10664a68bc480331bdc00c8b3d0032259437b894d05360a745e2857f2b161c2c81382bd249a21745db80a506120bd40ee828f16cd00662bf90270032106400c829d0afe25944a69027053615fcac586c928621a040528bc106121bacada891d119e569c95985dd16a22efc14a805b0b6608dc89b40198afe2594af686f7129a409c0df8019161506fe0df8bce80330af42bf89652b161c2caf6829b137a0c2400c86eb03965f8c57788512f0e0a3a4b2c6f7129a15fc813835f157e2b1455d81bf12ca072c4de49658e3e05b45878aeb12ca25a418486eb219e0a8414f8ac295772b1455f835f129a15fc813844915762c3c5838aeb16061c4c18486eb219e1ca448e8bb7119e5b44ad384f90bba124458284f103c6541a55dcac5157e0d7c2bf902715762f3c593801915dd2aee5628abf06be25342bf90270e522864b0b9279166e481cb908923188a14ec2b68abb0a7a2c4a50cc2bd15e61bacbf297e309f221442488a18958b2afc1af894d0afe193c14e8b51249a481c491958918a12b0e48e8923119e21b4b6895a706262e641b74abf86be1bdc55f829d16cd2afe37b8b3c95772c24597921316611bde3db857f23b61b2432a86f6956b038405a4a8d963224124eec0d707b25afa4dec57f18a125d63848a8d08f92536a6786d70db21b242bf868106ba5eb4b7f894d067a057c37f9447289525361ae857f03291f467a5960c800b19643bb80050fa11d26a1587489113050418c4879aca64ea2421c5512ddd0f061e0944f0eb920b63298fb48ffb606c29e8ab48f97217c49693e08f23038c24086770102020c97a83b9103d1e267ca8f7302e641a2363d4c110f20e7a2dac6ef260913ae2a991e110160d9485f88870e0254041a985b509ba19543c484bd09d5040e04b810289d7549c56384ea8b6b202c8f08365217e221ca80835309ba16d43e588808b6b221ca8084dd097a3bf427544f781ba0692275cebd1e4a36747b78f2502f639d2227cf3502de3e62211d319278e0ffe394854c87472dcc271933682ef1c340bb4107b07a1dfa04ec09d241602742a98701020e5d245744107813a1c042a980a5020e2b34386854106a605dc562409d820e2b3404e8ae907fe2afc57383a317f10ffe04e8ae915ce041c56683ff13062b821ffcae707fe2b3c3268679013a2ba40838acd084602942fe8045089e2b8cb268c89199a14ec76c8ac5290631a42858840889f199c38a858d020e2b34c2191411a5e2aeca498ac48847041c07a8acc884315248be43ff813a2ba44a6855107fe2b843828efb22c20e7430197d5043217745698ae313522b74967850d09064de47e543ff813a2b9c0838acd0de25e8c574409d95ce041c566894d07fe2b1404e8ae103a216c455d8419814a1bacb53409d87fe2b14384859b083202742a484930dfe12e4adb9434813b10645678ae707fe2b1476c8adf07ea1bc43238675020e2b3480b891f123a245c491879d1116233c883886d24f22afc9268abb0cb20d3cac1962f013a1ee421080a508de5af220cc3ff158a1c245738107159a15448f2841915ba21dc99180a509f25f9220cc58b020e2b343b8871f057a1bc456f848b0d8e481c93c8abf2dfa5a4455d43ff95ce0e8c20c8ae10ca60ffa20ccae7020e2b341d183010de60af4a3f92d511b2499448e88691092440416b80d71c250ffe4a687050b6251fc052964b12390e8e4a6864d0c9e191c5678abb15c21544222425b81560ffa0a9c705006a0e5c77a41078ef2253412d8107068e0b14b1092af21f629bc23e8abb046a0bfcbf48abf15ce4c1c390923d2e5d041e08391e115cd041e562815315be25343bd83a3069608bc55692b1159e3b6415a8107222e587cbac8ad3036a02741fa864d0de61e144c8891f123a2b74445884908460b541c383052ade02921d1cac50de6096c55d841915c24bbc48e83a3036a0114329964b014910660dd83a38de64fd442496c484b71b4438486fb0e0a1c049588ac5014a2b845738abb2b6a247442482c282a725342a491e509261e444fb9735159e2b9c1a5864d0a6e100c3168ad315ce2b14379894d02a62afc27b8ae90cda56c20a9cac506022b9c379972f157504a637d85130dfe12cc89a88d118e5032671c815300a2352c0a98e611d06325c064812882a73a0c0a98e7d00aa3a340288e4900de056c0af8e391bf23a5472a812718a63a5c88f818b1d0d032603780731f7e035c6eb80a304b6109c0649783129904a60288e49025200ec0a98e7d00aa3a340298e6900a23924038807306320c84168843f0b3a1fd426392e11d221d6c74c43778b36093e6bb810082a7014c0288b94825b062c41640c98d22093a05fc6772a11028e0648f8d02a6385c7b580c91f1a054c79080a3208204b44448ebb02021fbc4018bed0746131c81e84bd06ee411405f8c570b0614646358e7087473aec0648f8d014641040a989dd1e410dde75d80a3208203247c6815309d5028e0519043019226f47c640a381923e340a180bf0146522c81f40a3a062) (ReplayFast.packedGroup 6 0x2672193ca71057a191c43186f12c2e4b5448e8917134e26ac19389b68a43094412680b5004628fc290867923e60d64605899514222bdc54f45218046116402a8bfd13851166064805500a6402c226900c84a302d4545824d0046094465c894b00e601d433d930b08b228ac2928a3a88b301c402a8d5b0aee483422c425180e6008c03a867b261609340388251120248345198459813a05d602a8fa7019201446ef8175089a3d22128c023049a11641288a3b145a1bac2908525928a01c40288073061204441908f2e8a430d74bf389f484a3008c126825123b214841ae89ca8a43177433d8571187a2a8a22cc0c900e201540398a4f14560c84290425180e601d433d930b0cea1dd43b580c900de01540298021004e01442058251149e28ac5e78a41149a1bac1f8864d0a7a2cec48f89172d1222d411185251026139c78a865902f60acc1af894684a3287401080270816297c33a867b0eea496492291f114762a8c35a86f1117619a4493883f1525093605a802300aa429c33b930d2fa6207c2018279049a09442bc896284a34c34038806f00a201cc03a8ab3145229ac92c8c6314b215ec6a58958849b008c05a827900aa5f4c201824d261a17f41288a2914d62a7c41986f1248a2962128c055004609342fe82792fa6100c33b881f214e15e4bfa82511126251c4a48503129d09460388c630ef61ec205ac02304a21164bf68a83261a015412685dd2fa6100cbf68677103e1e4c46a93ab0e1a1bac4958929119e1f0c39984f9135228546f093ed26ba2f3c4b780b525625dba4d4c9290f86433a46aca67144a45e48fb87990e1631fa2ecc0232fd9116612880230192014c0288a3308b2235422685d891ab015402980511f7917667a682f12019166e55785718612116602a80c91b921162290c30908b34184226905c84a3008c02a8251063b356c46a42518f2626f402a8bfd004601c4037807300ea094412697d30bfa100cbf68833063a116449487c3150637848bc930114c111668fb87990e2e293218eca271446273c51042518046094413cd7ed150509463c9827913c1008e128855700461dec2cd87bd063a09e422c8a091516278402a97d31eaa0fbc52f8571304a14822b8c6bd09161e648bc8bce88b309e498689e084f3479402a8bfd0aae20cc2a484930bb24ffc13c431d80aa2ff43bd85570a7627c42ec85750ae2479413cd43507de18b43b58a8b14ee28745248a330b1a199c8fb864d13520e944d6892d12520c742ee888f1ef6116413c89af24960aa44ff977d130127c66f089bd906626f24f0c8330b01166e128859b00e201bc2bb81a500aa25b43d280510f72372444089f09397029452481cb13fd166e3dc80a504a2008c4e589e10afa1e946e4805300a21bac77883091576435455f859b13465cbc4b94abf8cf6014cb2b8b49051d2aee375805300a20c24778859b13ea28b4bf38a2a93c31e946e489e113e325544a2805300a20c242cd8ef093c301c403781a500a222024e5c02304a2155c2bc930d12c729244a1c0a5143a496452f47bb92aa250c92c89488ee701cc038832100a206fc7c942fd89222d12011c7bb00462a0a167c07100de01440d2888112ad008e0118250816b015402886d91c45008e3db8541016a26f41a683530aa61dcc0118025059e2e1a05ac7b70aa617643968541069a01cc038835306460094bed81d30caa1dcc029802100a20bf4bf7887b0d0e1a8405a828f047a139c1f789631e0a3a7c03b89ae816b01bc01080b50316059217ec72d0aa60bf24b1c9e113e2272c4e38bc312c50bf60138075073e1c040388b5305f9282641985848f771eec54149bda61a47942c047bb84a2155c32a87b70f762acc472892921ca5f6c1a9921113162e7c1a695ff1411224e98689428b370154827844d1ce9094602a846504a228ca1c8c02306ba2ea2128c89304a201540288a5f1296292465c809d0ace04441c842519126015402882510ab226f4524425184a2224c54193131492166c50e925914331ee405249bd8e52564a2cdc67b14ee0154028839107ee0e9474589bd29be22ec901891b0bba166c8b08a708b3719ec53b891b0b361ee499349bd8cf629dc0bd809d29ce0d741af89ff1d1226ba449c25111aa224c54189bd1516464c8bf8a1d12521f0c3de949f10c629c24deca4904a220cc3de4893a8a6297a363c7231b8909461a988d504a2275a1a9d7db0aa60094013807506a6224c36389eb27f125a607a8b9e84a30b44038805500e60c0418c825091ab01542328a328f6301444408d4b12061ee46cb43ffa9924ad41ff83648b870634274454f8e8a572a2a6c56f25361ca43bb850b0df61414677854f0a9a2b646e9854922b50fb638e85c28427119424895fd027e4e4c395867d2d3a0fb48d082130902022a3d5c01906be486a37bc6f7129a472c2bf902700321a043d592330f621b6436b870b27fe029446a921f1789235605288d5240e248c4b493b3219e2b0450d8a1714a125a67db93b291ab029446a8b5903962d4246ac6eb177a49e45e08bb915822eec46a848b177e4a3cb428b7086e717bcb4040198afe3b3c00c41bf8612612a00cd7f7037e1ca4b6984190afe409c00c837312d2441c4338efd06d925a6926927914310dce0df92332da610642bf902700320dcc1dc93930d3e3d521b9c373294a)))) (q (q (ReplayFast.packedGroup 6 0x11c01189ff0e320af4a0189ae8043008c38c8047044618dc010822b0f260d8c03b807d13fe0af4a5e94030cce26da03ec05500a64d6a03bc07100a6014403987bd06423e02037c2bd0e32500a010c04700460084012823d00de28344c780f52efa2abc333831c80df011c011806f13fe26048a98a7680df00840128047047a18dc46986c71395011e95786412bca4abc11a807300de483c16292b10046001c02a8047272e155c03b898f137e0a749c480a3125a009c8ac928b154d01de9578235135e297c0118055255e4e5c2ab9389125a4564417866f089201cc037920f04460b14958834700a22604327829d23163d9437c4047a55e08d416292b100461e4c02880470aae1d9c41b9073032206648f48cd112f1011e011806f000e4dcc957823500e6483c1a3832505a21e4c984816d008e04b403b80270d3e3a048168f7500aa014c028807d1e263bfc13a89b680fb024c0798151100e20243f987e9087e566c758407780a601440648f83014640547ab80930fca566a023c79300e2014403981910b0220cc3de804680eb19e493f404786424a1a011c0231515009e02a80530d3e175a011c077004619ec00387b70f72009c023807500fa09e4a73835f037e05d44e58a0d1f222a9a13cc047000e1ee403a807d00e601c401383230f6e1a943d28053051e06fc78e8175937e26744dd81cb134d01f62be8b1480eb01c41c840478f721edc003869f0d4a01c4037805300ea069402395c726ca1e942bc828f059e121c3d8916102e9011e3dc8279139601f2013c7b90f6e001c34f8027008e1c24003807100de00940398075064e006424383211bb64f2a193c07100de06943d8809c808f1ee43db86a50cf601c402995c726ca27fc02387a50afa1ec414789511276484c4aa40278f72001c34f8071069e399419383550dca009c1c8d5c70afa4d92013c709004e01d4c36934a86ab01cc0388321227d0c9e038806f034a001c35283270d3e39943db807d0f6205d649d89412c2e253a03bc02300e201cc03b87b908a501f63db8a8280ef0d5433d800700e20154029805100e61a943db87b9063201f455389e902ea26fc5578bab056e3f847858ff30dde34ccb2a8077091213243d287a32226294a03ec7b900e201bc03e96d708b101f603887b90f6e0d54192800700de01d403e848708320694262407d8f7201c4037805500a201f42ab936509de0e4422cc1a50ee6027203ec7b906aa01f40cc8459098b131449d893d158e22a449c44c58f721dca22cc0512dd501f6003847b00e601c418c87b90f6e1a941aa867b00a6275c37982b7098a261c4af8459037e078c03e80471fe91316977891f22b229dc94589ae88b325dc4c3895f12e606fc9024453864243ea1aac35b157d0c9e0298fec85fb014c0288f3920020bc482642798e520bf2011c00700de01d45458279109a0c9c33d8007246601c403980752fda0d5428b860b149229dc993802286ab11ec02a896d2466443c2ab8a491506297c50e850314e10c9e003923304f201c419395c709521df2193c05512da001c23d97ed24660d5419385571492250c5414327800e09e402a847b0ca65fb4193867b06aa1a8c05187050dee1a043ba91d7254e4e5c36b845308b21e2c26289c113011316028815f0791116613381611e21114ea3484b6864f0d5433d86f708f601544b6923300e201bc02883270aae06941e4cef301390d563909274864f19ec02a805300a20c9c78a8a83149204443dd432794ca288c5538a4d24b22a8a13cc27900e201bc0288327120202740d28d4a864f19ec53b800708de01540288a49064e28cc1d28f4906aa13e49b2845314be15dc1c4c11101390d5602a8a490cf629dc1938a33074a01447a48053201601bc0038075090e195c33a871b0eea032423790a1098a0d542ee86a312360e2405188d707de0fdc13a90e50d12297c4d7822b29a6260492689fe86ab19ec53b80230cf64584993872111b90c9e003805512da297c193930d249d0c9e524807100a20c9cae397f511820272193c05500a23d4a18ec6c7154d008e02a805300a242a480784c71e29001e003802321220c747698055211e0f2406480cf064e225c23b432780a257dc7a1431d800e008c06480552122113484742518a7a209a126c58b107102d61129290800f008c00380550aae0c72003c023049a094400397ed1479001e1288023000e17642cd40078046116405a8251064e19ec00391f306aa05d655381e3137d001e02a80231ab602d412883270cea01c40378073000e487432b86ad0566318c1af817512ad001e01180b504a20c9c33a8c0b00e201bc03a80731aca009c1cf802503aa008c05a8251064e001c29097ed152d148629097ed131d14867eb80551ab601c403780731c620acc63181bb06be05d449e91c112ad001e0648055089a35640039096864f008cbf68ab684a3093405a802300e201bc0398075064e094451f852512b109461938251049a008c33a8c0b146614842b8894f0de230dc8f996a7127115c6038806f0a49148633a8c0b00a614841ad91f3136a2504501896b053605d437892ef033246ea290c45900aa2ff4064807100de148449d8525834a05d2290c0bb1f510c9e02a825117fa093401185210cea409c480857706ba0d7c605832713ea268cb0b8a36864f11641938bc103c6) (q (ReplayFast.packedGroup 6 0x48cc27587210d061f343ae8bff0c0e0c5c3d747cd871248cc27587210d06145428987af8a42170c357875f0f5b12042b845c38856120449b9145136913ce31480870b350e2e1bd84ea8713097c275838917821a0c39087ad20464a7c3ba840d0b060e2c24886fb23fa142c2e18d73102255ba1c4c68309d64a7c39087ad20461dd42dd87af0712160c24891fd0a16170c27985c72add0e261c486832e062ee23d7c6fb09d50e26275872120461bec25e85bb0e421dd455e83c1176a0e941c48f4889d713acbf68bc489d71dec12f8bbb014a1ebc5e28bb50dd6264427547af814a2f145dd87ab09d6153637591c7013913ae5dc92992da615342758bc48a9b0294326877b081a1bac5dc96d30f5e1ca491992990aae2b044fe89f917760c2404e8bb5252e1c4c1fa94d10922247c48e89170d8a223c5db88cf116a0bd409a95a72da2437c0ff83d92a62115229ad337024604844cf84b5096600c4043932888ab5b444c684f9021205ec27983a108a9097e12f8bc50a92202a12fc4930a9232e43ba854d0f9a1c24a4186ff07460274052825f0ade2ee428b8111028a0c244d08f2e84bf152424987090dfe520c29a832704be106416381cd0e521f4417547cd8f9a32e404e47cd8a9a1f340528b710dd6433c48e8849176e233c3f2cc8f2f8e0f6448547cd8a9a02943488b708f775a24111832c8a9b19340ab8cb90a9a2ee404e87bb16e21bcc3bf891d176e4ea23ddc157176a32e404e854d17721c8437d84930a921dd43e686ff022236dc3dc8bfd25823d223d8c6eb298e4bba3c7c83b275519f6245855b1c750b9e33e9816805b00b401480a905cd1e2e565911d0456099c24f8998846308c420284e68ee7157c5e64767a7e214fcbe647338276522a37ec347072104b638482c5025a4aba37cc227048d1b6e1a1865906c24d5c30485f316691b1e7dc84ab2c211a469d48aa9219d17de97e8b6487731bcc326960283d319cc2fb81e926a5084e1dc8212888b04fc222411d827e0472003c00712e9001600380048253001c09440ad800e02b2340c0071559054e00381528cf7001c56441a7800e069a116c00704591956003886e8c87001c45e4635800e445a19dc007067518ce00387ec8c53001c93944ab800e12aa30cc00725d9144600385108a1f001c287460b800e4b4a2ffc0071eb9176e003902a8bb3001c8da45b1800e17fa2d5c0071c21166e003912e8ae3001c7034483800e120a292c0070db5148600390928a07001c77344ef800e423226ac0071ea113260038e9a898b001c64844a1800e31ea22cc00718e9114e00388d080db001c03641d7800e075a174c00705d11116003899a887f001c2224037800e00da0f5c00703d50036003800c8857001c5b74419800e1e3a1f5c00711e10f860038aa08723001c4fb437b800e16c21b8c00715610d56003862886a7001c54d434d800e1bf20e8c00703a10c9e00384a08647001c5484321800e2a1a009c00700250c7600385aa85fb001c53d42e7800e29e2167c00714e90a3e0038a6e84f3001c48c423d800e29720e9c00723cd05d60038a4a801f001c007412d800e287a064c007141d022e00388f880fb001c5054075800e281a039c007140101c600389f280ab001c4f64053800e279a028c00713bd00d60038034804f001c0454025800e009401387a50f4226e453a9374804f0b143ba80270b2619d401391b126f61dd401287b921f63b3c2aa89b9058a1c2402895d10776176ca4e83472a8d014632b89b92cc6447c9988051000e0b1453a849709ce27b40d982e11855014600387d114ea10ac95f40278aa2009439487b9188e3d2cae090fa804b0d1c1628775004e00943948592804f001c1628709004e1ca45224027a76219d450286570d521ab41f5848500a20b14384835d004e44a40298c2320ce56aa029c7d1227d009e0038675140a195c35486ad07d6121402886d723ae29740134051800e0b1438487750e42409c1a189b924e6135452e8dc6804b001c16292a50e12195c9b9835d00a21c84813801f13723e945658a5d0049014616292a52c4259b4b27913e804f160c7d290e10c860d1c3ba8597047207e453483e10cea186450280270f524ec2013c2c50e121dd4949837305cd00963ba8721204e1ee43cb8583138a4a4c87040238cea139a010c5512659001e011802500425f6c039835303a601c418c8701000e015402986552fda4844013869f069a2f041bd89c712d63ebc5014023804a0084bed807306a6074c38085530046001cbf68887004e1a7c1bd80f5004a01cc0e98071063201540298b9f13162a8c7d78a92808f13ac4204021950600840118047199a275a023c0470042008c028805513fe275c547829b17fa486453b89af20a234ec4a940518042008c4eb810f0139011e00380230f261ef4023807300e20084191807d00a224f44a089552f7a0bf45478369066a0a6c03a407d999a25a203bc70d2e35014601187930f7a0324039807100420c8c02989d713fe3bf47fc9055151e0d6413a89ae808f01c4028816d2916352a010c021008e001c03b86910c6a18cc0118793000e015402986890ce619e43468363211e401c84a89fb0b7a26da03bc021008e008c3c9805300ee49fc14c829b06ca0aa403e89810e3201449268371240e06644989765032101f602389fe80ef) (ReplayFast.packedGroup 6 0x32940008cc319c2012c02b859101e600ec2c78067002d0006652804319c200046c6803f0b22163c0768c850092024c3df887307a601746cc404399c200046c680431b320f4467e8ca5071a5124ad1404399fa00046c6803f00ae04fc0218ce1190a012406580930661010e0008d8d0b1e16342c584bd09c236441e3958c8053032c228400180d600046ca80431a9e16342c580bd02764f1c98c80f90192232440e80291b4608241eb85e6805300a40178031194a312c0778d6b09aa081c0e094191a35032603580bd263203e4014802f00624f1c09d8ce1194a312c3fa80c91b4603bc6b584d5283255f468d40ef893a1d142a781b905be1caca3440c9915e01ac05e93c7097a329401d80431a9e00046ca80db00ae08241eb810509fe366205ecce100d632940218d4f189633f405e87f510460dac1688d6b1b4e4ad432f831a817b01ac0008d950b1e220c05e93370f9e12f42708d9f0b96364205ec88300d633f40008d950086353c2c7858d1b320f5405e8d9106d60eac0778d6a817b00046ca8d9907aa22640218d4f01b602f425e92db089211da05ecd99194a55e4670406b99c23294076824519fa05b40218d4f0002365406d914c8003312c0008d9900d633f412280bc80d700046cc8c4b00d602f625683a280d732940218d4f01ae015c0b6819f101e1fc4ad18ce080030f8c0218d4f00d633f400080c9027a02f2064c027018f03840b1406586fa171421795d90b9a06bc94284e68003010c6a7806b19fa01940008da3043e02f2000c1f707b2000469a8211017b0dac6b5400182da035c02b8c85009a16442c6827503ca208441287c10fce000405e406583ee0214040806b19fa0f8c0218d4f0b22163c08d8ce101d23294032803b1ad6114c4ec8da31a6a0f64026826f18c901ae1f180431a9e015c2c8858f02762a5407281f719c2091498c80e9194a00ec0328d6b08a627646d18d3507b2013464280cd012643c2032cca50b1a162c0328da304322b5468d8d3505a6205c13a8c8480cb329467083c511c61fc4a22404380ca010c6b58ca5018e366422281f7042a33840358d1a818f019402184f91ad61a8c3528da30eca30fa021c21b008501960638d6b0192019425e8d951b320f546cc805709fe22c446383c51b461a846d3406580ca33f46ca80d900ae16442c78ca50076321402483a901d23384049817103a50ea66428049194a00ec0328cfd1b2a03246cc83d501b2031c6b58057024605b4b3b80571896505c3658da3040607f468d82891a690cc62c8858f023e0484074816d03a71efc45640c980ca33f40638d6b1b2a015c2c8858f027e0f940648da3043a074c64280df0092317c01c808f0662047c074801719490cc62c784bd09ba13846cf8d911bee51b42e540c9827e036402b85910b1e082c1eb80c91a36085401380df190a317c024803928c6023c08287bf01d2047a064c20b19c23294035c6d3038101960638d6b00d636641f2800d019204c46d18f7d042a34d468d8065266e09160c38d8880cb00f42c6858b00ca041423a888480d7038c09d80c71ad6365402b83d5048a387c0138d3503ee087410a804d1b46346c1e2803d11d201ac0678c84848b0f5409d858f0b1a0f9c1ed8da31b220f1447083310756518425e95f31b3d031e625813d0436031c6df8d91075233f41228d888753365406c858f0b1a321422683a8818f037c62f8c8501c633f4063813d1b2a32943a88d9f255a312c168870909d205b45868ce080870f8c0738042838316442c582d303810f4e2c7858b19050f162c6858b0e62082c1ec85e8871b163c2c5838c8263083c064410589c23644027805700ca0f343f040658b1e163425e84e11b220f341d5405d827e163c2c5838d1bde16fc1e283d31b2a36446d180e509c210aca23405780ae35ac0988ca480af338465280ed00ba015c2c8858f00ca0b4464280930f7e1fbc082406599c232940998d9901da017402b85910b1e0194470826f8f7e019e0498c8480cb50846d1806700ca16342c5826f0bd11fce74287f302fe05f472147f39c9e060477547ed8df613a48fe478f8f1e56d2140c1cf004d029e14081110ace0e9405347cda636455c9d047b7843623ca3d7c2272e790a1e143964c8ef71074abb45c381665edc177854c8ae711ec33b8657254228122a6c2a904565d72293c0f101da149a00bc0172aad13c62ae983689d70d2cb0f4471957a115699b944a888f125c166847c88371c6492b43898ac6027212fc5fd083504d609a83890f6e2f1209ac77509d62ee4b698729013a04d422386eb0922097c5dd8b3b123a21245db88cf2b4e5b441ec84f9121613c45b881090b260ad44c6444798a204d62758bb92da60274394877b071210342ab85790ade2ed45dd8ac114321934375929729a2247435e88cf26da1bac94b8917116a437c48e88cf176e247c447864d29a21b1435e8bb9092227e44fe83f10612569c22a82f5026a11c422344eb89d6029412f8bbb0a9a49642ac87ab176913ae3dc8388871726445dd431f82222634362831e802312d400884b2871313ac3909023013a0e249198bb90d0613ac94f83890ae62eec27586fb07160e2491984eb0d061c843d787cd0a2a144c29085c30ebe5844aed8f1a8f9b122c3b7866317fe2f0417f871b02222dc415b82f710a226945df47af8712))) (q (ReplayFast.packedGroup 6 0x31c013842b07c611fc3be80f92c224aba063c0e5018d03e63bc835301f258840ea40f9806600ac0d5840b0ed1037e16287090ef203e401383e308fe1df4070823d08fa1c842c4914906825884159823901be324a07cc48101ce038411e80df184503862c08dc70685037e16287790e8a1b8c06f4057858a44fc31980570eb61d6406fd6110681015e1f482c5227e05149f18217004e038431987090ef256fc28b805d09ae0b4c06f864100ae07949a6405780ae0e1206fc2c5068102fe07394ba807b16747a14039807600f476a8ead01f216b48b0803b007a3ab476a80f90b5a16bc06f80391c0a363c35786a907c602fa07cc0df007600f47568ed514da0bbc75980f90616204477185d714e63b5a07cd2170b4a29f206fc0390076381406f81611d95037e0ac8a1701be1c2401d803d1d5a00e47028ed5196e3b7c3818a7d0a7a296c8be83e50432010c69c834f04a603e437342198d5e43fc2d682191a7a1b3c05780d92171056601d80391c0a3b542188edb0872037c1c98a05077a355451740df807600f475680391c0a3b5465b80df04ae08548a880431db6470453e83511dbe0ddc1ce839903aa056434a85970ce628bc2e38d5486ef285c29e95e514b50d4601c803b1c0a058402740f9af4203e4a1e43358aa2195c1ce91610cc211cc34f979b00a50cc6a4892bc863b13bcb1b430d892218ea023c547008e256a185c4c32b410bf672881811ddd0bc6313918e84c70b4c11793c928d658841a08353059a0c2c1ae818706b20c3405997db01520574275826305fa5274178831d0f7a11642858ba7203a2b947db431d82861b9436c86d1041a38cc37f8442861b0b4c117834102ba4722185c22f06820b4c0ae830b02864722185c4f705a50bf60a08bd885e3086418e42e78e46447216fc2190ef226e43a442d3845e5d62011c77500450a9e35386592bc10a26325911884df1c5c24592e9122e1e0c306861324d109b687b87270ded0966022825f03560964ab3426586ae013a128c671026101462958050848b091406685c8848b39ac0698df0842719341fa8250841b1b447e2420b8e1213ca0d8c6d10361081e38c974082535bf42e14083810604a2101c7790619037624280dc83fb1c6491d41e5866a176a08dc7750235077e36f8524820b0b2408240cf8e0a033a014c173005100b61a7802c817f10c405f41db80660b9a0d4c20d0351074e3ba842283830feca4b41af8ef2111a0c4d6210d0105c610994c482df0994681413d80a616aa09dc77124a1037606e8f8882631dbc8b1411b8af23ffa082c5510a0503ee3bc863881b3144c28a8026819f0e6c2d890fc817b0a0c36886d9001a1d7a034c71f205101962bc87750f721fb491440618e4a474202cca7f04ea0a9a027c06900b23a0c064907f009e3ce403284c720ee48fc25e806900c601847658127019e033483d903107ba51e404586a30b7650b4844974f0fed01a60348065819241fc0278f391d9603ac6d595771b3a0f541e883d9079641ec83a908920ee019480082f1209a12ac7f44069819241fc0278f391d9603ac093804b097a48fc263907702021fd403495972ad202f483d4069809e3ce476580eb024e04043fc88b3019241fc034850701b23e6c39681f706164c8482640d9809e3ce476580eb02364532064c0d9210e013c79c8f7702fa02740278f3901b2421c7bb817d019241ec76580eb024e04147cd8143020236743f787f5097a132c5f6907707be145c07d904d05e24004098826d1d0504160b681de81b3032483d804f1e723b2c0758f77020a3e6c06c816f229904167bb8105013a062c83841399c02568a08dc04f308903ee0278f391d96049c01d804b01161d6c051908901b60f5c89540c99d960fa47bb80fb020a03240cc816325f2112474180cb18b64f7a064cf77020a3e6c0278f391d9603ac09381010fde2fb407d815d1c4a1544adc8449019103ee0b380fb291904160278f3902f63a0a07dd0831eee013c79c8ecb024e41c40c58e83210e024c28d87d92f5641dc25e83e90286511c07280270df623dc6db8db308c2079c28881bd191503160bd8966817b188c83a406b82e6384a02cc1051f35013e76580591f36013c0b68f7701da046c765405980b2013e7bb804f210e02740bf8e8280b3061c838404f827a06243e7813d009e016483d80cf1d0501660c48732809f41fc0358e251eee3b2c07681af209a04e402c9077009e0f2c3e98207040603148188fcd20ea0ddc0ed40599eee03b409e80dd035e413409c813b017a01643e981f70416274c844406b835e413483f81391eee04f409d818902e241dc05e80fb006203a4765941d20f601ac20b907500b203143e94171835e413483f8139079600e4027817123be1fd47bb941f1d9505c67bb8091035e413409e813b040e082c0629031211205c417e907a835f04f483881890b4e1b320b8c37920e904f67cd8f77027a05c4741413d9eee3b2c0768f9b023704148a640c5a09a080c0628fcc820b032c74140bd87aa02f4a0e907a81f316b4adb40c5a09a36ac0fe82070416400481880c5211103be92a95148193573474140c5af9e174414440bd87960f4483b837d20e901ae1a8941e80cf05142b8851680bb138c2c94057806610b2024c20901ae0312021c43107c6038405f844a807f2f9c03183ac8003) (q (ReplayFast.packedGroup 6 0xe94004853b0786416482e87210f461e7c3d087290db2595c8b9862f0566065a0eac34703a90ace7a58297071e0acc686417f88c205fc22242698e5209a459196d70db20d143d1939c868b1c840528729061209a45918727181217dc3d3835b16b2078c4ae85531ff20c6cb318345223e07522a9cff110fa5e8221cd28d2e5d09a62a987210e5210e417f90fb04d110e639484510e4e1c84394858918262d6c14e82250871162637587290afb5cbc5ac45538db2595a2a7c5490721108ea4194532bca1cfc21145478e1a247449592eb2b1115065fe86fb0a16144c6db446d8ce6194c38290fd2fde5274b38979c814f078c33580a6864715f439487750922164c0038323076611b229ac76307ce1d72297c91d08222f020e3c605038e50ca296c30127ea0db40da829b09d514ae15b96a0887310e435c972e8a4b409c5d344bb895a013a055c4bb08a900de2a88037015605a228dc779027e064228bc68f0d361faa227c47f0f590b96172844f1ee900ae015802f039110e6335871d2c65108e297841887f71dac9a74399887210b41fd89c90845011e023839884e7011c1394511808e2eb2283c0472229140e0238ac089e7011c7db44e9808e6142272c0471f55138e0238f8489c3011c6cb44dd808e31f226bc04715a113560238baa8997011cad444c7808e497a261c047177912fe0238c268977011c87a44ad808e1ef224ec0471859120e0238b5c88ef011c5a34475808e307a239c047150111ae0238a7c88d3011c6124461808e2e8222cc047186511560238c3a88a7011c5e24451808e3032226c04717b5111e0238bf4888b011c5b34443808e305221dc047182d10e60238b4a86af011c1ab4435808e2e32219c047172d10c60238afe885f011c599442d808e2ca2211c047164110860238b3c87f7011c5a140d381a649220d9cbd92bb606ca166c2cd00690f9e3a6875908410f960c5911e87c711fc23441d3830e53240af81d310ee0c6a0e9c1870e120d1c0e9836487af0ae43b5892b125223fc3e1860e85d345640ee88188263122c338855902621ad4361846a82731c2402984b8818b19e432b8271046a0ba4062883d07ae0d0421e85b72e1e161c21d815b1f5a3a5c77081391f05031633c82350b6e1de4138843507c60d641ad8165087a5c3c2c38485081a35c471a8e971eae03147c143e3846a19e432b82e922e50996023826487af19e432b82e906b645ca1e9c79912521f0c9d388f516250f465e78b1115da2c5c4e48b1c81a3195c33b8a0501a215ca1e5c3012162457a1e2d1472f3d04062c583c481db03b49338100808f154c4438046878b1c7c1e240478aa6029402397e91016478496640b58ca202d21e2c6f50d610dae7cb904906d640821c2c385176109e6371913e827f04fc36a425587224ac429682788017002c2e94253a49a439c47241ab8b1a199c61c4177808a571412a81ab2acd011ebfb804702da1bbc1e5870d062205dc15c9197296a5014422886705ae0db40788ea282ef5f6c0bb91e104a60f2a0bbd1e102ee0f2c1e290bd07a21c0486388e50cb64f921e2c3cb2e7e2d441888177008e05b41e295e9056e12f40f58bc10cce468c65e892b1b3a21242da43c587960c4438686ef056e4d1447283c512560a941518849176e233c2da898d1b625ff21e8c3cb2e7e2d441888177008e2eec4668bc107a607ac4f283d087a70f2c0bb8bbb2e160f460b582c28797478486643c78c4a30ba0bbc0470e02154c8f0938d216e12fc2ab83c70622011c8f097db02da1bbc0bb89fd178e27e45858bb90e1a19b496b83c525c624c415282a309fa13ec43685a906dd05de8f085530e0205dc86643c797ee05dc5da4047878e5fdc02343c7a3c21504bf687872fee1c041e38c2102ee2eea1e3d7f7013a0f1c1e58bc70572052c195910b10ba06d4467917510f6177461a870f2ff90f2e1e38311013a1bbc3868389116e58e486283c513fa27e44958929033a066c42488cf231a5ff486585dd04120f64272916122ea477c5d881b50fea0fd416d95a329bd0f1e04e83c70e1a22dcb1c8bbf12562124bed82c316150f1ebfb8c2f178e5874bee43798ede0de2142c67905090c3e0cd830f06dd0f16913879880131c6c00443bd82be12d21d6c0d908250eae9a583a9894e12ca1ccd33702461154650839880071bac15e83090e26072cbf297e310a221a448482f706de0db4ad380d704120f6400143a38a7a01ea1ccd3c71f0a14d21c9d04b0f4a41221c6c13506c10e1609a8b5086f30af41bc437d91b2214444643798916187c278848b2ed10dde0a5855d1426245cac486150c2612ea1a9c34702b10d46341916c82ff1bbc3b7848b241105f60be817f1c890c5eb6888a512f90c2e38482dd08f90b4ea5791b70d51095e052825381ea2c2a11ecf47167d040e342810280cb409c2be806484331a1c34984e683cb129c25b41d5858a015c0ea8fb90681014616291c30e121de419e834128d60d4c32080510f5211f20eac2c527c60d0411a8be102c5015e02b82c5309a4abc11786370c5e015c0b387791846598c0b184330cfd0566162984c828b0b143848779051e11f207cc77906aa08ec01a40df8f722ffa02bc057018f0c5c611405780ae0c546114057858a1de451a80570e12031c07386a5004e166c1f1927a818f0b149f180df0906) (ReplayFast.packedGroup 6 0x3ec229bc64f0df230c435c8e15105112663209788892f1934888984088db12440b843ed8e3e21c20b9c47b02e50f4eb73915e86ef3a5c7c1817b19750c9e68580190a490c0e24b8b1285cb218c59b42a18a9244b214fd7fd21960c442ee83d906de0db492a819d041206d43e982da850b248c49890e284af066c04e8285167e0a7c15084bb068e095a150c4910e4a142c4dc9483161622dc596429f967e043c57e428583362cfc04e8b232c7e24a43e18863166e15a438b828516260f4c32690cf0a76125c3bf80a50de6011457e81cd10820c9a142cb2322c24b64bea85dd165a2ce43018891163d066e0ab8047013a2c8c3fe8b1303362c2c0128afd0de624d406a8b370b1a5f5459c419b808e122c5098377122e0294431837b166d05ce3ba90270f720d0c32b8fa50509055e394849102ae26e457e8065014a066c27c829f02e62c4a14fc0470a7a4e9c48e88cf191d066e3948491013a055c4dc8afd00ca029418886f3097a011c0b98b130c9a14f49d3891d119e066c578958708da2c7c2ab94d10d7a1b14247873521965654817419b808e14f49d3891f24061ca424889b915fa25fc4bd84bd03362c7c2bc85e1108e2ce41d083ec833714f49d3892310da0c441b7819b0b660a8414f891d119e247c447864d0de61584a68933b0d7a4b248654173813a055c39484911372019457e80a5062205cc023831b0e260c0c08c82e507ff15e476742e595e22c7cb3782e482330d6c08c43038de60774a7b92351df648e442842e5963e5a5c57841738e5248cc8ce8b1f15e20c6c9684157813a011c585814b02ae019405241578922055c57e87092fca0c0c51c41578dd60ae488592d5036a193462e8efb1625029e6ce852a808f2cb42d5804702e62bc404e80a702ae2c7a053c05115fa152403a86750b6e2c4c05390251645029e1f886710176159c9d480a70d22215459c80a5111e4d645fe40518dfa0d1c0284173808e0d844bd897f15e22c2c52882b2808f1dd404e8047093215bc3949299299611b494e8b0b16260af4326973908322bf41ab83010de635f496a819902e60b941c985ed07fd011e2d680470f722732023c09d1a4a1c845918775092615240ab8047163e159c2c88357083214da2d6c09d014a479458990cf0b5a247448b892306b62edc883886d30762c2a2d6cb23013a055c58f8567014a1a0c3b5864d219e0fc448f891d176e22843dd8b390e4e0c7a2d5ccb91659125e29e8b2c88cf2de429e8b9085630ac467943df812603b20e4c495092e072402942fd816615440b442f188ce063a13ac7592cc509ae13581a3028227641f582171d9e022c25597a1200633b4178865310223a5485a80a31fba404c84e82750b3e2d82135c1a30282119413582fd011650a217ec46507b611941ef84b282fb3a4c0be82fc8b53073c06c426f8ab609ba2d2c6b5268516460278f310f4a3cd2267c66f099e2e1448b86b30f0116262bc8135176211eca26455391b2149e49493e123f2438a267c2290cde47ea236c00926f510e62368343200a5b6c0df84cf08725b5c59144cf86860294b6b8343251a06fc4a689710e26300c5f28b8916462d641fb82b725de1ec441e8865123e245c5e7888b116a14f420e85272aed11b68028450868b0d0c168831b013a0c4437790050e2611b42678553068a1dbc15b82d108a2114c223848b2c3218446b78357078a525491884448aa70c443d0905308a2156422344cf86224152236c09d197211d21e1d2a917810d163d9857708ea1ecc2bb90052dae0f0c0f9834487875b5c21083a508a21dbc1dec48b020212721d2c70504010d1621084510ede122c080849d088e0c2432987052c9659140d7886b1172054c9928a5704760a6427942b386860292134c5ef08d905fe7dc91af086d0026390817f013a0d74b6d8efd063600243d0905480131b640bf809d06ba1b5c00484f90d920cf41de819482ff05fc39082690db20acc9ce83450f420f841d28efd273e029437583c30aba414a1e1cb5f2e5e2cb21d2c721068a1e7c36c82b3273a002427c86d70636598cb7c9375068e00849a580571332599c3178d3d0d550d161598721065b0cb49b9831a865b3bf482a42b38d921b5c390800909f21ea43d1804f068e0ef418d8efd0f1105fe39384590e42029413486d9056602744b896db08ea595c0bf42b38e42029418482b304d21ca40b68111065a1e841f084750aba414ca648f3e865b4154a648f4285671c9c22c82690e521ea43d1835b06ba02742228111014e32ec223855d0689002615980090e420294134870b02220c244be8317114e1ae442b42b38e420294393870b0db20acc22c83090f624ac459c42b3865a0acc1a2c15708e90ace0048721014a09a438586eb02220c2415996d1120e213c17d81e302ae5bec5c8432d865a0f0c1a2432d84d20024088870b088e159c05383a5088a1344341835b046a0cb445143c380121c84052830904d2044438586eb0e6e241c427889d05f626340f186c5099e5be455243458e1609a439080a500120acc18486d908c21ec49588afc856721e486540098e42029439386d9013a25c4b6b96571dfa0acc0048475165a48545af42b388b22d8c90a8b38801309a4245876f0e42029404e894d2db61634004893f170100263948721013a5b6c77e831b2dae253413487270d92))))) (q (q (q (ReplayFast.packedGroup 6 0xaaca11849f00163d841d7808d063613548f68f731d820494076405dab664edc41e963b06b207cc37286d90cf208d4406877900ba0d548b7849b00e2025434e86970d360aaca11849f00163d841d783b51fa20fac0b082f126550176031806100be5ab49db883d2c760d640f9804b056a08d4048805d0de203245bf820715f5017602e8b9281230244050805d91ca0c0402e40a196f6464c5c14091b03a2392031c0612d5a4edcb1d835903e6012c15a82350aae018c04880a1018603261808a8f10c60a6c48e91d5176e33aa061c55f17dd02861ac81f30aae024403186f300c2017cb5693b72c76012c0508b37040e2faa050c35900c6018411a80a123aa07748b28aa910c5028614d8a8e812308d4406877901220d52031c55700c25ab49db963b06b207cc0258c5d00be1b9436c8235101a1de4192806315f62e4c37891a5040e0f3c5bf8175012345bc038869d2c79018e2ab8061276e0d644068ba90abe0d640f9809517010186b5693b7107a58ec1ac81f30096017c36c86790122155c8d88b3f00c2030c5d24061ad5a024433c963b0db2155c8d8805f18420d640f993b7107a0ad4025880d0192028459f8063123a212411a86d100c20f1a064c557097a2ea2048d6ad276e20f4b1d835903e6012c62e805f0122245c3c1922b0de6119a031d6ad276e20f4b1d835903e6012c62e805f00c6494c3c14095846a20343bc835522de15ec34e9426812322d4b5693b7107a58ec1ac81f30096317402f86d9056a024404a90230f72032460c8863123a21240528b2d05862e42064c76b091647c41a4877f123a1c7cb9488fe812b1dac610848b23e22c745be810117c5024602f96ad276e20f4b1d835903e6012c15a86d1046a0c940318c210142018462e8b3f1842213c45a82b502da030c5d28a9d15322f8c379853d230a1e148e7902f123e247435e848f091a3674417884905f20b540ee81b723aa5a2c14d8091012a0922061c0c31745018617f96491766018435085f316824752061c301056a13a44c240a1979e2e3c5958c110a7a23ea031c67900b1017e1ac81f3101a19ea025c6d90da20d6433c82350402194cb228298808710ec021805f0905010e21d8043086a0b143378271235624b48ac804b068e5884a35842d11ce4a2c3cb8442808719bc13891ab12562edc20d8953085a010c221405f901a08d4b1d93b706b20ad421a830100ba23942ab8ba880bb24ac4988bb710da33941b681dd05364752025c0a50612012c24193b706b20c6c2569054809710ec38c82712e32012c495842d176e5884021843512a6110a02cc35d0871012e05283090e26335421d40438ce64ac41a5864312ba1b6416585d52c1e07b201ec5070dd62f04389971b186900360a1800d00b203941f484ab0c66009c4ec81f7042e028401e872d0eb21d4c3a3857100ba070c363879709820324021804b02be0d5c6d9832515ae017c78c8f411e1e382c79d85bd1671017e6fd805f1d423abc75b8ea91bfe3b3476885bd048602441e68b25021a034a02fc0eb024e04543f787f510061f7c02f90331f9e389c86e8f7880bf23240b6805f00c637cc81b8fe50b7a17aa02fcde900be05440488e2880970cfc2608cdd20de3b0c7988e212042012c061906c8087056c0ae80431b663b0c798906b1f9241b40758127049d032601e875900b218cc36380e502860fa401382172ed6056cbae405d80b200f43ac84ab07e500f6050805907d20034a23803d095a1a34802403d814201641f49447001a032418d84bd02da0b4416e8db51da6017401e40c9adea12ea050d48d00b3016405081430192483435740c98142016435780c90346142419040c98fa2028402c86af01c6144c19040a1801a050c3ac84ad04ea19d42c881a4811f0a7427940818606108202cc75b1b95003617f800d00b21d643a380c9010256f4282850b0346160c29283770139020602c87590192142c0e9815b001a050c1f280810632086c10b80a328a6149474b8f571dc23f7c71a808f019a0282040c31501b101663e880811ba200340a1966306364c842aa964f07ca35c40d289d905a21c240fb821702da582402c95930db21ca4c26892f095a0d3c051811b1b5a3d5c78480ff1c19046e7708ead1c0a03fe121823c80b312f40a185c70b5638b40af815d048a016478b859d1d69016607f8dad1c823c347818f371e6638242cf824300b103fe7628ec71d4e3b246fe841701fd02066e881430e56598c18d855513b204b4b4087fa801b0034040811b1ba24e4a040c00d02861d643ad85fb24ba022c4ec80e50d5d003600687590ea61d6c064850b0286020410f818b27e6522c357421f86e203f60728566810319dc040821b07ca1aa40af8db3215900360068793095a12ec0ad81d302361e4433b83e506e2087c10d82170422544c36386a91fa218ac856823101fa477426f860a8463099427289da82370a5c7a583e506e1003633b8231023609ac256800d28b61ab2118c1432b8e43bc118426b84d6046e153952709c2046c56d42a7a46609b4997426b8cee12b43b397cd2102062cb1e82a68463050c07283e92916571c23d83e5046212b425d84e902be09aa118c143291619dc3ba826d0032549c34c8231064516ae2e39351009b1544716404987b20122025c04d00963fec6308f308b2340143e8456781c6) (q (ReplayFast.packedGroup 6 0x3c8a014c04b0051065e20597b3070243220a0c551263d03be5e396a7167d022ebb38077088901b604581b9032e02740458359090203bc23f86432cce19dc18d95c50282003403681fb2ad905060cb822c808712fc0218421077a11d2045c0ef032e0274136836308fe06cc116808b02821b1caed97c0845b064404e41b381de065c04e826d06c611fc22781912642022c36381b2832f05b4077853f1de503be07781972642240c04e9321032106e61a38056832f03bc18d84ad0d1a065c0dc8775042300641bf8322832f03bc23f84ad06361c2434c957103f6085c35281970373027429f8902832f1f4418d8019069e50f413381b919da08b41c1934a81df03bc3bc863f0eea0d941b18197201106ce10897c0832f0f74352844f2f8208441f591e282ef0fd420f40ef8e821d643a6869f0f7211ec34686a50d3205dc0cb836309ce1264200845b042206a42e98d2701de0ea423e419782ee11fc22786990d1a1ee43a087590e9a1d5c320819706c60a34884823324ba33720cbc197033f07640c9809c82ef120423d87410e9a06cc11786e102ee0ce419b81970326067a0d9c74d0e821a3434c844f09ce101420081c308fa06cc0a081910517240c04e41b3880210140e181b300a5065e0cb853e850f1e5c0524275827e063a138c4932906514caf282a109b61062135c48505c509562f78e64849f0d2c25d42458622212446782d50d7e432a11ec659081e03cc30b40758eee152c2f880750b2d08c69dc9346843f1d6487d421b86fe049203bc2b90de601da10ac7b90db5033e113829d0a6e06d4491886d122e441c194836d056a31da013c0cf0ca616c401397ef042a1aaa103c36905160a1a100c2d905ed07b61a981d483bf1bac79e41c9888a00a496181c92c422bc43278b69058a1c249578347044618dc11c805711ce1e5c5b19051139e24b45b0882f2575074e2a486fc8393074c5a681c9088a2bc438c86430d025c441dc8b5483a700a49618b688393111401492c303a62d3c37990e9123a21249fa81b5008a07220e9cb4d088a193c874891d176e11143798029234a22fc5b141c996d606ec5a74029888a074c4b8835d213600a4b6d96d703e6155c0528b4d16b22bc40e483110e2256d43d885510cba247c27c8b610f3a307486d417fac424abc0ea81a302fd074e5b484ad088a1dac0b680a50e1a1bacb138309301e151425d80d7068e0d2c18d8b4d15e2360487482b7122e1f5c98e8864839311145af8b5924b22d520e1c2cb0599070615a86d1130a5ac400d41b188ea11440d88460837f095c21041b7a58a048a0d8c9350939067e88f816282ef0b3c23e4175a05a3c5c0c08e6a82b70d2c131415985720f2a0aac6f307ad002e36c800a82a318dc0bb41478e7a0b7a09bc46708c104961a781c88237561c2c441138db206c2041c087010504060a383e281ff0b2c0ef405180a213d2063c347018d03ce1a58254819f021c06740e5892a070201dc6f31215005e01d801680231bec00840e381ce1652069c53d27361f1c8e740cd8e2a0ee2065d1a312562edc42487190de60adc9d2852b0cfa3672064c2bd07d9030e32797090d6a1db2050c911274d024e4288bb721ca24ac9f0406b8a763222031c549286a124c3849483069e12e46cd91c480c30bfc27c8bfe80bf154421f404d8e0a0e74026405d8af211b202cd7f31715011e1a5854e807300248ce402980120d74b9d401d803a012c29d8029095a2534b6d800906ba5cec2ab81bf0cea05b401c80590916011c47a8917124622d4436919f264a2d5a023c675056615441a28460807300740258029095a25c44a696db06ba06fc0b684ad0a7600e447a892310da4c945af40398cea10cc23485510689007629d8029095a25c44a696d72db600241ae973b0aae19d402c801d008e10ba00ec48b003a467c58f401d8f8e248400e8b9f276610c200ec7c7124200749a38476803b1f1c49088b909161dbc00e85a5084100a6192816d065a00a40af815d030e056418d8efd1ee63b048cc8fa301d900a677e81d506360cb402e8f9500d600a401c8549184100e602e81d506363e540358f73065a0c940b68519007241a40c68e7d1e5e024c0798151100e20243ff87e90226566425e844900c500e602e832d03aa0c6c7ca806b005202946c28d811ee605b428e803908aa2e8c5448511127e23ac3899335040a3132014c31b1f2a3dcc29d83250052017c030906880530c6c7ca8f73064a05b40aa88090fd200a4834818d1cfa3cbc7c393df2f56112425e854900c500a6402880f10121fa40b680a11cfa00a49ef905d089248040cf813720c90286402880f1f0e067a035c0cb1cf901867ca8f7300d63b0202fc16d031a39f479780cb012603cc0a8880710121ffc3f481132ff6566202ec00906ba370a025c359101a012c02e834300c2017c2c08ba880970174ad9850b2c7608d41ac883d03e65ab49db804b00be018405086d10db2030c40884b0818719e406140a18db21b4433c815f0142142cab7881101872ff45d7829881430d0c2c081948123122c080405d80ba4edc1ac8091107a4edc1ac805d00c219e40b684ad08c20d1415940958cf21de41a882ad0d3619fa048c4d516c9018e5d3858120d1018602e93b72c760d640f986d90cf208d44068779064a05b41aa916f093601c434e86970d36) (ReplayFast.packedGroup 6 0x409c0eb806501c102a60bc834b0312056c32190d525621b9405e8113028e03840c681b310fe058c37286d90da208bc0bc8c4306961de405481c30a020e043be895d0432145c48a92b6828f056c95880bd022658840a3819123c61edc10b84ea828f1b9436c86d102f2065c27582632d5217f40a342638366146a0cbc6d90da208bc1a582b102f21a8415796a90a1e146a089c34b21aa588411782b102f206840c58263085636f427785132d5102f60ad92b121aa58840bc834b0226062c1318dbd0179044e0ad864300964ac436c81792c4220b408987970dca1b441178779032e064407081b305061d7443f82ed122a4a0c40984ea832f08bc1a582b102f2310c7e3811f0a16166a0add2b103ae161c95882c503ae1b64368809d031208bc1a586590ef2103c15486172b0613ac0ad80a91206065c55e4329a546111a191d5ff17be4ea218cd16508c10c1e9e5806085df3d9c2294297915607f2124c1c916a1087e6668b6883ff2d441128b0a83eb0a5ca5940998ac211d2030c44d00c202645ee41cf869e073a030c061142e286c05286eb06121c4c0f88bb102f22c4c977972f0f6224740148b5510922edc467809d2df2569c5bc83d9275200ea0f8c71306121bac15e97e30006072cbf2885110d2242417a836f2b4e07fc0ce8d3e80c301849618bb100ca2f3c1bd806317a237945ea406180c6409c0328583013a2f3c37d87b906f61c845e88bd500c224d45d88b79028b0d1c0a241b98cb23dfcbc788012ee502660dc809d043e02640f8844d0f260da412b8b5503ea155c2b183e117a1087e22681b9013a07c408796cb16f1077e0ef92ef04ad07d614287c91062193c3379389053a0894a798c311032462c4948249060e1f0c3ee8863103655ca04cc1f1069608bc3c981b9047a19640bc877903ea16641549383287a4ddc31a90d5013230043be82ee83eb1e4c0f8840f037307c402581c90cde113419489290f8607d40dc821f0a760e44ba1974506962f3c43187172bca0fbc0618793166e09a41e8421f843e06e419489290f8607c42268047268e23d457c421f8372074c0f841b98f260ca449487c303e2012c226831906460d1c16292af2c4205fca35823b0372239c32a879707a223d429d821f09410c8e194893110da24a43e1892b109207c42268323065a119c379852c865b0ca449487c3063211343c0844d0d6e1bcc5bb905716e90c8e191844c86330ca449487c303e21134321831906470c8c3798b78863307c4025864303720d1c02b82c5255e0d34a35864111ce5f4c3cb90f30efa4fe20dcc32912521f0c0f8804b0f2612b418c817f837205fa18cc44d03be0c8a0fac32912521f0c0f8844d06322f3c2ad856517a22f3443181f50ca62f5218cc1f1065224a43e18557125a456402581c9089a218c5ea94530632190cb908b1325162f5a194c1f1009646b40e44323889a4bbc040878086431c140f9937321aa0cec8c8833e86331dcc5e842e78df6152439185f30a8214d20f8cbb1089a07c46668b7883e32ec40f880f5089a0c641ca82532efa322449482e68633113464480f5014a113402797a30de2108c0408bfb17a907c65d8844d069e07c442d82571912260c38c82bd28062cdc57689610efa17f433c808107365fcc211914283e32ec40f8844d249a481c49880f50c9e089c42c8c8905cf19b429d844d014a21dc5e7963f0ab62f445e697f3013907c622683950a4d073e11586590552099c0e792f70562143c17381f12f650b9e38483b10f2e17cc2b882e6862b014c2ff84af08f908663b082190ec50a560c58294860719d43dc87211ab90be636c86df0a1604fa178d0c32c5646b45a842e78ec60b9c89e402b806600aa171cc0f08a232245dc403d807a0af45e0401b95e22d34222801b16c101ce1fe866500e50b7e329839e85bb131c22a42bf854a0afa16dcbfd0be61c8c1d084cd0a6909860b2816704c22ad216cc699284d0b0e77e867502f208d412b95b5124621b41ba829b05290aee7f18bbe848b56d448e8849123e1e743758311037618949c8824505b60aec2f1957682e717cc5fe845f0d5d0346813857f0af21ee43ba801f14d228141fc817301a21a2c97342a784da0274153871f00c21ba41bc42a784da48cc1a1832506c205cc8878557179e1144109809c80c3122c136809d0296443c2ab82bd1186214444f939900c225f214cc55d0296122c38882bd06f204444618851113e1cba14bc063095904d604e814b026a135a031c29900c61ea4a294063854e0a6439487210db21b24249854929061bfc14b806700c644fa153c2991972027439486c90eea1524238872106363bf46cd96ce85330a643ba8cb909260a9c382847d05861524bc8837b013a0c6c77e8d9b1b990b0e2a49024854f514c15382c2859b0d5c0b342c38a9215dc04e856f092619d48f295e50c5a102420382b3230612e425986fb1a1a0a5c7a5838f2276399c97942b382ca397cb3542a7a8a615dc33a84930a920acc37d82a709710ace2a494530aee15bc33a932f09660a9e8f295e50c5a101ca4c8c4f23050a6624984192bc9093e3f9809c846743cc2318a312b6d08b6408982e833f4eec0cf41fb8aae348429890ae8367142c0bcd62102f1060622280bb088d05e61a5804f049e0d2c18d8efd2dae310c04e83931ce605e40c08f8f2632))) (q (ReplayFast.packedGroup 6 0x1bc42c58227249a5a44034978b10be217424481dd0a761e7445084b509721e5c27c8387183613442de85a0804f1c243dc806306b602a4006800b058a0d1cc068bff0d8e0d0200dc37b0036009c00d902700c6160c0688061013a155c1bd81b12446429429e8785248a24745dc8c07171221240548301056e18940cd4027813a018c6018b9118322eec9d4835b015221545af8e591659006e81380630b0602743dc8325054e1b6c6018b2d06462e42006c01b01c202a40059027001a009c37d8369005e4b6c5fe93cb05161bec0db80fb00623f0c04382df0c2d00be37d801b01c202a400584b7004f409c3bc86d7059e129c14586fb2992128c10c84b302ca01fc8a8400d80360384006401b801602a4013801b005e0ea4ab6402f805e02a400580270036161401986fb0ef24f2c0cf804103aa0d1c10140418cee190412c822c80671764017c0a90016009c00d85850df600bc0199481008212dc8798464806717cc30389b0805f02a40058027003616140178757008200cc4d84041840e0efa019d37705d900be33b86fb00160754605866305da08cc0f284b2803719dc37d809d0ef200243dc837b0072034406f8b1b0eba0754331806119360bb42ee96671fb2004425b853b051e05840df801b044a0a7455585c102223022013c6fb001602a43bc847f090211ec013902700121ee41a1837b0072037c22f845d035e18a43ae866329ba4cc434491dd002208ec19c8314804f02740058585004e1a943518765299201b40ec40278b0a027401389030cee1bec3bc8369157a0484091823505261c8c0428fd4804f1614006c2910139002e017834300164cdc2c2824e801700bc1a187790016010436886d9027e14540c781a3001a044a005c027005e07cc3a5873f035e010c0058032808701c432b847b0aa2539407c400b8a261de43a5873f005e176423e81af0eb21d540f993730686009c054800b02be0c8402581c90152010a005c3eb0346012c33b877913d6112c0b480ff066e1a6c7e8800b018100ce3a5873f0ef209d2017c027005e00cc39f804f0ca61df43bc84a90a3e03fc0b3404f8152013c02580330eb243ec0e492c3008500ce046804e805f013c961802f009e068c0c5802706e21bec0fb80891d9e003487d81a10856061c02581c9258605b433b80a90ef20c9439f82d9035e19fc04786a5013639740608033047251ac0e398070e76139c0af83ef01ba53dc07180e900fa0b047a790a3216636e476e40e380c20c9c6848e2b0ca206ec2c580e309d23eec73189b31dda3f6c7e982c111bd0376013804f03160b6433b87790152012c00681a3034210ac87d83710df61cfc0d7808f0d4a026c0448e5d018208e427383ef28d6057c0e38ecf00c2061c96184bf039205b406e83271a1238ac328858b01c613a414e82251cda3f9c13d827c81c71c6486940dd81520c94074807d202103060a980c08137079c0ed80f8811f02244d88c49077d013e0138779009e1ee408e8585011e050ca46920d077d023e2c2828a809f027402793371a9501f60478080809f009c0a1948d00fa483437d8173260636cc0af804e80fb009c07e95e2804f02a4013809d00fa1bec28a933701c21494076920d09ee0694006948d0d5e602c87f90fb0be61d0ca57944f01ba026c0d780e302fa057c254946b099103b6013807d01c24cdc1e4407d81c21de4013811d013a1fcc3dc8ba701c21de4013811d0eaa1d2c39f87b90a2a02a4289809d0ef201f4076847d06663cd47ba817b1d0103b625284a7051613dca468441082a018203ec09d0a426034481402781521de402592c30392038403e966d0df6023439f87590d4a1a3c09f90fb0322068c013804281c7018429d8d1f026d0236961802e80fb4b0c28980e10df600bc39f851b0df61de4071802f0e7e04fc87d8ba701c2012c0e4816d097e02a4192807d08fa147c24484950efa0eec0748bfd053a0e6459b8c5d0b161bc44318a63122e2caca668b0080fb0fac0d186fb0e7e06bc3bc813f0eaa43ec07082cb00fa047c046815f02ba12a43be827702dd023616586e50df606bc87d80e1009607240b68779064a36dc5fe9171044206b40a9808d02560a747b48eb91e3e049c076412b8102404208fc6570aa25e6c6db84c480fb1de42438ba900fa0ce43b4411388560832071c04b0eb21d1c0bf882d01c503a67b4901b1cde3ae478f812b07bd00be054804b02fe038c329882d008a17f4a4f802f0cee400c05f8c0a805f1d1c02580e1174e03a4ab38e5b005e3a72074c6af2b7248da071c0a9009605fc0e48043808602f69118c5d14c6024625f8c21185e303c59f809117450106054804b02fe07243bc9173067a18bc31b81f902a252dc16980bd2cda4ab437d85d90a7211f4385804102be36cc0218c5d24465c9c55c40438152010c230409f98ba488cb0140418ef202a405e8641086e038c0fb80e708de012c0bf966d255a0a6c3178151296e07e411d8223031e047c020803101d2044c2b9806105661cec29d804b02fe05b4054815b0086027c32686f3028e1e148a6891d109214aa0adcba308c22e241378b90813f012c0e480a9008619343798785123e027c5478c20813f222c32692912b76027c59c41479f3e361c7528d5f1f29044e0708194817b1de4b088cb10c121d0c3a783eb04e902a695881790152) (q (ReplayFast.packedGroup 6 0xbdc0ee810d002e00ce0218444802f0ae487583c503c2163c00b40238e5a05e4229800f08d611cc0b687110f560c242228229004611843778f6728862a341e9820901ae3132011c7ab088a1cb40bc8453057a0744003849d12661162007c6750eea00e401f87290922013423089b9001e084401a400f809a00fc3ba803908c21c4c39484911372114c2c982b500c611d43b7844707ee003c0b696d3088a0c2411486712e5a108401781d100c212742c586490dda24ccbaf88ed0faa23fc22c890710aa123c0208201230d003e0268447007e1dd401c84610e261ca424889b908a6164c15a809d06120174032800f0446089c2108659069e0ac415487290eea164c16382c90046015401982670a121434140400f80c611d439484911372114c0a587750b260ad4384890d10be2174430903b176e1f1c22c82f521be07a40ee853b001e0dcc783936e80cb018c0268475007e1ca4248803908c226e4229814b0eea02641fb87130b260ad430a890d10ba218446787c721be14a429d86b729fe4cb202ec06308ea114c04e814b088e02642228361030208a40c1818503320424440404d8dd600fc24887290eea0134ada891d122e248c467910710da01742c989b9056a528438983092da2569c4fe89f906260db41ec82a50849017601f804d2b6a248c436891d119e1bac01c872d13a2275477e972f0e2607c4b6895a7169a2dc41ec96d306b602741618457033a10941b6404d807e00e4396804d13a2275457e817903e22dc2026c4910e5226e4026809d02ae00d4017834f00c2433c48e891712462edc883886d3076018404e8bb5070a0e3405d8e7e809b1ca43ba8593058e0b2415a8491137219d40b696d300060c2458582490cb200bc0e88061177e16cc499829b178200b41db403f88a200e45c486eb148e290c03181f106122ee405496f90afa2c8a01cc03f00721bbc031804d177202a459192ef048a247460386533001013601f8a47148607c401c403f807e00e4026890510ba21245db88cf00ba019201fc039009a00fc02ec16d000500fe3778039009a0c4404e87132fca5a9c1be97e31afa00fc428886912120674885923506da17d4ad3404d80ba00e4377872d009a05e45a88385055208ac02f80b32eba2efc0da8bd310c5013602e806d009a0e12036c0390dde426c0df92ef123a21245db88cf00cb027437787e480bb00e4377806300ba2eec054909b06225cbc12b405d80ba018401c872d009a05e402f8bbf1fc614bc431404d856e0c1438980390ed61bbc0268c5d0efe247442488cf05aa0b5cbe38c8f040a04cc1ec957709fe03c445883fb102a4b9202ec0390a7a1bbc94b891f123a222c4248bb7119e14acb68888d01d61dea01cc45108d611cc377867506221c4c032844500720274b7f845305de43ac1149443151a0f4c09789dc80730194222803900c20ffc15b8311088e018c0b6805d08a602a40df804d10961272032c2d10e5a00e403083ff06360c4422380632da6027402e845301520d6c08c81bf009a53dcbbf849c80bb018c04c84750dde529c0a584d910ba21844228bb70f8e14ac44690df0a86045201cc4910e52018c23a80390af2017422c870f00ca1114b69811b013a529c0a5885d19322edc27c972b111900e620682d10e5a0c4438982b70636019422296d300da06fc038835b0072025408c8e1b03ba53dc17a8fc1176e090cb49407185a21cb4b69831b0622018c23a813506ae3db2036c063088e027404c831108ea1cb433a877502f20aa41158453026a3dbc8858f71036a13842a680af0371019618887290e5a0194210817908a624147c8885d08221162032c2b700c611d41fa876f05a208fc32888ef109611641d2849c80230194008403780c608541a781412fae00da034d3a722ba473a027c7270e0a009a021c35f2f6d001e39380190f56076c00340358e121dd424895ed246615e4186863106c20b2416383b3006a0b6408140418e262edc4678738806719640318775055216640169665024a4d2a018c5511df60e740e68138805f0d3c17e400f89221ca43ba859300420414135800e800f1dd41bf821b000d009e2f78c7925b6090200fcbb924b22eea00dc38b177100461a190270aae0dec3dc867500c6006c961826d06be0c0c0c6801f0082018400880270c8a19640178bb91776114c5a88bb50a0607fc38f8130804f17cc5fe94db07ba450a008c061006600bc0138031008614ec0084031857a0184b59927900622d645a68c670889010e43092070f8e248c8e786b709162cec22840118022020c0b285152a120c72020c55109c500ce5dc8b5116e20f0c5da401f80c64b0c26183030f7209b4813855706f600cc5dc8bbb08a62efc5a88bb507ee1bc4323924500c2007c2a88bc102ce23bc1a78b0a80671c2418187b904da409c390837b0cea018c3ba803300c2195c00f83c10aa203940418165012e02c4007813d041615c417581c501b100ce2ab840d005e0d3c0b180af041614542899351063900c624e8bef16c242941e2402f881a009c15e802f093a2fbc5b084cb214a1b041e2402f8c92162c0178447078a1112017c53d0de2226c9228b22804f10345f4847518322d7c1f88671214a093200dd0270aae0dec3dc8063013a160c068806100361c2401386db071a0a9c601847518322cb438f8111214a) (ReplayFast.packedGroup 6 0x30d40f780b5008a247c8fa40178002008c76784e90bf6006c00b402389020efa00dc0010be61c8c1b1800116d21bec22a800b0ec652742b880450179005e00085f30e46115459f8b69053a193c00b8bc726e60e9405e401780021bec22a8079206a40846ab8ba3094e0c2c0af847d0ec60be40c9400f8002115459f8c21181e122c0078bc7002e527c617858b0de25a4200bc0011842303c245845500c213a4034400f80023084607848b08aa012c0e4800f002e01a403040178002002c2a8949f09420242007c0010016115429d84e909420036a4f80bc8007000405280031a42161400780a90016003400b8a8908aa30845428c0f167e006c5d186f3248a0184a4f8090803702740528347018e015c4c990791e6a41f4906817501b60f5408582a32459005e0008003014a003c00681990152348404e80170036300c596963f050a24a443687c306de43a400ec2ff21f62e4200dc001014a000c00b800f001a0664690809d00360a14436836f05fe43ec0878b88803702940018017001e02a404e801b037e09bcb1f853d125201843e1949f24464bba00dc017001e0066005826f0a76128200bc001001e00342c28d21002a118422885a7013a22249e3811106023cb200ac00126ed003e04e800f002e11d4228801508a5005e000800f1a42027400b8c03177658fc44a892917221f0c1ca8863037e074460c401793c62ee4b1f801184de24a428187c3293e47aa007c0011a42027422a8c21181e2f1c1098a1300c2245ca4f91ee800702942dc8002800f2e4445b8b708007124437d8725013a000c0038779015226e451a81bf08f20b2c0048061001e4c8c29d80110ac623f4230849d060205ac3124011800211545d181c1185d003e02285fd0c026012004c55110ed001e000809d0e4a12440018007178e114c2b1810f11ca2dc48bc802100c1001e04e87250922000c0038001116e1152003c001013a1c94248800302961bec003933910ba2edc00485572e260e2467791ff1746042461a871d274900261098306800f124401080610c9a0e8a001c001184211d40878b9113724cb40358bba8003000400880a48003000c000809d001e018c003847517224ea40e5885117761f0c05495b5037d001e001872d06363bf4000809d001e157414c80070dd600245b880d51af636042708d6e8013001c0078001013a1574245872d1dfa018c0548009037e1bac000809d001e044400187110cea56d448e8bb71142233c17d831f2752134cad385bd1739001e000809d001e0a64001872d06363bf408884bd00c61dd423084530dde03540d8800919821c1455e4003800202740078063000611d414c845300120512001c6eb001e000404e8003238e018401285510e220de4088830913f20c5c01b84f909fa13ec0df84b313de193cada972f070e2efc48e83310bca177c9328bb7057d000e03180010dd6003c18481cb177602a4b7c81bf2e5e2d7a000c001001e072c00180190e5a005c0bc80010dd61dac007871100c62dc45dd8bbf056e122c2c5934110c5000e00e872d002e05e400086eb02da003c25e8063005e001c030800300362ed200ec72d002e05e400e802f03a200040b68061219e247c901800317822efc46d8384803b1cb400b8179000205b400c800317820aec5b84019802e0004396816d00be0184867891d0e0a05e432c80032c962dc200bc0010e5a00cc77e8017004600a41ae81f3003a19740308019219d00763968017004600a477e80010dd648ac00cc00f0e2200040b686eb123a233c39b84fb09fa1cd4491886d264a15144bf897b2d820dba00bc72d00663bf400c80010dd6003c38884bd0e4e013c915891d1092233c39b873509f2177412092db002e00d400e84b2806b2dc45858bbf056e1892019c001001e072c00086eb001e12f400c96db0046013c915891d119e317439387090e22018c1848bbb16162ed400d8bbf0f62461c245855929a2018427c85dd0a765ffc6db82408047006400086eb0ed6003c33a8063002e0c245dd8b0b1782193cada891f2e5e2d441af8bb507ee1eea00bc0010396003a000c00f00c611d4245800100121c9c22984590b1a008c22287ab088e19a400b84212d2249b437786ed00c2118424e825b0061005e01184450f56111c1af80010e4e1cb432c97b7002e0d3c3c540238002002422983090e4e3e4422c4001801e018c23a848b097a008c2108019000200d438496db0072114c01f8033093900feb6d8453097a1c2414e80270f6a116201ac0230842000414e82250032111c338806308ea0fdc3b7800f08c209f424e83a525521162000c0230842003c031847509161dbc388872d0052114c01a846106ae1bbc18882b900021f5c09d88450bba498431281b524aa127201ac019001e12f438480350073162c2c6849d004e116201ac70908421cb40148453088a408c0078019088e12f401a849d066a009c03084590cd249b201ac421001e018c23a848b00671bb4b484023801e018c23a848b0ede1c44396877502f2114c0118447002e1c2401781d1069e018424e802b0b161924376803500a611f415a8309019252544c481dd006500d632c806308ea19d43ba80972b0605a4222853b0452094200bc46100c611d4396817908a60ae437783f7001e1564388848b179205340a7831108e645a43088851246a)))) (q (q (ReplayFast.packedGroup 6 0x461a801b17822fe45f984cf0c9a191c59c853b00c230a4ba190ed181222545ce401b803600940238b38804b000461a866f2e12335437982ff21f62e7200dc0010e3230d200ac001003a00640058009013a005461a801b178208f412b87cd2fa22fc200dc00100de30d200ac001003a002c0048025002a2f1c114801b002658546174013800219cc12a80131746018437982b90c9a041a00dc009001600740128015005e00a400d83a4805f000439190cd014900a600080090016007400a8025185e1bc4077401b800209c4004401580020094339800d00ea005412b80611746089400d83a5185e092c33897d117ed009604e866f004a00a412b87cd005e00cc00a801b074a027c91180358e1a4bbc052891f05d21e5a00dc72b003500ce5da90ef177100beb1f85690e2e24ac3c797091142029437486b705b500a6339800d00522efc12a810f16e100a6378864710c6580c48b871721862ee498d90ef176900965fc864d23ca018200ec0010032002c0048b6916c600745a88025169a00bc04e803300522bc2019c00116d245041ca9711125243bcb1f8b58805f0004004800b003a2d445b4802f15e24504bf99710805f0004005801916c600745a88025169a2da4014c25513062d82012c001043d0076000801916c619cc0058b69001200340e48257013a00545a690e9122e430cb1f931b16b243bc5ab40198002002c004801916d200948d189290f8600745a8823d04ae43a41388b4c803b000400c800b16d2273c5b087150cce454c43a801d15e10096000801916d21c5400582493086454c4e791a315e22d840aa801d969a0d3c5fd84ba8033002400c960900020064335858d0016002404e90ef003a08f4028947b04ae0184112829d004a09fc1f889971069007600080090016006404e90ef0cd60d9ca3d806104e2009405d801c804b00045fb80cd1701007600e80238a9221da00ec001095a3a1a00cc0192fa2002200dc00105410066000800b0012006400e801b003219ac2c6871522ee24b48f295e500c20fbc32683b90f1a2dc200ec0190cd6163400e871522ee24b449487c30e12152424991e512b65794030855707de101c25c86ff0c9a433c061878d073e02945fd8b0a803b000400c801b978e303c7448bf68033074c000804700322e8c5c489c917010066000866b0de600646078b230e2a5c2200cc0010cd61c6c8f2806107724aa45fb400b8002111422a80090016114c00c80a502f2152421086fd2e7e118200cc0010012002c2298455088a006422c91a3125a24ac8ac8bb700364a2c210401b80021154b1081e30631006600084550ce61e5c0ee800d08421c6412e400d81e62572005c001003100260008009014a002c28380010016002405284ad0dd612ec0068b69178e006c1a78ba32c02243c323853b09d210fc617401b8002099459f80cf25dd0036000800909760294375800b0e1a003400d8b512e662c2a00dc00901ea0292006c70d0dd60d3c00696030cde2d440458b4c801b1934323806100be2efc0458b9a8017000400480a50152006c25d834700160034610926f16bd006e00080a9001202942568455088a1084b9f829d08c2028c0bf980d03a9003600080a9064a002405286eb09760d1c005800d16d22cfc5d183112e5d00369d5926f04920e22005c0010dd624ac49488cf0f864ecc977922b01022cfc57e8ccb22c10026000800900161cb4001800d003311540378444801b00040068b69003600641349617185d0066000801916d1006e0008b6923fe006661a822901ee33bc08481e30e3a40a2006c06f0032199c0069710803300040378b5f0e5a12442dc801920e61e6c8bc855300c200845a64019a2822bc442184f3191100368ff8b628013000400584bd0e5a000c0b6824900122f1c229866f092216e400682f116e2245c01080610a064e9a006c00108a61bcc5e382b706020bc465e8845014d0026000800b0e5a000c1248725015204b40068b3f08422bf4337871907720024030400d8002002c39680030e4a04b4124829d001a1154230866f2b09003600080a900161cb40018725025a092400690d117450036327829d044a19bc0068045036a30c412394891051003638c809e80171cb4001800f00320924337800b002202a42108b23165a1c5c137800d0102527c04f4011abd22ee45dd84530022462200cc72d0006003c00c806f16b22d7c691826f231213cc494949f0f86218c5b0401988a213742228717278208a449490e522bd005e3cb8458801b0064007400b801e0924337800b08ea300c5dd864f0e2e580c66a86f30039002e124800f0016114426e871727821f1449681dd22b21e5c9458458801700040078249001608fc8de800d00c1002e00782490cde005c00584530ef20b141a3817f051e09e2005d1bd04de01845dc85510015005e007853b001657a45dc84530a061c5ca4f8289177d002e00584a0801f00046108c0f0916115400780a9178e1c7c15e801709d2430400084550de61bc45d181d1185d005e0008c0f08aa527c6f28c2e801f00046108455167e003c2ab922f1d9e13a400b804b27de2f1a00bc00118423b3c0308b3f0df612fc00d8c350e461e5c2fd80172cda083cb4383eb01ce18f436a8190803700045b483f508aa193c477401780022da476784e900c2115459f8c21002e) (q (ReplayFast.packedGroup 6 0x4e203862d0926152437d8018801b001c37d80050cf200c40108659055208acbdb800d1966004c24995e505ce101c88e80450033460c25c4013800a0084bdb81dd001a00940258013000e003c00c801f026e0c040fe4021804a00140258013000e0084a4f91e5001e007400f8033a4465e8a010c0050096004c13283570062001c33c80212bca0f9c4ad8641006614542898521052a0daa019c0310042449c0034031804a001402580070a92006c0074021804a00140258007001e006400e80210101009600388772c120014025853b0aa20184012921b00510096000853b002600140258455178e2e8c07b89650461004e00080070df600140258013084600942858491039e21dc9e5853b00c200a422a8bc7005f028459f4029800e00a4229847508421ebc84c844723fe1162014c007274e245c8618c891776244c21491ff17690096003801308460014025800f0032486c00e801f00420204a4f8983166d008600080050096001c007801f22a6094c2ab8ba71d9e09cc0de85fb07d6065200fc011000d0076005845304a6108200cc005003e1c5c00c800b08a61e6415e892924364394a508420803714ec2a8801f00c21c5c00e861b0032002c23a879909164b1a00cc26f19122eea009c0050096001c00c80130dae1c2c391801b2906512c010800f0a76018400f801d0cce11641378c1a803f0004171401d980a11d45c28bba80371c8c28a85130a423752009c0190df619e400985150a26148400d92ab00b649c200dc06708561d7a009c6790025006637d86790e4a142c009c66304160ab4955400988c2119c0ad40078002001405280070012012c866400d80be04a2004c001000e115425d80a50dd612b404e8009001a303c00c82a1068e30842c28ba31bce0352006c001000e02948668001000e003461084bd0012027422a84bb014a1bac5448179068e004c12b8ba303be018427482450a4624744918069185e052442488cf10da1af4187829e801b000425e800708aa0294002867923ca0184867891d00320034b65825717465794122862d300230ba00cc001014a001c866401380021544003845509760294256800502f20d1c062825717460e741228c2e801300042ab801b0002155c04e800708aa12ec05284ad2546348461084bd092205c461a870f00120184274864d219e01ec48f891d178e222c4248bb7119e0d1c5d190cb083a00ea004c55114d2281421e821d0fc5001e052870d00121244003855700261bac00c8389003a4a8c0b88c1b0cce46944e797090c9a306412b805f00c1007600085570037514cb8740198026001c00480a5000a012cb04801900021bac86b855f2f462ed200cc001000a012c37585571d9e07ac030803d0c9a4692009c001000e029400280190002155c04e82dd0ad60ca2003c001014a1c342568007275624ac4988849176e233c436801303da1354230836d06de1bbc29590cb199201249d24013800202942838007814a0014003804b0026018452a90ce800f00040528547119e12ec00d84ad000a02743c7825701524d5c1a785dd1992001a00dc009014a0014b0493ab12521f0c00d878f219e095c2fc80608037000405280092c1202749d5893110da24ac5db892d111e15242b684bd0e1a12b400284470cda006c03a96cb00c2118426a831b01720dbc9d28be71ee5006e00085070149002600080a50012002c00d93ab125624a45db918d0542000422884750b0a00741fb83f5088e3b3c030401d80020274278845326ee4ea4230401b8002002405280050033012c283400b800211442ab84dd254602aa004c0a50016018486789172186002400c8d05275500660008009014a002c03090cf123e20bc32684bb0dd61c342568005009600642ab95e9174e01dcb0191a51a1218740808709069e342c00d83ab1c5e1c1c01e401b871e511c0c84019a19e245c88390c327c2007a004c0a5001601848678917220e430c00285490926002400c804b0a66155c96b93e11769006600081fb27550026000877708064ffc2cc81fb0011002e8f280010016004c00ac5571d9e2e9a009c001000a096c05286eb0e1a12b42a3801304ca00c452a922a8027000446788c50aa2029437584ad000a0aa41159357015a60d42ee962d218d002e00080a5000a012c03a81791a0a00263c78256800b0004004800b0032007400a801b0ce600140068013004a46b449487c310c62cdc32980290bde07d425686a9017e4952014c797293a0112012c66f00721acc01a40138002002400e801500660004004800b0032007400a801b0ce600140068b3f002612b4052817f0dd65924b9740138002002c0048019003a005400d8673000a003459f864f0f2e077440c88350f8620ac61881b5008a47ba002c0010012002c00c801d002a006c3398025178e00bc0098029185e01843788005092e2fda002c575000900be00080090016007400a80190036009401780338ce25fcc5fb402f80020024005801d002a006400d8025167e00bc5e380010c9e0e54b008835174620640d381dd00b100963b5866f004a00dc5f9822523ca018401c86b30d761c5c97783a7006500e6337970904ba1bac0ee8286806f19bc4658b0a804b19bc33980250052018432687190772580c5b886f104aa2efa014c54b00e500965fc84cf0c9a14ec03980608037) (ReplayFast.packedGroup 4 0xcaa012c00504560aa418087190d6e440c14b844680431c640108d9d0ab6122c05b970112521e6a010c3010e32214c9d28851012614748b4401f800200140258007001a004c00c82b70012129c29d80610df61cb422a8bc7001e16e407b864d0de64e14bb08725060213b4677889b10a2088c8458109022e2cfc1ed82f309de0774bd9401980022e8c2308b7108ce3222004c001000a006411582a9047e0184003800d0026012c33c8877001e009400f80210efa097c1c3846f00120adc6668451001611d438b832f0f96024c8e9957b11164e943ed8176804300040038877000a0aa41158025003e12fc010845108ea127423082bd0e2e122c40a9714804b196437d834f005a00ac13382b10b52186200cc005000e0034009804b003221dc007801f003a008603098431306000471580d318310066002804b000e01143be85fd0736006415582ad07d603640b38413059a0b84a404019800e0014006867904be004c32980450efa00640108797072e0e6c43b80250346062c9318486804b0094a848164804b5f0411b8260804317f402286530df60a3488e81a92336173c39186dd10ee0eb4240802680330e6c37d84270032466c1f58164803319046e097c12cc9004e33c854923ca5d14af282e712b61904204818b05665ecc009911d0089))) (q (ReplayFast.packedGroup 3 0x168a00ac0070012527c2a88005001a004c02596fd10ee003c0088015003a005c29340158002005200bc7c3072a0b92004c001000a001c006801300960184004853b002e006422a8bc7001e073c0174019802e00240308005000e0034009804b0a76001c002801b039e00a200bc0010012129c29d8061000a001c0068013009605b400c801f002e2eec22980110c9a1bcc38c80cb23264da45e08bb50aae05c200bc001003e00140258007001a004c00c82b7001214ec03084bf02da333423a80210dea009424e8421008a1944aff822729ee217c0d5801680431c64010852b02b2211430e86212186441c3eb87950a3a) (q (ReplayFast.packedGroup 1 0x1cb400280230005001600380090aa221dc002804b002a001c004949f001a004c0078011006611d423082bd093a114400587190b161bd42459701124a) (ReplayFast.packedGroup 0 0x8005000e1cb400182a1000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39440 : (runProg 6 (evenMask 217) (s39440,get4 s39440 0) p39440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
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
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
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
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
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
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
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
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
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
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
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
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h48 h64 h71 h74 h77 h78 h91 h96 h106 h112 h120
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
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
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39440 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3427,(R (R Z7596 u30 30) u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z982 4),Z4398,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z5752,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2705 120),(R Z6744 u74 74),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z169 68),Z3645,(R Z7763 u30 30),(R u68 Z169 68)⟩,⟨(R Z1155 u31 31),(R (R Z4667 u48 48) u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u120 Z2066 120),(R Z6054 u71 71),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u117 Z2846 117),(R (R Z6998 u30 30) u71 71),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z3839,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 (R u27 Z1395 27) 32),Z5087,(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R (R Z2265 u42 42) u48 48),(R Z6314 u31 31),(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7204,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z723,(R (R Z4164 u48 48) u112 112),Z723,Z723⟩,⟨(R u65 Z1698 65),(R (R Z5366 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2448 u112 112),(R Z6529 u64 64),(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7394 u64 64) u77 77),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3498,(R (R Z7643 u30 30) u31 31),(R u65 Z24 65)⟩,⟨Z1018,Z4492,Z1018,Z1018⟩,⟨Z1948,(R (R Z5822 u48 48) u112 112),Z1948,Z1948⟩,⟨(R u53 Z2732 53),(R (R Z6839 u30 30) u31 31),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3719,(R Z7826 u64 64),(R Z249 u14 14)⟩,⟨(R u32 Z1190 32),Z4698,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2128 121),(R Z6122 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u120 Z2903 120),(R (R (R Z7059 u31 31) u74 74) u77 77),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R Z544 u91 91),Z3878,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5146,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2316,Z6370,Z2316,Z2316⟩,⟨(R u121 Z3026 121),(R Z7237 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u78 Z785 78),Z4210,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1765,(R (R Z5401 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2581,(R Z6558 u30 30),Z2581,Z2581⟩,⟨Z3243,Z7466,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3548,(R Z7681 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1082,Z4592,Z1082,Z1082⟩,⟨Z1973,Z5866,Z1973,Z1973⟩,⟨(R u117 Z2751 117),(R (R Z6907 u30 30) u71 71),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z304,Z3743,Z304,Z304⟩,⟨(R u57 Z1253 57),Z4938,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2193,Z6189,Z2193,Z2193⟩,⟨(R u57 Z2926 57),(R (R Z7127 u64 64) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4068,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1498 u77 77),Z5182,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6426,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3085,(R Z7263 u31 31),Z3085,Z3085⟩⟩,⟨⟨Z888,Z4250,Z888,Z888⟩,⟨Z1816,(R (R Z5567 u48 48) u112 112),Z1816,Z1816⟩,⟨Z2635,(R Z6626 u64 64),Z2635,Z2635⟩,⟨Z3323,(R Z7513 u31 31),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3595,(R Z7722 u64 64),(R u4 Z153 4)⟩,⟨Z1119,Z4626,Z1119,Z1119⟩,⟨Z2009,(R Z5990 u30 30),Z2009,Z2009⟩,⟨(R u117 Z2787 117),(R (R Z6945 u64 64) u71 71),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3793,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,(R (R Z5036 u48 48) u112 112),Z1325,Z1325⟩,⟨Z2224,(R (R Z6253 u30 30) u77 77),Z2224,Z2224⟩,⟨(R u121 Z2942 121),(R (R Z7171 u64 64) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4126,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5292 u48 48) u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2416,Z6482,Z2416,Z2416⟩,⟨Z3101,(R Z7303 u77 77),Z3101,Z3101⟩⟩,⟨⟨(R u27 Z928 27),Z4296,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u68 Z1854 68),Z5695,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2674,(R Z6688 u64 64),Z2674,Z2674⟩,⟨Z3380,Z7567,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R Z7611 u64 64),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),Z4412,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),(R (R Z5797 u48 48) u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2710 120),(R Z6754 u30 30),(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u68 Z173 68),Z3674,(R (R Z7768 u30 30) u64 64),(R u68 Z173 68)⟩,⟨Z1162,(R (R Z4671 u48 48) u112 112),Z1162,Z1162⟩,⟨Z2083,(R (R Z6066 u31 31) u71 71),Z2083,Z2083⟩,⟨(R u120 Z2891 120),(R (R Z7015 u64 64) u71 71),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z493,Z3859,Z493,Z493⟩,⟨(R u32 (R u27 Z1401 27) 32),Z5107,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨(R u106 Z2270 106),Z6330,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7214 u64 64),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z738,Z4178,Z738,Z738⟩,⟨Z1724,(R (R Z5383 u48 48) u112 112),Z1724,Z1724⟩,⟨(R Z2452 u112 112),(R (R Z6533 u30 30) u31 31),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3205,Z7423,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R Z7647 u30 30),(R u65 Z28 65)⟩,⟨(R u53 Z1038 53),Z4512,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1957,(R (R Z5838 u48 48) u112 112),Z1957,Z1957⟩,⟨(R u117 Z2738 117),(R Z6854 u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3725,(R Z7832 u64 64),(R u78 Z262 78)⟩,⟨(R u120 Z1212 120),Z4706,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2173 106),(R Z6138 u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u120 Z2907 120),(R (R Z7086 u31 31) u74 74),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u4 Z551 4),Z3882,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5163,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2321,Z6394,Z2321,Z2321⟩,⟨(R u121 Z3037 121),Z7242,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4222,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,Z5411,Z1788,Z1788⟩,⟨Z2600,(R (R Z6566 u30 30) u64 64),Z2600,Z2600⟩,⟨Z3256,Z7476,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3566,(R (R Z7688 u30 30) u31 31),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1100 u30 30),(R (R Z4596 u48 48) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1977,Z5903,Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R (R Z6916 u64 64) u71 71),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3763,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),Z4950,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,Z6206,Z2204,Z2204⟩,⟨(R u121 Z2930 121),(R (R Z7135 u30 30) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z612,Z4092,Z612,Z612⟩,⟨Z1533,Z5191,Z1533,Z1533⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z6446 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,⟨Z3089,(R Z7277 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z895,Z4266,Z895,Z895⟩,⟨(R u4 Z1825 4),Z5576,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2647,Z6638,Z2647,Z2647⟩,⟨Z3339,(R (R Z7522 u30 30) u31 31),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3615,(R Z7731 u64 64),(R u4 Z157 4)⟩,⟨Z1125,Z4646,Z1125,Z1125⟩,⟨(R Z2027 u71 71),Z6006,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R u53 Z2818 53),(R (R Z6970 u64 64) u71 71),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,Z3799,Z387,Z387⟩,⟨(R Z1337 u74 74),(R (R Z5041 u48 48) u112 112),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2234,(R Z6270 u77 77),Z2234,Z2234⟩,⟨Z2946,(R (R Z7178 u30 30) u77 77),Z2946,Z2946⟩⟩,⟨⟨(R u78 (R (R Z703 u74 74) u77 77) 78),Z4135,(R u78 (R (R Z703 u74 74) u77 77) 78),(R u78 (R (R Z703 u74 74) u77 77) 78)⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z5297 u48 48) u112 112),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2420,(R Z6492 u64 64),Z2420,Z2420⟩,⟨Z3105,(R Z7340 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z950,Z4308,Z950,Z950⟩,⟨(R u68 Z1862 68),(R (R Z5725 u48 48) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2690,(R Z6708 u64 64),Z2690,Z2690⟩,⟨Z3386,Z7576,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,Z7627,(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),Z4420,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1931,Z5806,Z1931,Z1931⟩,⟨(R u53 Z2723 53),Z6787,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3686,(R (R Z7786 u31 31) u64 64),(R u1 Z180 1)⟩,⟨Z1177,Z4682,Z1177,Z1177⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6090 u71 71),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u120 Z2895 120),(R (R Z7030 u64 64) u71 71),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u27 Z512 27),Z3863,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u32 Z1407 32),Z5127,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2278,(R Z6346 u64 64),Z2278,Z2278⟩,⟨(R u57 Z3002 57),Z7220,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z753 u71 71) u77 77),Z4185,(R (R Z753 u71 71) u77 77),(R (R Z753 u71 71) u77 77)⟩,⟨(R u106 Z1740 106),(R (R Z5390 u48 48) u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6541 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3209,(R Z7435 u31 31),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R (R Z7651 u30 30) u64 64),(R u65 Z32 65)⟩,⟨(R u117 Z1059 117),(R (R Z4526 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1963,(R (R Z5844 u48 48) u112 112),Z1963,Z1963⟩,⟨(R u117 Z2742 117),(R Z6873 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3730,(R Z7848 u64 64),(R u78 Z269 78)⟩,⟨(R u120 Z1224 120),Z4726,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2183 106),(R Z6158 u74 74),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u120 Z2911 120),(R Z7104 u74 74),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u4 Z560 4),Z3886,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1473 u31 31),Z5169,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2342,Z6406,Z2342,Z2342⟩,⟨Z3072,(R (R Z7248 u30 30) u31 31),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z851 65),Z4230,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1799,(R (R Z5525 u48 48) u112 112),Z1799,Z1799⟩,⟨Z2607,(R Z6590 u31 31),Z2607,Z2607⟩,⟨Z3261,(R Z7492 u31 31),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3574,(R Z7699 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,Z4614,Z1105,Z1105⟩,⟨Z1995,Z5962,Z1995,Z1995⟩,⟨(R u53 Z2763 53),(R (R Z6928 u71 71) u77 77),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3780,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1288,Z5000,Z1288,Z1288⟩,⟨Z2214,Z6226,Z2214,Z2214⟩,⟨(R u121 Z2934 121),(R (R Z7143 u31 31) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4104,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1544,(R (R Z5228 u48 48) u112 112),Z1544,Z1544⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z6454 u30 30),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,⟨Z3093,Z7288,Z3093,Z3093⟩⟩,⟨⟨Z908,(R (R Z4285 u48 48) u112 112),Z908,Z908⟩,⟨(R u4 Z1833 4),(R (R Z5680 u48 48) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2659,(R Z6652 u64 64),Z2659,Z2659⟩,⟨Z3353,(R (R Z7538 u31 31) u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3625,(R (R (R Z7740 u30 30) u31 31) u64 64),(R u68 Z161 68)⟩,⟨Z1129,(R (R Z4652 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2034,(R Z6026 u64 64),Z2034,Z2034⟩,⟨(R u53 Z2822 53),(R (R Z6981 u64 64) u71 71),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z396 1),Z3805,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u27 Z1349 27),(R (R Z5066 u48 48) u112 112),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2238,(R (R Z6290 u64 64) u77 77),Z2238,Z2238⟩,⟨(R u57 Z2951 57),(R Z7185 u77 77),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z707,Z4146,Z707,Z707⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R Z5333 u48 48) u112 112),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2440,(R Z6498 u31 31),Z2440,Z2440⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7350 u77 77),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z967 u91 91),Z4312,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u53 Z1874 53),(R (R Z5733 u48 48) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2694,(R (R Z6721 u30 30) u71 71),Z2694,Z2694⟩,⟨Z3413,Z7580,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z7634 u31 31),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z4486 u48 48) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R (R Z5817 u48 48) u112 112),Z1939,Z1939⟩,⟨(R u53 Z2727 53),(R Z6828 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3692,Z7805,(R u65 Z208 65)⟩,⟨(R Z1181 u71 71),Z4689,(R Z1181 u71 71),(R Z1181 u71 71)⟩,⟨(R u121 Z2121 121),(R Z6102 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u120 Z2899 120),(R (R Z7036 u64 64) u71 71),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z532,Z3874,Z532,Z532⟩,⟨(R (R Z1441 u91 91) u96 96),Z5135,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7229 u31 31),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z758,Z4192,Z758,Z758⟩,⟨(R u106 Z1749 106),Z5396,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6549 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7450 u30 30),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3540,(R (R Z7659 u31 31) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z4536,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1969,(R (R Z5851 u48 48) u112 112),Z1969,Z1969⟩,⟨(R u117 Z2747 117),(R (R (R Z6900 u64 64) u71 71) u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z290,Z3737,Z290,Z290⟩,⟨(R u57 Z1242 57),Z4905,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6170 u77 77),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2918 57),(R Z7115 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4052,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1484,(R (R Z5173 u48 48) u112 112),Z1484,Z1484⟩,⟨(R Z2347 u77 77),(R Z6414 u31 31),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R Z3077 u64 64),(R (R Z7256 u30 30) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z879,Z4242,Z879,Z879⟩,⟨Z1808,(R (R Z5552 u48 48) u112 112),Z1808,Z1808⟩,⟨Z2611,Z6606,Z2611,Z2611⟩,⟨(R u120 Z3295 120),(R Z7503 u31 31),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3589,Z7713,(R u4 Z146 4)⟩,⟨Z1115,Z4620,Z1115,Z1115⟩,⟨Z2003,Z5978,Z2003,Z2003⟩,⟨(R u120 (R u117 Z2783 117) 120),(R (R Z6937 u31 31) u71 71),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z352 4),Z3787,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1312,Z5009,Z1312,Z1312⟩,⟨Z2220,(R Z6238 u77 77),Z2220,Z2220⟩,⟨(R u121 Z2938 121),(R Z7160 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z624 u14 14),Z4118,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1593,(R (R Z5278 u48 48) u112 112),Z1593,Z1593⟩,⟨Z2412,Z6462,Z2412,Z2412⟩,⟨Z3097,(R Z7292 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z915,Z4290,Z915,Z915⟩,⟨(R u4 Z1838 4),(R (R Z5690 u48 48) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2663,(R Z6670 u64 64),Z2663,Z2663⟩,⟨Z3372,Z7561,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3637,(R Z7756 u30 30),(R u68 Z165 68)⟩,⟨Z1141,(R (R Z4662 u48 48) u112 112),Z1141,Z1141⟩,⟨(R (R Z2056 u48 48) u56 56),(R (R Z6038 u71 71) u77 77),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6986 u71 71),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z427 65),Z3830,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1365 27),Z5076,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2242,Z6302,Z2242,Z2242⟩,⟨(R u121 Z2974 121),(R Z7193 u31 31),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z714,Z4160,Z714,Z714⟩,⟨(R u1 Z1663 1),(R (R Z5356 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z6514,Z2444,Z2444⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7363 u31 31) u77 77),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4393 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),Z5738,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2700,(R (R Z6730 u64 64) u71 71),Z2700,Z2700⟩,⟨Z3420,(R Z7587 u64 64),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R Z7597 u31 31),(R u1 Z5 1)⟩,⟨(R u4 Z984 4),Z4400,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),(R (R Z5789 u48 48) u112 112),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2706,(R Z6745 u74 74),Z2706,Z2706⟩⟩,⟨⟨(R u68 Z170 68),Z3647,(R (R Z7765 u30 30) u64 64),(R u68 Z170 68)⟩,⟨Z1156,(R (R Z4668 u48 48) u112 112),Z1156,Z1156⟩,⟨(R u120 Z2068 120),(R Z6058 u71 71),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2847 117),(R (R (R Z7000 u30 30) u64 64) u71 71),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3841,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u27 Z1396 27),Z5103,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2266 u42 42),Z6318,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2979 121),(R Z7205 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z729 u31 31),Z4166,(R Z729 u31 31),(R Z729 u31 31)⟩,⟨(R u65 Z1700 65),Z5367,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2449 u112 112),(R Z6530 u64 64),(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7396 u64 64) u77 77),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3500,(R Z7644 u30 30),(R u65 Z25 65)⟩,⟨Z1023,Z4496,Z1023,Z1023⟩,⟨Z1949,Z5827,Z1949,Z1949⟩,⟨(R u53 Z2735 53),(R Z6845 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3721,Z7827,(R Z250 u14 14)⟩,⟨(R u32 Z1193 32),Z4700,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u106 Z2163 106),(R Z6126 u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u120 Z2904 120),(R Z7071 u74 74),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R Z545 u91 91),Z3879,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1446 u96 96),(R (R Z5158 u48 48) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2318,Z6374,Z2318,Z2318⟩,⟨(R u121 Z3027 121),(R Z7238 u30 30),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u78 Z786 78),Z4212,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1770,(R (R Z5402 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2582,(R Z6561 u30 30),Z2582,Z2582⟩,⟨Z3244,Z7471,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3550,(R Z7684 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R Z4593 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1974,Z5868,Z1974,Z1974⟩,⟨(R u117 Z2752 117),(R (R Z6908 u31 31) u71 71),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z306,Z3745,Z306,Z306⟩,⟨(R u57 Z1254 57),Z4941,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,(R Z6193 u30 30),Z2194,Z2194⟩,⟨(R u57 Z2927 57),(R (R (R Z7128 u30 30) u31 31) u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4076,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1499 u77 77),Z5185,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6430,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3086,(R (R Z7264 u31 31) u64 64),Z3086,Z3086⟩⟩,⟨⟨Z890,Z4252,Z890,Z890⟩,⟨Z1817,(R (R Z5569 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2639,(R Z6628 u64 64),Z2639,Z2639⟩,⟨Z3331,Z7515,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,Z7724,(R u4 Z154 4)⟩,⟨Z1121,Z4628,Z1121,Z1121⟩,⟨Z2024,(R Z5994 u31 31),Z2024,Z2024⟩,⟨(R u117 Z2788 117),(R Z6955 u71 71),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3794,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,(R (R Z5037 u48 48) u112 112),Z1329,Z1329⟩,⟨Z2225,(R (R Z6254 u30 30) u77 77),Z2225,Z2225⟩,⟨(R u121 Z2943 121),(R (R Z7172 u64 64) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 (R (R Z699 u74 74) u77 77) 78),Z4128,(R u78 (R (R Z699 u74 74) u77 77) 78),(R u78 (R (R Z699 u74 74) u77 77) 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5293 u48 48) u112 112),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2417,Z6486,Z2417,Z2417⟩,⟨Z3102,(R Z7304 u77 77),Z3102,Z3102⟩⟩,⟨⟨(R u27 Z935 27),Z4302,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1857 68),Z5697,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2680,(R Z6700 u64 64),Z2680,Z2680⟩,⟨Z3382,(R Z7568 u30 30),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3462,(R Z7617 u64 64),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),Z4414,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1919,(R (R Z5799 u48 48) u112 112),Z1919,Z1919⟩,⟨Z2716,(R Z6755 u31 31),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z174 68),Z3675,(R (R Z7775 u31 31) u64 64),(R u68 Z174 68)⟩,⟨Z1164,(R (R Z4672 u48 48) u112 112),Z1164,Z1164⟩,⟨(R u57 Z2095 57),(R Z6070 u71 71),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2892 120),(R Z7019 u71 71),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z500,Z3860,Z500,Z500⟩,⟨(R u27 Z1403 27),(R (R Z5108 u48 48) u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u106 Z2271 106),Z6334,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z2999,Z7216,Z2999,Z2999⟩⟩,⟨⟨Z741,Z4180,Z741,Z741⟩,⟨(R Z1734 u42 42),Z5387,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6534 u30 30) u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3206,(R Z7424 u30 30),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R Z7648 u30 30),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),Z4520,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1959,(R (R Z5840 u48 48) u112 112),Z1959,Z1959⟩,⟨(R u117 Z2739 117),Z6860,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3726,Z7837,(R u78 Z263 78)⟩,⟨(R u120 Z1215 120),Z4708,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u106 Z2174 106),(R Z6142 u74 74),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u120 Z2908 120),(R Z7091 u74 74),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u4 Z554 4),Z3883,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1470 u30 30) u31 31),Z5164,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2322,(R Z6398 u64 64),Z2322,Z2322⟩,⟨(R u121 Z3039 121),Z7243,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4224,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5415,Z1789,Z1789⟩,⟨Z2601,(R (R Z6568 u30 30) u64 64),Z2601,Z2601⟩,⟨Z3258,(R Z7478 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3568,(R Z7694 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1101 u30 30),Z4602,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1982,(R Z5914 u30 30),Z1982,Z1982⟩,⟨(R u53 Z2760 53),(R (R Z6917 u71 71) u77 77),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3775,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),Z4951,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z6210,Z2207,Z2207⟩,⟨(R u121 Z2931 121),(R (R (R Z7136 u30 30) u64 64) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z615,(R (R Z4094 u48 48) u112 112),Z615,Z615⟩,⟨(R u78 Z1534 78),Z5192,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u78 Z2383 78),(R Z6448 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3090,Z7280,Z3090,Z3090⟩⟩,⟨⟨Z897,Z4268,Z897,Z897⟩,⟨(R u4 Z1827 4),Z5586,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2648,Z6642,Z2648,Z2648⟩,⟨Z3341,(R Z7528 u30 30),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3616,(R (R Z7733 u30 30) u31 31),(R u4 Z158 4)⟩,⟨Z1126,Z4648,Z1126,Z1126⟩,⟨(R Z2028 u71 71),Z6014,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R u53 Z2819 53),(R (R Z6972 u30 30) u71 71),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3800,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1338 u74 74),Z5059,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2235,(R Z6274 u77 77),Z2235,Z2235⟩,⟨(R u57 Z2947 57),(R (R Z7179 u31 31) u77 77),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z4136,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u32 Z1623 32),Z5302,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2421,(R Z6493 u30 30),Z2421,Z2421⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7342 u64 64) u77 77),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z956,Z4309,Z956,Z956⟩,⟨(R u68 Z1863 68),Z5726,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2691 u56 56),(R Z6710 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3388,(R Z7577 u64 64),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R Z7629 u64 64),(R u1 Z16 1)⟩,⟨(R u68 Z1006 68),Z4478,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1933,Z5808,Z1933,Z1933⟩,⟨(R u53 Z2724 53),Z6803,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3689,(R (R Z7793 u31 31) u64 64),(R u1 Z186 1)⟩,⟨(R Z1178 u71 71),Z4684,(R Z1178 u71 71),(R Z1178 u71 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6094 u71 71),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u120 Z2896 120),(R Z7031 u71 71),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z515,Z3866,Z515,Z515⟩,⟨(R u32 Z1413 32),(R (R Z5131 u48 48) u112 112),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u106 Z2282 106),(R Z6348 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7224,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z754 u77 77),Z4186,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u106 Z1743 106),Z5391,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6542 u30 30),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3211,Z7441,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3536,(R Z7653 u31 31),(R u65 Z33 65)⟩,⟨(R u117 Z1062 117),(R (R Z4528 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1965,(R (R Z5845 u48 48) u112 112),Z1965,Z1965⟩,⟨(R u117 Z2743 117),Z6878,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3732,Z7849,(R u78 Z274 78)⟩,⟨(R Z1229 u96 96),Z4728,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z6162 u74 74),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u57 Z2914 57),(R (R Z7106 u64 64) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),Z3903,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1474,Z5170,Z1474,Z1474⟩,⟨(R Z2344 u77 77),Z6407,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R Z3073 u64 64),(R Z7249 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z859,Z4232,Z859,Z859⟩,⟨Z1802,Z5530,Z1802,Z1802⟩,⟨Z2608,(R Z6594 u31 31),Z2608,Z2608⟩,⟨Z3263,(R Z7500 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3575,(R Z7702 u31 31),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1108,Z4616,Z1108,Z1108⟩,⟨Z1998,(R Z5966 u77 77),Z1998,Z1998⟩,⟨(R u120 (R u117 Z2780 117) 120),(R (R Z6929 u71 71) u77 77),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3783,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R (R Z5005 u48 48) u112 112),Z1302,Z1302⟩,⟨Z2215,(R Z6230 u64 64),Z2215,Z2215⟩,⟨(R u121 Z2935 121),(R (R (R Z7144 u31 31) u64 64) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4110,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u78 Z1545 78),Z5234,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z6456 u30 30),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,⟨Z3094,(R Z7289 u64 64),Z3094,Z3094⟩⟩,⟨⟨Z911,(R (R Z4286 u48 48) u112 112),Z911,Z911⟩,⟨(R u4 Z1834 4),Z5685,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2660,Z6654,Z2660,Z2660⟩,⟨Z3355,Z7548,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3632,(R Z7745 u30 30),(R u68 Z162 68)⟩,⟨Z1132,(R (R Z4653 u48 48) u112 112),Z1132,Z1132⟩,⟨(R Z2052 u48 48),(R Z6028 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6982 u30 30) u71 71),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3806,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u27 Z1362 27) u31 31),Z5070,(R (R u27 Z1362 27) u31 31),(R (R u27 Z1362 27) u31 31)⟩,⟨Z2239,(R (R Z6292 u64 64) u77 77),Z2239,Z2239⟩,⟨(R u57 Z2953 57),(R (R Z7187 u64 64) u77 77),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z709,Z4148,Z709,Z709⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5339,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2441,Z6502,Z2441,Z2441⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7352 u64 64) u77 77),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z968 u91 91),Z4374,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1877 53),(R (R Z5735 u48 48) u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 Z2697 120),(R (R Z6722 u31 31) u71 71),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3415,Z7581,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z7640,(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R (R Z4487 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,(R (R Z5818 u48 48) u112 112),Z1942,Z1942⟩,⟨(R u53 Z2728 53),(R Z6830 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z225 u71 71) u77 77),Z3696,Z7812,(R (R Z225 u71 71) u77 77)⟩,⟨Z1182,Z4690,Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z6106 u74 74) u77 77),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2900 120),(R Z7038 u74 74),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R Z540 u91 91),Z3875,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5136,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2299,(R Z6361 u30 30),Z2299,Z2299⟩,⟨(R u57 Z3013 57),Z7230,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u32 Z764 32),Z4198,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u106 Z1752 106),(R (R Z5397 u48 48) u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2560,(R Z6550 u30 30),Z2560,Z2560⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7452 u30 30) u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3543,(R Z7666 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),Z4544,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1970,(R (R Z5852 u48 48) u112 112),Z1970,Z1970⟩,⟨(R u117 Z2748 117),(R (R Z6901 u71 71) u77 77),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z301,Z3738,Z301,Z301⟩,⟨(R u57 Z1245 57),(R (R Z4914 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 (R Z2188 u74 74) 106),Z6174,(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u57 Z2920 57),(R (R Z7117 u64 64) u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4056,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1495,(R (R Z5175 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2348,(R Z6416 u31 31),Z2348,Z2348⟩,⟨(R Z3078 u64 64),(R Z7258 u31 31),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z882,Z4244,Z882,Z882⟩,⟨Z1813,(R (R Z5559 u48 48) u112 112),Z1813,Z1813⟩,⟨Z2613,Z6610,Z2613,Z2613⟩,⟨(R u120 Z3301 120),Z7508,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3591,Z7715,(R u4 Z147 4)⟩,⟨Z1116,(R (R Z4621 u48 48) u112 112),Z1116,Z1116⟩,⟨Z2004,Z5982,Z2004,Z2004⟩,⟨(R u117 Z2784 117),(R Z6940 u71 71),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3789,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1314 u30 30),Z5010,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2221,(R Z6242 u77 77),Z2221,Z2221⟩,⟨(R u121 Z2939 121),(R (R Z7162 u64 64) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4120,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1594,Z5282,Z1594,Z1594⟩,⟨Z2413,Z6466,Z2413,Z2413⟩,⟨Z3098,(R Z7296 u77 77),Z3098,Z3098⟩⟩,⟨⟨Z916,Z4291,Z916,Z916⟩,⟨(R u68 Z1848 68),(R (R Z5691 u48 48) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,(R Z6672 u64 64),Z2665,Z2665⟩,⟨Z3373,Z7562,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3641,(R (R Z7758 u30 30) u64 64),(R u68 Z166 68)⟩,⟨Z1148,(R (R Z4664 u48 48) u112 112),Z1148,Z1148⟩,⟨(R u120 Z2059 120),(R Z6042 u71 71),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u117 Z2843 117),(R Z6989 u71 71),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3833,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u27 Z1366 27) u31 31),Z5080,(R (R u27 Z1366 27) u31 31),(R (R u27 Z1366 27) u31 31)⟩,⟨Z2250,Z6306,Z2250,Z2250⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7198,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z716,(R (R Z4161 u48 48) u112 112),Z716,Z716⟩,⟨Z1680,Z5357,Z1680,Z1680⟩,⟨Z2445,Z6521,Z2445,Z2445⟩,⟨Z3158,(R (R Z7367 u31 31) u77 77),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4394 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),Z5740,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2701,(R Z6734 u74 74),Z2701,Z2701⟩,⟨Z3422,(R (R Z7588 u30 30) u31 31),Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3443,(R Z7599 u31 31),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),Z4402,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z5794,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2707,(R (R Z6747 u64 64) u74 74),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z171 68),Z3649,(R Z7766 u30 30),(R u68 Z171 68)⟩,⟨Z1157,(R (R Z4669 u48 48) u112 112),Z1157,Z1157⟩,⟨(R u120 Z2072 120),(R (R Z6061 u30 30) u71 71),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2848 117),(R (R Z7006 u31 31) u71 71),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z3854,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u27 Z1398 27),Z5104,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2267 u48 48),Z6322,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7206 u31 31),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z731 u31 31),Z4170,(R Z731 u31 31),(R Z731 u31 31)⟩,⟨Z1706,Z5368,Z1706,Z1706⟩,⟨(R Z2450 u112 112),(R Z6531 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨(R Z3183 u30 30),Z7412,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,(R Z7645 u30 30),(R u65 Z26 65)⟩,⟨(R u53 Z1027 53),Z4504,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1952,Z5835,Z1952,Z1952⟩,⟨(R u53 Z2736 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z251,Z3722,(R Z7829 u64 64),Z251⟩,⟨(R u32 Z1196 32),Z4702,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u106 Z2164 106),(R (R Z6129 u30 30) u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u120 Z2905 120),(R (R Z7081 u64 64) u74 74),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨Z546,Z3880,Z546,Z546⟩,⟨Z1447,Z5160,Z1447,Z1447⟩,⟨Z2319,Z6378,Z2319,Z2319⟩,⟨(R u121 Z3028 121),(R Z7239 u31 31),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4218,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1782,Z5407,Z1782,Z1782⟩,⟨Z2585,(R Z6562 u30 30),Z2585,Z2585⟩,⟨Z3247,Z7472,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,(R Z7686 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1095,(R (R Z4594 u48 48) u112 112),Z1095,Z1095⟩,⟨Z1975,Z5872,Z1975,Z1975⟩,⟨Z2753,(R Z6913 u71 71),Z2753,Z2753⟩⟩,⟨⟨Z307,Z3749,Z307,Z307⟩,⟨(R u121 Z1268 121),(R (R Z4945 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2196,(R Z6194 u30 30),Z2196,Z2196⟩,⟨(R u57 Z2928 57),(R (R Z7129 u30 30) u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4080,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1531,Z5186,Z1531,Z1531⟩,⟨(R u106 Z2379 106),Z6438,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3087,Z7268,Z3087,Z3087⟩⟩,⟨⟨Z892,Z4258,Z892,Z892⟩,⟨Z1818,(R (R Z5570 u48 48) u112 112),Z1818,Z1818⟩,⟨Z2645,Z6630,Z2645,Z2645⟩,⟨Z3335,Z7520,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,(R Z7726 u64 64),(R u4 Z155 4)⟩,⟨Z1123,Z4632,Z1123,Z1123⟩,⟨(R Z2025 u71 71),Z5998,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R u117 Z2789 117),(R (R Z6958 u64 64) u71 71),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3795,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1335 u74 74),(R (R Z5039 u48 48) u112 112),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2230,(R Z6262 u77 77),Z2230,Z2230⟩,⟨(R u121 Z2944 121),(R Z7173 u77 77),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 (R (R Z700 u74 74) u77 77) 78),Z4133,(R u78 (R (R Z700 u74 74) u77 77) 78),(R u78 (R (R Z700 u74 74) u77 77) 78)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5295 u48 48) u112 112),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2418,(R Z6489 u64 64),Z2418,Z2418⟩,⟨Z3103,(R (R Z7306 u64 64) u77 77),Z3103,Z3103⟩⟩,⟨⟨Z940,Z4303,Z940,Z940⟩,⟨(R u68 Z1859 68),(R (R Z5718 u48 48) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2681,Z6702,Z2681,Z2681⟩,⟨Z3384,(R Z7569 u31 31),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3469,(R Z7622 u64 64),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),Z4416,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,(R (R Z5800 u48 48) u112 112),Z1924,Z1924⟩,⟨(R u53 Z2721 53),(R Z6763 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z175,Z3683,(R Z7779 u31 31),Z175⟩,⟨Z1166,Z4674,Z1166,Z1166⟩,⟨(R u57 Z2100 57),(R Z6074 u71 71),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 Z2893 120),(R (R Z7021 u64 64) u71 71),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u27 Z503 27),Z3861,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R u27 Z1404 27),Z5110,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u106 Z2272 106),Z6338,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3000 57),(R Z7217 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z750,Z4182,Z750,Z750⟩,⟨(R Z1736 u42 42),Z5388,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6537 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3207,(R Z7433 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,(R Z7649 u30 30),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),Z4524,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1961,(R (R Z5841 u48 48) u112 112),Z1961,Z1961⟩,⟨(R u117 Z2740 117),(R Z6868 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z264,Z3727,(R Z7841 u64 64),Z264⟩,⟨(R u120 Z1218 120),Z4722,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2176 106),(R Z6146 u74 74),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u120 Z2909 120),(R (R Z7094 u64 64) u74 74),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u4 Z555 4),Z3884,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z5165 u48 48) u112 112),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2323,(R Z6400 u64 64),Z2323,Z2323⟩,⟨Z3052,Z7245,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4226 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z5416,Z1790,Z1790⟩,⟨Z2602,(R Z6570 u31 31),Z2602,Z2602⟩,⟨Z3259,(R Z7487 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3570,(R (R Z7696 u30 30) u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1103,Z4604,Z1103,Z1103⟩,⟨Z1984,(R Z5954 u71 71),Z1984,Z1984⟩,⟨(R u53 Z2761 53),(R (R Z6921 u71 71) u77 77),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3776,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R (R Z4972 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6214,Z2210,Z2210⟩,⟨(R u121 Z2932 121),(R (R Z7138 u31 31) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z618,(R (R Z4096 u48 48) u112 112),Z618,Z618⟩,⟨(R u78 Z1536 78),(R (R Z5201 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u78 Z2384 78),Z6450,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3091,(R Z7282 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z899,Z4270,Z899,Z899⟩,⟨(R u4 Z1828 4),(R (R Z5656 u48 48) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2649,Z6646,Z2649,Z2649⟩,⟨Z3351,(R (R Z7530 u30 30) u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3619,(R (R Z7734 u30 30) u31 31),(R u68 Z159 68)⟩,⟨Z1127,(R (R Z4649 u48 48) u112 112),Z1127,Z1127⟩,⟨(R Z2029 u71 71),Z6018,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R u53 Z2820 53),(R Z6978 u71 71),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3801,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1339 u74 74),Z5061,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2236,(R Z6282 u77 77),Z2236,Z2236⟩,⟨(R u57 Z2948 57),(R Z7182 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z705,Z4142,Z705,Z705⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5310,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨Z2438,(R Z6494 u30 30),Z2438,Z2438⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7343 u30 30) u77 77),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z964 u91 91),Z4310,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1864 68),Z5730,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2692 u56 56),(R Z6712 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3390,(R Z7578 u30 30),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,(R Z7631 u64 64),(R u1 Z17 1)⟩,⟨(R u68 Z1008 68),Z4484,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,Z5809,Z1935,Z1935⟩,⟨(R u53 Z2725 53),Z6818,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z192 1),Z3690,(R (R Z7796 u31 31) u64 64),(R u1 Z192 1)⟩,⟨(R Z1179 u71 71),Z4686,(R Z1179 u71 71),(R Z1179 u71 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6098 u64 64) u71 71),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u120 Z2897 120),(R (R Z7033 u64 64) u71 71),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z523,Z3868,Z523,Z523⟩,⟨Z1435,Z5132,Z1435,Z1435⟩,⟨(R u106 Z2284 106),Z6350,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u57 Z3010 57),(R Z7226 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z755 u71 71) u77 77),Z4188,(R (R Z755 u71 71) u77 77),(R (R Z755 u71 71) u77 77)⟩,⟨Z1744,Z5392,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6545 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3232 u64 64),(R Z7443 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,(R Z7656 u31 31),(R u65 Z34 65)⟩,⟨(R u117 Z1064 117),Z4530,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1966,(R (R Z5846 u48 48) u112 112),Z1966,Z1966⟩,⟨(R u117 Z2744 117),(R Z6882 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z277,Z3733,(R Z7851 u64 64),Z277⟩,⟨Z1235,Z4730,Z1235,Z1235⟩,⟨(R u106 (R Z2185 u74 74) 106),(R (R Z6166 u64 64) u74 74),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u57 Z2916 57),(R (R Z7108 u30 30) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z563 4),Z3939,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1475,Z5171,Z1475,Z1475⟩,⟨(R Z2345 u77 77),(R Z6409 u30 30),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R Z3074 u64 64),(R Z7254 u30 30),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z864,Z4234,Z864,Z864⟩,⟨Z1803,(R (R Z5535 u48 48) u112 112),Z1803,Z1803⟩,⟨Z2609,(R (R Z6600 u31 31) u64 64),Z2609,Z2609⟩,⟨Z3291,Z7501,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3577,(R (R Z7704 u31 31) u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1113,Z4617,Z1113,Z1113⟩,⟨Z1999,Z5970,Z1999,Z1999⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R (R Z6931 u64 64) u71 71) u77 77),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),Z3784,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1310 u30 30),Z5006,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2216,(R Z6232 u64 64),Z2216,Z2216⟩,⟨(R u121 Z2936 121),(R (R Z7151 u64 64) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z622 u14 14),Z4112,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u78 Z1546 78),(R (R Z5251 u48 48) u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u78 Z2394 78),(R Z6458 u31 31),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3095,Z7290,Z3095,Z3095⟩⟩,⟨⟨Z913,(R (R Z4287 u48 48) u112 112),Z913,Z913⟩,⟨(R u4 Z1836 4),(R (R Z5687 u48 48) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2661,Z6662,Z2661,Z2661⟩,⟨Z3357,Z7554,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3633,(R (R Z7747 u30 30) u64 64),(R u68 Z163 68)⟩,⟨Z1135,(R (R Z4654 u48 48) u112 112),Z1135,Z1135⟩,⟨(R Z2053 u56 56),(R (R Z6030 u71 71) u74 74),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z6983 u31 31) u71 71),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),Z3809,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R u27 Z1363 27) u31 31),Z5071,(R (R u27 Z1363 27) u31 31),(R (R u27 Z1363 27) u31 31)⟩,⟨Z2240,Z6294,Z2240,Z2240⟩,⟨(R u57 Z2955 57),Z7191,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z710,Z4154,Z710,Z710⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5352,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2442,Z6506,Z2442,Z2442⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7359 u30 30) u77 77),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z969 u91 91),Z4380,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u53 Z1879 53),(R (R Z5736 u48 48) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2698 120),(R Z6725 u71 71),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3417,Z7585,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,Z7641,(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R Z4488 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,(R (R Z5820 u48 48) u112 112),Z1945,Z1945⟩,⟨(R u53 Z2729 53),Z6836,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z228,Z3716,(R Z7814 u64 64),Z228⟩,⟨(R u32 Z1184 32),Z4691,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2125 121),(R Z6110 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2901 120),(R Z7042 u74 74),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z541,Z3876,Z541,Z541⟩,⟨(R (R Z1443 u91 91) u96 96),Z5137,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2308,(R Z6362 u30 30),Z2308,Z2308⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7232,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u32 Z766 32),Z4200,(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u106 Z1755 106),(R (R Z5398 u48 48) u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2575,(R Z6554 u30 30),Z2575,Z2575⟩,⟨(R Z3237 u31 31),(R Z7458 u31 31),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3546,(R Z7672 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1070,Z4548,Z1070,Z1070⟩,⟨Z1971,Z5856,Z1971,Z1971⟩,⟨(R u117 Z2749 117),(R Z6902 u71 71),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z302,Z3739,Z302,Z302⟩,⟨(R u57 (R u27 Z1248 27) 57),Z4921,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨(R u57 Z2921 57),(R (R Z7119 u31 31) u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4060,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1496 u77 77),(R (R Z5176 u48 48) u112 112),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2356,Z6418,Z2356,Z2356⟩,⟨Z3083,(R Z7259 u31 31),Z3083,Z3083⟩⟩,⟨⟨Z885,Z4246,Z885,Z885⟩,⟨Z1814,Z5564,Z1814,Z1814⟩,⟨Z2623,Z6618,Z2623,Z2623⟩,⟨(R (R Z3313 u96 96) u112 112),Z7510,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3593,(R Z7717 u64 64),(R u4 Z149 4)⟩,⟨Z1117,(R (R Z4622 u48 48) u112 112),Z1117,Z1117⟩,⟨Z2005,Z5986,Z2005,Z2005⟩,⟨(R u117 Z2785 117),(R Z6942 u71 71),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3791,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1315,(R (R Z5022 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2222,(R Z6246 u77 77),Z2222,Z2222⟩,⟨(R u121 Z2940 121),(R Z7167 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4122,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1595,Z5283,Z1595,Z1595⟩,⟨Z2414,Z6470,Z2414,Z2414⟩,⟨Z3099,(R (R Z7297 u30 30) u77 77),Z3099,Z3099⟩⟩,⟨⟨Z917,Z4292,Z917,Z917⟩,⟨(R u68 Z1851 68),(R (R Z5692 u48 48) u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2666,Z6678,Z2666,Z2666⟩,⟨Z3375,(R Z7563 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3642,(R Z7760 u30 30),(R u68 Z167 68)⟩,⟨(R Z1151 u31 31),(R (R Z4665 u48 48) u112 112),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2060,(R Z6046 u71 71),Z2060,Z2060⟩,⟨(R u117 Z2844 117),(R (R Z6991 u64 64) u71 71),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z436 u74 74) u77 77),Z3835,(R (R Z436 u74 74) u77 77),(R (R Z436 u74 74) u77 77)⟩,⟨(R (R u27 Z1367 27) u31 31),(R (R Z5081 u48 48) u112 112),(R (R u27 Z1367 27) u31 31),(R (R u27 Z1367 27) u31 31)⟩,⟨Z2252,(R Z6309 u30 30),Z2252,Z2252⟩,⟨(R u121 Z2976 121),Z7199,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z718,(R (R Z4162 u48 48) u112 112),Z718,Z718⟩,⟨(R u65 Z1689 65),Z5362,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2446,Z6522,Z2446,Z2446⟩,⟨(R Z3179 u64 64),(R (R Z7368 u31 31) u77 77),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4395 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z5744,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2703 120),(R (R Z6738 u30 30) u74 74),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3424,(R Z7594 u30 30),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3445,(R (R Z7604 u31 31) u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),Z4410,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),(R (R Z5796 u48 48) u112 112),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2709 120),Z6752,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u68 Z172 68),Z3651,(R (R Z7767 u30 30) u64 64),(R u68 Z172 68)⟩,⟨Z1160,(R (R Z4670 u48 48) u112 112),Z1160,Z1160⟩,⟨(R Z2078 u112 112),(R (R Z6062 u30 30) u71 71),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 Z2890 120),(R (R (R Z7008 u31 31) u64 64) u71 71),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3858,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u32 (R u27 Z1399 27) 32),Z5106,(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6326,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z2981 121),Z7211,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z737,Z4172,Z737,Z737⟩,⟨Z1712,Z5370,Z1712,Z1712⟩,⟨(R Z2451 u112 112),(R Z6532 u64 64),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3200,Z7416,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R Z7646 u30 30),(R u65 Z27 65)⟩,⟨(R u53 Z1032 53),Z4508,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1954,Z5837,Z1954,Z1954⟩,⟨(R u117 Z2737 117),(R Z6849 u31 31),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3724,(R Z7831 u64 64),(R Z254 u14 14)⟩,⟨(R Z1205 u56 56),Z4704,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2167 106),(R (R Z6130 u30 30) u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u120 Z2906 120),(R (R Z7085 u30 30) u74 74),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3881,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1464,Z5162,Z1464,Z1464⟩,⟨Z2320,Z6382,Z2320,Z2320⟩,⟨(R u121 Z3036 121),Z7241,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4220,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z5410,Z1787,Z1787⟩,⟨Z2598,(R (R Z6565 u30 30) u64 64),Z2598,Z2598⟩,⟨Z3255,(R Z7473 u64 64),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R Z7687 u64 64),Z88⟩,⟨(R Z1098 u30 30),(R (R Z4595 u48 48) u112 112),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1976,Z5895,Z1976,Z1976⟩,⟨(R u53 Z2758 53),(R Z6914 u71 71),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z334,Z3756,Z334,Z334⟩,⟨(R u121 Z1270 121),Z4949,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨(R u57 Z2929 57),(R (R Z7131 u30 30) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z595 u74 74),Z4088,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u78 Z1532 78),Z5190,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u106 Z2380 106),Z6442,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3088,Z7275,Z3088,Z3088⟩⟩,⟨⟨Z894,Z4260,Z894,Z894⟩,⟨(R u4 Z1822 4),(R (R Z5571 u48 48) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2646,Z6634,Z2646,Z2646⟩,⟨Z3337,(R Z7521 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3614,Z7727,(R u4 Z156 4)⟩,⟨Z1124,Z4640,Z1124,Z1124⟩,⟨(R Z2026 u71 71),Z6002,(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨(R u53 Z2817 53),(R Z6968 u71 71),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3797,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1336,(R (R Z5040 u48 48) u112 112),Z1336,Z1336⟩,⟨Z2233,(R Z6266 u77 77),Z2233,Z2233⟩,⟨(R u121 Z2945 121),(R Z7177 u77 77),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 (R (R Z701 u74 74) u77 77) 78),Z4134,(R u78 (R (R Z701 u74 74) u77 77) 78),(R u78 (R (R Z701 u74 74) u77 77) 78)⟩,⟨(R Z1603 u96 96),(R (R Z5296 u48 48) u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2419,(R Z6490 u64 64),Z2419,Z2419⟩,⟨Z3104,(R (R Z7333 u30 30) u77 77),Z3104,Z3104⟩⟩,⟨⟨Z947,Z4306,Z947,Z947⟩,⟨(R u68 Z1860 68),Z5723,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2689 u56 56),(R Z6705 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3385,Z7574,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3470,(R Z7626 u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z4418,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1929,(R (R Z5801 u48 48) u112 112),Z1929,Z1929⟩,⟨(R u53 Z2722 53),(R Z6767 u77 77),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3684,(R (R Z7781 u31 31) u64 64),(R u1 Z176 1)⟩,⟨(R Z1176 u71 71),Z4676,(R Z1176 u71 71),(R Z1176 u71 71)⟩,⟨(R u57 Z2102 57),(R Z6078 u71 71),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u120 Z2894 120),(R (R Z7026 u64 64) u71 71),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u27 Z505 27),Z3862,(R u27 Z505 27),(R u27 Z505 27)⟩,⟨(R u32 Z1406 32),Z5112,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2276,Z6342,Z2276,Z2276⟩,⟨(R u57 Z3001 57),(R Z7218 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z752 u71 71) u77 77),Z4184,(R (R Z752 u71 71) u77 77),(R (R Z752 u71 71) u77 77)⟩,⟨(R Z1738 u42 42),Z5389,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6538 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3208,(R Z7434 u30 30),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R Z7650 u30 30),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R (R Z4525 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1962,(R (R Z5842 u48 48) u112 112),Z1962,Z1962⟩,⟨(R u117 Z2741 117),Z6871,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z268 78),Z3729,(R Z7845 u64 64),(R u78 Z268 78)⟩,⟨(R u120 Z1221 120),Z4724,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 Z2179 106),(R Z6150 u74 74),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u120 Z2910 120),(R (R Z7098 u31 31) u74 74),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u4 Z557 4),Z3885,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1472 u30 30),Z5167,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2332,Z6402,Z2332,Z2332⟩,⟨Z3068,(R Z7247 u64 64),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4228 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z5417,Z1797,Z1797⟩,⟨Z2605,(R Z6578 u31 31),Z2605,Z2605⟩,⟨Z3260,Z7490,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3572,(R Z7698 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1104,Z4612,Z1104,Z1104⟩,⟨Z1986,(R Z5958 u74 74),Z1986,Z1986⟩,⟨(R u53 Z2762 53),(R (R (R Z6923 u31 31) u71 71) u77 77),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3778,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),(R (R Z4995 u48 48) u112 112),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2212,Z6222,Z2212,Z2212⟩,⟨(R u121 Z2933 121),(R (R Z7139 u31 31) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z619,Z4100,Z619,Z619⟩,⟨(R u78 Z1543 78),Z5207,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u106 Z2391 106),(R Z6453 u30 30),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3092,Z7287,Z3092,Z3092⟩⟩,⟨⟨Z901,Z4278,Z901,Z901⟩,⟨(R u4 Z1831 4),(R (R Z5673 u48 48) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2658,(R Z6650 u64 64),Z2658,Z2658⟩,⟨Z3352,(R Z7532 u31 31),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3620,(R (R Z7739 u30 30) u31 31),(R u68 Z160 68)⟩,⟨Z1128,(R (R Z4650 u48 48) u112 112),Z1128,Z1128⟩,⟨Z2030,Z6022,Z2030,Z2030⟩,⟨(R u53 Z2821 53),(R Z6979 u71 71),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3803,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1340 u74 74),Z5064,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2237,(R Z6286 u77 77),Z2237,Z2237⟩,⟨(R u57 Z2950 57),(R Z7184 u77 77),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z706,Z4144,Z706,Z706⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5312,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2439,(R Z6497 u31 31),Z2439,Z2439⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7344 u31 31) u77 77),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z966,Z4311,Z966,Z966⟩,⟨Z1871,(R (R Z5732 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u120 Z2693 120),(R Z6716 u71 71),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3412,(R Z7579 u31 31),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z7633 u30 30),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R (R Z4485 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z5816,Z1937,Z1937⟩,⟨(R u53 Z2726 53),(R Z6819 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3691,(R Z7802 u64 64),(R u65 Z207 65)⟩,⟨(R Z1180 u71 71),Z4688,(R Z1180 u71 71),(R Z1180 u71 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z6100 u64 64) u71 71),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u120 Z2898 120),(R (R Z7035 u64 64) u71 71),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z526,Z3873,Z526,Z526⟩,⟨Z1436,Z5133,Z1436,Z1436⟩,⟨(R Z2293 u112 112),Z6354,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u57 Z3011 57),(R Z7228 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z757 u71 71) u77 77),Z4190,(R (R Z757 u71 71) u77 77),(R (R Z757 u71 71) u77 77)⟩,⟨(R u106 Z1746 106),Z5395,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6546 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7444 u30 30) u31 31),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3539,(R Z7658 u31 31),Z35⟩,⟨(R u117 Z1065 117),Z4532,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1968,(R (R Z5850 u48 48) u112 112),Z1968,Z1968⟩,⟨(R u117 Z2745 117),(R (R (R Z6892 u31 31) u71 71) u74 74),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z289,Z3735,Z289,Z289⟩,⟨(R u57 (R u27 Z1239 27) 57),Z4732,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z6168 u64 64) u74 74),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2917 57),(R (R Z7109 u31 31) u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z3947 u48 48) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1478,(R (R Z5172 u48 48) u112 112),Z1478,Z1478⟩,⟨(R Z2346 u77 77),(R Z6410 u30 30),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R Z3075 u64 64),(R Z7255 u30 30),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z869,Z4236,Z869,Z869⟩,⟨Z1805,Z5540,Z1805,Z1805⟩,⟨Z2610,Z6602,Z2610,Z2610⟩,⟨(R u120 Z3292 120),(R Z7502 u30 30),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3579,Z7712,(R u4 Z145 4)⟩,⟨Z1114,Z4618,Z1114,Z1114⟩,⟨Z2001,Z5974,Z2001,Z2001⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6935 u71 71),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3786,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1311 u30 30),Z5007,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2217,(R Z6234 u77 77),Z2217,Z2217⟩,⟨(R u121 Z2937 121),(R (R Z7157 u64 64) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z623 u14 14),Z4116,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1548 u96 96),(R (R Z5261 u48 48) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2401,(R Z6460 u31 31),Z2401,Z2401⟩,⟨Z3096,(R Z7291 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z914,(R (R Z4288 u48 48) u112 112),Z914,Z914⟩,⟨(R u4 Z1837 4),(R (R Z5688 u48 48) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2662,Z6666,Z2662,Z2662⟩,⟨Z3359,(R Z7556 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3635,(R (R Z7753 u30 30) u64 64),(R u68 Z164 68)⟩,⟨Z1139,(R (R Z4656 u48 48) u112 112),Z1139,Z1139⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6034 u71 71),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6985 u71 71),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z405 1),Z3823,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R u27 Z1364 27) u31 31),Z5072,(R (R u27 Z1364 27) u31 31),(R (R u27 Z1364 27) u31 31)⟩,⟨Z2241,Z6298,Z2241,Z2241⟩,⟨(R u121 Z2973 121),(R Z7192 u30 30),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z712,Z4156,Z712,Z712⟩,⟨Z1659,Z5355,Z1659,Z1659⟩,⟨Z2443,Z6510,Z2443,Z2443⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7361 u30 30) u64 64) u77 77),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z970,Z4390,Z970,Z970⟩,⟨(R u53 Z1885 53),(R (R Z5737 u48 48) u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 Z2699 120),(R Z6727 u71 71),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3418,Z7586,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R Z7642 u64 64),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),Z4490,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1947,(R (R Z5821 u48 48) u112 112),Z1947,Z1947⟩,⟨(R u53 Z2731 53),(R Z6838 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z244,Z3718,(R Z7822 u64 64),Z244⟩,⟨(R u32 Z1187 32),Z4692,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2126 121),(R Z6118 u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2902 120),(R (R Z7044 u31 31) u74 74),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R Z543 u91 91),Z3877,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1444 u91 91),(R (R Z5141 u48 48) u112 112),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2310,(R Z6364 u30 30),Z2310,Z2310⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7235,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4206,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1761,(R (R Z5400 u48 48) u112 112),Z1761,Z1761⟩,⟨Z2576,(R Z6557 u30 30),Z2576,Z2576⟩,⟨Z3242,Z7461,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3547,(R Z7677 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,Z4552,Z1076,Z1076⟩,⟨Z1972,Z5862,Z1972,Z1972⟩,⟨(R u117 Z2750 117),(R Z6906 u71 71),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z303,Z3741,Z303,Z303⟩,⟨(R u57 (R u27 Z1250 27) 57),(R (R Z4930 u48 48) u112 112),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2190,Z6182,Z2190,Z2190⟩,⟨(R u57 Z2922 57),(R Z7125 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4066,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1497 u77 77),(R (R Z5177 u48 48) u112 112),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6422,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3084,(R Z7262 u31 31),Z3084,Z3084⟩⟩,⟨⟨Z887,Z4248,Z887,Z887⟩,⟨Z1815,(R (R Z5566 u48 48) u112 112),Z1815,Z1815⟩,⟨Z2634,Z6622,Z2634,Z2634⟩,⟨Z3317,(R Z7511 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3594,Z7720,(R u4 Z152 4)⟩,⟨Z1118,(R (R Z4624 u48 48) u112 112),Z1118,Z1118⟩,⟨Z2008,(R Z5989 u30 30),Z2008,Z2008⟩,⟨(R u117 Z2786 117),(R Z6943 u71 71),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3792,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,(R (R Z5029 u48 48) u112 112),Z1316,Z1316⟩,⟨Z2223,(R Z6250 u77 77),Z2223,Z2223⟩,⟨(R u121 Z2941 121),(R (R Z7169 u64 64) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z694 78),Z4124,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1599,(R (R Z5285 u48 48) u112 112),Z1599,Z1599⟩,⟨Z2415,Z6474,Z2415,Z2415⟩,⟨Z3100,(R (R Z7298 u31 31) u77 77),Z3100,Z3100⟩⟩,⟨⟨(R u27 Z922 27),Z4294,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u68 Z1853 68),Z5693,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2668,Z6682,Z2668,Z2668⟩,⟨Z3376,(R Z7565 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3644,(R (R Z7762 u30 30) u64 64),(R u68 Z168 68)⟩,⟨(R Z1153 u31 31),(R (R Z4666 u48 48) u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u120 Z2062 120),(R Z6050 u71 71),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u117 Z2845 117),(R (R (R Z6992 u30 30) u31 31) u71 71),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3837,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1394,Z5086,Z1394,Z1394⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6310 u30 30),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z2977 121),(R Z7201 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z720,(R (R Z4163 u48 48) u112 112),Z720,Z720⟩,⟨(R u65 Z1692 65),Z5365,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2447,Z6526,Z2447,Z2447⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7392 u77 77),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4396 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z5745,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 Z2704 120),(R (R Z6739 u31 31) u74 74),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3425,(R Z7595 u30 30),Z3425,Z3425⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39440 ok39440)
