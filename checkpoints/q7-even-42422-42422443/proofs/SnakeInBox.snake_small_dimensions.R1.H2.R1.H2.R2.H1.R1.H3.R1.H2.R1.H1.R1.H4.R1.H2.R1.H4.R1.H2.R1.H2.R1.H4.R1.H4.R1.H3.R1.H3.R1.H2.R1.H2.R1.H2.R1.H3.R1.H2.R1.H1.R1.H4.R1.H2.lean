import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s40312 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359007) (lf 999895884366217238) (lf 90117)) (node (lf 6715398561535624495238) (lf 1144014369836744758) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7047028805) (lf 8412679166894570913844) (lf 7047028805) (lf 7047028805)) (node (lf 811075) (lf 936839988602601510) (lf 811075) (lf 811075))) (node (node (lf 2885787659) (lf 3408207) (lf 7674728328156437577760) (lf 2885787659)) (node (lf 131403519221903) (lf 1026938369496236039) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 8486421110491804434490) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 138003609075782) (lf 1958125) (lf 1958125))) (node (node (lf 10182836929063844724740) (lf 3539313) (lf 122058408591408) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 837768490630152236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852466197) (lf 9371954909019137376334) (lf 7852466197) (lf 7852466197)) (node (lf 2023669) (lf 999920072951300108) (lf 2023669) (lf 2023669))) (node (node (lf 12684796045) (lf 139647037456428) (lf 122058945577028) (lf 12684796045)) (node (lf 138551150198964) (lf 8264952088618760306734) (lf 138551150198964) (lf 138551150198964)) (node (lf 8389369947) (lf 1022431474152505358) (lf 8389369947) (lf 8389369947)) (node (lf 2072827) (lf 7305631310497920057364) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335435) (lf 3522861) (lf 7674728322658879438870) (lf 1335435)) (node (lf 11342766245) (lf 1135009369000722439) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 9298194940028278063156) (lf 6107537483) (lf 6107537483)) (node (lf 128108474179749) (lf 990888681689284656) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918813498284261508) (lf 3490135) (lf 999920074293477408) (lf 918813498284261508)) (node (lf 401455) (lf 1135026961187028999) (lf 401455) (lf 401455)) (node (lf 131406606491791) (lf 8412697184591615311930) (lf 131406606491791) (lf 131406606491791)) (node (lf 1024109) (lf 7674485122781442850828) (lf 1024109) (lf 1024109))) (node (node (lf 963870386017198214) (lf 3506557) (lf 8560181059691454447664) (lf 963870386017198214)) (node (lf 105015777091751) (lf 1035927976698888236) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 8412724223781565628506) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566517) (lf 7969714093854136991758) (lf 8389566517) (lf 8389566517))) (node (node (lf 15100813465) (lf 1026916379263352839) (lf 8560226106682844512324) (lf 15100813465)) (node (lf 1597507) (lf 8265060175009817395246) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 1022435872601735188) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980353213) (lf 8117360107336654782484) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 122887) (lf 3211577) (lf 846768000148488224) (lf 122887)) (node (lf 3154468899) (lf 1026932874152804428) (lf 3154468899) (lf 3154468899)) (node (lf 42336231399437) (lf 8486421108292781178934) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 16845881532) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957263) (lf 3440993) (lf 972881984123240484) (lf 5435957263)) (node (lf 3959840787) (lf 1035953265466703877) (lf 3959840787) (lf 3959840787)) (node (lf 101553310987325458780586000) (lf 8412643151291691417676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 909391) (lf 846764700271378444) (lf 909391) (lf 909391))) (node (node (lf 14563877015) (lf 98965106622508) (lf 122058542874680) (lf 14563877015)) (node (lf 9076653868811560468630) (lf 1026932871938015276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 9372081021903331885156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 990895281644732430) (lf 7986667575) (lf 7986667575))) (node (node (lf 55528894308389) (lf 981883683739484212) (lf 8560280156475442823248) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 9371972905825460846638) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332555800657) (lf 1044959918186889238) (lf 53332555800657) (lf 53332555800657)) (node (lf 2072801) (lf 972881983049498644) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1253511) (lf 3506497) (lf 999900283083882528) (lf 1253511)) (node (lf 11068532859376786243596) (lf 1008919575154917454) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130306155323589) (lf 9371927874227233570870) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257833) (lf 114361960783952) (lf 15638257833) (lf 15638257833))) (node (node (lf 14027202705) (lf 3178857) (lf 8117450189224807006246) (lf 14027202705)) (node (lf 64325255864357) (lf 1144052852273938437) (lf 64325255864357) (lf 64325255864357)) (node (lf 745555) (lf 9298167931624653324364) (lf 745555) (lf 745555)) (node (lf 1657385143260479568) (lf 7969786150348663422988) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1319061) (lf 119855827861548) (lf 120959031279708) (lf 1319061)) (node (lf 1414197357163462698) (lf 1026940568519524396) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 12765696388745191374922) (lf 1022438071088152588) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 16577667257) (lf 8117540248023215046670) (lf 16577667257) (lf 16577667257))) (node (node (lf 56628003282983) (lf 837769595309211702) (lf 56628003282983) (lf 56628003282983)) (node (lf 118211393151171) (lf 9371783757939645825076) (lf 118211393151171) (lf 118211393151171)) (node (lf 15101321425) (lf 1022413883442593828) (lf 15101321425) (lf 15101321425)) (node (lf 3293449) (lf 7674566193072293806102) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548875) (lf 3195173) (lf 999900282412793878) (lf 548875)) (node (lf 8486322024707295297670) (lf 927843786880041018) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 8265123228703135580212) (lf 13490512069) (lf 13490512069)) (node (lf 1859779) (lf 1044959919260631078) (lf 1859779) (lf 1859779))) (node (node (lf 1171595) (lf 3539279) (lf 7674737335355692335136) (lf 1171595)) (node (lf 131403384938639) (lf 1135024762163740679) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920480632667160590) (lf 8043708259921224646714) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941675) (lf 124809469624400) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 3473779) (lf 936853187909517360) (lf 1237015)) (node (lf 9002857885867424645268) (lf 981883680853491756) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12544308438262711205908) (lf 9371981930616901648462) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2023651) (lf 7674512145478718750734) (lf 2023651) (lf 2023651))) (node (node (lf 990895282853150860) (lf 819750798753185838) (lf 122059750883408) (lf 990895282853150860)) (node (lf 140200551833775) (lf 8412535048407959912494) (lf 140200551833775) (lf 140200551833775)) (node (lf 68725987057741) (lf 1044959917650018318) (lf 68725987057741) (lf 68725987057741)) (node (lf 2072701) (lf 999887088138846228) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597603) (lf 3457327) (lf 8117459187627968741398) (lf 1597603)) (node (lf 11879653541) (lf 1144016568389681159) (lf 11879653541) (lf 11879653541)) (node (lf 13893214411) (lf 7600896327959819272246) (lf 13893214411) (lf 13893214411)) (node (lf 8707908163813707907236) (lf 1044959919931719728) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5301985295) (lf 3342681) (lf 846773497975144484) (lf 5301985295)) (node (lf 97318457376912) (lf 1144034160575987719) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781650092566125297806) (lf 8412724206189379584058) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315693645) (lf 6493920523659648335884) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214797335) (lf 3408255) (lf 8117540266714912718896) (lf 2214797335)) (node (lf 135802102669463) (lf 927843783054671916) (lf 135802102669463) (lf 135802102669463)) (node (lf 122609976631495) (lf 9298185953719744233562) (lf 122609976631495) (lf 122609976631495)) (node (lf 2072821) (lf 7674584203072756809742) (lf 2072821) (lf 2072821))) (node (node (lf 2886000675) (lf 1135002772535476270) (lf 8560280149878373056580) (lf 2886000675)) (node (lf 14161584323) (lf 8265069182209072152622) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862863) (lf 1022405086409916438) (lf 140202833862863) (lf 140202833862863)) (node (lf 1720444884832141422) (lf 7969822183543728963604) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1171591) (lf 3326265) (lf 846773497706709024) (lf 1171591)) (node (lf 11745452171) (lf 1135019264605519877) (lf 11745452171) (lf 11745452171)) (node (lf 51132727140365) (lf 8265069186607118663734) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076843046387410583718) (lf 124807858847814) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288604689) (lf 3375461) (lf 8117540260117842952228) (lf 3288604689)) (node (lf 12148170899) (lf 1135032459349426276) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573321) (lf 8265105227498765598796) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449927727) (lf 7674566187574735667212) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416458905) (lf 102263507337260) (lf 8117450199120411656248) (lf 12416458905)) (node (lf 3825655833) (lf 963883575726948396) (lf 3825655833) (lf 3825655833)) (node (lf 6510288921) (lf 1022398488668962828) (lf 6510288921) (lf 6510288921)) (node (lf 2023607) (lf 972881982646845454) (lf 2023607) (lf 2023607))) (node (node (lf 88255274414891845003001860) (lf 1008905279020367879) (lf 1044957174105440348) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 7600878312461798129716) (lf 1630279) (lf 1630279)) (node (lf 1585320401323098192) (lf 103364831240224) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3227907) (lf 7674728321559367811092) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1253509) (lf 3293509) (lf 972880884343177248) (lf 1253509)) (node (lf 26941189316623) (lf 1035941170838618117) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 9371954895824997842998) (lf 130306960629957) (lf 130306960629957)) (node (lf 909421) (lf 14899724387) (lf 909421) (lf 909421))) (node (node (lf 10134659219) (lf 3359083) (lf 999920074696130598) (lf 10134659219)) (node (lf 101716973740197) (lf 810743593928343596) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698602707) (lf 9298194953222417596492) (lf 14698602707) (lf 14698602707)) (node (lf 1657384043480219696) (lf 7674674273965792755724) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1220749) (lf 123154362794028) (lf 990899682778251332) (lf 1220749)) (node (lf 1414197357163462698) (lf 1026943867054456876) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 121510733439179) (lf 1022399588314824718) (lf 121510733439179) (lf 121510733439179)) (node (lf 16443580633) (lf 5903633724897170210836) (lf 16443580633) (lf 16443580633))) (node (node (lf 88859811084653856798556166) (lf 963870384741597238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 8265060178308352278580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15101305049) (lf 124807321780260) (lf 15101305049) (lf 15101305049)) (node (lf 3244301) (lf 8560009908611962896406) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 990895282181603350) (lf 1204357)) (node (lf 3825541159) (lf 1008908580038639674) (lf 3825541159) (lf 3825541159)) (node (lf 14027399365) (lf 9371927873127721943092) (lf 14027399365) (lf 14027399365)) (node (lf 57731139018789) (lf 138001327194160) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 3375445) (lf 8560181050895361425440) (lf 1663115)) (node (lf 8781442908838841073806) (lf 1008926172224684122) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967751) (lf 9298086856935755857978) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859787) (lf 124809469689944) (lf 1859787) (lf 1859787))) (node (node (lf 5838921751) (lf 3449251) (lf 1044939578966605872) (lf 5838921751)) (node (lf 30239992635415) (lf 1144013269854748716) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788998) (lf 9371927891819419615318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056371) (lf 846759202847375374) (lf 2056371) (lf 2056371))) (node (node (lf 157232310435854) (lf 927837189676056622) (lf 122060556189788) (lf 157232310435854)) (node (lf 139650796044462) (lf 7896044228741662457902) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101305051) (lf 1022418280415428628) (lf 15101305051) (lf 15101305051)) (node (lf 1711436586065690716) (lf 855774099086278676) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 172037) (lf 3391797) (lf 999917874599100438) (lf 172037)) (node (lf 15637815465) (lf 963882476215304197) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 8412553067204515938358) (lf 13893198019) (lf 13893198019)) (node (lf 57731273252903) (lf 1022424879901212728) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927820697673220230) (lf 3473755) (lf 8117360116132747804708) (lf 927820697673220230)) (node (lf 97318457376912) (lf 1035951066443415557) (lf 97318457376912) (lf 97318457376912)) (node (lf 53331750412365) (lf 9298185936127558189114) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 846759202713157644) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825410069) (lf 3539327) (lf 104466222612536) (lf 3825410069)) (node (lf 105015642742935) (lf 1026922976333217836) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976533143) (lf 9372081016405773746266) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 855780695753490446) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476983971) (lf 819754097153851444) (lf 8560226107782356140102) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 8265123225404600696878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699579599) (lf 124807187447830) (lf 140202699579599) (lf 140202699579599)) (node (lf 17114783967) (lf 882808890990297108) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 204817) (lf 3473723) (lf 7969786161343779700768) (lf 204817)) (node (lf 24741897609229) (lf 1144026463994478597) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 8265105215404137693238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7047274569) (lf 124809066807384) (lf 7047274569) (lf 7047274569))) (node (node (lf 10805715087) (lf 3506533) (lf 7969786164642314584102) (lf 10805715087)) (node (lf 12550824099) (lf 1144039658738401380) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322191048) (lf 9371909871923351961676) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718439) (lf 8560009903114404757516) (lf 17114718439) (lf 17114718439))) (node (node (lf 1532051) (lf 112159112134700) (lf 8117540271112959230008) (lf 1532051)) (node (lf 101717107974297) (lf 1135020364117164076) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384921) (lf 1022418279878557708) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 8117450176030667472910) (lf 16577781975) (lf 16577781975))) (node (node (lf 125906229469349) (lf 1035926877187244037) (lf 125906229469349) (lf 125906229469349)) (node (lf 98530627489893313900199942) (lf 8486322028001467220020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 12986944727638820388896) (lf 1022424878290599968) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3482023) (lf 8560262109091584475156) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1384593) (lf 3293511) (lf 882809991307231264) (lf 1384593)) (node (lf 11142328842871013457934) (lf 1144027563976278094) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8707854109071898132676) (lf 9298194941127789690934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 1022431477776384068) (lf 892971) (lf 892971))) (node (node (lf 1237139) (lf 3539307) (lf 999900284157624368) (lf 1237139)) (node (lf 103916265447589) (lf 927837185984806956) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 9298122896727891165262) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 936853185493598220) (lf 958515) (lf 958515))) (node (node (lf 1810573) (lf 126452897726508) (lf 990906279848018000) (lf 1810573)) (node (lf 12685107371) (lf 1035953265466703916) (lf 12685107371) (lf 12685107371)) (node (lf 14967070923) (lf 792711606386950158) (lf 14967070923) (lf 14967070923)) (node (lf 1908921) (lf 7674521155976508391444) (lf 1908921) (lf 1908921))) (node (node (lf 96218610196643) (lf 1008906381149601846) (lf 96218610196643) (lf 96218610196643)) (node (lf 8486466157489704943750) (lf 9371864822732938641460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15101304993) (lf 1022438072698765348) (lf 15101304993) (lf 15101304993)) (node (lf 3244303) (lf 999890386807996438) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 972881983183716374) (lf 1204359)) (node (lf 7046766629) (lf 1035930177802911802) (lf 7046766629) (lf 7046766629)) (node (lf 15638077641) (lf 9371954894725486215220) (lf 15638077641) (lf 15638077641)) (node (lf 130307766132933) (lf 936845486160740400) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 8560226086891635212320) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1035947767908483077) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 8486466146488078221370) (lf 113813078204559) (lf 113813078204559)) (node (lf 1663147) (lf 127558584352872) (lf 1663147) (lf 1663147))) (node (node (lf 118209782145171) (lf 3391869) (lf 8117450194722365145136) (lf 118209782145171)) (node (lf 11437512780695877238806) (lf 963870381587218476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 119311441748167) (lf 8486529212276024311894) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056518695862450) (lf 846764700405596174) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 270353) (lf 1008901982968873006) (lf 999907982081310788) (lf 270353)) (node (lf 21475295264) (lf 9371783754641110941742) (lf 21475295264) (lf 21475295264)) (node (lf 15101305037) (lf 1022424877485293588) (lf 15101305037) (lf 15101305037)) (node (lf 16980549853) (lf 855780696156143636) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1220741) (lf 3522869) (lf 855774099891585056) (lf 1220741)) (node (lf 3154485291) (lf 1008918473160097797) (lf 3154485291) (lf 3154485291)) (node (lf 14698504331) (lf 7896125297933001785398) (lf 14698504331) (lf 14698504331)) (node (lf 131407277777095) (lf 124809469427768) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3277149) (lf 104466222448676) (lf 1187857)) (node (lf 3959857203) (lf 1135030259721961479) (lf 3959857203) (lf 3959857203)) (node (lf 5436465169) (lf 9372080998813587701818) (lf 5436465169) (lf 5436465169)) (node (lf 138554371768524) (lf 6051252709085342334988) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 5973155865) (lf 139647037456389) (lf 882809992917844024) (lf 5973155865)) (node (lf 9076653869361651925158) (lf 927853678659469356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191327264458147414166) (lf 9371981940512506298464) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 7674674275065304383502) (lf 8523800663) (lf 8523800663))) (node (node (lf 1351717) (lf 918833288956182580) (lf 1044957172629045318) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9298167915131978907694) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1144037465621479630) (lf 1022431474689376278) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 17114587327) (lf 122058408362004) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 598041) (lf 3375425) (lf 846777895753285664) (lf 598041)) (node (lf 11068532859376786292772) (lf 963883578881130574) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724082829) (lf 8265123229802647207990) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282128667113555558440) (lf 15235530940) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11879456909) (lf 3424615) (lf 1044938478783889446) (lf 11879456909)) (node (lf 31339638579237) (lf 1135033558995271782) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229322158224) (lf 9298140910026889052236) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114718383) (lf 8117315066942334484492) (lf 17114718383) (lf 17114718383))) (node (node (lf 1794235) (lf 113258757996588) (lf 107764891746372) (lf 1794235)) (node (lf 12416622761) (lf 1026938369496236076) (lf 12416622761) (lf 12416622761)) (node (lf 1794139) (lf 1022424876948422668) (lf 1794139) (lf 1794139)) (node (lf 2023641) (lf 999907978457432078) (lf 2023641) (lf 2023641))) (node (node (lf 1026919682161262724) (lf 1135006071204577332) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217821735768159698950) (lf 8043618184630142189620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212065) (lf 1022438072430329888) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178761) (lf 6789122477532624715798) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1646761) (lf 3440973) (lf 990896382364319776) (lf 1646761)) (node (lf 105015240155303) (lf 1008923973201428566) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 7896125300132025040954) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811083) (lf 1044959921273897028) (lf 811083) (lf 811083))) (node (node (lf 1728659) (lf 3441009) (lf 891816092124102704) (lf 1728659)) (node (lf 134702591025301) (lf 1026916379263352876) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241853509) (lf 9371927887421373104206) (lf 6241853509) (lf 6241853509)) (node (lf 811091) (lf 8117459182130410602508) (lf 811091) (lf 811091))) (node (node (lf 14832378005) (lf 138547525812268) (lf 122060556173404) (lf 14832378005)) (node (lf 12685107381) (lf 1144040757645852716) (lf 12685107381) (lf 12685107381)) (node (lf 6510321755) (lf 124807187382286) (lf 6510321755) (lf 6510321755)) (node (lf 1024123) (lf 6493974571253223391252) (lf 1024123) (lf 1024123))) (node (node (lf 100617059360931) (lf 1035927978913873974) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973286983) (lf 8486430114392524308532) (lf 5973286983) (lf 5973286983)) (node (lf 15101206689) (lf 124807187578918) (lf 15101206689) (lf 15101206689)) (node (lf 3227927) (lf 7305703369191469744150) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 855785094336938006) (lf 90119)) (node (lf 8486285992611741450374) (lf 918836587491065914) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973352521) (lf 8486466143189543338036) (lf 5973352521) (lf 5973352521)) (node (lf 811043) (lf 1022431475763118118) (lf 811043) (lf 811043))) (node (node (lf 5033271307) (lf 3440975) (lf 8117450185926272122912) (lf 5033271307)) (node (lf 105015105904807) (lf 1026938371845161046) (lf 105015105904807) (lf 105015105904807)) (node (lf 12322920481182758551622) (lf 9298077849736501100602) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941731) (lf 1044959921408114758) (lf 1941731) (lf 1941731))) (node (node (lf 12147925139) (lf 3359091) (lf 1044938479454978096) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 918833285130780716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241689621) (lf 9298185947122674466894) (lf 6241689621) (lf 6241689621)) (node (lf 2007267) (lf 8560280119092047478796) (lf 2007267) (lf 2007267))) (node (node (lf 14832279693) (lf 810743599364210734) (lf 122059079794758) (lf 14832279693)) (node (lf 105015911309487) (lf 8412526041208705155118) (lf 105015911309487) (lf 105015911309487)) (node (lf 68725718605901) (lf 1022435872199081998) (lf 68725718605901) (lf 68725718605901)) (node (lf 2089211) (lf 7674566191972782178324) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597579) (lf 3359023) (lf 7969876227838769135638) (lf 1597579)) (node (lf 11879653543) (lf 1135009369739460666) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 9371981916323250487348) (lf 6107553867) (lf 6107553867)) (node (lf 130307497435301) (lf 1022438073504071728) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1171471) (lf 3178841) (lf 8560280130087163756576) (lf 1171471)) (node (lf 401453) (lf 1135026961925505114) (lf 401453) (lf 401453)) (node (lf 8781650092566125297862) (lf 8486484160886587736122) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 893005) (lf 8117206980551277395980) (lf 893005) (lf 893005))) (node (node (lf 963870385950048390) (lf 3539325) (lf 7969930285327948841008) (lf 963870385950048390)) (node (lf 105015777091735) (lf 1135007169977434156) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 8486511200076538052698) (lf 135804250415303) (lf 135804250415303)) (node (lf 958565) (lf 8117288046444081840142) (lf 958565) (lf 958565))) (node (node (lf 15100813457) (lf 1035923578652311557) (lf 999917877686108228) (lf 15100813457)) (node (lf 4765294659) (lf 9298077843139431333934) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 1022438071625023508) (lf 123710025195727) (lf 123710025195727)) (node (lf 9335178535360133824700) (lf 999895884231999508) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 188423) (lf 3227961) (lf 855775199403229216) (lf 188423)) (node (lf 3959808043) (lf 1026932871938015239) (lf 3959808043) (lf 3959808043)) (node (lf 51132458688525) (lf 9298077847537477845046) (lf 51132458688525) (lf 51132458688525)) (node (lf 135805189808295) (lf 107764756799556) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2214731789) (lf 3473761) (lf 990896382632755236) (lf 2214731789)) (node (lf 12282405043) (lf 1035953267547095140) (lf 12282405043) (lf 12282405043)) (node (lf 114912858317001) (lf 9298086866831360507980) (lf 114912858317001) (lf 114912858317001)) (node (lf 909359) (lf 855771899526119436) (lf 909359) (lf 909359))) (node (node (lf 10805780629) (lf 100064484048940) (lf 1044939579503476792) (lf 10805780629)) (node (lf 1515577) (lf 1035940071326973996) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9372081023002843512934) (lf 1777753) (lf 1777753)) (node (lf 2089207) (lf 122058408312846) (lf 2089207) (lf 2089207))) (node (node (lf 55528894341157) (lf 981883683873701940) (lf 1044957173300133968) (lf 55528894341157)) (node (lf 1026930679425286276) (lf 9298194936729743179822) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332555800609) (lf 1022407286104293408) (lf 53332555800609) (lf 53332555800609)) (node (lf 17047716064) (lf 990896381559013396) (lf 17047716064) (lf 17047716064)))) (node (node (node (lf 1384583) (lf 3522881) (lf 8560118000500578123808) (lf 1384583)) (node (lf 1433647) (lf 1008919575289135182) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 8412724203990356328502) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 124808529952848) (lf 15638241481) (lf 15638241481))) (node (node (lf 7674638256168252850316) (lf 3211625) (lf 999907980068044838) (lf 7674638256168252850316)) (node (lf 11363716797751741530148) (lf 1144052852743716988) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6107619411) (lf 9371954907919625748556) (lf 6107619411) (lf 6107619411)) (node (lf 1657385143260479536) (lf 8117360102938608271372) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1319053) (lf 123151745122309) (lf 14899724476) (lf 1319053)) (node (lf 172631513325618) (lf 1035947767908483116) (lf 172631513325618) (lf 172631513325618)) (node (lf 1558312547387064394) (lf 124809469067276) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2007273) (lf 999917874062229518) (lf 2007273) (lf 2007273))) (node (node (lf 56628003266595) (lf 918834388602028086) (lf 56628003266595) (lf 56628003266595)) (node (lf 127007486173379) (lf 7600977391653600460852) (lf 127007486173379) (lf 127007486173379)) (node (lf 123710025113761) (lf 1022418281489170468) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326217) (lf 7969714098252183502870) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3260709) (lf 8560117995003019984918) (lf 286739)) (node (lf 1384489) (lf 963872583764852794) (lf 1384489) (lf 1384489)) (node (lf 14027399367) (lf 8412697181293080428596) (lf 14027399367) (lf 14027399367)) (node (lf 1859747) (lf 103365904982064) (lf 1859747) (lf 1859747))) (node (node (lf 11476787339) (lf 3211601) (lf 7969885240535582031904) (lf 11476787339)) (node (lf 131404458745999) (lf 1135024762902249558) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858300615) (lf 8265069188806141919290) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958115) (lf 1044959922079203408) (lf 1958115) (lf 1958115))) (node (node (lf 3691192343) (lf 3506547) (lf 972881984928546864) (lf 3691192343)) (node (lf 1499191) (lf 1008905279020367916) (lf 1499191) (lf 1499191)) (node (lf 12544308438262308438036) (lf 9372081009808703979598) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 2023635) (lf 999880490666328078) (lf 2023635) (lf 2023635))) (node (node (lf 2214780943) (lf 837765197128482862) (lf 1044949475510779984) (lf 2214780943)) (node (lf 105015844192430) (lf 9297978763947629002798) (lf 105015844192430) (lf 105015844192430)) (node (lf 8389369933) (lf 1022405086275698708) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 8560009907512451268628) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 999907978994302998) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1144016568994218042) (lf 12416524453) (lf 12416524453)) (node (lf 13758980291) (lf 7896044233139708969014) (lf 13758980291) (lf 13758980291)) (node (lf 9003056068993060733092) (lf 103366441852984) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81605370723237347941498886) (lf 3359067) (lf 855780697229885476) (lf 81605370723237347941498886)) (node (lf 11879694504) (lf 1144034161180262490) (lf 11879694504) (lf 11879694504)) (node (lf 8781650092566125265038) (lf 8486511182484352008250) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315693613) (lf 7231790286609372577804) (lf 7315693613) (lf 7315693613))) (node (node (lf 3825410071) (lf 3441023) (lf 999917876343930928) (lf 3825410071)) (node (lf 105015642841255) (lf 963872580610506796) (lf 105015642841255) (lf 105015642841255)) (node (lf 122609976631447) (lf 9371972930014716657754) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007269) (lf 7674593210272011567118) (lf 2007269) (lf 2007269))) (node (node (lf 11208532131) (lf 1135002772669693998) (lf 7969930297422576746566) (lf 11208532131)) (node (lf 13624729795) (lf 9298086850338686091310) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099727) (lf 1022407285433204758) (lf 122610245099727) (lf 122610245099727)) (node (lf 210015244730486) (lf 8117396136133673811988) (lf 210015244730486) (lf 210015244730486)))) (node (node (node (lf 1237127) (lf 3359035) (lf 855780696961450016) (lf 1237127)) (node (lf 12550758563) (lf 1135019265209892940) (lf 12550758563) (lf 12550758563)) (node (lf 59929625468997) (lf 8412643139197063512118) (lf 59929625468997) (lf 59929625468997)) (node (lf 9076870067985174806694) (lf 114361826566224) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 3391845) (lf 8560280132286187012132) (lf 5436088337)) (node (lf 12550856883) (lf 1135032458745249799) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573265) (lf 8412679180088710447180) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735119) (lf 7969714092754625363980) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563942553) (lf 102258474057735) (lf 999907981276004408) (lf 14563942553)) (node (lf 3825639465) (lf 981897974504865836) (lf 3825639465) (lf 3825639465)) (node (lf 12691792317210438467608) (lf 1022405085738827788) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783975) (lf 990896381156360206) (lf 17114783975) (lf 17114783975))) (node (node (lf 99517145063587) (lf 1008905281637974068) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687899719) (lf 7896026217641687826484) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585320401323098144) (lf 124807187529760) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293443) (lf 8560172037099036901396) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1384581) (lf 3342661) (lf 990895282852692000) (lf 1384581)) (node (lf 25841409253391) (lf 1035941173053407310) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 8486529194683838267446) (lf 121509793800333) (lf 121509793800333)) (node (lf 893027) (lf 15235530942) (lf 893027) (lf 893027))) (node (node (lf 1220755) (lf 3391851) (lf 846777896827027504) (lf 1220755)) (node (lf 101716973740181) (lf 819750793317302316) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134467) (lf 9371981929517390020684) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 104466222252044) (lf 974965) (lf 974965))) (node (node (lf 1548437) (lf 125353251864620) (lf 122058945560644) (lf 1548437)) (node (lf 105016045559987) (lf 1035951066443415596) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832853203) (lf 1022405085873045518) (lf 14832853203) (lf 14832853203)) (node (lf 16443580601) (lf 6789077440436839301140) (lf 16443580601) (lf 16443580601))) (node (node (lf 88859811120682653817520134) (lf 981884783251111990) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 8412634130898297126964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709890961569) (lf 1022424878559035428) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293453) (lf 855774099220496406) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 122058408378390) (lf 1335429)) (node (lf 7046766631) (lf 1008908580172857402) (lf 7046766631) (lf 7046766631)) (node (lf 14564270277) (lf 8412724202890844700724) (lf 14564270277) (lf 14564270277)) (node (lf 107598678076773038304280644) (lf 104465416609840) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1155085) (lf 3391829) (lf 7969930276531855818784) (lf 1155085)) (node (lf 8781505959783715651726) (lf 1008926172358901850) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 9371873833230728282170) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859755) (lf 1044959922616074328) (lf 1859755) (lf 1859755))) (node (node (lf 84023517546404981246148614) (lf 3187075) (lf 7305793455477668479024) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 837769590141796396) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104419557713788950) (lf 8412724221582542372950) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1859795) (lf 7305586271203111387150) (lf 1859795) (lf 1859795))) (node (node (lf 19193315342) (lf 927837189810274350) (lf 1044956072580546652) (lf 19193315342)) (node (lf 139650796011694) (lf 8043618181331607306286) (lf 139650796011694) (lf 139650796011694)) (node (lf 139103053766861) (lf 103364025933844) (lf 139103053766861) (lf 139103053766861)) (node (lf 14020088513050675347548) (lf 8117306064141126238228) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 303109) (lf 3424565) (lf 999920073622388758) (lf 303109)) (node (lf 15637881001) (lf 963882476215304199) (lf 15637881001) (lf 15637881001)) (node (lf 14698537163) (lf 9297996782744185028662) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563847118798918) (lf 936849884207251512) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7600842263877932630150) (lf 3490139) (lf 8560081973902582349860) (lf 7600842263877932630150)) (node (lf 11879645328) (lf 1035951068523839584) (lf 11879645328) (lf 11879645328)) (node (lf 5436465229) (lf 9371972912422530613306) (lf 5436465229) (lf 5436465229)) (node (lf 16980484325) (lf 855766401967898636) (lf 16980484325) (lf 16980484325))) (node (node (lf 5972893717) (lf 95666437472263) (lf 936852088934760504) (lf 5972893717)) (node (lf 135802505322663) (lf 1035930175722176556) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068439) (lf 9298185957018279116896) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443547829) (lf 7674638246268285353998) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013854883) (lf 819754097288069172) (lf 999917877820325958) (lf 12013854883)) (node (lf 1613893) (lf 8412697177994545545262) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161194702) (lf 124807321665558) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 17114783935) (lf 936852086518841364) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 335889) (lf 3506491) (lf 8117360113933724549152) (lf 335889)) (node (lf 26941055082509) (lf 1144026464464650316) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 8412679167994082541622) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047274537) (lf 120958896332892) (lf 7047274537) (lf 7047274537))) (node (node (lf 11879456911) (lf 3539301) (lf 8560081975002093977638) (lf 11879456911)) (node (lf 12550824083) (lf 1135033558256893957) (lf 12550824083) (lf 12550824083)) (node (lf 8265082710607389065360) (lf 8265123241897275113548) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040911055) (lf 6493992581253686394892) (lf 16040911055) (lf 16040911055))) (node (node (lf 1794195) (lf 112155286667271) (lf 999917876880801848) (lf 1794195)) (node (lf 12416639157) (lf 1144027563506122796) (lf 12416639157) (lf 12416639157)) (node (lf 15101272265) (lf 103363489062924) (lf 15101272265) (lf 15101272265)) (node (lf 16577781943) (lf 999906878945787918) (lf 16577781943) (lf 16577781943))) (node (node (lf 810740302977712260) (lf 1035926879268028468) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 98531217785703672605851654) (lf 9371765743541136310324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025212121) (lf 1022425977802244128) (lf 123710025212121) (lf 123710025212121)) (node (lf 3514795) (lf 999920073488171028) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646737) (lf 3342663) (lf 891817190561988640) (lf 1646737)) (node (lf 11142328842871013425166) (lf 1144027564110495822) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 8117504253868195217548) (lf 9371981917422762115126) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 1022435875822960708) (lf 909411) (lf 909411))) (node (node (lf 12013723795) (lf 3285391) (lf 8560118009296671146032) (lf 12013723795)) (node (lf 103916265447573) (lf 963865983540641836) (lf 103916265447573) (lf 103916265447573)) (node (lf 981902380672499858) (lf 8265123242996786741326) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974947) (lf 990896381022142476) (lf 974947) (lf 974947))) (node (node (lf 1810621) (lf 138546786959365) (lf 122059750867024) (lf 1810621)) (node (lf 12819325107) (lf 1135032458745249836) (lf 12819325107) (lf 12819325107)) (node (lf 14698569931) (lf 1022413881966198798) (lf 14698569931) (lf 14698569931)) (node (lf 1777849) (lf 7969669061156398088212) (lf 1777849) (lf 1777849))) (node (node (lf 100616656707747) (lf 1026920779524898870) (lf 100616656707747) (lf 100616656707747)) (node (lf 1646665) (lf 8043708256622689763380) (lf 1646665) (lf 1646665)) (node (lf 15101272273) (lf 1044959919126413348) (lf 15101272273) (lf 15101272273)) (node (lf 3195157) (lf 846773497035620374) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335431) (lf 3440941) (lf 990896381693231126) (lf 1335431)) (node (lf 3825606697) (lf 1035930177937129530) (lf 3825606697) (lf 3825606697)) (node (lf 15638143177) (lf 8486529193584326639668) (lf 15638143177) (lf 15638143177)) (node (lf 130307766132901) (lf 1022431476434206768) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9887797121270329483268) (lf 3359063) (lf 8117540257918819696672) (lf 9887797121270329483268)) (node (lf 3288719405) (lf 1035947770123173978) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 9298122885732774887482) (lf 122609439694991) (lf 122609439694991)) (node (lf 9224444023323630321834) (lf 5903597691702104670220) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 819738705199775878) (lf 3416479) (lf 999906881227489328) (lf 819738705199775878)) (node (lf 105015777091763) (lf 981884780365135916) (lf 105015777091763) (lf 105015777091763)) (node (lf 119311441748119) (lf 9298185951520720978006) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 855771899660337166) (lf 2007157) (lf 2007157))) (node (node (lf 794657) (lf 1008901983103090734) (lf 7969930296323065118788) (lf 794657)) (node (lf 21475229728) (lf 7600977388355065577518) (lf 21475229728) (lf 21475229728)) (node (lf 16980386013) (lf 1022425976996937748) (lf 16980386013) (lf 16980386013)) (node (lf 16980549821) (lf 7231916391796985692180) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1351813) (lf 3408183) (lf 7674584212968361459744) (lf 1351813)) (node (lf 3020251171) (lf 1008918475643289676) (lf 3020251171) (lf 3020251171)) (node (lf 1679437) (lf 8043699250522946633782) (lf 1679437) (lf 1679437)) (node (lf 135805324288199) (lf 1044959920468590648) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1140973581) (lf 3318163) (lf 936852087592583204) (lf 1140973581)) (node (lf 3959873587) (lf 1135030260460388448) (lf 3959873587) (lf 3959873587)) (node (lf 6510223437) (lf 7896134317226884448332) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 6125039685380314759180) (lf 1957999) (lf 1957999))) (node (node (lf 10268893333) (lf 95666437472300) (lf 936853188446388280) (lf 10268893333)) (node (lf 9076653869361651925142) (lf 963882476215304236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571222) (lf 9372081019704308629600) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 999900281875922958) (lf 8523800631) (lf 8523800631))) (node (node (lf 55528357404707) (lf 918833289090400308) (lf 999917878491414608) (lf 55528357404707)) (node (lf 125907840311491) (lf 9371954891426951331886) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144037465621446862) (lf 972859989528608790) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 9408965512754617893054) (lf 882809990501924884) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 598057) (lf 3408193) (lf 855785095008026656) (lf 598057)) (node (lf 90673421184014633310388236) (lf 963883579015348302) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713566560397) (lf 8412697182392592056374) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257893) (lf 127555966140515) (lf 15638257893) (lf 15638257893))) (node (node (lf 14026940557) (lf 3457383) (lf 936853187238428710) (lf 14026940557)) (node (lf 31339638579221) (lf 1144040757645852677) (lf 31339638579221) (lf 31339638579221)) (node (lf 1008921229187940496) (lf 9371927886321861476428) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16040714415) (lf 846773496364531724) (lf 16040714415) (lf 16040714415))) (node (node (lf 14698373267) (lf 117656670355500) (lf 108864403374150) (lf 14698373267)) (node (lf 12416622745) (lf 1135024762163740716) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388745191374922) (lf 1022425976460066828) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2023609) (lf 7969930266636251168782) (lf 2023609) (lf 2023609))) (node (node (lf 1026919682362613892) (lf 1144013270325116980) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 113812943986883) (lf 8264979113515059462196) (lf 113812943986883) (lf 113812943986883)) (node (lf 123710025179345) (lf 124809469231136) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211529) (lf 846764700942467094) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7379454317793767374980) (lf 3457357) (lf 122058542678048) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 1008923973335646294) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 8043699252721969889338) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811051) (lf 1022431477910601798) (lf 811051) (lf 811051))) (node (node (lf 1220629) (lf 3457393) (lf 936852088397889584) (lf 1220629)) (node (lf 103915996881045) (lf 1135002771930857516) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852499033) (lf 8412724217184495861838) (lf 7852499033) (lf 7852499033)) (node (lf 811059) (lf 7969930265536739541004) (lf 811059) (lf 811059))) (node (node (lf 12684894349) (lf 139646432804869) (lf 127558248530024) (lf 12684894349)) (node (lf 139100906021045) (lf 1144052852273938476) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332555817037) (lf 1022424877082640398) (lf 53332555817037) (lf 53332555817037)) (node (lf 1040507) (lf 6789122476433113088020) (lf 1040507) (lf 1040507))) (node (node (lf 127005338427555) (lf 1135007170581987382) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028807) (lf 9298086853637220974644) (lf 7047028807) (lf 7047028807)) (node (lf 8302034753247350751392) (lf 124807321796646) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3277079) (lf 7674638250666331865110) (lf 3277079) (lf 3277079)))))) (node (node (node (node (node (lf 155659) (lf 3522847) (lf 7674674279463350894614) (lf 155659)) (node (lf 8486322021408760414342) (lf 918836587625283642) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7047094345) (lf 9298122882434240004148) (lf 7047094345) (lf 7047094345)) (node (lf 1876195) (lf 1022435873809694758) (lf 1876195) (lf 1876195))) (node (node (lf 9597722763) (lf 3457359) (lf 999906880153747488) (lf 9597722763)) (node (lf 105015105904783) (lf 1035945571099918422) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364581849158054887438) (lf 9371864826031473524794) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056429) (lf 1022435876628267088) (lf 2056429) (lf 2056429))) (node (node (lf 12147957909) (lf 3391859) (lf 882809992380973104) (lf 12147957909)) (node (lf 9002839869819446395028) (lf 927840484519739436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7852302357) (lf 9371972923417646891086) (lf 7852302357) (lf 7852302357)) (node (lf 2007251) (lf 5903624714399380570126) (lf 2007251) (lf 2007251))) (node (node (lf 14832607381) (lf 810743599498428462) (lf 972891881472720976) (lf 14832607381)) (node (lf 140200551866551) (lf 9297969756748374245422) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321741) (lf 124809469083662) (lf 6510321741) (lf 6510321741)) (node (lf 2056411) (lf 7969714097152671875092) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1335443) (lf 3408175) (lf 8117450180428713984022) (lf 1335443)) (node (lf 12416524455) (lf 1144016568389681157) (lf 12416524455) (lf 12416524455)) (node (lf 6107521091) (lf 9372080995515052818484) (lf 6107521091) (lf 6107521091)) (node (lf 9003074085041039229124) (lf 122057602654256) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 3154255887) (lf 3277145) (lf 1044957170078908448) (lf 3154255887)) (node (lf 401449) (lf 1144034160575987717) (lf 401449) (lf 401449)) (node (lf 8191291231262545068174) (lf 9298140900131284402234) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 892973) (lf 5903624713299868942348) (lf 892973) (lf 892973))) (node (node (lf 1253401) (lf 3359103) (lf 8117504237917893689392) (lf 1253401)) (node (lf 135802505339063) (lf 1144014369366392876) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 9298167939321234718810) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 999887087736193038) (lf 7852564533) (lf 7852564533))) (node (node (lf 123156108083344) (lf 1035923580733145134) (lf 8560262135479863541828) (lf 123156108083344)) (node (lf 13356277955) (lf 9371864819434403758126) (lf 13356277955) (lf 13356277955)) (node (lf 123710025162959) (lf 124809469132820) (lf 123710025162959) (lf 123710025162959)) (node (lf 2089087) (lf 855785094202720276) (lf 2089087) (lf 2089087)))) (node (node (node (lf 319495) (lf 3277113) (lf 999890387479085088) (lf 319495)) (node (lf 11745452195) (lf 1035940071326973957) (lf 11745452195) (lf 11745452195)) (node (lf 51132727140421) (lf 9371864823832450269238) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394310) (lf 124807724630084) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3288473613) (lf 3490145) (lf 1044939578161299492) (lf 3288473613)) (node (lf 12550840499) (lf 1035953267681312868) (lf 12550840499) (lf 12550840499)) (node (lf 123709085573325) (lf 9371873843126332932172) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523735143) (lf 7231844329804901122060) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416393365) (lf 100064618266668) (lf 7674728341350577111096) (lf 12416393365)) (node (lf 3825655861) (lf 1135019264605519916) (lf 3825655861) (lf 3825655861)) (node (lf 6510288983) (lf 16845865059) (lf 6510288983) (lf 6510288983)) (node (lf 2023655) (lf 891817189354029070) (lf 2023655) (lf 2023655))) (node (node (lf 88253503491431971867082756) (lf 1008905279020367877) (lf 999920078051573848) (lf 88253503491431971867082756)) (node (lf 1026932878448541828) (lf 9372080992216517935150) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 53332555735073) (lf 1022408385615937568) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162371) (lf 122058542579732) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1646727) (lf 3547567) (lf 104466222415904) (lf 1646727)) (node (lf 26941189349415) (lf 1026933973664432206) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306960662733) (lf 8486511180285328752694) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241449) (lf 124809066823768) (lf 15638241449) (lf 15638241449))) (node (node (lf 1204243) (lf 3309929) (lf 8117504232420335550502) (lf 1204243)) (node (lf 11363716796102272647188) (lf 1144052852273938439) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6107586627) (lf 9298185946023162839116) (lf 6107586627) (lf 6107586627)) (node (lf 1657385143260282928) (lf 846777894411108364) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1548449) (lf 123154228576300) (lf 127556101046376) (lf 1548449)) (node (lf 172631513325610) (lf 1135026961187029036) (lf 172631513325610) (lf 172631513325610)) (node (lf 122610379350227) (lf 1044959917515800588) (lf 122610379350227) (lf 122610379350227)) (node (lf 2007257) (lf 999920073085517838) (lf 2007257) (lf 2007257))) (node (node (lf 56628540203047) (lf 927841587722567734) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023044291) (lf 7896125296833490157620) (lf 127008023044291) (lf 127008023044291)) (node (lf 15101321377) (lf 103365099675684) (lf 15101321377) (lf 15101321377)) (node (lf 3178765) (lf 8117288050842128351254) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 104466222333974) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 963872583899070522) (lf 2751782949) (lf 2751782949)) (node (lf 14564270279) (lf 8486484157588052852788) (lf 14564270279) (lf 14564270279)) (node (lf 1876069) (lf 124807187660848) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3244369) (lf 8117459193125526880288) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 1144031962022789206) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609573945547) (lf 8412643141396086767674) (lf 122609573945547) (lf 122609573945547)) (node (lf 1958091) (lf 990910671921840216) (lf 1958091) (lf 1958091))) (node (node (lf 5838675991) (lf 3539315) (lf 990896383438061616) (lf 5838675991)) (node (lf 31339772796967) (lf 1026919677798285356) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 8265123247394833252438) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 5903633721598635327502) (lf 2023603) (lf 2023603))) (node (node (lf 19193397270) (lf 837765197262700590) (lf 990910678028746840) (lf 19193397270)) (node (lf 1144019321196298414) (lf 7527109347266800336942) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 12839492374438441861196) (lf 1022408384810631188) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1711436586065756268) (lf 6493992585651732906004) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1089541) (lf 3522863) (lf 8117504223624242528278) (lf 1089541)) (node (lf 15637749925) (lf 927853682350473292) (lf 15637749925) (lf 15637749925)) (node (lf 14698520779) (lf 8043618185729653817398) (lf 14698520779) (lf 14698520779)) (node (lf 9003074083391570215076) (lf 124807187726392) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 113811198713999) (lf 3391835) (lf 7231916400593078714404) (lf 113811198713999)) (node (lf 97318457376912) (lf 1026943869269082208) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781650092016033906830) (lf 9298167921729048674362) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389501005) (lf 7674512144379207122956) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972893719) (lf 3473791) (lf 8560262124484747264048) (lf 5972893719)) (node (lf 105015642841239) (lf 981886979388424236) (lf 105015642841239) (lf 105015642841239)) (node (lf 118211661586583) (lf 9298194960918998990938) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007221) (lf 999890386271125518) (lf 2007221) (lf 2007221))) (node (node (lf 11476967587) (lf 1144009971790233646) (lf 8117504250012521594950) (lf 11476967587)) (node (lf 14161600707) (lf 8265105211006091182126) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612375) (lf 1022408384944848918) (lf 140202699612375) (lf 140202699612375)) (node (lf 210015244730478) (lf 8560117993903508357140) (lf 210015244730478) (lf 210015244730478)))) (node (node (node (lf 1368199) (lf 3391803) (lf 7231916398394055458848) (lf 1368199)) (node (lf 12550758539) (lf 1135019264605519879) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 8486430115492035936310) (lf 51132458639373) (lf 51132458639373)) (node (lf 1908841) (lf 124808529936464) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 3424613) (lf 6789194543922755797030) (lf 5436219409)) (node (lf 12282388643) (lf 1135032459483644004) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 8486466156383682871372) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735087) (lf 8117288045344570212364) (lf 8523735087) (lf 8523735087))) (node (node (lf 14564139161) (lf 102263641554988) (lf 8117504242315940200504) (lf 14564139161)) (node (lf 3825639449) (lf 1008919572671741996) (lf 3825639449) (lf 3825639449)) (node (lf 15101272279) (lf 1022407284762116108) (lf 15101272279) (lf 15101272279)) (node (lf 17114783959) (lf 122058542530574) (lf 17114783959) (lf 17114783959))) (node (node (lf 125905424130211) (lf 1026919680013271092) (lf 125905424130211) (lf 125905424130211)) (node (lf 56630687883331) (lf 8264961099116549947444) (lf 56630687883331) (lf 56630687883331)) (node (lf 1585320401323032608) (lf 124807321747488) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326211) (lf 999907978860085268) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1646725) (lf 3162439) (lf 122058408460320) (lf 1646725)) (node (lf 11142049619144025096206) (lf 1135020364721520718) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 130305886822541) (lf 9298185933928534933558) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007725) (lf 127558584090728) (lf 1007725) (lf 1007725))) (node (node (lf 12013707411) (lf 3441003) (lf 855785096081768496) (lf 12013707411)) (node (lf 103915996995749) (lf 837765192095219756) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134419) (lf 9372081008709192351820) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 122058408296460) (lf 958563) (lf 958563))) (node (node (lf 1810581) (lf 126450682658821) (lf 122059079778374) (lf 1810581)) (node (lf 12819341499) (lf 1135030259721961516) (lf 12819341499) (lf 12819341499)) (node (lf 14832853195) (lf 1022407284896333838) (lf 14832853195) (lf 14832853195)) (node (lf 16443449529) (lf 855766402504769556) (lf 16443449529) (lf 16443449529))) (node (node (lf 88859811120685952419553286) (lf 981884783385329718) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 8486421107193269551156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15101305041) (lf 936838889090973732) (lf 15101305041) (lf 15101305041)) (node (lf 3326221) (lf 846767999477399574) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 882809990636142614) (lf 1597573)) (node (lf 3288670245) (lf 1026922978548154426) (lf 3288670245) (lf 3288670245)) (node (lf 15638012101) (lf 8486511179185817124916) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280612) (lf 124807321878576) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 9887652990688889487364) (lf 3424597) (lf 8117504229121800667168) (lf 9887652990688889487364)) (node (lf 8781505959783715618958) (lf 1026940570734198874) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131406606508239) (lf 8265105217603160948794) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056395) (lf 124809469722716) (lf 2056395) (lf 2056395))) (node (node (lf 118207768879251) (lf 3219847) (lf 7674728336952530599984) (lf 118207768879251)) (node (lf 11437512781245968695334) (lf 918834384642424876) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12618104419007622332438) (lf 9298167937122211463254) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859763) (lf 999881590177972238) (lf 1859763) (lf 1859763))) (node (node (lf 1318945) (lf 963865986829303854) (lf 127558248546408) (lf 1318945)) (node (lf 3825606689) (lf 8264979110216524578862) (lf 3825606689) (lf 3825606689)) (node (lf 14832853197) (lf 124807187431444) (lf 14832853197) (lf 14832853197)) (node (lf 1711436585663037532) (lf 8560027921910960783380) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 565253) (lf 3473717) (lf 1044957169407819798) (lf 565253)) (node (lf 8560118009301034123428) (lf 963882479503720524) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893197963) (lf 9371783759039157452854) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798886) (lf 1022431476971077688) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 927837190414786694) (lf 3539291) (lf 8117396144929766834212) (lf 927837190414786694)) (node (lf 1466419) (lf 1035951068658057312) (lf 1466419) (lf 1466419)) (node (lf 5436465225) (lf 9298194943326812946490) (lf 5436465225) (lf 5436465225)) (node (lf 15906676941) (lf 7231799293808627335180) (lf 15906676941) (lf 15906676941))) (node (node (lf 3825475609) (lf 113258757996549) (lf 122058408656952) (lf 3825475609)) (node (lf 135802505322647) (lf 1135009369000722476) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116066455) (lf 9371972933313251541088) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023543) (lf 999895883829346318) (lf 2023543) (lf 2023543))) (node (node (lf 12013887651) (lf 837768495663366196) (lf 8560262136579375169606) (lf 12013887651)) (node (lf 6778560579) (lf 9298140893534214635566) (lf 6778560579) (lf 6778560579)) (node (lf 1008928926708973774) (lf 1022424877619511318) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 17114718431) (lf 972880883537870868) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 598033) (lf 3522875) (lf 999895885037305888) (lf 598033)) (node (lf 59926403915789) (lf 1144026463994478599) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 8486466144289054965814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7047258185) (lf 124809335242844) (lf 7047258185) (lf 7047258185))) (node (node (lf 14026940559) (lf 3359079) (lf 8560118003799113007142) (lf 14026940559)) (node (lf 6863008549520194945170) (lf 1135033558861054054) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 941365585509941392) (lf 8412697194487219961932) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040911023) (lf 7674584201973245181964) (lf 16040911023) (lf 16040911023))) (node (node (lf 1532043) (lf 112159246352428) (lf 999920075904090168) (lf 1532043)) (node (lf 12416639145) (lf 981902372551442476) (lf 12416639145) (lf 12416639145)) (node (lf 15101272217) (lf 124807187365900) (lf 15101272217) (lf 15101272217)) (node (lf 16577650871) (lf 7674737325460087685134) (lf 16577650871) (lf 16577650871))) (node (node (lf 1026913085091496068) (lf 1135006071070359604) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 98531217821732469624815622) (lf 7527109350565335220276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025212113) (lf 1022431475360464928) (lf 123710025212113) (lf 123710025212113)) (node (lf 3547567) (lf 8560280123490093989908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384601) (lf 3375437) (lf 936853186835775520) (lf 1384601)) (node (lf 105015240155307) (lf 981902375437156438) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707800064226900869260) (lf 9372080996614564446262) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909387) (lf 1022438074846249028) (lf 909387) (lf 909387))) (node (node (lf 14161207443) (lf 3375473) (lf 104466222546992) (lf 14161207443)) (node (lf 101716973625493) (lf 981880382318559276) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973368853) (lf 8486484171881704013902) (lf 5973368853) (lf 5973368853)) (node (lf 974931) (lf 999906878811570188) (lf 974931) (lf 974931))) (node (node (lf 10805747853) (lf 138547391594540) (lf 990910677894529112) (lf 10805747853)) (node (lf 12819325099) (lf 1144039658134208556) (lf 12819325099) (lf 12819325099)) (node (lf 9224371956933029675210) (lf 1022418280012775438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 15638143161) (lf 999881590580625428) (lf 15638143161) (lf 15638143161))) (node (node (lf 100617059377319) (lf 1035927978779656246) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528773) (lf 8265069185507607035956) (lf 4899528773) (lf 4899528773)) (node (lf 123709622460577) (lf 1022413883576811558) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277077) (lf 855780696290361366) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 122058542596118) (lf 1597575)) (node (lf 7046832169) (lf 1135009369000722437) (lf 7046832169) (lf 7046832169)) (node (lf 1663051) (lf 9298185932829023305780) (lf 1663051) (lf 1663051)) (node (lf 134705812644037) (lf 936845487771353136) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 13758472331) (lf 3424599) (lf 999917875270189088) (lf 13758472331)) (node (lf 3288719405) (lf 1135026961187028997) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 9371909862027747311674) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941613) (lf 6493893502061884063756) (lf 1941613) (lf 1941613))) (node (node (lf 963853893275631750) (lf 3441021) (lf 8560172052492199690288) (lf 963853893275631750)) (node (lf 101717107957927) (lf 1008906378532012076) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 9298194958719975735382) (lf 122610110881991) (lf 122610110881991)) (node (lf 8389566565) (lf 7231844330904412749838) (lf 8389566565) (lf 8389566565))) (node (node (lf 6509830169) (lf 1026916379263352837) (lf 8117504248913009967172) (lf 6509830169)) (node (lf 175925618933792) (lf 7896125293534955274286) (lf 175925618933792) (lf 175925618933792)) (node (lf 16980353229) (lf 936830092997951508) (lf 16980353229) (lf 16980353229)) (node (lf 16980484317) (lf 7674638249566820237332) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1613957) (lf 3424567) (lf 999889287967440928) (lf 1613957)) (node (lf 3959791659) (lf 1008918473160097799) (lf 3959791659) (lf 3959791659)) (node (lf 51132727140427) (lf 8265060179407863906358) (lf 51132727140427) (lf 51132727140427)) (node (lf 135805324288167) (lf 12752224355) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731791) (lf 3375457) (lf 122058408493092) (lf 2214731791)) (node (lf 3691405347) (lf 1144037459580928096) (lf 3691405347) (lf 3691405347)) (node (lf 5436448785) (lf 8043708269816829296716) (lf 5436448785) (lf 5436448785)) (node (lf 909415) (lf 6493974566855176880140) (lf 909415) (lf 909415))) (node (node (lf 10805780631) (lf 95666571690028) (lf 972881985465417784) (lf 10805780631)) (node (lf 9076626847213796245654) (lf 981896874993221676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 9298194966416557129828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 8560117990604973473806) (lf 7986798679) (lf 7986798679))) (node (node (lf 29140078370853) (lf 927840488210939956) (lf 8560262142076933308496) (lf 29140078370853)) (node (lf 125907840344261) (lf 8486529190285791756334) (lf 125907840344261) (lf 125907840344261)) (node (lf 1144036915530088654) (lf 1022438071759241238) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 2089213) (lf 891817189756682260) (lf 2089213) (lf 2089213)))) (node (node (node (lf 79791760605869320014184452) (lf 3440961) (lf 7674674284960909033504) (lf 79791760605869320014184452)) (node (lf 11068532859376786292748) (lf 981897977390645326) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793849485) (lf 8486484158687564480566) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108608659625) (lf 127558584074344) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11879587985) (lf 3506535) (lf 990896382766972966) (lf 11879587985)) (node (lf 29140480991253) (lf 1144040758115811430) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 8412724216084984234060) (lf 1728595) (lf 1728595)) (node (lf 7449944145) (lf 7231916387398939181068) (lf 7449944145) (lf 7449944145))) (node (node (lf 14698373259) (lf 117656804573228) (lf 114361961513040) (lf 14698373259)) (node (lf 833265998702641304) (lf 1144031961552699436) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1558312547454246994) (lf 1022431474018287628) (lf 1558312547454246994) (lf 1558312547454246994)) (node (lf 16577798361) (lf 8117504219226196017166) (lf 16577798361) (lf 16577798361))) (node (node (lf 1368103) (lf 1144013270459334708) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 8412553066105004310580) (lf 118211393167559) (lf 118211393167559)) (node (lf 15101321433) (lf 1044959918857977888) (lf 15101321433) (lf 15101321433)) (node (lf 3227913) (lf 855771900197208086) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1138699) (lf 3490125) (lf 1044939577892864032) (lf 1138699)) (node (lf 105015240155279) (lf 1026938369496236037) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 8265060181606887161914) (lf 1695823) (lf 1695823)) (node (lf 614443) (lf 1022435875957178438) (lf 614443) (lf 614443))) (node (node (lf 3556941843) (lf 3482023) (lf 972880885416919088) (lf 3556941843)) (node (lf 134702322458773) (lf 1144009971319816236) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241853461) (lf 8486511193479468286030) (lf 6241853461) (lf 6241853461)) (node (lf 679987) (lf 999913475881435148) (lf 679987) (lf 679987))) (node (node (lf 14832377997) (lf 139646903238700) (lf 972885284402954308) (lf 14832377997)) (node (lf 16980091067) (lf 7527082325669036064814) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057755) (lf 1022425976594284558) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007707) (lf 846764700808249364) (lf 1007707) (lf 1007707))) (node (node (lf 127005875298467) (lf 1135007169977434119) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416069) (lf 9371873829932193398836) (lf 5436416069) (lf 5436416069)) (node (lf 827491) (lf 1022424878693253158) (lf 827491) (lf 827491)) (node (lf 3293463) (lf 7969786155846221561878) (lf 3293463) (lf 3293463)))))) (node (node (node (node (node (lf 286731) (lf 3178789) (lf 7969822184643240591382) (lf 286731)) (node (lf 8486322024707362447494) (lf 927843786745823290) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7047159881) (lf 9371909858729212428340) (lf 7047159881) (lf 7047159881)) (node (lf 1892579) (lf 1022438072832983078) (lf 1892579) (lf 1892579))) (node (node (lf 1155211) (lf 3490127) (lf 8560172043696106668064) (lf 1155211)) (node (lf 105015105872015) (lf 1135024762768031830) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758551566) (lf 7896134307331279798330) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1941707) (lf 1022438075651555408) (lf 1941707) (lf 1941707))) (node (node (lf 810731505810817156) (lf 3424627) (lf 891817191635730480) (lf 810731505810817156)) (node (lf 9002857884217955877012) (lf 963869282075574316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308438262711205956) (lf 9298194954321929224270) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 2007219) (lf 855765302590472206) (lf 2007219) (lf 2007219))) (node (node (lf 14832607373) (lf 819750798618968110) (lf 990906279982235728) (lf 14832607373)) (node (lf 140200551866543) (lf 8264961095818015064110) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389402717) (lf 138003608616974) (lf 8389402717) (lf 8389402717)) (node (lf 2056379) (lf 8117288049742616723476) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597587) (lf 3440943) (lf 999906879482658838) (lf 1597587)) (node (lf 15637749927) (lf 1144016568860000314) (lf 15637749927) (lf 15637749927)) (node (lf 6107521035) (lf 7527109351664846848054) (lf 6107521035) (lf 6107521035)) (node (lf 9003074085041039229092) (lf 124809469362224) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 3154239499) (lf 3293529) (lf 6789194542823244169252) (lf 3154239499)) (node (lf 401425) (lf 1144034161046044762) (lf 401425) (lf 401425)) (node (lf 8781587041621250719886) (lf 9371927876426256826426) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501029) (lf 6051198665889813790732) (lf 8389501029) (lf 8389501029))) (node (node (lf 1677910037) (lf 3383707) (lf 999913478297354288) (lf 1677910037)) (node (lf 101717107859607) (lf 918836583665713196) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 9371954915616207143002) (lf 135804250415255) (lf 135804250415255)) (node (lf 958517) (lf 6493992582353198022670) (lf 958517) (lf 958517))) (node (node (lf 2617548835) (lf 1035923580867362862) (lf 999920076709396548) (lf 2617548835)) (node (lf 13624713411) (lf 8043708253324154880046) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862871) (lf 1044959918052671508) (lf 140202833862871) (lf 140202833862871)) (node (lf 1720444884832141422) (lf 7231952420594004721684) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 581639) (lf 3309881) (lf 6789194540624220913696) (lf 581639)) (node (lf 12550791339) (lf 1035940073541779532) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 8043708257722201391158) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394278) (lf 108864268427334) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5435957261) (lf 3514795) (lf 7674728330355460833316) (lf 5435957261)) (node (lf 12148170915) (lf 1135032458745249797) (lf 12148170915) (lf 12148170915)) (node (lf 114912858316945) (lf 8043744298613848326220) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449927759) (lf 7305631306099873546252) (lf 7449927759) (lf 7449927759))) (node (node (lf 14563877013) (lf 102258474057733) (lf 7969876246530466807864) (lf 14563877013)) (node (lf 3825655849) (lf 1144026463994478636) (lf 3825655849) (lf 3825655849)) (node (lf 6510288969) (lf 1022395190134030348) (lf 6510288969) (lf 6510288969)) (node (lf 2023639) (lf 936853185627815950) (lf 2023639) (lf 2023639))) (node (node (lf 88255274378863047984037892) (lf 1008905281503756340) (lf 8560280160873489334360) (lf 88255274378863047984037892)) (node (lf 1026932878649892996) (lf 6863008549512073887796) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 53332287299617) (lf 1022413883174158368) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195139) (lf 1044939577087557652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1187973) (lf 3178821) (lf 936852087324147744) (lf 1187973)) (node (lf 26941189349391) (lf 1026933973798649934) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 9298167919530025418806) (lf 130306155323533) (lf 130306155323533)) (node (lf 1049465172316979368) (lf 124809335259228) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1543675923) (lf 3342697) (lf 999913477626265638) (lf 1543675923)) (node (lf 103916265447603) (lf 1144052852877934716) (lf 103916265447603) (lf 103916265447603)) (node (lf 6107586579) (lf 9371972922318135263308) (lf 6107586579) (lf 6107586579)) (node (lf 1657385142991847472) (lf 855785093665849356) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1810593) (lf 123151745122311) (lf 972885284268736580) (lf 1810593)) (node (lf 1414197357163462698) (lf 1144034160575987756) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 14967087323) (lf 1022398488803180558) (lf 14967087323) (lf 14967087323)) (node (lf 2007225) (lf 1044957168870948878) (lf 2007225) (lf 2007225))) (node (node (lf 88858040197222780681601030) (lf 927841587856785462) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 8043699249423435006004) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890961617) (lf 124807187562532) (lf 123709890961617) (lf 123709890961617)) (node (lf 3195149) (lf 999887088273063958) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1138821) (lf 3162407) (lf 936852086653059094) (lf 1138821)) (node (lf 3288670247) (lf 981886982408585274) (lf 3288670247) (lf 3288670247)) (node (lf 15638012103) (lf 9298140896832749518900) (lf 15638012103) (lf 15638012103)) (node (lf 64328477483045) (lf 103365905178672) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1400971) (lf 3342673) (lf 999907979665391648) (lf 1400971)) (node (lf 8781505959783715651750) (lf 1144031962157006934) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609573945543) (lf 8486430117691059191866) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958059) (lf 1022438076188426328) (lf 1958059) (lf 1958059))) (node (node (lf 5838659603) (lf 3252619) (lf 122058542809136) (lf 5838659603)) (node (lf 31339772698647) (lf 1135006070465789996) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 9298140915524447191126) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056403) (lf 6493929531958414721038) (lf 2056403) (lf 2056403))) (node (node (lf 19193397262) (lf 918829990421299246) (lf 122060287754328) (lf 19193397262)) (node (lf 139650796044470) (lf 7600896323561772761134) (lf 139650796044470) (lf 139650796044470)) (node (lf 123709890977997) (lf 1022413882368851988) (lf 123709890977997) (lf 123709890977997)) (node (lf 1711436586065756252) (lf 6789140490831622602772) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 106501) (lf 3375413) (lf 999913476552523798) (lf 106501)) (node (lf 12416589993) (lf 927853682484691020) (lf 12416589993) (lf 12416589993)) (node (lf 13758980235) (lf 8264979114614571089974) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 124807321944120) (lf 1892455) (lf 1892455))) (node (node (lf 783705509597364358) (lf 3440987) (lf 7969786163542802956324) (lf 783705509597364358)) (node (lf 11879694480) (lf 1026943869403299936) (lf 11879694480) (lf 11879694480)) (node (lf 1712209) (lf 9371954898024021098554) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 5903633720499123699724) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214797333) (lf 3506559) (lf 999920075367219248) (lf 2214797333)) (node (lf 100617327796375) (lf 1008908577555300396) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 9371981937213971415130) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549861) (lf 846773496498749454) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013838499) (lf 1144009971924451374) (lf 999913479773749318) (lf 12013838499)) (node (lf 14161633475) (lf 9298122879135705120814) (lf 14161633475) (lf 14161633475)) (node (lf 140202699612367) (lf 103364160151574) (lf 140202699612367) (lf 140202699612367)) (node (lf 1720444884832141422) (lf 104466222317588) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1630343) (lf 3440955) (lf 7674638256163890004000) (lf 1630343)) (node (lf 837765199679471754) (lf 1135019265344110668) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100344827939109294114947140) (lf 9298086854736732602422) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047274597) (lf 118759873077336) (lf 7047274597) (lf 7047274597))) (node (node (lf 9731956877) (lf 3457381) (lf 846773498109362214) (lf 9731956877)) (node (lf 12282388627) (lf 1144039658604183652) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556881) (lf 9298122895628379537484) (lf 123709085556881) (lf 123709085556881)) (node (lf 7449731119) (lf 999887087601975308) (lf 7449731119) (lf 7449731119))) (node (node (lf 7969822190145161576596) (lf 112155286667269) (lf 999913478834225208) (lf 7969822190145161576596)) (node (lf 11511025036863824265240) (lf 1026933971449659436) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384969) (lf 1022413881831981068) (lf 14564384969) (lf 14564384969)) (node (lf 17114783927) (lf 7674728318260832927758) (lf 17114783927) (lf 17114783927))) (node (node (lf 125906229436579) (lf 1026919680147488820) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 8412535051706494795828) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585320401054597152) (lf 138001461280800) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3416479) (lf 999913476418306068) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253521) (lf 3211591) (lf 1044938478381236256) (lf 1253521)) (node (lf 11142328842871013457958) (lf 1135020364855738446) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 130306960629901) (lf 9371972910223507357750) (lf 130306960629901) (lf 130306960629901)) (node (lf 893003) (lf 1022425980218163268) (lf 893003) (lf 893003))) (node (node (lf 14161191059) (lf 3457387) (lf 7969822198936891752496) (lf 14161191059)) (node (lf 99517816152213) (lf 918829986595848236) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698569923) (lf 8265105228598277226574) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 882809989965053964) (lf 958547) (lf 958547))) (node (node (lf 1548429) (lf 126452763508780) (lf 972891881338503248) (lf 1548429)) (node (lf 12685107379) (lf 1144037459110920236) (lf 12685107379) (lf 12685107379)) (node (lf 14967070931) (lf 1022408384407977998) (lf 14967070931) (lf 14967070931)) (node (lf 1908953) (lf 7305586274501646270484) (lf 1908953) (lf 1908953))) (node (node (lf 88859811120685952352403462) (lf 1008906381015384118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489772093574) (lf 9298077846437966217268) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709890896033) (lf 1022431475628900388) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162383) (lf 7305658333195195957270) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 936853186164686870) (lf 1138823)) (node (lf 3825541157) (lf 1026922978682372154) (lf 3825541157) (lf 3825541157)) (node (lf 14564335817) (lf 9298167918430513791028) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076771388835266596) (lf 1022424879364341808) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887797105876965343236) (lf 3473749) (lf 999913477223612448) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 1026940570868416602) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122609573945487) (lf 8412679170193105797178) (lf 122609573945487) (lf 122609573945487)) (node (lf 2056363) (lf 1044959922884509788) (lf 2056363) (lf 2056363))) (node (node (lf 118209782161559) (lf 3375485) (lf 7969876242132420296752) (lf 118209782161559)) (node (lf 11437512781245968695318) (lf 927841584031383596) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 122610110882003) (lf 9371954913417183887446) (lf 122610110882003) (lf 122610110882003)) (node (lf 1728691) (lf 6493974567954688507918) (lf 1728691) (lf 1728691))) (node (node (lf 270361) (lf 981880385338818606) (lf 8117459212916736180292) (lf 270361)) (node (lf 21475295280) (lf 9297996778346138517550) (lf 21475295280) (lf 21475295280)) (node (lf 16980353243) (lf 124807321649172) (lf 16980353243) (lf 16980353243)) (node (lf 16980549869) (lf 846773496901402644) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1155205) (lf 3506485) (lf 846766900636844064) (lf 1155205)) (node (lf 1400875) (lf 981896878013235276) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 7600977392753112088630) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563297027211302) (lf 1022438074040942648) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 927837190347636870) (lf 3244381) (lf 8560118002699601379364) (lf 927837190347636870)) (node (lf 3691421747) (lf 1135030260326170720) (lf 3691421747) (lf 3691421747)) (node (lf 6510223439) (lf 9371981919621785370682) (lf 6510223439) (lf 6510223439)) (node (lf 16980484301) (lf 999881590043754508) (lf 16980484301) (lf 16980484301))) (node (node (lf 5972959257) (lf 138547525812229) (lf 1044938479991849016) (lf 5972959257)) (node (lf 7010591510958326464662) (lf 1144016568389681196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571270) (lf 9298194964217533874272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 855785093800067086) (lf 8523800679) (lf 8523800679))) (node (node (lf 8338730055520019054755) (lf 837768495797583924) (lf 999920076843614278) (lf 8338730055520019054755)) (node (lf 6778626117) (lf 9371927869829187059758) (lf 6778626117) (lf 6778626117)) (node (lf 1144037465621479638) (lf 1022425977131155478) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 17114718399) (lf 990895282047385620) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 335897) (lf 3350935) (lf 8560081971703559094304) (lf 335897)) (node (lf 11068262641749675245580) (lf 1144026464598868044) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724082885) (lf 9298122883533751631926) (lf 114912724082885) (lf 114912724082885)) (node (lf 7047258153) (lf 14899708003) (lf 7047258153) (lf 7047258153))) (node (node (lf 10805715085) (lf 3408231) (lf 104466222465062) (lf 10805715085)) (node (lf 1482805) (lf 1135033558256893959) (lf 1482805) (lf 1482805)) (node (lf 1008921229322190992) (lf 8486484170782192386124) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114718415) (lf 7674593209172499939340) (lf 17114718415) (lf 17114718415))) (node (node (lf 1794187) (lf 113258623778860) (lf 8560280143281303289912) (lf 1794187)) (node (lf 12416639129) (lf 1008923970718318636) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905540248) (lf 124807321583628) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023657) (lf 8117459183229922230286) (lf 2023657) (lf 2023657))) (node (node (lf 8412526037914533249156) (lf 1135006070465789959) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768226848774) (lf 7600896326860307644468) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15101321437) (lf 1022435873407041568) (lf 15101321437) (lf 15101321437)) (node (lf 3383707) (lf 6493974572352735019030) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646745) (lf 3391821) (lf 972881983854805024) (lf 1646745)) (node (lf 97318524510351) (lf 981902375571374166) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 7600977394952135344186) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909355) (lf 124809469526084) (lf 909355) (lf 909355))) (node (node (lf 1466515) (lf 3408241) (lf 882808892869345328) (lf 1466515)) (node (lf 134702591025317) (lf 1008901980485435436) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241804309) (lf 9298140911126400680014) (lf 6241804309) (lf 6241804309)) (node (lf 974899) (lf 7969885229540465754124) (lf 974899) (lf 974899))) (node (node (lf 12684894357) (lf 138546786959367) (lf 122060287737944) (lf 12684894357)) (node (lf 9224227824150620029098) (lf 1135033558256893996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 103363623280654) (lf 1810525) (lf 1810525)) (node (lf 1108019664322756792) (lf 6051252713483388846100) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 127005338443943) (lf 1035927976698888199) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 8412643138097551884340) (lf 5436416071) (lf 5436416071)) (node (lf 15101272225) (lf 103365233893414) (lf 15101272225) (lf 15101272225)) (node (lf 3162391) (lf 7231916392896497319958) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 1044939577221775382) (lf 1204363)) (node (lf 7046897705) (lf 1135009369605242938) (lf 7046897705) (lf 7046897705)) (node (lf 5302231115) (lf 9371972909123995729972) (lf 5302231115) (lf 5302231115)) (node (lf 134705812644005) (lf 1022435874480783408) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 13758505101) (lf 3473751) (lf 8560262115688654241824) (lf 13758505101)) (node (lf 3288719401) (lf 1135026961791287386) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 8265123232001670463546) (lf 131405532684431) (lf 131405532684431)) (node (lf 893029) (lf 7231763265011608305676) (lf 893029) (lf 893029))) (node (node (lf 7896026202252887867526) (lf 3473789) (lf 999907980739133488) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 1026920777309929516) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653084887) (lf 9372081014206750490710) (lf 135804653084887) (lf 135804653084887)) (node (lf 1024117) (lf 7674566188674247294990) (lf 1024117) (lf 1024117))) (node (node (lf 6509830161) (lf 1026916381478387758) (lf 999913479639531588) (lf 6509830161)) (node (lf 175925618933792) (lf 8043699246124900122670) (lf 175925618933792) (lf 175925618933792)) (node (lf 1135030266232520908) (lf 1022431474555158548) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16980484285) (lf 7969786154746709934100) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1105927) (lf 3178809) (lf 8560027928508030550048) (lf 1105927)) (node (lf 3020251147) (lf 1008918475777507404) (lf 3020251147) (lf 3020251147)) (node (lf 44535388921869) (lf 8412634131997808754742) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608413863) (lf 15235268796) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473615) (lf 3408225) (lf 936853187104210980) (lf 3288473615)) (node (lf 3691405331) (lf 1144037459715145824) (lf 3691405331) (lf 3691405331)) (node (lf 6510223377) (lf 8265069198701746569292) (lf 6510223377) (lf 6510223377)) (node (lf 1040495) (lf 6789122472035066576908) (lf 1040495) (lf 1040495))) (node (node (lf 12416393367) (lf 98964972404780) (lf 990896383974932536) (lf 12416393367)) (node (lf 9076653869361651826838) (lf 1008918473160097836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061472918) (lf 9371981942711529554020) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 104466222268430) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528357437477) (lf 927840488345157684) (lf 999920077514702928) (lf 55528357437477)) (node (lf 918844288368394372) (lf 9298185929530488422446) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1843297) (lf 124809469149206) (lf 1843297) (lf 1843297)) (node (lf 2089185) (lf 936853186030469140) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1187975) (lf 3473729) (lf 7969822190140798730272) (lf 1187975)) (node (lf 11068532857727317475340) (lf 981897977524863054) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301381) (lf 9298140897932261146678) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257865) (lf 124807724646468) (lf 15638257865) (lf 15638257865))) (node (node (lf 14027071633) (lf 3539303) (lf 122058542727206) (lf 14027071633)) (node (lf 31339638464533) (lf 1144040758250029158) (lf 31339638464533) (lf 31339638464533)) (node (lf 712787) (lf 8486511192379956658252) (lf 712787) (lf 712787)) (node (lf 7047094321) (lf 7674638245168773726220) (lf 7047094321) (lf 7047094321))) (node (node (lf 119859250872458) (lf 119855693643820) (lf 118760008024152) (lf 119859250872458)) (node (lf 1531963) (lf 1008926169741606956) (lf 1531963) (lf 1531963)) (node (lf 1558312547454246986) (lf 1022435872064864268) (lf 1558312547454246986) (lf 1558312547454246986)) (node (lf 16577798329) (lf 999913476015652878) (lf 16577798329) (lf 16577798329))) (node (node (lf 30239724216359) (lf 837769595174993974) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486189767) (lf 9297996781644673400884) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025179297) (lf 1022408385884373028) (lf 123710025179297) (lf 123710025179297)) (node (lf 3260681) (lf 7305631311597431685142) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006739467) (lf 3359055) (lf 7305793446681575456800) (lf 1006739467)) (node (lf 131404458762415) (lf 1026938371710943318) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523139599) (lf 8412634134196832010298) (lf 44535523139599) (lf 44535523139599)) (node (lf 109412288176133264657432618) (lf 124809469542470) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3556974613) (lf 3506545) (lf 990895283926433840) (lf 3556974613)) (node (lf 6936804533563976614036) (lf 819754091852234796) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973254165) (lf 9298167932724164952142) (lf 5973254165) (lf 5973254165)) (node (lf 111830139851395718072385586) (lf 8117540246923703418892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832607393) (lf 139646432804871) (lf 990899682912469060) (lf 14832607393)) (node (lf 16980091061) (lf 8043591159733843034158) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 936826794463068174) (lf 6241869901) (lf 6241869901)) (node (lf 1007675) (lf 855771900062990356) (lf 1007675) (lf 1007675))) (node (node (lf 127005875364007) (lf 1135007170716205110) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286981) (lf 8265105214304626065460) (lf 5973286981) (lf 5973286981)) (node (lf 843875) (lf 1022425978204897318) (lf 843875) (lf 843875)) (node (lf 3326231) (lf 8117360108436166410262) (lf 3326231) (lf 3326231)))))))
set_option maxRecDepth 524288 in
private def p40312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158a99bc4e9075a0fa299ac341067203c409f811ca667037c0d2807709b14cc60b2817320f14cbe16982d125714cb642a88651169475e3bf91d6a6571734908d21111554c2e3a0930aa653472c993c0dd03492276488889c910f231c443532591fa1af4477532381c201ea990c86510a9236e47e88daa63f0a6c138531d8d0e1a0425185f30a712496492884b0f531dec3d486f706c14c6e45f85caa633485c48b53178dc60a6414743698efe0da2914c77f23c20d8c33e92288ab7138c2ad53158efe157a989c0e109b601e415947d79156066c3eb88bd0b994c46954869aa61f246c45f47cf92321f3c45f92e4a47b1e1c36c923c90ff249c43f52878bfe4a1a986c0d301614c2e0888318a6130f3c3195307918a4aaa982c64f0dc54c0e088901aa6030a6c1cd52ff885211c297ec41500f51f7e3ef805c9087243c42148479176211a97dc4e30a254be63eb881691df23bc33f52f7879e3d623d5c7790e721eaa97ac4fd231d4bce3e78918a5e312cc37252958efa10843569294a5df091c34d52eda5721a6a966d2cd11394bae3c38247070e1b641bb870d0f754ba642c839aa5cf249c45552ab8efa157c2ae867525551eb63bd87aca5cb066c2e652e387ce4742970c6cb0f591e463bc86af05361e4496fc39b25bb246448d885aa5b7044480e48c58ef2249449487d70f9e245c456922a8fa71f4c46252d98146063a96bc0f102454b5635f9226855f151428942ab855e01c415552d3814612a2968c8ab0fae14fe47a86e483e307c414b45398a7e1c2c29c52cf8d9a489a966c91112554b2e21a843100551e2e3bd878b259320b4963c77b0e6e1b143d446378bfe18da962c6070da60f9c3a8864a8f2b1c7c3ca52c3844e088431352c18c0e182c10148e98fae23a433f48b38fa622ca94bc787252d4afe3bd92bd0f16245c3eb88ab124a481295ec4230d961dec37586ef0f4e135c2ad52bb923622b295cc42f085600aa95bc7a709af135c45652b581220ebc07c802aa5671a9449287d711ea4ac615186e2a55f193c31a52ada51224aa955c6f50f4d4aa6304860b00554a9e39c87a6a54b247c43dc8fd10f54a8e25784a8a5431b8c94fc919123623da94ed1db11e94a6e35292830dc6208c49388f4a53313842bf855aa52f0df43d1529592521f3c45689250fae245c2c1878b0dde156a949c6bf0f4d4a4615186e4a51f1ad434d528d8c0a1cbc3598626a517091c149482da4ea24923eac7d510591f463bd87d0904f209c944c91111b14a0e11c928291d723ac33f5287879e18da942c8db11fa227a3e8c2390fa149c63d7927104dd20a633f88b111fa23ba3e8c7af125a1f444149283853609ba940c67d090d0da615d8368a4ff050408d527d89be14423d3c77b0f4d49ee455892710e949e612182a104dd49de4559275924e245a939c8fd105149c641488fd125949be05b80b5003e01bc08e526d84021b54102526b81d2041a934c05d108a1f7e47987dea4cf0b3c38c80f5067549961d283ea861300ec11081ab03ad0bfe17f87070611498e07780ed0e3149861628376a4bf046c3aa811ca4bb0b0c19d51d18ea6474292bc40b09221352849c70d0e2e14da28fc5170a3e1c62845d25721160fdc849525ba4b6411c10f9056a4b7086c10e9062a4b303e42b784f2a4af0fe42019088a4ab00e40a2807a8a5f18fc207852e8c83181c320869aa4a71ccc181525183560752927c72d0605493683983fb20f9491e923908707fa4262925c6b50ccd4926924909107ea421a924c3fb080241fa141c28306ea06c41275247880a100484052458812102c23852438da64906214869a8a5f0134297523f87161b641c74f7d82d205bc7be523d8ae21a6a297c20500520fb2294c52f0a521c6291dc40b091e136291cc04f081e01ea91bc7b920a948d630387830e961c62919c16102ca0c1a404c9151011000e1108002a46305240d24003809a06ac10240018012000c000805d07a21f64436c91310d91336266807aa45f1de4916855f06c622ac37887d7122e1e4a916c7791096214c3eb87d3122e22cc915c55d0abe1bbc3378792a4531bf42b052278ef61cec3d75225883201ea911c9170fae212c48183610cf61bfa335c66b0ce21bfc1b09221920e244442751f98f0a168c8fc521f80de155a90ec3c92437137c2a28510a4331b6c2565217924e212a90ac77b05761cec1b491f70f51484e90085c8a423249c45e44d78f9e24a2268c4d100e6135a907c4b10b9947be2fe87250d5647ba906c3450731482e1628306a41315142e446258c0a1892903c7550e3148163bd86cb08461e9c37a855aa40724c41cd88638faa218a900d1db117947fe088818ca3fb0eec01551fb8f0a13a42d591f9886615d28f9c7210d5e1e32426c77b23e61f5c48b91eb109a1f3c49487ab0f5a1bac334878ca3d70d8c37891eaa3ef24a48fac91b109947ce3bd884b124a0d8c37b87aaa3e30ae41b051ef8386185a8f6c4b10b9147ae1b286710f1947a63bd88ab115a1f5c3e7891712521e2c33487a6a3cf1dec36682390f52479633f892911d7246c47551e38efa13842c0855aa3c31df41b251df85361b341cb87a923bb21648edc927124947663578790a3af1cec3d551d5847a0d928e9c5850a0d474630386d503fe192a8e7c74f0f75473620f83cf0905472e03780750565) (ReplayFast.packedGroup 6 0x1b1c8e647af8ef61eba489c77f23e124462ff936a921f01349b1490d845e4d32485c77b24e924263bf91d48ab71df42ad49038ef2476247ec6c3250523ee025926e83e309140f848f38efa4a62477c1631ef9235628b92589197036415943658efe0d92309c5fd0c25040601881008c6717fc31941c78066071a0e4c0330391071601981c4877300d41dc4099805e026204ac02f0129025e0178096813700bc04d41138086044a055c041015507a602281e883d701140f541e7808a079a0f7c04503dd07b602281ec87a7011c1e943d5808e0f521e8c04707a10f6602383d887af011c1eb46358bfe18d240cc91b103121de48d88769127246c44948c79236232a3f1c9270fc5226e49388d490cb249c44d4801924e2002405c8f310151f2648787c88ff3243c3fc483990ca20e2410c8651041201643288049143231c4504899918e226243ec8c710f9200e463880291cf23f447748cd91fa23ea419c91110652256488889490d72444466485790ae21aa472c85711cd22a642b88a8911f215c447487390ae21ca45dc8bb11c9204e45d8812901b22ec40647c7922a1f1a3e2c9130f89203e489880e8dff243437f48f192161bfa476c9090dfd1f8e48186fe8cff23c433f47e191da19fa02ec7e300b91f6e3f0805c8fb31f6c02e47cd8fb20172006c7cd00191f2e3e5800c8f931f2400647c78f8e003242ac85510ca24c43d352af8d7a17fc95753dd86c61bf43bd83650cfa1bdc33b87a727b724a4456c91b115a158a970c77b25c10d8e3bf836286cf1dfc1b347938ef21e4a2afc77d0abd158e3be85628abb1df42ae45618efa158230ac5fd0c29185e2fe8616a787013c9e153c5809e4f129e0c049278149fe025927ea61b01249865337809e4cda92fc04b24bd49b6026926ca5871814961526b807249aa932c04f24c94b5e02592d6a7b31b2c95352618f0e4982928c22124a10a0e04782828a5f089c2974201809a0802101c04d0405081602682048413013410443ed809e0fb21f8c04f07e10fae02783ea87d3013c1f443ef809e0fba3ddc7830f75473e3c191ce840f013410341d5807607522bac7850ae906de30581b6876318241d840b3809202ca05bc049016d192e303864a823b012c08e411f8096047a091c04b024504860258120816b012405a40af809202ba058c0490161028601b80a0820f00e4083411b8096046a313c6050c4d18ae302862a8c93181c32446478c0e191a322c6070c89074e01d81d283b700ec0ed41d78076075a0ecc03b03b10f0601e83c0877f00f41df43c5807a0f121e1c03d07850f1e01e83c686ef1e1c1bb51f38ef247ca314c6050c5118b6302862c8f471e043d153bb8ef24eea960c04d25811f163e2800ca7af177c2ab53d5815e022c046c08d0d354f4e02e81010fe61f6a9e8c2a105462bea9e7c3ed0c120eb438c53cd8d2609341258719279713ac276802aa793433c875830f1fe54f1e0c4808701414f1624593c387560faa9e0c08d01614efe123838305254ef635581c304b14eee3be877b1a614ee602785388f5f1b2439b87aea76f17f42ff8d3ca76b107c2588486a7671cdc39c8d1ca07b0d5c81e53af822e4eba9b0c55326c14ec621484a8a75f154429c53ad8e924ea41a08339266a045c81ec35500f53e0681e8f8905be4182782cf831e0a12047c04fbd9e0e3efc2408fbc9f9b3f3c78584811f994eae8398f1b090241d29d4c04b009a0d029d3c5ff0d921cfc9d3530f84864e9248cd30f12314e9e0f28634a74b1b34492c77912494be62c58a0290974be44254827904e09ba9d1c71d0d4e17f43bc88c9105e245c30b82e50a061e4a9d0c71d0d4e1e363bc878c903b23f440e539f8bbe06929cec03900764e6e6ca8de705be38b29ccc379272f00e401d93958e5a482a9c9c24306d11e3e3bc878ea3e3090c8f8527589c61572492c78d24ea24929c8d39122c9221647e8884a72318448ac538f83360e629c6c9232717218c1cb52c98ef24b243c653898a321c62467c1c3119d4e060e19380a70f0b5438c53798e5a4de29c2c2c5056a287c1b0c77f04860d829c1c2c506f20c1a467c6ab0bfa1c9415b83450c2a0b8c46788fd10694e0639285fd0d560a6c11c861504b24dfe466891110350c5615b834506294df614d8974a6f749cc42851399f760b7c89c5221a4421bfa9bcc03900760b0c9bc4823924e208a9bcc35306094dde0e18de6a6eb0834704535da6ba01729b9c05d26ba026a154c06700d60aa29b8d21710b149ee2c29208915722ac49388bd0b91236693d844e910723644888882a6df0b2c19c536d91fa233a9b5c6c50c651f7648787dd00b94d0e02e934303894da638e86a70bfa0c140dc86150f1a4d9e466891112394d9609f807aa6c709e410147f792261fda9b0c55500f54d360a4934c920b246c48286fe8fe724543f9535f80ba02549aec7e70fb54d6e2c58cd2a6b34d642bc857f19c14d66692858519b14d5e39b873f18e920f6488883ca6ab1c94483c911120e1bfa418c91b10611fbe48987eea6a70e3c1475285847a0da2288c73d0a224a1431953518afe33b2445c88b0fcf24543f3534f82964d3606e807aa697037c03d5349952e2a5403d5347955a2abc03d534580ba071c9a1c8090fb54d0606a807aa67f47741cb533d829a01ea99dc12b0272144a99cc365265a)) (q (ReplayFast.packedGroup 6 0x7ac40888130fce1ff40898005012d55ce0a6907707fe41c4201907508be13f483c408b811602c20a6c05b07e605040a681471fba416c7bf85512ae655dc83a83f707fa1014839907120fa4a0c1f1863f0c5e410c18783c30c1a188481c82df034e0724abec1eb2af7203c4035577aae61dbcabb5579861e069c0f55577a49a55d6247907aaae715441f9957320ea01bc2f984d8aae70fcc1fb83fd20e6510c8385571874a0efaab7c07f015555b630e83c2aad71f9c04b5569810a033c05847a9a3b6485c3d4556790b621648fa91db0f51559638a87090679558e3bf956111ce214449687a8aac31bcc37d955f8f4e55768fb8366aab708a40eb555984560752aabc2b7068a0b8aaaac7490671554e2be949caaa31c7c2c3878ea5fb00f497e554f810a0282aa6c0ad0721552e2c385811a455526274853aaa8f4c64942554589e61c62aa1d3670c2555062018e8aaa7f39f470286311d2554f61918120aa771abca9cc71f0f1954de9e5853aaa6b1cdc96392ad122154ce1218270aa630214057528388124a0aa97c1a703891e663cc872f2a5b0f0c238552b83360e72a94c4712a4f05c423a552583361eb4900d2010b99548e3c382cb240d54862408514aa3f137c284551d827a048205ac0d10169546e36981fd0c955466369869aaa2f1b343d35515856e527aa89c2cb067553f62a294fd055d54462a285caaa1f1aa4a66550d80de0ac2a85c3ad09e554262108452aa0f04443a08316aa0b4f341bb550385960e0ca7a55018d5a1e52a7fc0f1023953f62e5886590ca22f2a7dc6f50cea1582a7cc73b28a90c5e1a282b7062d53de11c9496a9eb05cca0754f386a65382a78c2cb0e3153be1d9862ca9db22d44599321125e53928f5c6cd23d553ae369875107ce1912a74c1c30e4a1852a73c67d06cd53963d692930cee1bdc1b354e38d9a1eb2a70c2c3249d537e3b18644a9bb1c7c3c754db86860ceaa6cc2cd0405535e1618353060153563998718a9a7030c04d54d183860b8aa67c6d9070e1eeaa66c3b70c2d532e1bc9260a9930b149e69260a98f0f2429e54c588461b3c24454c389c21572a60c36f0e3152fe3ea867ea97b20b494954bb8ea21c62a5cc4c5296f10a4a30c6d328c152d635a94b38e661892a58c72b28a152be33c8560a80f1c84a0354ad82e60ddaa55c7450c9552a63659226a7d31ab49f454a782220f3c28a54a58276046aa51c1e504dd528639d88af1166241c4978673244d527e2ff873f120d52764629292a4df1b3c937549b8c9a191aa4cc7210f1d525e05486cf04e152563f18916a6170aec98548f191e2144aa49c1110e820abe26f82aea92304443a092faa91f108c05486cf090d523615d8362a45b48b41b1548b82820482a44c8390dfd4c4621485b482bb1934313415b82ba056c1ba9310a90f19f42b1548580de136aa41c2c50605520648b91db25c151fe818818b1ec551f609e811aa8f71ab49f488f2a8f31ad41e154778db61a6aa3ac7390a8a51ce94992010b9551c61b6838ea8df0b1438c546d8e3e15143c7946b9232172aa34c8b3125e4a4aa33c92925e61e4aa32c6a70e3a1e4aa31c59d0f4551562709454a7bf10b49ef54518e8a5142a30c3e70945516638f87390a8a51642e5545f87520efaa2ec6af0f19516e3938906a8ab1c7c2c091e9a80a47a42b0892928a94b369668512a8b322fc45e92f323b61e4c33487a6a8af476c2b094558cea1e9aa29c64d07921912a28c65b2585511e459855ca587191432486810daa4b0ca238200a89f20b43c6544d922e476c3d6544b8daa1912a24c1af03a5511e0d58626a88b0ae4a205443874a0fa2a20c78d287f4c641b1543d92421f4c9b9543b8d52151439184df0b0a0edc283844f10f6225a478c8a111e150e6368874b081a106c3225437844e0802a1ac9210f2550ce95d8560a8631cb41ae542f8e3e4fbaa16c3dd263950ae1be838ea853477c25354278d6a0ef431254258ef60ae43d39423920a24a2a10c8b311e14ffe35993fea6730edc99c541f811202baa0ec0f1283704fc08d54198afa151498dd4052635505e8e59415845e0d72456c42309c622b446b54138fb6204c0f3541185260a541228204a81f091c1bb485590aa4f72a06c2b906c5502e04480b6a5371aa494d53398afe4ce4479540992524aec47954078d5e1e4aa02d2bb25e64752a01c023015d474e1db854509be1c8c8e9540182261fdc3e653ff8e5e18929fec08926194fee04480b0a7f3131421484a2a7ef15ec210855aa7eb15ec9f053f385720d9a9f8d2110b954fbe2c493ed8d5a1e4a9f5d2770f1d24562588914a7ab10cc9ea53e9a4ee1e4a9f3c0d501694f9645f92bb0ab94f8e3e985c8a413161c90453e1884215829efc58f0ae94f562c88574a6e7066c2e5536b8452076a9b4c2310ccd4d8e270934d8846158299cc507112a22ba99ac0f102354c7629c853709da046a984c5a109d215d294dc3b70c254a6606980b4a4df08e447340a5814a49ba252c68d09494a0e1d283eca4eb22cc2b05271821a043c937c7c50f9923ce21088f2a4b300bc9b9523d8ef24da2915c247247947c63bf9338a3d71dec93851df80924f52288c5ff0a2147669d49334a3ab1de4915466d853a4a6a335c66d0cd547363bc91ea9efb1dec8ef49278e7a4c2248dc5a526391f4636687d0922b) (q (ReplayFast.packedGroup 6 0x5a7e09b812f1b415a760679530aab71814305955aad37033405f8d80ad3339342e38e50ad2f08641098ddead2b00d40198deaad2710142008e70a687069c9a15691888e4962b47c0c3019635726e7c7dd0fb21fa43f98dcead1b11ac1e2568b806200d46cc568985ea594ab43ce8b0b8e3a4a6facdf51c52083c7044df5843a084c6fa566b881a59aab42ce890b8e3a42b41ce872d031b7c71156538c0a182cb29567fa42e20bab3ec6111ba136de02380431b6d59ee38487130c0e182429e853b091e0faab30d6791bb259846eb5679acf2171c2e28e8eacf33a1c2e18e84acef1814305822d03ad59d625d83b71ce159ce27f8dd6ace3125cab4566f8c0a18241e1566d91761f6ab35c6070c1214741f65669a3ea0d9ab33c343072d599622f966388220f02b30c5c11ba9369e6f98da705be38eab2fc4110785597649491f506c5596e302860700ca018c33356599c760e547144de39bc6184471856579bb238dc1ca8e22acab080c19e56538456075a6dfce7f1d22143c6df56518c0a181cb27c07700ea199ab26c8b526420d8ab25c0e109b1592639787a2ac8f055c0a9802aac8b4a149b8839aac87024407b815eac831a043448292ac7f0e941e1563d886612a2b1dd5a9023514d629685350e3158e61128204865f497c197811aa4d704ec93556378356074a5c1c7210e3a2e0a125c2d104960ddab1ac64b286e1912b19c62d045a18925cdc4bb096e2e6ab18c6b5077618b2a6fc74529be1c62776ceed217a094c880562f81b2038423a562d8eb61d9c38c562b81ae11dab14c0d1283d589e2718562ac4b0e148e748d1876e2342b11c42d0ae9588611581daac3f1934467561d8e920ceab0dc563116624bc9ec5619a89e1e9ab0bc1c32911249e2ff8926ac2b04f408e56138f2649dc9a6561191564d32b07d45d253e4ac2b06c4230d4215f43c9891725ce157a403c219100d582e2d687baac1304447f35607827e0482b02c91f119a1b82b01c4e90a6d58061f387510a6d57fe3a494f0a487181c92155fd8766184aa78c78729e157ee8ed92c6abf3193cafbc6bd256157d6088900cabe716849ef55f18f4e57be33b8366abdb0a8c12c55eb8ea21912af4c2cb06ed4ac635292b08887110c12e55e791ce23b2a44d557056e5222af2d36d11612346309844f10fb21f446855e3845a076aaf0c6bf2ac5577e32d8776abbb0f3c9ec892d110a120aaedc8b312421e52aecc3cf0a21575e25786e8abab4dc41cb55d38f061d3cae8c2c30e31573e1518396ab9b08f41b355cb83560802ae4c4c525fd571e3868300918f231c47b55c58296570e06f81a4ab83208448055bf8592040c18155bd8d6a11c423c862501b61994331807aab77193c30955b98e161ddaadbc74906a64972adad29d0f4d56ce15a8366a9931e1ca6455b18b0e1e52ad7d5af0af2161c5b255af96be16045b655ad89a2136c06a84ac8ed303cc07a875d8ed21d7438c55ab823e56a607a80f30e31569e36a828eab4b009401080d1027a02bc0fc811a8ffb05043fe447b8d021a3423a446f88f61a1c239445d88de117434d55a3858e0b341ae55a18c6207a2acfc873102949061e183bf0d6a4902acec02f018e1f3231dc63b0a460fb2acdc6890d3211daaccc14901a24bf2acbc2f5020d5656399862c895721cc3ff44a5894a12aa9a2c6d10f75201e0228033034e4d140f4880f100e1f3432a81c6ab27038426d559180f201d42ab558f867e136aa86c0752a1956360a581a4ab171fa404b5589881e0fba9d8c6d72761561e340868d08ed56168e581a4ab0701dc0d25581a42e21641cc5345806619443279344aaff01e403884d8aaf70374158957780ea0692abac3fb0fb955ce03c82b0aa9f483496e924d8d4241ce390878ca0e30b0caaa50438ea61b540ff86468c3f0e7c3718467919a217a22cc7310f450cfe22c84670d350cde19f870d066d186630c83c288af14742ab414d819e553a045c08b20ee05341f9845720fa4934202840120ea41c41d283bf0c3e155c26283e89e3703dc38c461f811641dc28e907a85fb08b4012926305fa187c0eb4dcf8202001404a47fd8a4a047231cc6b50c5f1cac31344618a1a155a18fc329063e1c62197c32f0e31115e045876f20ed022e20183f920ea41cc04580d51e36115caba957a88af100c83a808b01b63b0c06a8f1b01c2412c03883ff20e20fe483983a5080e41f41f98dcd1b9e10ec22b8461098e0fac31786390c7e1a6c82187fd2aee069c81c95718c420f0a3fec253207218840d681d481171ff47ee83ff20e20fe483983a5009e100c83a840720fa05341f98dcd1b9e4bf4113822d046608c4821903920b6412c0d3830f2ae210ec231845708c23b0c12995731e36124c1f5863901161a6aab9c05500b609a403f957303cd55ee203907d07fe41c41fc9073074a0fcc1e0862120721834201907500b60fac26a862f0c7e036c07090431d86412c0d3826904a607a4abd81c6aaef015402d826900fe07a4ab9c0990fce20423fec3f920e60fcc201907507fe41c41d2907b091e14c41f4414d829a41dc201907507e601bc1fc90730ffa55d426c47fd829a41dc1ff907107f241cc1d2840320ea101c83e805900aa016c1f983bf078610ec26284630c420fa41f58ec320721434317863f2086069cab98f7f027605147ee905b061e) (ReplayFast.packedGroup 6 0x187486793c90c6208cc881463d808604240f6807101de039400f8027025203e407b80eb1f2e00c431e90fb019618ec3ef87cd0ff621b40899703220243d4797941f050e02c4b5790cf279211f487c823327ae0f5aa28c1a703cd4f5e31891029fe700d41fe87de83db03ac0f6475d881a01ea31dc3f3080a0fdc88190f91c1a38441fe840321ee43f4ab6863b0e3111863b0876d24c507b607881ec8667178c0d242558816124c1f441ed83da43f47cb82552e310be6199840b21f6031c0608edb1e5e1274ab442559fe6095488181ed21fa0be47cb84612092101ca2893d700861d72a28d3d7008600c4077841121f6032ca28475d89fa43fc203803101de009cb7f875d08be3b6c87d80c328a3171c452c7df114a152a9ebc043006203bc013850d0a1e440487c840907d20ccc23e848f0fba43ec44685452dfe10ec260525388be43fa707c87300b91dae2088463077d11860f690fd08c23e5a30ec28721e9118627e861c86670fa424796b321f6030479741ed88c241240f690f9081a0cca3afc49d22010b7606a82dc83db118482481ed21f618f600f970322023cbc27ac49701aa02c20f6c2f904aa440c7cb803101de118482480cb07f6011c3e6880f2e06440479790f502a21ee41c783910616098c14390cf0c6207b2255c7650eb256a2230c2f904aa440c7cb80ef003200440a584ab21f610140788ff3008613d487c91010bbe18f4b61807b1db602e4068959d1e5e1fbc240956f04c643d405c814b006203940a8846106160e2a31ec41321ee140c30ec16721fd13d6880840d029614749eb42f99f2e049c09981311fe643f417c90ea8957105c25542f99c1a38443b0970684ab09547cb80270ede43f427f84fd21ee43fc20a96d284ab095476d42dd892602c212ac63d05f242a47cb803101de039400c80271c1e382c7068e110ede43f409984ff0a0213f427a90f721fe10541e183bf0c3a10ec22f90fb018e100c3ef87d90fba49643fa87e7111a09541288101012e0b7c16e807f010643ac79780f901ee566438c90490e6a171caf386c1098118f6021863d1fe51d7627f96ff08d643da31ec025004e011c022863d21f2433c08c840f0c7e0fb231ec047008a43e4b8890ce8957052c06f96dc85f3009417c877503a6075416492528667009c880851d2d665c1217cd0fd05f25c8487b42fd822612ac1ea42f9804e55c20ebc47d016103be07790eb043e440c10b90a90422433c10580251c1a38440eb82fd0c7a081419990f483af03bc875821f2206085c8548211219e082c01280271c1a38447cb957121ee075c10282cf2e1603e43ae41d781de43ac10b90a9043e440c012820b05f2196c0eb42f981de0b2492740ef804e1d7c164945101de3e5c3b583072ae25c32077d4510ebe0b24b87820b004a383470880ef05f25b7c38c90cf0c7a0812a28d103004a5c3cb8d971d0416084c867874504091d7eb8d970f041600943b5875f2206086410990a9219e075ca2882048ebf1dacb8d970f041600940138e0d1c221dd487e97172e3e0814867820d215255c487b875f2e4313fc7cb475f8ebe498ab8fd70f28a15c5e1058025004e383470881d72152083486782050c7a498c7cb84ff2e2d1daeb8d970f004a1c043b5971d8416440c10990cf040a49b4322571b84160094b8d9103043242a40e9820b2e1e0094b8d91030426433c1028745043242a47068e1101f20bdab8dd70f041600940138e0d1c221d7c3b587752e22498c87e90cf1f2e083485495712e3313fc87b57118c7e0812b87d70f21520834b885717a1ee5c5620a83c2ae1f1d24b875713881e0fb2b87d70f2206084cb88d0cf064243d2b87c3531c1a384417e8f97041600940eb86212e1b43dc3ba970b89fe43f2b84c86d07aa143409057078eda56a2b82cf2f2e07062cb80c0f11fe55bfe27f83bf21ed535616194d48743009c1d0811d0a1a0f42b7ec3a508120efab7dc4130aad5be60b18edaadef031c2238096adeb17940d256f38e9a16c4b5f56f187ee0f42b77c23300f55bb60a580d103495bae19396e9844a0d72b73d5a902390cd619683350e315b9623e84c0adc710341f4432581d2047218dc32506361c62b70c22d24715b7e108820d21d60bd48545575808e55d2b6ec011003201eab6dc1af05a95b66007801700f50bde17b82e90e311fde226809688c3010c09387cd0fee118408944d3882e037c26956d7874e0f02b6ac417091e14741f456d388d60efa175c10705d60be438c56d1874a4a0c1f496cf8da6191ab66c5212d895b2e20b81410a42155aab8c4152ae15b261109636ad8f1194b6056c5828253fab61c03701ae01eab60c4170be6136ab5fc6d70f755af62d894cea6b708f43d453598e760d1499f87a6893f0ea41e244998932127a9a8c5a90b464d44698449fa6b2161c9ad44998b024d62140c499093e1a6a13bc27705021a6a04cc2530131098601483e30405095e12b867104c15aee02283fb0c621f6cb5cc81303d55ade29580f502395ad6078927ead6712741f4521f80e6487ab58c021015d5abe24e93faad5b102424e9442a44b038491256ab9c1a0e5471656a981124aa2b29c3532ca55a9e025804d2ac95a9606982b104fa09ecaaa561189c25842b51c0bd1b015a8636f8dd4ad2f362c0998dd6ad275a4c73c83fd1d154dd6b4b93751be5)))) (q (q (ReplayFast.packedGroup 6 0x58cc0e9535191b618da0e6c3790f7e34c45bd82a30d4a18143a4872b29e213743c382f90596091c571950302ca05ac0aa816f039a342c21185631162233495886e50c9a12bc2598ced0d6a561ca13862f2d920a3c14b80d3275907363a487bf0e5607342ee85e10b4a476427996c908620ea41d696312e4a4d4413d91291f4213fc88c41cd8db634c43a48ae715c61cac0e691d909e65b2421883ad2c6212b4676827b0afe44ba0e6c6db0a9a4f2c2fd81f92f1e132c14781cd056550ce95384e3286624a2bcfd2b12f3b23a447a579b83ba09baae3c7012b8d5e6609f811caf2f19343715795848e4982413c6c90542209abc9d53d024204ec18157918d9e0a6c11c93a6af1f09140fc81b6af1b4e8448b921723b61c74353944106ca1bdc33b87a6af171a9c38e8614af131644bc356f98d865be2bc3d7812c8d5e1621c802aaf0707f40db578189de10dc2ba577f80520eb4ba644cf8e261a6a266c4cf099952fe38b8574a74f108ca5f9496904f079441393a6aefb1a7cbb9977b90965d62bbcc6bf05464d62bbbc29b04724ef2bbac24327424c641b4577383865dc611e95eca62f1b5482181ff0c9a4c5abb7c6772e7d5db63d692930cee19d437a91f0aed74744821840f07d14c161509304aed31e3441692d4aecf47cc41694e2abe713a4af957658d9a0a84bb1d2030f595d860d18188aebf08e414e91f3277a5d764108922aeb741cc98c8912a74f193c9d3575985725732938c04324e1563e06d958eab7b1cacade55058f0e54120adc78702b547963bd91e4ae971a54ba554678d42519aa27c6a1289d5aee10996ba85d7051417554df8c0e537a98dc57926351e6635b8798a8db161ca3654a18ef652829e6c78727994f3e02793ceae031a84b8056f98d425be2aeec6cb2bb955863399560a6731c8c99c466d8d8619b2ba6c6d12e995cee3a6973aa697012c9a54099818a0262a6ac60529a95b4620496d0ab43084cad054058b025012babc0d92e715cde0a09736a7cf125c9f3572d881e5cb2b83c37f2e0d579e1bd95e6aeab04ec19256cb8bb65b2ab88c2272e21134e2fa84d2ad7b1d34b5e552f841a54baacbc1452b2d41c61a99070924f1b1c493551b8ea6546aab7c0bb2add5d4e11481d4aa7b04fca9e49118e6e2442487c223121d23561d488d4aea308bc4655735819e5cd2ae5c2212b9558fe204963eae9f104cb3753458e964d12a21c40928854f1620593c4a4cb1024932525180764942ba6c74b2c6947962ff91e5258d5d2e17c809102bd5d2615097429e77062c79d574785424e349265719870a57a2a33d467244d0b261649718ae8b054495c544fa89e489a93ad27510a55d0eaea8912ae834c84491878eae7f485c1b3573d8ea6192ab9dc6d1268a14c4325533d845e4cf2b9cc22905655cde293811e8ebf0efc3af83c2ae6b0214ab486db015d5cce36d941eae631d4432454b383a652cc0ea428984920a24046572f809a00ac0fe811aae5b18fc1f5572b81aa125c9fd57298d0e12a2b93c54d0a715c9636d84a6ae471a3c34c84acae430a1434d571f8e8e15021ebc0db07ad48961189224ae3b0244047869aae37037c26d5719858e00aab8bc0db03115c3e01481d4ae1b1ab42108583089d4d2e09e934aa8df1e1ca37570b858e0b2496557078b3a1162b82c15502a24aa2b81c41f089d5c06151945d2dff4a7c37256f985421b8a14ac40b07d50a3614a868f05195b7e3618270ada717fc35e88e8ad67350c63a8bc51a8259b632d9042ac931accb2455e7a4c21cc434487a2ab7724c43d65599925247d4a465479a8f211da239c47308ee1ad4b1f556d8596503a9ebc69f2b754bd606893faa4a704f4a7f51b389d216b42ba50cf900624ba7b1d2f51f893cbe7b191bb090246ca288c3cf0c9e144278dc1c32151384692f96b70e311fee298811c8cbb04fc191811a81df03bcb8043d788c60282077ce0d1c2203bc093812b025a3e5c875846121f907b6b36865881df0f5c28681ed00f201d407790fd220217742ab461d87d25b3c1f642f981f23c6a077c3d70a1a010c0f6807901de009c28790f922020fa417c96b3091e3cbc87d840301d63e5c01887dd0fd25c0c30e90488c7b01fc3fd43d78cba18f487e83d703da01e401384ff09fa5bfc92990f68c7b18f482483d70bea07b47f9c07500e206923fdc0bb012d0f5e87d83d7024e04ac0968f9721d643f47088e0d08c11d7e35a862687af0f5c32ec0eb1f2d18ee1d196f087af0f5c31d80c701823b6cab48f2e8c770f5c018804303da03bc072863b0cba0894110822721d642a488182df080a4f4a31dc63b0ff519760188043021207b407780e5022619749e487e904661f7420291028c7700c40778ff30fbe18ec87b465d87ae18f482481ed00e2007c058875e8c7707b403c8027080a0fdc88190f907d61974b8a43d78062010c0f680ef004e0f5c405863b1fe61f7c87b84052206089c1168233219e42a487581a705be072430697148c7718f482480c72df10f5e31e904903da01c403c801f004e383470887fb07ae031c0608edb1e5e02bc0be86db21fe140c87b90f5050a49021ebc0f901ee039408980310c7a412402180ef004e18ec3ee87cd0fd221b41eb875f9e5e18760b390ff02c63b6c224807f012d0f5e23e81ed00e2007c05783d70ebe43e21ebc10907ae) (q (ReplayFast.packedGroup 6 0x20e2b22c2a32c895f86151839aafbb5604a4657d9848a07ec0db57c388de102423957bf847a49d2bd2d7a502bd473e36c8389239d49d6270857f084249d48f057b1895210744735791af4e572621f86e4ab2b5654ae48626aec305ac182574583724ac4372864d095e18ac3af84130bf5572620a83beaad71a8c34f8ce4a84313149d3c42908ed4e2eab587d8a62f009c0af52f1a086350a8a3c5ff1a8520e6414883882b71efc0ad50619f5613f4281914697170a845c54f43a026062c7a14f3b9e7641827d3cfa709f23ea279dcf3b201147f6897912b09f2446a896c06f283d43be27084230ac5438636092f0a1a33cc47ffc18b1fe93f0639991fc88db140c7e0445b88b611b434d489b81fe229241cc4e127c1209e3a3853a8627231c37141cd8fc623220adc1cd0f822b8c6a08ae70e461a7c18985771072209c612872d1ffe5e5444d827f02b634c4270859902da33b490583b7084206e42b095e50c2d056e2c7856d0d72056a44dc5d716f60a8c6a087230b3205440aa8ced11360edc88d4fff8f82209c612872d10720c4c2bb8b7b039a350434f87230bfa2f14361823902b216649dd8d3119da13841db842111ce23a444b88c90a16185c07d81b92415209e18987c116f607346a0869f0e46209a41cc3130f8207346a083790d3e1c8c5bd8c25104f16640e188392f7d0c4e0e687c11a821c8c5bd931721c23094162872d104e0aacab6979518ea09e40ac815102aa4eec698865d11360c4c6768fff02d211bc07082b306b208a41804fffa41608a4bab976105650c4e27087230bfa0edc2bf8312904f35045bd90e1184a1cb416282a30e462b9c57181591a62209cab6979518ea05440aa92a92716197444d90d11ffe44640888d1f0a9a44a427f8fa102d211bc2f0912ea1a31cb46a093a70a0613e486887710ee644b47cf861105ea42ba868c303060205a4928846f0be63ff4868830f21dd4e9e7fb81111a3e153488b84fd1f3605a423785e12235226e5738ae32552091cab6872d058a2dec6a08787076658fc9d3920b06021d6c17583a9005606dc0ee81fb1a864d5c44d95f8a74f350434f8b7b0372494430b886b11f257e46a187450daa192a32ec65d02360414181538b9a8233b49c59744904f35045bd90e1184a1cb416282a30d3e1c8c5e286c30472209c3a494f306a6040c08283010372494419e811d0a9a1ddc3268615118e4ac2413cbc50d862b9c57181591a624eec3968d410d3e17f463a88271a86181c3a2946f284205440aa8393274e092c9308d0b00561a241d495c8a8433504676849f2e894c5e3e08b7b039a3504870837918494386151869f0e465ef40e18d430e8a20e430b94e907660edc3268ced106231d48218bc50d865ddc40b88211046240447e86e503ba12bc32388d38d021a342384831868a555c418839690735ef46a181c305461a7c469886b104220e447c9777277a555c5e282370cee31d41c19316874f0e9c1e2431388424094870856106260c44a105745876e15fc88c538b858a0f1424f83c7005251bc03c81d50eb60c026b8c6c30dc507360e697b115c62b9c5bd872b054635c415591cb2ada091c0ac93bb1a621384bec8c25058a5e5413f827d02a2046cbc8974519da5f0c2bf842102da158418188b506864e2aba2c2c502aa054439586050f0e1ad48fe869b0ee25d140e78300af8733b42bf8e20af2348cc0d181d1056556f632d95378e8a191a7a0c18901b24f1a710cf4120d6062c8084d7196f60a8c3958ae715c605649dd8d3109c235c42bb85d70bd21664676842102a205540b68561116238945e2956d18ea5f6461282c524160c0cbca81cf0eb61974a9b8d1f022240026b8cb7b0546056469893bb0d4a1cac30281512b7a57fcab68bc50d8608e47108ced2f86342ca059791015235c2be1c6b52b92131421483bb08ee13cc0b1854d0b4a17ea710c4e10afe108471097c2ab7b05540a884e10e562b9c57197d9184a0b14bee8ced23fa1dc41818301020a073c31092b92b7947f635a862523fa189abefc1cf00555f762bf90feafb7073c0db57d98e4e5f52ab6c3832ad9389635286c30472389447357d7a75a5eac1df41cd86f20732b19c05d111e13020e6c37d16f63094151872706da0dbc0ac817302d64eec69884e12faa1d240e682ab221a3e64beb84fd0686442c19d854d2d8907361be8c2516f60a8c3938159277634c427097d506160db430682632c660732bebd10d1f3243b427e877322155f5663a8345056e0e5c42e8833293e555c6a181b92fa71cac32d94b12fa3189c3158409074a1ad41df57cfa21a3e6427e910a906320c442d57b385465ecabe6c40503d95f2e0a38106af93013c1f2802aaf8f0a8c78d57c5844a080abe1c8290ac15f06928828f052e08a4bd052af8c9e350a44dc89b255d5efea668cecaf7b1a7c32795f9118e53a2bddc4af08dd226e44d88f4a8531a3c349869928515ee60a0811cab4f07fcad3515184620aca267c4cf0ae9452624f87189f5745447d584ff22915ede1598292af6b038415943af875e13cabd9c2a115f95ec62cd9648af5f0a3c9868296af5b424c93f8540af574eb403c84152f53074c31355e9abd21a3c8e757a78d4a0972456c6c7079e22b431b57a5804613cabd1c77d09c22412bd0c0d3056547f60e791fcac671af4b5953ad8c5a) (ReplayFast.packedGroup 6 0x233440e823d05464b74bd3975904b25c04958839b042e04d40639269869e10149344c4d8d823132beac64d20855e46026804f0c955dce3c69669122d5dbe3c69761922e48a690b92e70b0248a2ba4c74d0b4e533aba2c2a30cfa19d421397a725621b9404b96d3880a4d72b59c73328dd222e44584c0ac0706ac19e55ef8356080aae7c74d2c054b76a2e92dd2b9d57a61ca9078a97f1ad43125387806200d42854ae58d6a18a244cc3852bd119fe326877682b71efc3e08ae115ca19fc21d815b303e1dfc44c8c250e4e0ae4a5f8d312be6347c26f982316f61a9411e938730425d64428884f103a226cbb982591a8635040dc966d2fa552fe0ad87bf303e1f0444c8c250cfe1664c138b7b0d4a08f493a8851103a2334bb982592f4e35040dc80932bdd4e1ea5f8912978b214c45990ee91331efc33f85990f82056cc0f872d3046226469895f31a3e137c5bd86a5047a2424428884f242e207446d885904b25e9c0dc8093178a3504391938706a60b0cbb094d6978b1f0435a862f0cc6196ca10864d0eae1dbcb698d428cdb077433648998f7e19fc3e098230b32056cc0f8b7b0d4a08f45e2927510a2207446682592f4e06e404988990e463504af7c6b50c5e50843268d0b2baf1b04371489989c249d4428921710b2214c459884f0e5a0b5c2cc9387061608f440e97a70d4a09642cc843b072e0e6c10b813501860d3c42087e71012025c00390ef0392342c44c84c530354e1e11e86a5103a09640dc88cd0efe31d415d949f072e350c1a187452fa635042fe8e131a3e15343bb864d2bae606a5e2cb7b15c22b9421d8bc5270e52fe361823d0d4a214490b881d24e6233442c82592f4e54cc37286e3072e0e6c10b80bb0c7a101409a935ca70f2dec93ac23d23c1226e2ff97f28cff1f0433f815b0f7e607c61282b90e4e33b435192750b2234c444d830b304a4e1cc1097452d6617fc35e8b7b047a5f8a9c3c7272fcd226e3df8ced0b2234c421084e10aee056cc0f82b90e4e1a8c5708ae50efe16fc63a8345304620c4bea83972bde08646a0885f10ba19542fe83b710f62254483844f0a0e142c3a084bd113549d60ad87bf303e309415c872719da1a8c5738ae324ea098c9c38d310f0a52fc1858749304a5d146a096b32cda1af4ba4864d0ede198c37188f925125b4cc0284330b46186c2ba97870e2e5e3ab69d6d31a155d26395874902b61efcc0f8c2515ce2b8cc0a83430eee17742aa854d2f0e009416681f92fc95d1644c929b06265dbc46456d3924e347c27485a126124f0c29b54d5859a5e3aa5fc7bf184a056cc0f8c75068a2dec1519814a70f1efc0ad981f19da3094992c8f3265a5032978c02700524e1a44cc64d0c9e4bc241bc899106d49d63518bc504860a84361974912260d144288c75119a1d2437284b31a1649d41c88d312fde10cc2d194bea2930924122802aa28f12ccb81467f82b61efcc0f877f304e19fc2f485910b3634c467684210e5a1a8c5bd823d228e45246a0932506161d241a996b30eee17fc35e864d2f3d45265bd823d0efe1b7442891e0a28f08f4351872d08421dfc36191491a824c943a483530eee193432d91472f3d4526361877f22910c4e39186a306264a6a8a4c6a30bfa20e233fc7c10cfd384e3bf82bb250a1d04910467fb04e1efc67698110f0a056cc0f8b7b047a1a8c3968ae715c61dfc709826322923504992830b0e920d4c16194d52d6613bc2ff86bd0cfe107c68585a32f0e073cbc7467f9a8208f43bf979f0cfe23a4b69864d104223d41cd877704b206542ee9744a64b08f43518c75264a4a1433a8851103a2334bc851498f0a33b43518ae715c617f430686b9300a342c36084b3083e3856bce86e49c271e145bd8ced178a0aac3618e151a82384c3a494d509d213c41c895b7023a155408297ce9c270e3470998129c2b2f1436187850e5a33b42fe860d076e604c3a482c3072238548a49104b02708f43bf8c75071a4a14886981310a160463df8d3102b66044c0f5325847a1dfc63a928510a2207412c81b92fa6350c2ff9324ada708f43bf885b10b247d4b6992852d651b761db87230bfa10842bf86a326da21ec473929b0dba113ac16c7850e5a1d1c27485a1261214ec0ab97810a6e1a441648534a9af1cb4a6b582b8eb60baac14d6d311e9609e3e098258f7e608e1518b7ab0431f045e2581f8f8232e2c0ec24306c9606e355936d103a605c12e98198766024c23758178d56184ac0ad5d516f5604e358881d0886239ac08d7bf16f5603e1c890f4b01b13a438c580b8b42580ac04c6c711d159a69739217245154262bf9508abdf0e5caf7885b0ce259a2c03c02907764eb2167c2cf005557be1cb885f10b623348fa95ef0dc5601636d84330b465e1c12284ceb0071d4c32458018db610cc34d57ff878611babfec75303fe0cf2b83c6b72e0d5fee8218b78aff30e5483757f78db6128abfac4b30dc15756aea9758a9371b0c93988cd11fa526c95857f38e7a241abf8d273119a09bc371949b83ba526abf7c851242e49cc42c826f072e07741a18338afdb090c15095d506cd5f9e27086c304861dfc35188f310721bcc37d97e6afd71b443a58646afd303ac08357e78efe22bc45a8907264219ec1b357e5823a0cf2830c413077d3eae09988a49f4f41847d38faaafc71dfc41cc57f0842))) (q (ReplayFast.packedGroup 6 0xc92512c71f0ef2226a0adcaa502b61c7c3508a250f1a245c90b87bf303a5d14bb7978e9137137c44d46fb8cf61bec1b3578f8d421e3448b9217123e4db4a208909281a0ad458893792f362bf44c083530e5a4de43a4878502a6055c954871909de591cbc781f90372073c19e8b752d8a5e2cbf1c64d26b95e6e2c8854d2be6295cc16576fae8a28940ad871f0d421e3448b9217303a2a940ad871f0d4228943c68917242e247c466936d0f7e51044848365281a0ad433b8b1126f22bf44c0976f2f1217742d1935d16a61934bfa576faf1e06e40e794cd16e91fae1a787eb012d5d160ad87bf144a1c7c350878d122e485c484815b0e3e1a843c68917242e52345924aa5954a056c38f86a1144a1e3448b92170f7e5d1460897592fdd5d160ad871f0d425dbc5124aa98f8a1f92552d74502b61c7c3508a250f1a247c939891706be1efc55283912fce41c412182a10d865e6a552c15b0f7e5d141a982c30e5a0c2c38f86a1144a1e3448f881d122e48a45528aa916ce08f415197e304b21af436081b91a5e33e418291d12ffa041408183e702395d160ad87bf144a1c7c350878d122e485cba292852fdd465636f9194afdf48a45b357e7a4522edaba2d22918c154862a687472a91222e202888aa6bb1d2439683530eed38962c094c29117031c445809694531cac9d64a258f7e4d745128a291c4a17740ad871f166e0a8ca2e92dd123e247448b8923068649cc466889d1002218c1cd81352e8a329c2d085a3193a324c26f81990d824ac4b80864d043e10143ef88452a4230d41a787492fce1ddc5cc872b208632ccafc8cb6aa4304443a0952103255d1638f945d122e4b9c48f86a111e65d129aec15926b95f9e11c96f92ebe525c3268d052b731cac3bb53c98e0a56e29aed3c902b61a843df871f26ba5b4e2c09822a6bb1a845528aa916ce0a8ca2e92dd123e248c40e9273119a218c1cd81352da6605436188fd04725be4b80821104e2097420280c126ba18f2b69c13528ba247c466881d06860a8c5548aa50d423184c1e83470e5a0b141bc8301037257b412b8677047e030c04b92b12da65c029efc4050fb94f2671285d702b61a843df871f0b161e4c48b92e711e64f243a4815905961a843c9891f119a2d9c15192dd21c20d0c67c85a527be0e0cc1c833b2f27472ca7f53df855660e29e4c1590d421e4c48f88cd18c22d9c15192dd21c260f467c872d058a0de42d291612f26344408890109c4b056c35087bf0e3e1e24bf98793123e248c4668863304e38946538b3725ba0d0c9e48c850b1e5f9cc0893deafcf329c3c486a10f26247c466892310c62cdc96e8343279232142c797e6a7932cdc15190e119265fbc3a48b3705464384649843308761e145158a270b224f24bc391fb0aea601416681f92f1e1c1435c833d0c365b143bb57ef986a16448fd8c9d071e4c0e96b9302a793289c51585912f0e0b34012874917320a8436190e1072e0e6c3728c930686065425791fb0bf6155408e98129c4b609c0ad871f0f7e38949e481592fdd4f26c13815b0e3e5fcc9e457ef99b61664bf798149c4b609c0ad871f2fe61efcc1f983505961d2435087931246218c712956d07060564a81837902d63f0c1cb8c1105be0d0c86196c906713896c1a82ab02b21a843c9891f119a20743bc8bb716ce1b0c11c86e504ba10fc712583f82b61c7c9e4c7bf279160ee36d84a8b07344341b690fea7931a843c9892310c6247cc1a9839279260eac1ecc61068a30429e4c72d058a0de4bca815916ce4b749e4839ab0732074155983930770e5cc1d834502b23182c1dc159182160e6350872d058a0de41cb90ff068616441808bb716ce06e4c1bc2392bd960d6151815916cd5d168f181350546233440e867d04ba57b406182172e8960ce202821f2c651fae42387eab0632dd43278b78b05f1d14322582782b65fcc38f98258d42608e3c9891725ce530ac10c045008209cac0fd2e711e5606e383870d0eed5fce0ad87bf0e3e15dc2c585812fce5fbcc0a93df8e921a84bf9878d123e248c40e886302b232145138a2b166e57cc9ef978705464b7438b81f92f1e0e6c1a1833d03720654b6282590bf619dc2579700b02b1a846538bb719b6091c165838329961e345b3891f25ba23341a1955503fe5b2469786bd2bf24ac4695864d0c715fbebf3830b2fde604636182a104c61d24350878d123e248c46688630dca0e5c1cd84af068606542fd854d30224f7c38b81592d8a604e1c8833ab023056464257ef8d860a8435085bf154a2aa43c6891f124649cc44288cd10c65be437283970736101410f80cb026a1f7444684c10152525c139867d04825aec24457e7afce5fbc0ac8c852be630d464e838f25ae4b6abf9c15917315fbe3508ca718c22edc3c6892310c62d9c15192dd07360d14608872d058a0de4bca93c9868631841a28c112b7e19747a1828704fa4f22bf3c6a104c60a8436197e70f1a247c49188cd10c61b941cd84af032a17ec2aa854d072604840ac8c35193a04441558ff4afcf1b0c15082630d4216fc6538c61154a2aa43c6891f1246233443196f90dca0e5c1cd8405095e032c1a18345068e0d240ca85fb0fba30443b285550a9a22341bc95bf023e13047a1847d28155f9698c945caec31c7c2c097610f1d5f8e350878d1246218c48b9217123e) (q (ReplayFast.packedGroup 6 0x24843e9891723b6162cca88c8f32a632ac0cd84bb0b99654e2c891fb19321eac0ad5951a5c2483c0ad8caaa41f066c907594f85424382ca6c4330b5e15d2ca5c7470eed5d8e37a9292aaa71c84b06543581ba0aca983c2a32ec54a7e94f9822918b231498395530f5a22cc37586692869652607899478112057ab72d6e50b795bbe20c96eeb28b0a8c870527b896249eaca1c4b70d42172448c8792b2830914c00593f856e1c9c482593d8b3a4642c9dc2a1073564e63d69405125106c60d8833cb26f06e494659358d7e1eb2c99d2f30f2964c61ee84a4b25f16dc251592d888e095ac95c7430f754d0e1069342b253048408d87472b51649e29184a4b24b008c01097d6a8ef091ca3b5923af164d9ca32592183721934946591f919a2142bf2d7e52509647621088e6b2374a34b648646b0131df4c0454cd8e465332c30d88f30c1601e35a9806b0031e14c0054bb8f0a52eab59c6052d65543e391950e8c6f1cdc31b58918e3e6242a90c5a12a414a6e391929aaad71a84ab55783859a5e0aa74c6ab29d1527e38585748fc3527c3f058438e96610ac8cc4af08ed644603b9910b22f1accc0a5703876e5c0ac8ac84b06cd5c0e2589702b2272334c85591180de1352c87c8bf0b9164363509440b2171b0425b86e0b2131af4370482b910e20aab1dd07703163d22849c7830e9a1c642a09093028258eac83c3b30c9a4ffabcdc5a52f3564160588290b20747d41b050e18d464382c80c19b0b9d50fea1f878eb1cb1d44c7258ff874a0f02a73d1f52576539a37cc6f927e963f625b86e4b1f712ec35186e4b1f31afc37058f78b0a2d12c7ac6a316890c6602280430631539ea738562b1e71dfc366824311cd475e15d877f0af213848eb4cc1896e12ec66058f189762f8ac77d75912f15586ab0989eb1db0444687576da7ba47dcbb658eb8cea158ac74c6990521639e42c938eb1cb0f9c2a04f639ec64642c71c7510daa191ac70c2f50311637e07597cab1bb0f2424154b98b4a52e2c6dc09d085e11da1ddc6b525720eec01555958276047a1ddc3bb08e1531605494c48e671cccaca54a1856e5282c6cc239053a096aa5dc607297557ae36a95eaa5871d4496158d180326342c6bd3190f2563563468290b1a71afca2758d180c2041aa31c6b728c5633e351829d2b92096a41cc6b1107152562fe949528c95286a50855cb19b0f841d8584f8ea2613a961c6252dfa4b0aa5dc4e929755bc670796f0b19708f490a58c989c2137c68658c7883e1b84a298482a6a356a4091489fa6a2227aa33c6bf28cd573e2d695cea3af475cc37892b0ce6241ac62c23d2a764c641b358c38ea20f9cb0096b50a81242e48594c989ae4a9a398c73106f65322c60c6bf254d61be3be87a7125661bc49458bf8b2647eac5ed25106795d163a99744b0e31adcc38567f857208f40e183672cfe0b92c5dc027004a5f5aaafc6cd0486557aa91c4e92a4562e636692b688b30dfc22c58b78d4a1a8c59f58b5920e22bc2b058b38d320a4ac58d217119162beb05868d236562b68fa975891d31b3c20f88e8b157620c48158a982ce47eac53c5952c4562960fc8338b1470eec1d85785af025e142ba58a183f25ebac4fc6cb0f4d18de3628636a74b08f435793a4a9b70424a6d589d88ee32fac4dc2b9144961e639998790609626621691b2b12f1a7c47358958312021c0af589399c212cc67f5889b1122fa2c48c58b27d9623e2d691ce859f0b34167588d8946622e06a941eb11312cc5fa58878e9a1c62c42d35b102d620e98c89089f4f00f401c8fa6ab2b6054aca42ed85da1c62c40c411094561fe0b98574a94708e414d94a29c27137c7094307807600e41834cef896633bac3ec6d92c1561ee2d796beac171d34b05563587ce1d443699634a3cb1b148f25409a8124a4a868d0d1209553de14d94f6a56f4adc479587983a2073c101587789c261d6a76855cb0e722cc47958718b261e8ac37c907295f4aeca5746ff8ef61bfa948c6a5252157c635f86a12c31558626b934c8dff19ec37f8907264224acaf8467b8cf65582c36c3792ad95d06ba08912b0d705cc0b78476b0d31abcb0c5867882a59bac04c5ff084660228a4c53b0a721c3c38984ed09d6013c8a458658f061b649775863885a16548d95861a39e16bcbb5557380e655cac2fd1f50efe0ae437d8904b0bb137c3355149a2921a6ac2dd32d298561661628379281d615e7a5901b031641e2c2ac42908e9614e21191f0b0a30a8c1508af6b09f5f24b1a53f18af24fc4a61584d83360e6ac25c2f92e3a057ac24c8b13089611e1be956ca81f0e1ca0758458af24d8a1a8c2c3020a0d4418158438da21912bb8c6a52ee161062bc9373117e60fe95d94c2b07b0a846b8583988260f1a455c585115560d646688c2b05b23dc8fa981cb04f1cbc359862cb0470a84c1148ab896222ac47958238d861b92c0ac03d007618b2befc60530295656bef9594b02b51bc275959502aa073c9e558138e9a14dac08c64d29d54ce62709338a5a30a8436192d0affb10b423b57f5828a041abf9c64d186a410c65b57efa42e5d62bf3c5ff0d8e108c4735223a6325d62335c77905761d0433592230f195e6e26285faaf1f245c9738e24a8f71c7c2c0947aaedf2edc0ff8d2eae8b1b4c3224aa585921c62192c72d05860d4cadb8305020a) (ReplayFast.packedGroup 6 0x67de23b83c4afdf5fbc41756a981e25aa2cf9c68b0d2607d414859a382b61f0ab94c6d307ce5cf2b11c41709b14d0620b9340a69b1a8495f52078af242c28f6c6812e5143a61679206910724544418926941f43a450787c1142543a65078a130a9a43a28dbd1bf1eca12048db50e9941a288c8748a170e3e283c5098049009e47b4504894d0f7e28ac360873930d147b626284a4a1d3283c5098a17009e01248748a090be61292874ca0500be019423e84d50966283c5098a170092012c7af902f0316668a507d34d144667cc2df806100ca155c50b934d144647b4507874733ca1c5c2ce8a17009a012c87490330ee6455419e830f13c1283e2bb92050af2283a902c4e92c4547b65028585140a285c025854333ee283c8f688bf117a481495d91db14124fd496384dd31ca2cca8f6c04f009217248f684af094a2822cfbca172e3f013c025971ea69b285c027804b269a283ccfb971f89d25c7acfbc5bf33f1676e3a684e933c9644e21999dab21f1b5c21484aca69b643c502857d142e013c0248543269a28242528429095e12b42e486d70da622f4afd8a2aa69b15f450b854332264816211804f009622fc45e92bb23b64d342ad920509ba2834515874d0a81643e50b804f0092150ccfb84a5141212c4c8759f78a8612bcc87c57d321e4fb695d92f327ea1bbc9f655fbabf62cca50bca1714121774030806533ee283c2d58556b3f301940308556b3ef1564cb6c019002e057a50bca1714461c7ccb64a17942e1774509806100ca150c2ab84b733ee172445f88bd2576476cc228a0f0b5a4b8451559f78d661cac00d80630aee1e8c3b7837f03a64a32cb6c5dd32da67d62c38a12b2db150c2ee99431425644e25b85c8942f11f42ee805f00ca136450b996d14461774509804f009a67d4515991316661d143b78648b2271a9c963864f322624b2cfac5dd142612dc50b806300ca67bc59986670c9e1ee48c5596db2da67ce3de8a2ab2db285c2ee996d1426018402f804f009a1dbcb9881a5166612dc0cd864f213165b6509804f009a28349ec876f0eb224b432488cd16661a7ccb659f1879e2ccacf7c6d10e965e42cf6c18b211a67ae2409094b3d3103420b84a2b3274294318908eadc30a84cdb98229dd31abccc94ed780765b82112ced71de23ba4190822504014c7e11c931eb3cf1cec18a59e58096013c2a057ad8e1a5eb2cf1c755059a1c628efc27723bd67862128562a4af102c92b84d509161a6ac61c30f03d5529607494a48ebb013c3ae516989d2630a7dbd1691f6e13fc8ba59df9226212cbbb427383364832136c2730cee09b2c29c24330a509be364826eb3bb08f4492c6cd12494fb62c193ec8abf4fac2af59db8dae12b2cecc4293075675e20583ecb3ab1bc43c652878e7a4a1a552c72d0f0a1a4421c8aa4b3a7137c39c86feb3a35d54c5e59cf83fa5cf2a2dc4e128b5625e2fe98969f57031c7d559cd81a60ac222ac09d08f1114622a866f08a1672e489991f3079557611e8925924a672c378955cb3971e9c3758924b3931a843c6426fa72607949bd826eab971cb4ae58201044a0c02ce3c22d03a9671608281a4b3873cfc832818b20194aae97391db255563ae8ed92e709c663ac95352878d8e4a1a0aec79f02ba1b8aa34d4690abd60363c2980cb38347440ff849d051966fe0148079078566f6396803b00720c12cddc72d2b7e040caac920ab37312ec3519822b36f119c1cd5167822253f27dacfb50a06459a9a1c045268566d683c99b38f724282cd8c40f07d549be2fe926e90fb1aa494d858510f966be0d6824eb35b66b4238458f885a163c23859ad830e11d29b3d367253566ae34c8470b35316449845367a6ce6242cd3c25f018a0962cd2c0cd018e0972cd1c5f30bee425aa2bd2e728ad6686c2284d7313d49be355926eb33f0f84251599d8d961b345c7599b8d7e4acacccc5792985665e8ed94e4b32b1a9cad8487d90fa5c0aa8fc5452a3d094633e8250b32708e44755991a58e2ccaa8dd8e507ce5184a8d81192595663e27f8faeb31b157437e922cb3175444449c893117d66260399582b307137ccc15987925a538a0cec0c3033a1faacc2c4e1076e15fc2855391a72242e2cc1c5450a0d202e4058844b30304240ee889f913e1452910c77b057648841b4597f897a115406286e4b2eb1a7c2c583b732ea624246cc69f0af20edc21088f3097623628ebc73b23ad65f639c9454b2f70a74b6f48f189be1514478561389c21604b0959798fa64b92cbbc4b72b62246490448f18efe0aec088874111e14a7e94f93ecb2eb4a948a3578faf1e56c2cb9c64f321165c627085792c2565be25b9822b2db193cc85596b83361e42c41d8832a7518de02380450c6d65a60cd9510a7ab168c9ea5967905a5542a35c19b28d65542cb2d0772af6442acb1c2bb1209658648f995f919a5be265bc6a1196b60b4c1e4cab83866572128c25108a52cce5998cab19021f0465a4b33b2be32dc35f8b3303364c1aa39c19b28e5657e64087bd1969657647995e52a1d656e2bc9372994716548fd4c81990232ac0cd95511246218cbf08b3299331b5c2514c8f833651b2640cc811932056c39c86bf0e3e61a45994c81991e3204af98ca332b3056ccabd40532ab24a4c9a4c8fb122245c9738c8f11e6328aca9c4a332a310341f64c8fb122))))) (q (q (q (ReplayFast.packedGroup 6 0x4ddc5e94da78322181c1818c730c0a31bc3278191060618146378e6d1b4e31d45928e5d26a637ccbc5c1c306fe2f4a9a9c6050c165a840ec837b26a60e326d3c1910606181463786a70e3a39749d0891f26da5e2c30981b9343e06443028c6f1c761c543818da7247a2f4ad0fc3b303221a44341818503023a5c6b28479089a3112d0ec6070c16088c1025a1b82964c9ad04d9bd13b54d4e349868b0c0e000c9a943038606668aa15c3450e424b728a8c0390c16182404480eb0055308e2be922c86070c0c1bf8e3b184638bc1818191285536c6d04915098470c0c3038db1068a308a6d8c605068a0df46d8539d844e0812181c3031c7d36c65f08b11183e4a1442888cd2bf10c0e71d8e2d1b62686c181939d2e090c0e0c88e3b060638b46d889db2e090c0e38a8e2d0c0e1c0c1815a1b83220e3a6d8c04b009a36c2181c3010606000ca528db19b620c3c6fc4e3b82b638ead0bc07700f20d7271dc7c31c760644d0b807700f20d7430286092e0e0f12701ce031cf5684ed098dd2b42f59bc71d5541aa82101c2028e84aa83550474956658c0a1824b324e039d1618c47015a139b8a18c46ee5a0d88760f12b76c0772cdd381620084071ce5363670284ff1b195a46303860b2c7155666ac8d5f09fe352271dc60b0c0a556434187032d225bb40ad87730f861e8c71d82a33426391430281791bce38346e5861134325a6469a56edadda5a46b4887a133455a46cd187710ee65a4473c8e9309f23a5ab48c37f0f821dcc34886831c760a8cd0b84792d226834d0c8e1f1c2e388e27c8e22b43308bcbda5a17aea20604b3c5a159b823772d09ce511c8a684627f8d94acf359e470f58b1a9d262c4bac5a0d8c0a68345678ad11a6a3424695857b1ac23a1c2238e74b41b68346f85a0f8b3a11e2afbc2531c2e383422695f6b41b682c30884451bdd682e6ac84491ce168066aa8e45088e3932cf9c57701f60622b76c7711cb9370e6a58dc704a6370ab55c15b16dd5a061138202acfb126472a56759bd238bc16f8d96aca317d4ae255658fa6173a9c6c1f504694bf630386090a4a0fb26efcddf0c2237f2957c4112cdd38a69c693a09c131c2438a86070c160cec48795649b8359f46e14d41a55e350222ac6910d061152684c60b0c12591a400c6bd0d8234220c8c15b03210bee09b88a485c70ae4171419183220d4c302860705f606443b8877306a61f0c7148e0900be019c039890d01be370497e84bb0b8220042ce96749c1301cc3e18e0901c23704b2896809c13598430286090b3a0f0c7049675ad222d1a704c6052cea12ec7048dd4ad2318143038ceb19ce5ef45f84e2983221dc41aa82b3246238a415196819c76066c6ee4e299c525a446e356799b1e13fc70b56518546371c2e18e0d2bef1e847114dc19d26370470f52fd9d16386c6e0c2a31c752006b408e9685f734d469c8c192f7a2dba0c8c15b0f8606443d08dc12d560becd049651034a372a0c8c6070c0a0bec3b79a091b825944b5386910d061c0ccd187c10f46682cb2b81912aca089cd07866725fa5bb420c8471054616145a3419185f63704303860533461f043419a0b0ede6824b28864d2d4e1a4408481910cce4bf420c84712bee5bb4b3c97b310023732afbc6050c0e2dbc69a8d3919c60a8c35e831290031a0c34884712cae1c0c3d1868b0d260cc41489a0f029a5bb4b3c8d4b054637442268b4683230bec6e099a30f821a0c38187a32bee23d4400876f0e121c541138339341a67cc0519a0f340259e40c85a0f8c0a181c5b78d351a725ef41bf8c18b41b668c34187030f460df41c85a0bb41259440d25a098c0a181cd03c07300e2199ad00cdc105f61c2438a86050c0e1064333822733e60cf4051810903360642b76ce1f1c46170c2e08dc72b86386aafbc6050c9a1824afb97152dd957de302860716ea57dc69f56ed8d221a0c303869f34025bb423884af0dc21ba435e82a316f1680634f9a011a722de425d82a30dd1680634f86bd2bf21b84c18c4bb16dd5bb667595f9168d54be35e960e90170d3c405952e9b83181c30282fb04624da403982b285f7668c38487030eee1f046e082fb2d2318143038e090c9e066c69c4e09833634d217dc7090e061ddc17d99a30f823704ba786910e2a18143418e0923964c9c6e18dd10c2234d4b48833904460acc070962f340e3752b48c6070c0a34fc2a186910e26182c4878dc50c6261046e98dcb1a5659ac3d085749c131c24381877733461f046e08e3b0546382271dc6050c0e60c2704cdc702ca38326e0c2fb1c7637ccb768e091bba052c9938e292f66362471480bf0082085c345869305260a4419881a51b8201cc06f80d7025659bc7458d651cf25a4c12996909c1338ec17d8df3042e0c2c38487150c0e182c09a9659055639b4131890f067a38240d381e7101e20fc1a782d724d6369ab76da012dda59646ee5a01b4020aaad03c4bb19cd68161be8b3285f7181430582fb03b1680e3bb854d0f850bee302860b2ea60bead00c7090e2a09f413d833885f71c5438182fb06060584cffd6ab1b955a86302860b2ea50bee1bf82faad075a0c74b45539bba5a846e342fb8e121c0c3bb82fb0f8617a42a985dd2cde369474a85031ced645611e82b9072a64549de59fd8c0a182cce34df19be2184473a59fb8d22181434186090822) (q (ReplayFast.packedGroup 6 0x41058e730c0a182c0ea93752d220c847364001921e05b4000883f1cfa00242a9813b121e599474280cb1d26550430286092d3e368401895750fd222341e2843b08d613046af847d1a91002609d890f2cca154c0b996988003154c000819f0aa60004739813b121e5994aa0883f1c6a04dc302860903ae00c43ec805d0fce21cc1e2813b121e599441f85530b8e39ecb4285bf007a1c24389843b08d6357404b863d0ace00246c080492d52151429e94130b69075e2a980010b8e04ec48796651c61000609d86050c12683409d890f2cca154c30286091aca243c09d96652a8239cc0eb883f0002356c6b3816d1b35359eb32816d08fa367c24086df1ace4ff46c74d5b921e04ecb3295411ce6075c41f800108fa38d42a981370c0a182401887d90fce3524b46813b2cca35746ad84810dbe351c6a78d5181a608bc1594d49921e04ec04b863d00fa59bc03980b102e635e2000ce350aa604dc1a1813b2cca00f430286092cde0f14032846b2d1e35243ec805d0fce223c2608e7b1aba025c31e80011b02143cb548db89a9300c4019802f1aa2352271acdd10fda36da6b2d68d2d1d075e09d86052c7e154c09d890f2cca3a2c0659687026e550430286091d06011c71a8d65005e1f6402e87e7111e59bc1e280730876025c31e84c100fa075c6c44e358276243c30286092d1938c60b68d9e907f20fc09d4e038c0a181c3334d519a9a5a246a8490f82761814304971502764abc4874dff8192030c6a74dd1808e01146ff490f827659bc039890f1ba20acc0b78e0d1c9a1b7c72e4dd19ba204ea6e6c6a12a71243e03c966e8fcb032cb5145538276154c3f2890f1b9937469578dd09b9b034434586910c0a5bb4b37963f082267ecab496f5094535ee1048234921f154c2f8813b121e1f962a987e5027635ec2f88e309af735ec2f28d849af75bb40d286050c1201cc6bd45538fca04ec30286091ad65c54957855301a639e46e64deb846649526bdc3c10d221a0c06f962a921f0344ac1966e8fcb04ec30387e508fa4994487966f082211542f28e3102752fe62ef958c921f181c23e92651ba612046f547e5827618143f2890f2c7e374a487c13b255e04ec41f890f02f63922487ce451af51f9609d87e51bd64abc487817502f23742487d867255e3a2c1fd83c91cc6367c348868b0146129c38a86070c161c0c73a890f1c0639dc71a96a11bde0c1416f8bf89cef181c53580dd1b3e00f43028609121a104c74283c509fa3a1c2cc92309ceb00c474580410146386cb4d821d2e9e3a1409987dd0fd2181430484fd078a3a1c21d846b0c7a3572739c7090e061dda738c13d034939be302860726d137ae9578dd48fdb0c9cb4847e582761fb46f58dd930ce12bc06086050c1259bc1e2843b08d6352c03f80970fca1fbc05582632ae6154a6f5c7ed1bd604ea72fc4df0a1537ae25786050c1237ac1e28e459ba21664718d9892cdd37ae0be817b1ca91fb625783f7027615dc3f681631ba31a4430286830c1267da3f6cd990aee030425786910c0a1a0c30484771a960f0403f8449012e104c3f68dd7111e17042604db58e121c4c3dc85b90b7a177429e4d9982de372a6bdc6050c120f126acc7b90b7120fe302963e88ab3a242408e7e8277397c22a813b0bc239da22ace732552374422a8e75027616fc41f8d990c0e182473885fb0806032c70b81691af63564d05863d0fda223c260847d090238c47378deb1b69115609d85d71ced04ee41f8d9902760614722413b907e36648a880e902764bf472f9695007239d46848454a2a34bf472f96950e121a4438986830e0636d429e9151258239d4bc587a3093211c4922967aaf1720fc0b58d98ad2b1c24389968b8096013c29e4e5fa5fa39dc2908db51cbe4aa641f81611b31115601c86832552041c22a84590931552eaa58d370af234b297ec83f1b325d546da81611cbd454641f91511b314b0641f8d99007234228a8c1791cbf3744718c83f1b32062c6bd8e1780924542702c6070c12675a6fec22304f64b0241fce4525fa381471886070c160e5472f8e17121e37f441f958584c60aaaa09c47d07a1381672281731cea13f470252fd82ca374273cc27d283d061e3488683030e11c40a64e3b8bf20692702c7731ce537ae29883f0907f20fc09281350272374473985f7264d20fe71d883f1c0a0844b5080451bd65a540d39412907f20fc185830f294a36d2702c6050c0e0fcc9b48e792d2638141fd80e10be639bc91d8e76907f0d0cb50883f061e36d46cc8deb034e1c0c098968b042201143848e3b25fa1f3440781e91b6239e43188e6f2b0a10343bb55858c0e18241f685311ced4bf6302860707e64bf49b48e78a5fb0fcc70283fb25fa39ba41fcd99026208446f581a705be079c407883f069d4f4e07393d29c7738ec70b9a1f1af60304738978b1ba202e42fc9584b43f4ddc72f578b817a397c6bd937784fa0aaa9a9c27d2a6138ee06480c51ba235640bd8e449be70a5cd0e82929b4f1c943908b729ae7480c9634c73817a03246b94bd38092013414b43039b220e546c74191832218141818c6f17a631d46d3864d0e3a181c639952f16492f4e5e981911b4e0c0c3028c6f0c162c94ce38db11be65e2c6f04df3860606441518b2497a7369c0c883030c0a31bc71d87150c161c0c59299c70602) (ReplayFast.packedGroup 6 0x7fc3a991d894f3410c9638ac294bb35b423c4a598bfa4d52478d32b27ed1e4e223863c8ba30e040c44015802a1e4a1f4d5db3319005652e80150f7e1d0c3de83e91422174450f43e98db2533c1c38d4707d1174603480110b0e23c48e794cf0236066caa889210fa6544450584e91abe629c2a18a0309761742478c5870db2351c2d687b92aa224843e983e932d2282a1f4c06700d6091cbdb401580d2019c52e87bf034a01b43de8a79002a0fa44788d470b5a16bc3dc84d914b123c63df83e90b0e23c4aa8892112461f4c431819b2a220e6c151895a91e301a4008811b1abe150c2c3946a87d301a4008811b0f7a019c0d2803b007a066c1f485ad09d2357cc53876f0eca5b04525862b09762b241db908087d301a4036855711e100560348067034a005403691cf0712623c6a385af07d2136452c8ab314d92966036801507d2323c52c8ab383364eaa53cc7bf002a2adc350871f0f1a247456e9379311e61844e38a7931362aca56ec71f13de5f944b24a918e3e6172478c9fb11e22a1a53ad64d0ab929763df87bd14ba2a4455b871f0b02609252ec7bd15ba29743df806900ce069401c803d1ad22a7c2c39551033624843e995110b9629d42d88f8909fe42126b4c06900ce069401c803d00d601b4639819b12ea0acc1518f79246e4134b7984ff0aae4142639c6a12f1d297636c8067001e01ac0588a5d14da554448b9229140e091c1c397b695bb12dc3e78a9f0af22a9e3eb98448f9f12dc2c387cf2aa12a3638f86a12c2529c635099768f271e4c3f28acf1ad2276c5388aa712fa070c4be8067007601ac3e082b3157a2a341519206951b1f945678067007600f4036859d0b36294c26d8abd076e12ec8634a718f261f945678d6913b625f40ac977d144d1e4e6b489db15c625f456e8acf0f262a9c0e18159144e0ae411e973f27451e4e4be81c30d5e1de439384e10b021e4c48f891726da4b9c8f794e9299a19345298d6f157a61145388c731ad653ac5008a8d056e1d04a4a4d6f8c9a00e401b8015007600f4036859908de3e4c63984c509fe1b543a28645219215341f44add93b625f4393803b007a1cac315864d0cb654bc56e4d6b8c9a410c6394d69a6f228046b58d6915c535b621484d89ad71f945678067007a01ac1bf970714a625f415983b7054643da6b4c71f12fa5f949cc8a269acf0dec9cb4d65826a3ea26b1c9db058668226afc74d2a9123c60888039007a15146dd8f73204614144784d5b879e49f26abca150fca287a6a5c9f30fca27ea6a4c6a70d5e25aa6a3c067001e16bc0584d1987d61502562c6b5158931ce3278adc958b1cacc0a48d185721c9c2c586ad11a1243e3aa872d05866032468d8d706c520fe90b83628fcb1cbcc8b45db86fe176639682c3060d154e3d3846b905a537217ec04d00921a643468296828703540a141d7881263fa0cfc27b044667320a1c40b09261352042c6a911a101568cf84812331014602a805080a73944000805309f2368a02ac00902c63662029c4ff00010146004800107660214062819f00a2371c70f805302f259e2029ce23000101460a1819f0aa638142358009017200041d986050c0e075c2ed8051061668749188da91bae3774d098dd30a1e1762028c5db08d6021405d8009017201446fe92311ad501462ed814303ae067c2a98e0508d60024028805500a602e400087e52462375c6e29a131ba60e8c28783d505fa21c400596b88fcb176c2358009017248c46d445db8286075c0cf8e728aa71c2438985530a79050e0cf846b010a031c00480b90002375474281a5028613fc6cf419f8bb6021406380091baa052c235819e8bb702e4235958d0bb517be00083b30c22377c6f1830f1b55176e20b846b010a02ec00480b91ad6176c2efc49709b1176e0048dda8bb33464b508dc088d70214004846b0bb217d42ed8dda8bb3031c00485f71ba911ae04280c700121c2438985d90a7a14ec2d2846b0bca37522ecc085018a02ec00480010bbe176441f890f0fca36a42f784f91b79243e00086071bae360c70f85e30bde075c6fe8dbf1d1e54fc2268ccc907f00041d986910d0617b423c47e5818a02ec00480010c0a181c2fc8d6b1b8e374c0eb8dfd0a1e684c66683b71a31176604280c7001237543f285d91d111f96742800109f23a1a2efc0850176031c30386091c0a0fc46c0849d1d11154e205967a810b021400080091a960ecc6b187e50aa6177caac47e580020ecc0a595588aa700246a5819f81720692042cd630012352c0a180b9000205e46b084f9273e357a004c0850186002405e8d472d1e355c13e93e71ac50216065808500121f9405c93531cc50216042800903ae68647394085817a02140cf8d7d000200240eb8d890c161814ba98d6d0c2200dc05c8607082e20fc6b485531ade18c4562933d1c1235d41878c6a907f02f404296cb1b091fb602a8053117619622a9c04d343a4cf4704419f817a0214235848f1b0902160428009033e4c32235c6070c120a520cfc085092e067a1e8c27d015d067e00480b9033d075e20c8e6e833f02bc13e8e6a82770e8c1e84009819231cc6ff80cb1c3659c4713400182765d3c09d9867000200241098e730aa6067c0008009043239ccb4883212ca637a20cfc19f1bea36b40c58d6f26ee37ea0cfc7ed1bea1fb4b5093748013))) (q (ReplayFast.packedGroup 6 0x5c044a1864d047e08ec4fa899f038647bc7698f8d076a5bdc07e8aa88c5311ec31489b506f217624fac03b007a2b924dac6bf13ca1c7c4da829d29c61a8401b803d125a24a446692f30dca1e3c257857708dd26d649f94e3150e24a2314c71f0d4218a44da930f129126d600a893b0c531a8435f80150c5255744c54943802a00ec01e86e3277a1934572899e8c5311ec4f2871f0d421afc01d803d274a0a749bc89b50f1a5d7c48f8a15119a1ad4bcb862888f71c7c53f847b12860a84640447b94fe0a7411c89e50d421afc01b803d19025174b8098692592247c257873513ea11ecbf84c8193ca1a8435f8037007a4b3c4969467119a15dcbdd86e494ff1afc00a898712761c7c39d986893cb27946408a7f058a66f41a1871f0d7e513c96e894299034de453fca7f13722a7ecaa8a87a5e6493253fd93512524bccc484a0b922e281e8ed993493cb0054503898f1316624448b91db14fe260c00a9891122e485c4f24a078d42249454392f93122245c8ed891f119a1c7c350878b2526320439c8a0b05425be4870864d29d6281a543c6a1124a280a53fc01525aa27ce9bc8986924b090c49249eba3b6538a4f4c71f2c252796bac893a93831c7cb0c495f856e29624add217332d1bfe49688cd31f113de4ba87e512d50c1e1a18e28802b13dc37f9379002a0c1c391871f1a96256c6ab82c5337a0d0c4ea495b8dfe00549bc89e51a950c1e27b83070dfe0b144ad937900ce00e401d803d00d60acc15189c113d2352c4af82ff21ee1dc4308910293d327a437f8015007200ec4ea83431ad527a64ad86ff26f200544fd8a1f13cb1afcc65430789ee256c37f872d002a0c1c4af873b27320dfc50f823d0cf6632c15d92210d8a674c2708ad5150e52ec54f49d5854626c699f92d492df00ec01e86b50c59257e37f937906fe27ea4adc6ff26f2517448b895b12be25bc0ac89de92df485c8ed94e50029257ea2e891723b635d24adc95b0dfe4de400a98d313d5256ea2e891f119a257c37f9379002a256cc6989f292bf1bfc396803b007a367a4adc58128ba245c973801526c665f448f88cd0dfe4de44ad89e913ca57e46c4981113e9256ea7c801489ef1bfc9bc8015128613dc4ba89518e3e634a27bc0150dfe4de44a1873b0ef6019c01c803d00da1f946b3896b129217f439182bb12de1a7c96a892d125624a443d89072f46137c4af895b1ada47ec4a8895709aa0edc259914709ee3f224b7c6ff1ace25249bc89431afa1f944b58723002a475c2cd89648dff005437f85fd0e4626c44ea8a7f127e25d44b789430e760adc2cb895f2f4624a496a496f936224fc37f8723002a019c007806b0566360c4a482b9326a674c494895b23ea0d9c11b8d8112de1b540ff92e3320936064d880151b062524c9a89290dfe29fc4ba89d50e4617f439b8d809b0726c453f984712e9360649f82b92f4635f62cb895e952b4cfc3d64a7f8dfe27542bb9465122e476cc9a801493ab1bfc4d889d514fe2a5400a893f0c9e49344b789172086476c561d2d5128529fe3538723002a4d9c3c6891f119a00dc01e8a7e952b1a9c3918015006e00f432693670f1a247c4668a7f92a211bc25798f894f31afc37149d5936224fc4d8897514f219344ea89b10dfe1c8c033806b05661a7c54a8a7f0f82259254ac9b100d201ac1ae8943068a1dbc7d34a7f802a274c4a482b9326a674c496895b119a4b8cc85895694f31ca44ea874513621bfc0348067006e00f4035806d20860d743bb87c10aae53ac26c846f128625444b28345076e12ec8a249d5936225bc00a86c513621bfc01b803d258e24b49b688cd0d3e193c94d86e1095e11bc4a849b193621bfc0e189c093a7091c1c195a6938300543d28067007200ec01e806b05460acc85690a91f1a140c27f90b1215e1e842f487c293631bfc033806b1362275415982a313a626e46b687c10d6e27044e385790b3a019c01b803d00da11bc23c8d83225d274e033803d00da10ec1db87c1138e136c25d911493631bfc391945d122e476c48f88cd002a1afcafc960f25aa274c326904313611bfe00a803b007a1bfc4e687e50e5618ac4ea864d127e1c7c35f960e8dff1bfc4b58727002a00ec01e87e50e5618ac316865b0d3a25bc96489748dff005401d803d14f21bfc47a91db14fe1f94395862b0cb62b5439b8d8094ff29e45648da90dfe23dc8fa9759142a29fc0ac8a9494ff29e456486ff11ee4aec27093f514fe290237fca79002a01a4033806b00da36645648dad0f0236ac5208d6d0f824d2455686ff1afa29fc459892f258e2b0c92192e114c929fe034806d00d6019c6b693490f82666455646ff802a138439382b923ae53b4ce986ff13e6611453f873714ca4b8c5614dab94f2366456486b11b5536b634e86b7148236ae00a86bf05461b9425d8da98f822ab26ccc015007600f46cc4a79807600f48f9891f119a29e43958d9f8c5a1ad46cf4a79a3e6245c8ed891f119a0054bbc8d8913e6193453c4d9f8f12005401d803d0d723666395862b1b1f19346c4c6bf2561360e24684d89b034a4c00a4d7d802600f43448247145228526bcc6bf25624a7496a4d75a5aa00526b6c6b7006e00f46b64d6f86fa26d26b6c42d0b2611e26b5c37f05fd35a627f91a6851b0a4c936828c9a8f010ca004add8386648a559c2cb25c6) (q (ReplayFast.packedGroup 6 0x1e341a18917337a485cad940698e3e0042033c067007600f4007872d0c5619344b782390536004435780390ef2280c36189332c1e23dc37692f310323ba4221879480cf00ec01e800f0e5a18ac326829b00d20042016c0390022003c396802d002a00ec01e89ad144e25f414d8067159e18ac32680698d8624ccb0788f70de2640a033c02d0022003c16b8067060e358a033c011007200b45138015135a5dd45004039a732003a008c00f0e5a00e401d938300ce0aa450f803713f601ac00a8013040226a40168ae304de2b54bf5865b0021019e154801526fa26a201bd379001d0046154801513520a8400a806700d60ac4154800f26f22b2434f80110c9a0aa400a89a9005a2b8c3df8ab7307a23dc48091f510c600dc1a1952a806f0aa400a89a9001e4e14cde4011855227ec0358015002608044d4802d15c65fac56a864f03ca434a007c2a9002a019c007803b00d6004403480b300da0ac4112864d006e26a45368a4b13ea0a84564826712e900de036803700d228b400a898f0d420044926891f119a608c25b8a3b0f7e187a01bc2250c9a005430f8069002227d46a480371276255c926891f0f7e2334cb78964806f004439080150c3e01a401b89910d825c0425b87bf133100de112864d13ea0044361872100d200dc01e97012ebe12bc532846f096e16645564267838602a47934225844a01b400882a904ca292c4ba9381158a2b22132d9612499089600a806900220aa44d489910e421b04b07893a840728643278a1480db01a400a806d13221b0c1548a6d0d5a0044016924d0542247c46686e50976056c530406d80da00543608011055226a439084b32e0224ea036c2030966019c00a806b055a01b4034843b09aa003c0598011006e099c1328253044a3a82133c6b10472019c00a806b055a1b3c20f806d00d210ec26a8e1d1c323852101c2a9040625d2112c015007200dc009803b1d5a3b5476f82df04d20892132c06700da01a421d84d5001e0054059803b01523ca2101c6a300221de4390878d09661a8c367841f00ce01b4034843b09aa187c007801501660044009806b123e245c44288cd0dca1b843268267090a35fc1e488e9308609941018f2a84cf12cc35180150072004c01d806b04ce09a44748e011cc236746f6820106420b7c719406980d2187e01682a915c600544d68011249a247c46696f90c9a00ec01e861f159e1cac315461f805a00544d682a915c6493448f881d2eee25f2034c5db0c3e1efc154801500ce01ac1588069156e06940cd92372095187e36b8011002a004c03587430f7e1a84926891f12462334431839707360d0c1a2819b133227bcbad96f91422193430f87e53086080a008c011005a056a008c02d13b6004400a806713060a8403582b100d2271c0d2819b246d004600a8983001e019c05782a100d60ac401689db00d2004479880a9137a5bcc08e8ff50316443c82585a903491f960348011070a589416587fb0675187e3a7838526dd176e00a82a3054224ea220c4210af64c52137c24304dd0ed639294d085531ef401687c1157a1f945678015135a019c036897d05520a6c22083b50386276cb8385db272e294c26d838d09764422220c02d12fa1f945678015135a0dfc1be89db33be289a1dac02d002a26b44be829b055200ec854405580aa3d4a07ec42310526112016c0fd088200b49bc83b5127e176648984f7a64224c4c9a43b581fa1104121835f054217643f286cd0d4a4d6caf0881711ea1074bd39823087e12bc27b83b5148113de01b803d0d6e11d2016c44106be03f4150801500ce01ac15885d90fca1b3401687a5007600f41c690ab220a13dc47a861f12d6632c6a5461f8d3e1844c1e44f7888203f436691db26b62b0a220c0fd05420054033806b05621764366802d0f4a00ec01e84411ace4de46ab8949071a277c8559105259e18449594441888203f4150801500ce01ac15885d90d9a00b427b893f12921f044b2837d0d3e00e401d803d21523e5c87b82df0c22066c30f44418d4a03f411c82a1002a019c03582b10bb21b343bd8037007600f44a190a91db643dc70589b503861844bcf841d088226e435b9a0e936b176400a806700d60ac407e82a1128600e47cb803b21521f9436689cd05be2a524a1c5d9005a26d44a1837d1aad26d66b785d8928703f4bbb8a07102d18a634f86cd260a4a7496345d98c521762499c03b007a6054315869d2f2d18a601680fd0f4a0054033806b05621f0c1508933007a00e47cd86291f3e13e47d085ed1f3a111c2cc8a4a926703f415087a50f860054033806b056200b401e8629126613fc27e91190bae446a499c03d222e140c89485990bda292c22391228c5300dc01d803d0ede17a43b285f30c5611bc5648a4b076e446422491148bb303f43d2801500ce00e401b803d00d60ac43e182a11d523b7427f85031dc217a4771447b8572557a1dac0fd04721b344dc8a03277a1ea440b40fd81fa005401689a90d7e24ec1da837b1316632c4f943b5802a03f449d86bf0e5a00e401d85d92416261cc65898a81fb00544c1802d13521f944cf8067007200ec01e806b056224ec0e182a3215a42a47c687a10a0642c2016c0150d7e279438f847b0c524de44c18015127647cc48f88cd103a4db4499806700d60ab43508039006e00b401d82a32c1e) (ReplayFast.packedGroup 6 0x5e9a0c0c1a9009e012421484a70da607bc238972523f6043c00e806503022a4c4cd8ab50f5e24a48fa83c30b021cac55d87a306fa60745094181835247ec0c0826b8af2161c55141818092013c0d481ef003a019421487990f465c9423b847123f6017c00d80632e0e06041be81d3055a0e443af876f0af25f3c1508996821f06a455f810f23f62aac2bc81a9021e47ec22586db135e2afc024804f03de0e8c573996b1301043e3e1804f009206a425285b7021e26f452b410f8352112c3698adf0db626bc49c8abf097609ac8fd8a8f014b1614027804d007e0124025902d21ca46b47ae810d021e078c0f083cb079a029c052426b8352112c3518abf09761b4c56f86db135e1aec024804f009a2aac3be857b084243948d68f5d0c6209acc1486e08897012402781a903de129c214843314ae2aac1d1947b15cd0e8e1d183c18e521e8a1d1c019002e0df40af41ef8d021a1c25341a983520e8c0f78a56874706a44b789bd15ce0f040d48a73074626b21e0c587157d0e8e0d48abf096e29ca0f7ca73157e12c42c289ac835326944e684b700ca26a400e81ef078227340d489a5135a4b8449787d3074613e4c8043a380c2017c0259021031627d20f7c1a9139a26b44d4801d009601940f78503078611bc8108163031642020f7c01d00ca5ffc0278049009605a40b18f7103163c120d4c9a9003a012403281a907863d3a0d4c049139a26b41d981a908de05a42818f08835301244d289cd1ebe16ec0d486cb12de4b84496892f110a1f4c243867d03de48540ac8a0483df013c274804b13c61d5429e8543320106a64d289cd0d9626a43bd804f009a00740248065087612c420f83c1135a276c9da8f5f1eaa3cac6bf8f4f110222142dd844b07460fd4475892d0a1a06a4a5494e3258e0f54acf81ee93b712c402589db131e066c7f049db896226b421d806100be062c4f989db089a27d60d2908093e7017c00b80a093b7018402f81a51d9126b6024804b135927364d489a5003a019453389cd14de276c51783c10b0a018402f89f3034a27924f9c3b714cd27be024804b205a3d740c585cc93cb012402590831ea2062c81249df9d9a4254223908293b725bc00e8065085a1adca9649cd939a24a49799994939b013c96a94e3258e29ac4f391d1132526b68168f5d00c2017c02781a533d926a64d689a9139a2824c418958939b26944d4858700c2017c0d2804f0092066c84699eb1e4526a64b78159135126b60ac896e935326944d489b50c0a25bc537806100be013c02481a50336260c9d585bb121e0e3a4d4c96f135259244ec89ad252624a48fa815931de288a4d6c04f009a1ce439b8a8b15b2196cb9849a9934a26a43e189a512de018402f804f00960df44e6895b117a06940cd84b71306173c2dd854313592736030805f009e012c50781a50336260c2dd89ad89d226b24d4c19b326a24c4431839b054625624d2c96f14c626944d485ba936b1acc22c49ad8e8e14f24d4c4e9134a013c02587470a7a26d44d689bd135126b6024804b147e26b455d858b09663d740c5902c935b007403283bf147e018402f80170092012c03189c7268e0edc4d680a1139a062c7a784491d3d273675a8449204126d6030805f009e0074024806300ca26d44de8a3f077e271c9a383b7034a41fc84084811e39271e3b793fe937b1ca435b9871137305bcbfe49b5934a26a64d48aba935b013c024919d1ea212048cb49a982b225a4c418a16934b26944c78982934b2664024804b1e2a013c7ac806100ca5c7c53d8557130f143c797496f8b7225bc4c38a9314c64b844cfc929257643ba4ccc04f0096062c4c8d02b090240ba4c7c06100be06924c3c06100be06944c38a5f1317066c4c14987833615e48504983809e01244bed0971e4a120484749758b82425a4b7c5b9157e2aac5398579009e01248db496b898a4fe425297352b0d259647995e5253520b6aa8882d3181255e19687189293128424d869a860b1cb418249438a42522a49fc0d1246114ce09f96b7063e046c09085332b51221e44388fe9277003c93392ec926711e423b841111d3035426c4829801e5bba403c12d100d02661298099000e071a40cc69f0d4231b23f2c02f018e1f6a3b6c3fd006a032c09a87d88ec300bc05d87cc88c3051c20985570eda1d843ba846105d6565c275875e8e23011c2a485452de11b3e3a487768c3f0cdca6c833a8bb7003c8e59224890b066c900993488871d6c3b382f886f7105cac94307806200bc75242a9b2560a1c90c42678d82233444284b3318d089620f86c10905080e13490dc81671a94c1b406d801e1c4499792ee80d702fc0628ea280d304fca18992880cf12ec2598c8a807b0dec905403b86da03c41a04039848e0a3a01bc6d52cda56f4b6497d2805b003c0259364802b009c1f64013a30e3bcc223917e8023008c21798db2cbe11e2007c039001e1cb400a803b007a004c4c58037130e00444cf862b0bb624ec942865b10a2269446686bd1265004601c80150026262c01b898700221c74bf2893a8027004c2ed801104861a8403695388027004c01c89488027019c00a829b002200b401c800f002601ac0348a150e3a38a41a199bd05860804361960f0c9a5fac101406d801e245c491921710c60d9c1cb82b5068666f2034c23900221abc007806925ba)))) (q (q (ReplayFast.packedGroup 6 0x63a4b924875a4c65f2a188c89d09be28941888514906f1d1cc054451906e2a640ac8b330066114456d896d047a1ffc35f988488a311443de8ad2906f114456988370af21f04558483793462ccc43a89d1057200cc01884e10e4e4e1c41b82e493471144569837d005e00d44b6887513a213843939387112e4db443d91ef15821cbca318a4508421ac4229487592da11445699707148a1ac42288ad3005e00d4b838a450842114cc0f887488a325b4357845114d200bc019953b123e207412f823d166605644f48a9884b708e412d445193462914c48891d112a247c43d89a3148a366454c802f006a00c438f858b0a16114426e84bb27aa2ac24d1c6a11346367459949a39346247c6e649a38e3e20749b684290d4200d400080330c2e2b0435a8a2d134625b46cfc02f006663626ccc6a1005e00d46cc4d9d805e00cc4b6823d04be207448f953a9b33160c2108795254a114a007c00f268134260078d08954b003c552475d801e1d726c1c00f21d13606007951a8777003c1dd42cf801e0b3a6bfc00f2f091cc600787309afb003c8a44d75801e5f7a6b7c00f2f1135b600797c89ad7003c7e04d67801e3d02266c00f0999358e00798049abf003cbc34d57801e4d2a6a5c00f2e153526007972e8593003c1644c81801e4cf2572c00f2c8d2b8e007922495ab003ca824acf801e4f2a564c00f27992b1600793c69587003c95a4abd801e40f255bc00f26c12ace007934e921b003c4864aad801e4b2a554c00f25712a1e00792388057003c015407b801e01ea53fcb9d05362cea536c783310d299e94392ad27b11c3e389870b0e1e1c149a84a65a89a6722530c00f082e4c8a529c6ad253d292e3be945a8133085404c4a478e2e5eb2520c03326850946338825094770094cdd49cd8e3e65c234bc697139926b634f89ac88c35d3c230422589660892516c78728ed289e20c8e02943f182ccf14a1b8b5645a250cc7233309285e396923282770fd409d403d8e5a00f21e8c0d307a128561c18ab294230834a284a058b5a357a272c4e533c1280e27598cc940316bcc8943518e5a0d424fdc72d290527d6396946e93e71cb4adf49ef8e5a574a180c72d060127962d699da93b719f4c67465d8e5a19724e6c689285126b635e9304935359bc92049a78e5a48f24cac7252cfd24de39097408fff1a94af646dd8efa1b72267c785099d1fceaf4910c8f5f1a44ba547998b0e5162282c00f083608c49a7447b87525c521d1c32728350b8697991f5057241cc338836683530d0419c80f52f3106060079704821f1adc92140a58352043c0c0804f009212942db8433094e1b4cb9281ef014a0e8c4cd8ab50f5e24a497982e133922aea170ca7b0f5e24b49b687390a0a2abc4da89cb08f60b82282c64f27ae0ecc238929b147d0e8e0d4804f009212940c085b7086607bc3f98471021e5c9425386bb014a1414963892d12524bccce4892b113a23349398737003a01941e183a3151626ac4bc921b0d4a0a743cc88fc87471cbc1d147f38092013c0d481ef021e12940c085b70866129c35d80a50a0a4b1c49492f3339224bc3e987370bfe1fcc25d858513dd1fce51a8a4f02b2116426f8a05284a26ea282c10f035206040278049094a16dc21984a70da62a14c60892925e61414aa88ad88a0b043c0d4804f009212940c085b70866129c3698a85318224b44669725134e07bc00e80653372291c23883a30e5e0f0a052c1a9021e06040278049094a16dc21984a70da65c9437586f1014a269caaf8159166502960d4810f0302013c02484a50b6e10ccb9280a513361bc4375955f05c3056450940a58dd606a40878181009e012425285b70866129c35d9725252624b446680a5132a0b8451a84bb0d461b9414e895c85c31bac087929312524bcc38d81810746554454540a5809e01240d484a5021e06042db84332e4a07bc28286eb252624a497995510dd64a4c49491f5014a26ac0ac8459131a2614bac893c814b1bac949892d103a1bc4052815908b2557c4a689b71efa0b8405940a5949e24dc25d80a48a0b1bac0278049035212940879293125a233440e871b030216dc21984a70d765c940f7847701260e8c28289ab12f21a9411c829d04b61b8c0dc864d0c9e189c56645058dd6659c949444ba5e655421d1c1a9009e012425281810b6e10cc0f7847702de61c20c0c3a3030206a4087844b23f628dc024804f03de0134282863b154650bc48b91db258e4b5454d972913d914168fd996c88970e8c2bc81a923f6006400b815f035206041d1810f0092013c0f7806100be18ec28281a5089514162829455149d18ee39492968a0b013439d873713c65ca4523444b803a01941df89e50a1a013c23e804b0896066c84a908d1fca05a431d8f8710de21cc07381270fe61ffc080811309c21414a50444b93ca066c84a84471d990e8e0c081a9021e28fc8fd8a930d7e0e8c36d844b156a269639b92b688971d44bc843a3801e47ec549804d0032005c00d899b07462ad43699729309d0e8e39b98b8830306040d4804f009210a425386d30d7607bcb9291fb021e11dc04983a308e2007403283c308962a6c27098753272286c56c896f86fa5922225c44b132e22060cd97648f3318c4371444ba58e60fc49443a39526266c55a84e10f5e24b4494881d2576158433e8969053a) (q (ReplayFast.packedGroup 6 0x407e75990cd042643ca759c211043e086c869476d80823acc80a901f202e01fc10f96f70fce1db2828c33f01411c3e295870ea07b087c9ef49a38e72268a6ffc4e11bfd3ae601493ac92af146c4ab480b9d763a947578ebf1d72049c187821105be202a816cb3d1f726102812c3b10591408e36b85b1333d3b862bc8ee0a0431dfc12186c32f3a608a425c23d250a212c3ff46738ce661ba363c6c72bb13f2620884da9f8f08f435799d506cd3f069739217290e47827dcc54516753ea635188cd10f6113cc8386e09f4f1cb430387532ba120a60a480df105101b638a806c9f3f1604712927712050bb639682ec9f3b1abccee46f98efa12ec21086e511ee4aec37c88ea9f3706b40e94f93826604dc09c8f7a9f1b1a4434584a69f0f022404782929b9f00c46e74f55ab52585270ac14b0aad00eeab682cb048e0e243a786d906720d041478297007604fc0698e1527f528a636a95bc8a274cec1cc8129026e144a316c6050c5a28a401281af2a893d4693994f69e9f070c9de937f2a1d3d062a2921331813cae8fb92a69e531b6cc974f2789be1d04a534ef18366081262ad081089a3b225e8d0bf1de2094c8844bcb8e761cdc39c8c5491072f345e48bd111062f2a5b4c4bb16d13c76069807a9d5b3c7475680cb1d493c7606380c31f053c1631095e29e0710a436984a69df3012c02683369de722f42e54ee98c9e337a771c6d316613b86c2d83669dbb0134113807a9db3146c19e4ecd83ae62041e34ddd835e076260fc4cb099201ea5e9c6870d02012402784ac96eb1c8c3938c1e96e712cc5d44b718e4618525b4c4b316992d868b58fb909fe45da5acc6110abd2d3e0338c7d096e31da5a0c6890d022f4a598c7450cb6646a013c02700520b5258fc7990c2244e23cccfc705be450a2afcddd16c22c7c5b9855f0f322d022afce8b16d2157c5ba8b3116b23b349638b7129724b845a74ecd92522c7c5b98ddd280a2d82598cddd16c22c7c5b9855f32fa2dd258fce8b0f822da23ccc7991662157c5ba9295163d3a2e2af8b751bba2d846fa8b410f322cc42bc84e11b8e22cc2b0867532722dcc73fc6b70b3a18ea6eec79902b22cc258fce7f25aa2c7a3ccc55f16ea3b345b4993512524aec3cc8b591bba2dcc745999916c13b5639c86bf13813b366ee87c116e537766ee892925e647d48e64e83a17244c416f8fae9bbb157cc9a8b749b4f22cc6e341d5858e075257cc4bb0909157e74187bd0abe2be40cd8b730896216cc9d4b0d89d229b22afcddd1662157c0ac8b608abf37745988ecd308e3774598857916e661645868da70abe19bcbc74ecd9bba2cc41238387163e1ef47668b7303364834225885a9d9b532c5864ea3ab0250326eecea30f7a2dcc6ee8b591d9a2d842d78a71169d3b363de8b731d0b1a842be83e89bbb1ef45b986a11d4616b42d88b61169e15f4211922e8f33066c6ee879916e5377639c9293125620f46ee8e85163e3b345988e451da93a1639c8e851dab0dfc5864ddd8e724a4c495889d1daa377458f4ed58a1a3b345988e45161a3b4e161874906a6535cce894f29d9b1ce4949892f100624c4431819b0e923b34bb28af89d9b0b2c1c1839929b6063221bc43715493a8e3de8b730e863a8c59894cf15f20a84aa88eb59246218cc264ea38f7a2dcc6d48af9239e2c7c0cd82bb18462d84751946d16b124662e689190f2936a62c38da89d531384c294ea38e9a16b4a678b310f7a2dcc8e78b1f1d430aec3508e938e3e5102745ce8b1d26121274fca0711793a4e2c28b4102b25c1c5988b0d1c47388cc9a4e8b897612dc5a098bf169d3a1608883169d071efc5b44e7fa9c64b1c57c8e3316e139f6acc92d49cf700a473cc02509e52416037835c90770adc3be84e30222241441d83169cef0b0c1a983049ceb193ca744e6fb0622d1a736c6a309761ba2724c6bf047a0a8c9ad8dbb2ac623d4ae44e458e4e0ae4ce94e358b4635ba719c6d5048e0e0c0ff8a152f5e022414b4e3180ee5212119c22d04660c12714c6a309766422711d1f72819387e17881d29c3b1d543a992829c370ea41e14e19805e03143ef4a1b8d462334ae488e6801f13a42d5800f143519ce33a867331693856b79811c9c0701340d58d5e9c03181439587189bff511c6e34df5b0e6371a6f6cdc725261eb445994fa9bd30b0c1804de3806204bc06487cc9bbf051cb7d4ddd82220aba6ebc17123f5375639d8dc711661dec2bc84e10ac219d433c87a71ba764fc4944dc7925e64d26e2c6fd06c53706c9c86692b6136ee11e86bf05466214bd34db983ae127cc1c853692d758fc4b54dad8de26722110c2212bdd36ae1cd93711225360620c84da82331d4c36997912e520f9ca7581fd044e003c567843528c212b420c80d5275e01ea007d4eb2e52089c0fe83e70ea61b4cbc88d810a6e639408c8141155a003c25642e38e4a070cc8a97ef05c536a635087951b3f245c90b981c9b3b4a0c2534d71853a35c2570c77d3239118e231809d07752b6e21583b095a71d6443a424d8d6a1e1c34d824d300e00aa560cef91db218c47814ab18d4a367a54cd9110bf529a6115835c93a32744228815b0d8a1c7c53249d18f8225cc4e88450948b0a8c017803304ad2746151802f00662744496881d04ad289639193d693a31efc9638ae093470444966922692db) (ReplayFast.packedGroup 6 0x1c641768207058e1d7c7598fad155258c423b869d1d163c3a812c5dd0f7a1ee43b78773265e487cac693fb2b220accb1190bb07025b343dc90570dbe3c3c82b86df20951d762ee921f2b1a564415987bd0eca1dcc3b7962333f21ec43dc87832222051c6ef80eb0eba5f2c8598d090ae24092888c5dd243e5634ac882b30ee6588c3dc90bb0bba487cac696232b220acc3dc87b10f6a1dbc3b987bd267a2b140b796cd265e0e04adb93fb25f2610cb7e904d22221b7c78752f985ae3dac98794111d662dcc97c8faca67b159c2cf532f82b216d2991c719262f00a427953158b2a16d27d6c0cd060e3eb2987c0031de20c12814c043205141f689c907ca60b3c3c82a44718d061a44238506f8d061a4423c41d583aa493a7bdcf7b20dd07560ea82fe9be71a4c6f952fd8dbe46fa88ec0e92b29415e8ae9111223a415a97cc2a11e1d080e101910c9faf507c2544fad9f5a3f5a84ad2471faf3de47eb804327a509e613c82b0a04b055c2b790250e31421eac681889e27010c7895081a39e5952826cf79212a140c843904d0dbe4202978c2c706094b3ebec92ce9fbf011c0218fdea5df3acc7f787dca2675e0491e51218b5e42ca879cf0f0eda0e5479b47f38fe644fa859c4990b3e448484a4ee7872a3b9a5dec6550ca22ef2853d21f2b193c5e8598f17214e086487951218fe644cc8a65095a2424252976d2ed0d160db4c9552ed8f065302967d78307153b961ca8ee4a59b1b5cad68c988407080c7a55137acd63e3285ad0b520cd269e32789a699f7088c7784cc1998233ec66084b319b9424684891369ef7412436f90669ed73dac7bd52cba21e0e5483d52c184625e82400c6bf100143168629842a5735b74b6c815e9d171b7c9e89851233a3a2a95ac6d9052142a655684a69f2f42a487582df1f2d4ace5f784bb182d4abe5f78be70afa2fa2956c3852a254aa615182a115d1431628e93448f331e6486252a5a4165b6c7004a5db0a246d452e93d0a53f0a845b95297854236aa8a1d8350dc944ce899910ca17741d485d9108a2671b7c8a150bb872a44ea7d9d1331f660b7c85d503b833661427c1d03b1f053e967d28f98a4fb1a8435298f4a0bb1a84b02924ca077417416f903aa453556c11494490e313dd601092289d5700c401a802f1d553b7e79d83951ee9033676f80cca3af062c7a34f13808e3c4a2efc0b90bbe02ea7bdd1d71ed204ac7bd5277b11249b625b98f0a22344448a1c39522854956abf97b4a48b16b40af5139a2723d9a920c3ed193142ce78b90b2a47f0be4ca34edf81923b7a066cedf019a03147644ea7806200cc0178ea6a47b008c98b5235afd648d4195c1b306560b52823c4170d29370ed0a8dc30abd1fde3fb9046a473057c3d78089095148ce83e86df20e9432e7ba9054a06f10a42534217a06e085c10f90caa45f44ec80b830f21b548a6012815ea44b2b1403881daa4431a24cd552138c124bc2477c16f11dd3f5e7eb86df1fd1448682986df2145447636f97f920c542d685a91329fdf010c7f74f799ef23e0a7cac277055523be7ca88ee9f4b0e547d250b7872a3cea7b5c12f1ed53dd67ba90009e2f087410a821b22ae42da75ec04100fe00bc3ee87610fd20a7404a47f79d7a41347eb905720a63c3478b802f025610043fb5113a22644741fa9120a22710041fd9112a167455c859520b9bba07643058718a2af082cb1b8eb2a167085c10f90b29ef33de436f8f8aa0c7411c36f9062a16b0e5487d5091aff2440a81fc6df207d1fbe3b68f468ec31d843f7956e8fef1f7403f87e90fed3fbe02380451fdd3ba67748cdca06f42d410c91568a231af4288500b90120722786c0431e193afe026822300f53abe7578ebf209e3aea7d6c4af248e10141fb96d121213e5682c82df206d3e3e7ca8fad04323e3a7cac217043e3e5279ed00b03163cf27ffc0d11ce13fde7fb84471ff53c3e7ff8f0f1eea1ee47985207897612dc51752018b8e44aa86ac38b21aa057a786c0411e19478636b984a9acb3e4c6b247939d7a41343c98f16a3af04c409781271fb11db60c5876d20053c760248f1ca23348fcb90838aa09f0c3c1a74f898e5a0d643bb4edf9f12030c0658ede9f133af4063904e9d3b2ab490c40bb9d3a3c5c05d8ebc9eeb062c79a4f0b9f123dd47854f6b826a04a47b54f07a2323c1a74ec0c3017a3a728e0c43b0c791ba60d081a300f51b9e37486690dcd46d615182a115e93a2e1518e8aa35b1a84352897894bb15f448c469594ba136a342c6850d2a11da8ced3a10e3a550a8ccc2a305422bc27b8c2a305422bba784cf831ee2062c784519796d22cfc25b8b38a2471b54bc84b9b825e448a046c249011a0a425b9cb9b16e62e828b4c3f7236945468a885c50b8e471a8a8d1c10b8646f28a4c13f064e047a8a3c2530abd3c4e0208f12a28b094c5ac4e9b817e031474d411381ce044a89cc18b20693dd60c58f74a24704cc0938fe29ee704a409b8f72a233062c7b6511785460a8449e51158c161a0c38a94b30609441606a8fc8a1d312ac08e50e581aa02ba870c0db09b543560478290a1a714c409150cd8e9e0b0c19c50c78e561892857d03d0fd142b60a596faa1071e042df87830f8541fe3c187810f85255e341869108e9046e4ab811aa03f0cc408d42ef8e5a0bbc38c4eb39d66407c10e820f21a9))) (q (ReplayFast.packedGroup 6 0x6c2757c56f2f49384e2fe87231c253a6e0c58f329c2b01c41ae4e05875213ca4d4d2a50ebd269e216931091df10a4b9245df8bbe1a5e0648e9a8c83084486c461d845651222e8c49b23bd11d6394837f10e90b1e15096de850761448da857b1ee1081624e827b0c9507560ea81471dbe0754baa8147058e03ac0b58107040a1efc0a386d70aae67a42198282840b1cb47bc86d70b5e16a43dc87b10aae67e4ac88773287210341598205328e1ebc25342058e5a1b5c93082050d2d0a0e0a386d70f061efc3ac87650aae67e4cf48691086210d49318875059255120eac2c70dae1e0c0ea8475082e17cc1418f790aae38543b984db2d8e472c3ac8765325617440b999ff0b2a612a2e8c4290dae1e0ca67837306ea507c92193cf09590a0e23a85f3082e075416386d70f063de42ab8e150ee6472cc958283283e0a142e8818933fe563a2e8c4750be6105c16388ef1ef2136c3de876f0eca075489987830dae64ac141941f050a26a4a5f855723961dcc214849305523acc044984308761d640928e1533f212bcb62816f070241bc8238eab05ae0b2417c869d328e15642e8861d0546066c2af8b6d134e2daa30ecfef24920a9c15187db24b2211c75745d19d563acc7f7911320aa06640cd90f1225e4bbc3ed88b7108e16341a7871f3392247c48b88cd242e1b94a4686bd16650a0e16386d703aa11d42f988ef3256105c7bc84db08521d642ab91cb0f7a1dcc3b78e1533f244ccb628783095a3814ca8861d05061904ac786b524a217440fd8ae51d63432c52ecf3b05460e54ad790a08ba30e2c73b85d091df11d42f9841703aa0b1c36b87831ef2385426d8759325610a4a67836d06ea507c2568e052b1e062223ac1d5058e1b5c3de8f7908ea17a4758958d0ede1dcc8e58173216a424436f910088eb3de40ea82c70dae1dbc3df87590eca64acac6847522661d74a0f82872fd6654425184330f5d1d76b1e87af095111d6a67836d283e4ec456244738c7e0cf20eac2c70dae1e0c2a185af0b521ee43d896c50f7a3de4cfc95910ee65634159876508e612bc246848f092e105c26d81d50aee05cc22f846508ea67fc8f0447582aa0544945824b00560ec426e84751e1e61448da93e50b9111d682593d130a24c6c8da41d5858e11cc24b85a90eca3de4ac882b30f7a5b143d887b90b5e1b5c3c181d508ea0a4cb20869323c111d6159958d0ee611d4341974f208e05bccff4475895e1e0c23a91e083ab0b1c2d4876f08e6105c7bc84db092e5644159958d0ee667e4b6287b90dae4a2c3ae81d5210e092c0e9903b11de4aa4825475d8f720b1c23984971ef216a4ac882b30dae4a2c3de96c533f2060424684af2b1a16bc3c183710d3611d634e903b14b911ce16385a90eca3de4ac882b30f7a1dcc3b799f92d8a1ec43dc85af0dae1e0c239933d02e211d424e8089283e610c102815f05f25d3c4ab4475858e16a43de8473267a10a40b981710eca3de4ac882b32b1a1dcc3b799f92d8a1ec43dc85af0dae1e0c89b84a708ea478423490f31f5911d63c182f913f6092c126963f21e6419c923875c88e70b1c2d487651ef2564415987730ede67e4b6287b10f7216bc36b8783204a11cc24e8089283e610c102815f08c60be2102c783030205449568247051e0814778932288e710a415985a92b1a1dcc3b787b10f7216bc36b8783226e129c17c840d08e6021c0b7815f03aa4a2c23a963f209a40ee81d8f0ea04b0b1c2d48f792b220accac687bd0ee61dbc3dc912094bb29748254fada466412a7bcc7bf243d3b7e20b85f30aad3ac62f4855733d23a2e21984290b3d23562248eb08f2710a435b8476858f1efc16344758d6a189ca5f8f9b08b50b1e23a97552b22487c23a87730ede588c15982c702c205ac9fd8e8a88eb0b1c90f959105661dccac696c508ea55a40b78edf20d911d61639591243e0accb11876f0eb21dcc3de87650f2611d4ac693fb0f0667e446a8e8b9dbe3dea46ac17306da0e0423791332e9e104c1e182f9085e35aa23ac7930eb2487cb11959133f20b1c3dd86810d1a11d40a0807b082654a223ad21f2c461e4c3ac82c70f7611d43b7959105664fec745816f11a93a2e90f82c70eb21eecb11879308ea4fecac8868d0d021dbc159847702e623568ae907d0dbe4c1223ac68d0d02058c85684748f275b1490f959105661dcc3de88d51e1a56343db87650eb21dbccfc82c727f63a2c3c1818906da44cc1c096e320c2445432282f90f26473c98790d505220914572479387161e4c73b82c3039e420246ad6c511a93c3604380a091ab0b1c90f90a727f62354745c1731bbf3d0c83648d5a43e0b1cc95876f0ee61a0485393fb2c46564415987590f06235482690b726092356209983920c2517c3178e0122665acca2441b18716093c16681b08f270de41c58e77058662f23aeceab019a3dac7bc8f0d24b6418c3ee90950fd20b5c16f879303b640fa231d74f08e110be2378023085e51e2163c5dd243e588c3ae82c71bbe05b40b4846e858f1d742ee93150f721774812876f0ee61d7490f958d2b220accb1199f903aa235485d41d583aa27cc9279087296a0b1c23148d58bba487cac882b32b1a4fec3dc96cd204a56dc16b87b10f6a1dbc3b987650f7a1d747b5962333f21e0c0b7846f2b360eccba784132886235414982f93086) (q (ReplayFast.packedGroup 6 0x3592552c5791bfd29763be97e6948f1a9c8ce48c58afa231251dc6a51ae1280e3518e4893b71a84c8548ad8e7a22b2106c20d2af126a61bc8a3a927744dc87848398d1637ca41bc74f2559202e2189022900304bc7b9442b8856628a3fcc54d106d1fde1158e1e86f717cc1bd476d8862280a342cef912750cbe36197f082bb1cbc0ae42838d4665fa11ac67513b507ce3be883882771e146b140e39a0212cc671409189d21e142ba8d5f2f021a3450f81b32226291a047cb330c9e32c2045c77302d605bc3a3808f09d2022c04885752e3e5e04552815907010246045808f0b5a1f0a045c729011e47ec274878501161d1c2a7876f0f7a029407185752f021a343488091154a360c38c82f921aa291c16a91112785038e2a8876f011605943de80a50e52023c8fd84e90f0a07cc3a3854f0a1a1474290857106fe055c684871901c64fec0389449251a60e41d88d831e0642ec93b8cc11e022c7a071c7290f0a342438c82b502b2054c06680e300f608d41e3813b251a2d3c0dc836310a24c8440e8931326a5dc473742358e521e146848719138e0ec4905915715c904ee1058f131ed626a41858f09006204ec84c8fe12112039c8a0413b82760e5474d8ffa82773ce40c59004811f023c09d82350f860db4b79423586fa04ee047808b20fe1d943b781f30e8e04ec24c87c307025a0c2d886d7247e129487984a9009e352a09dc76f011e022c83f876503e61d1c09d8165046a02240af909505f108d63a3875d094a1b6c29291a7219504ee1bf87bd011e11f4045907f0eca1dbc0f987470a9e143428e852102ca1ebc91e80cd1ed60efc7558f17209a08d4ca382f900025a0cb498db70f9a21b409d85031b3508d6b9283910eda3cc41418f4a811f022c3b781f3011e0df424c9121011607cc047876f06fa1264b4187650e8e145c86a408f811641fc3b285510ede07cc3a3854f046a12643e183812d0647840b28f7505f2057c00b8089011e038c03d832f21964bf4823432f8a2e14743da87b905da27bcc2182931af508d6045907f0eca15443b781f30e8e153c3de879f014a16e41bf81651eea48f4beb81d90d0a146c078815f0112038c03d9095065e08d2342cf7503b248f41df85b9014a4134342808902be2b3c17c85410c0e0faa342c0e300f61a143b68f5e8d0b0e449c6838e83e7022c0f997fd3132177e35b87c283e7022c342854f085e561c23181f306571d1c3b287c305f2057c1b6836f0a3e64aa0f9c08b0e8e1ca435b847706fa1eba089c07b059208ca045c16f0115026e0f9833c81171544ae1808b2e9e41bc26891fb01361264b2b409b81161544ae1854f0d065d3c34a906f01aa01c434586910c0a182c3b7837f03a6370c08995ad0a4a026a089c5512b865d3c3b786051b86148404dc6050c0e596479e819b1a9e378477495f72075022e2a895c30eca1d1c2a7808b0f86026c26d84d101aa47ecb7985b106da1ebc966852509323cec86583952141026e04587c30f061544ae187650e8e626404d836f06da435428f96f30a36445452e930481371544ae187650e8e022c3e1878305f262640af80890702478475887650f860e048f087470f060be40af808f011248f43b7854f0a2e1ee43da82ed05261d7c04d80bb1e1e1fda04dc2a1216e1fca045c5512b861d943b787470f021e7c1bf837d0f7a022c26891fb214a612a045c5512b861d1c3c082f9095e153c2a1850d0876481427491fb2392603421691152afe147429085df08f251247b58f1313524a3404d808b2bd64344bd9985103364652045d0d1054a0a8c79e808a8137415c1858f13056a0e4419591d11d66200404d86e511ee23d448091f523b6218c1b199350736066c657409b9ed60a8c2af8f3d1016026c92c87e90caa1fe47c581131fd13cf61518395033640ec79e52058e8e1544ae1854f0f5e3dd491e984b08f21d7c0e9957f214b1b6c24a8391214947863c185513252146c4f751df89ee0d8a8e4d1fb240a13427abc04700823d5a4d4d213135140a60239028a34f0a0c89051959d3e173a8abc1b3046945061fd940084d709ac55d8581152544e6a2f96fd0a8144868df912f0dbe47223fbd25b0fed445606a9622a227191c1f551118366191a879c4a5271243c6348868b0951436620683ea9e2f455c78b50d58f0e5302761c16f0d29022e761808b24b140e67618253207140d681590350c623fc285bd0b70af2161c5da50b7976216045dc50b38d3206dc55650ad8db662ccb924f018dbe1e6493b4b1f963e42aa762cec5237e3c0422391a6a14b4b2c8a050959d12389c36f8e9885170ecc000828b050a116a77ed293253a29e277ac6090c0e1a44345995298ab46248ca910e93bf31544ef4ec59d8a3bd42228efc9d8b1124226919e98ab3b1462a508785420a8c5794f5f9ebe3cd436f8f66a0fb44048bd86df22e5418e0ac85b69e070dcc1c74d9d9e0636725b4cb4f198249dc327977d16d22d0a5f6cc7d167e3374c588be897d72fac3278bec9ddf11142248eeea0c356d437250578d3e1a942af4d9d8852561c6ce846ea08f44e48524a7589c229d234bc6a12dfe672205dc697017540fe9bd9532a077157c3278b6a9d8b11242228ec4a04b3e6c34d41d783ae5b5c2534fad9f36188c34d4f79850e502a799c5890af62ed2778cbb91762160c5d04edf848a) (ReplayFast.packedGroup 6 0x409a5f6c3c52c921afc1518d7b17da344c5ff8cab199135ee1518d211812334cbbc8f4f18b208e4ab68bb097db138cc7592a7102e24a495d85630cfa108466e93bd17d103eeb2483c10d6e2fb468b8caf1a4e34d46718b6f047a15fc15186dd0e460edc87f88971cbe03ec6b34bed878a37c464f8c9501c631f21e2cb5f16ae2cfc071c6bf0e724ada00fc6bf2992158a009c15900261f0cb24848f1da60e3c96b801f192a57d4617401f803e345c69a8b6f1c2631a200fcdf10efe2d5c2af8b1d326a137c39c85fd0e460aeca1140138f86592424783c10d6e1a2434386810e521e0474397810aea357c1e2870b09e2004c0c48d67244a007c0a6875d01c635ec71b40e396de038c151912680271c5c0b4810700ea38c48e5814503b64f2485a864d2c9e2fb49678eef00253a1e1e086b72c921e040a98eaf1d0e359c9128e371af634d460c97c716dd3a1e07d8107305601d471891cb216a076c71b8d7b1a6a30644ca8e6e9c6f32a45ed97c7165d35ee6bd8df189ee24226bdcb571c8a2c2a247c48f1af525d64ba8df09a331ca4aff401f9a32438400f8e36891f05642474e639fca4234287909a9be71afc4854d8b897616147a04d819b1637ca6bdc5b70f2f35ec8bc448f8f860f0435b86890d0259240cd906d1cc6419483585bb0722362c24b848f23a236043cb86cf064268641484d81b40e3602731c38f1c93066c8324e3985860d4ca6b8749317938de0398077020e2b12717c64d2c1d389e35086bf2ab9387e357955c9c0f47d49798fc69bfb457c27e8fae84ff0d6c13f4dfbb0360c026f9d17520d6171c8b84df19be242826c5cd8b0b8617148b74df1a37e171c8e24dd9863e1b3a4bacdd912ea42726ecc5c30b8a46ea6e8c4232c3536f621193db313d36ce2a28f2e9b3722cc2b14d8ba0d217048334d7ba0da170c8bb44b1992212c46414d6585be094c5814d61b24e43ca6aec001089a11146ae46738af213843394d1981b641425cfcf33173e15f45d14cc185c2216c9064aaf955e0edc51f4bc59c4e0e5471c499f933e4b1a5b4d3212b752996024804f094907f60fe802a938f066c4ad92e8908b0e24adb4839857229d23f7c6ad0b1212c448c4799a072412a2b8cbc527b9147639d956088cb1dec39b9423258d0cae2bc961084ff0d6403d4277a8ae22f20c3c5791d3e172a048c5ad04fd022e2c398aa80a3061c3de80910116061c1558db106fa1a44341827700020ecccd696a10ee61e84195893b23f609f40b59a1b1cc637f49ba800107665a4c01a994900a23dac2b884650a3a37443ef88451c5e37ecb3a904f1b6511962328e988ae300046ec85031b15119600086050c0e3a542e284451dd10cae04881870ee6022c1558db106fe0df413b832b0a424ff4704838f10710cae348868300020ecccd686050c0e3a645b48e88830f022c04896a104ee1a443418001076666b43e186050c0e153c9b4877302e646cc24c8e371d2e3a1c6f88cc1127616c464c8dfd030e14947038d611c1236f4223830f187d09de04580e1082e024400083b30d0605cc76141f1940e23d2048c32b0f4202448fd808b05561b6c3cf87810e8e1ca41be984a8123022c195879f0f020aac048811b81a64f0413b40918116472c993808b06561ef43b9876f0f3e1e843c087470e520aac1bf837d03e2024428b85210a3e16e491482b5251a05bc2b897fd04ea60e408d836b9ac6477c5a7411b8fde41d2048c32b0f4207c404587bd014a1dbc3cf87810e8e11d4394854f05560dfc1be811b05f20dac89c89c70122612c36a8de1208e3c2c5b48503233d0246048980c86d709fc232984a82370cac3d081f101161ef405287730ede1e043a384750e52153c155837f06fa146c29284ab023648a438c95eb251a0244532918924ee2da43cc432b8656366c195836b0b621f0a1b5c08b26ee07c419587c30e9a1e0c3db87652c7a12a4879836b2c85046e293811a885f191c68c432b865613a43b287c30e9a16b44f292ed0f6610dc1c0432b8656022c2cf8499085e14842dc87b927fa35947a5442f865612642cf808b34361f0c3c187650aa235ec36c91cf325664a413e8de0865705cc19598990f850cae0b98d7b0f861b642a787c30f0607c40b7842f0655313635e8c4c99f71b6441b824719f60a5a6bdc2ab0115358e6b180e3096e33123d9c4e930fd1196346868130d50b5635092a129b909fe274842d30fd07c604584172c960384ac9842908ca472c75f8d7b0d6e09fc394878106fa0dfc1559a192f6a3e543a386db052e0cdc03181f104922b3c38c80f705a909fe3c082ab04eb09d413f869a88cb022c20b964b1b36022c20b964b2b26328c0708279258a35ec21484af05325ce43b287c30ede1ecc3c187b70b620aac13a94cf04fa4864ae2869b0a325f4434e846514da0ad48238de12a9656bc35e864f0dca23dc48091f510c657341cd819b19513786850903303163d926bdc08b082e564cb2584290a4214946bd87810d6e36de1558f95243135ee04584172c9635ec6cdd6f30f8535ee29285210116105cac9964b08520aac6b8c27d2431359680d818b2661358e25d80e29a9f2ab4bfb408b82e6022a137c2a104dd352e35a93a694cb05bc91e97fe82370504ad4811a813b1afc5324011813a00420d4c717035104ee2c8813a84f3088c13c4b1f825e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd72384ce0d000218146aa8de7228a39721aec00106ba3a3c345c4f90a0636821c6c0010c0a2abc684868302de0f0424c8da286bb05cc345428f80020ecc341860b1421014e38a828f00a639cc5138075045a0e34bf4816b0601014e14787090e063e541478053028a5fa41a993351c2e5a240b58001076618140b485e10ee23d0c6e1405393620a3c2f087bf0f82014c0c4835d07020d4c6a64053936205bc029435d9b1a0d724d8c5ed051d1a4e0008605146a0edc541438d851e17841c640a181b60282147c6931ce60a3c6d899fe8d270a3c4d8814501d6385c0b685fb020e1efc1a994a50d260e3c71f46938d261c540ac818106ee013c7c68db49483379c5208df89a9b0e3c7354a11845652ca4d8c28f0d170004d088e50851f05ac3e08715051e39ccb2d99fd060a06041c0438d9b4a3a42147cdef0f7e06443e086070c160d0c3b8816f1a9a3994b1c838d04c60a3c14c96a113622842147c68b0d2651c4147438d80020e346cb435d86f20604031806106b939961a983811b1b1c2438a818106da4ea2508c00107665a4c9ba8a111b1937beb4f96969a9b000400496731d5928460228001006a1f643ed87e71026079c50880071bde5bdc6a64d8d9b1a00026cbce6509fe365a6c2c22d06012f8eb3a8be288ab11546c24da5800213fc6d2496d8db625b2772c06500be136a760cee51d8144e63aa8e9f0a56497289bd9af25e2093a1a0c341067544863ee87f10155417e06f923a894f269c2534effa51a4ffc0e98029077d3be6202840322d138de77f8ef91c6e417a87bc6070f0a10cca8c50ed80a20752861c755067942f67cd928f03b53d2e101910d21ba430c8c9901b1e96463405f8806a1573e6487682df2155190610f8640a14318fcb404eed841266fc1034b59a2f642f48b58eed16b13f5686b90f504d23cfa5cdd0a122ed20064008b9a88e711cc3674fd3854266da7e3c7010e0a14ea6b4cfd31ad247127c9cfd5238e13fc8d44e8f8002368e6d184ff1d1d3ae6ba88eb91195148e29193889ed3035487b4b9b97363f1c0968f689f0b3e1489091bd0802466a7c2c403226d2c7e58f8f931f093fb60218fec9dff04dc77f50f7892643da7c2d05f026204d47c2513787fa10148d2512187fe101c8d04279aeae09e40db511598ca18a463151138cb6431a788c04300823c42888c4030a9543de20584d8a02745dc2879012920b01c44825025abc608b435a9024a1e7505cb2048f1897623c2878c2a30d4a42ea870c4bb2175433e98091dd2a2d356e39e8d5aa177450c2e650a5868a5f72779d4571de5428e25b84bb197542868b985c720d92da65b483608cc71cac3319426803f138c00f46c98bfe1b24570509f80520fb24afc74112bd07f63a997452d9e0f8c0fe509b83ca47aa84cc6c9294518b6395862ca12b135c970508d8e725862844c0c72c65420e352829d0472097283fca03169111962ff8464a0f757843728093083a6462766d91f3045344e1228d128cbf0b0c18243df8da60f7c32f982e81eb03d41d746618e72315a0fbc1f70cc254da163c243058d0e9e1d38ecc84c309841f65079827e56aa837c1ff20e141a639e9071330256da831c6d32a6d41464958929295e292a1a0d7c5068141365af977918b1411e2029632810b1c8c04242678d46099a81dc1090a2940e6d038667150e106425250338e8a1cacaef50238e4e617a803c0c12c6540163a082bb120d3fa6b2e87ac871b0db41c64fd99fb241b27f2c73918a11d8602087609fc70b2cb0e4f8b9f1643d27f0c44721ed3f6689a839522013f1e4008b9b1f093ee63968e9f26a1255e00083b312ad3ede8e58f4e9d5f38c4ae140f981f23aba70ada171c62385426d4fb58456074a7d8c07700de13627cad7b534323ae611887768c5b3ae43164f8ba72242e48a38eea9ee71044a2f4d4b8786352ca2f4f6d81be48c2759d6c91d653aee75d912e9ed7128cb9984a49ecb0b34b0e409b8e161c5c04d4f618e923a7a7afc4151db93d7609681331ed93d3e89e9077072a442a12ac2dd0046095279ec3c10f851176841845c9e7315146024f3381e60cb40914f318eb61d9c09f96e69dcb3b9476d4f23b05603b4b164f1789763ee2789cf4d203a062c83d4f0f9f6e3ed427c84fd1f6111b6236917c9e13433c0c64eff825a3bfa780c3a92cc53bfe09c8fd89df304d409490069da33d847ae85c71e4537462718dd09d7744ac2e190549d133aec7448ed09ddf1adcbfe4ec98b82170c7644ecb885a10cc2684ec78ec61d5c38c46ff8dfe64d26bdc7490c3d0cde0ff833697db35ec5f685c10b8641d2759cf9b05213ac61fd91aa9d57020c04088e69d3f1cb4ae84e9b9df63b2c2e28efe9d33454484c90a30b82427a74bc2cd06793a263188ec69d0f151462b4e5f81b63c3271bc12b1fc5384e208840b0761072e0e583009af72fb48c285c520ed344e0fd829097db46348c385c720f1123e34482908027004c07dc0011ca213e472a40138f86123c00983c10d6e03ecb248d271a6a338c5b783b70afe23cccae88b110f60f1612886dc81f703ec1e086b7078a1a7434386812c922fb4af390631da60e4cc9a92d70d7e0a8c4968929119a4aec6c486e5095e344c6bd98c90ac535ee326842108463ba465f87450c8e0a1c2544d139a4234346698c59076e12cc0888cf31d9a) (ReplayFast.packedGroup 6 0x60f467b864d134634b4369949b16c9268e39c89ad1a521cac36783431efa2d92280cd311a1e1ce426f883d2776317cc7695071346303c70b8ca5071e0aec734901d120e5d542808fc49c2f1e1c1bc816d02e2054496b86931d6e40bc27984470752409a708c6bf258e4a9c96a92e11a5a343c62f8e0919ed38366528a0316c937fe0ad85771bfd1c460ad85770e21382636994612c020f9cce784ed155937e632d92c28c5b1e04359862c9bdf404c8b64de785422ed26edc2a11755376611b869a9b9703549fd4001800244e26e1c001217936fe00090248a4700042914db7800241e222ec00108b90cd600083349b6b000479842ef80020bba6d8c0011ec136960008fb89b470004ca04da180023b1a6cbc0011d3d3656000962c9b2300047914d198002346213ac00104e936360008db69b07000486a4d7580025b9a2e8c0010ba1359e0008fac88eb000423a42ed80020bb26b2c00121d135760009118811b00040464d5580023d52586c001161921d6000887495a70004569424d80020932034c00100d114ce000853288870004221445b8002116a4a4c001129128b60008a2c8d0b0004342431f80020c7a536c00114d9243e000890e9a9f000492b4d4d8002360a6a4c0013019344e00099289a130004c254c818002424a5f1c0012a452f16000971c973f0004c324b6980026002144c001051127d600089f485f3000417c428180020a02255c00109550bde00082f68637000418d42eb80020baa541c0011c2114d6000853494830004ad44a35800253c24f7c00113dd289e00095fe8ed300043b4433f80020cfa508c001245526ce0009262936300049334529800214a228fc0010a3d1a6e000869a8e33000438c4957a5aa2c5249dd09526c523c6326889f8686652a41dc4332fed1c560008c4f121e2fea389c30b02224b5c7f347118d7e5134a6e411ba532000408d4709a8fe4272323d043166510e634684391a92191a37cc43330751bd60008dd88d270004162962d13f51a467e784ff233d1a2e99a8fc68d07103c99b461197961e9a305c57b11e118263668b688c0f29946a7460581c23f220bec12b02f917be361927883531c2c0d445eb8daa344a238c5931ddd07de36a81f688c7160c94a92930dd6108437a93e90ac111561fb8710882f1cb46ba438d8e9e42021aec6a30df10c463a0831086071d0441d42a98e7a227a147c6d7055108165cf8ef083231b4c1024181832a42420bec211209d03ee09e95c280a7165c2dc400981c2105c6404001801200042fb817c8003014c004898f00a65a54027804b001200041d985f10bf2179423880fa82fb014c4c7800881f736fc349405381f60024b28805281f7002402980df01f605f47399577144d05f607d80091eda014a07dc0530bf20022029c0fb02fa014c34183c11a120e3207dc0090bee03ea0bec053001203ec0a585eb264e00240be81790e2a18143058773249e07640c840fb80a6060407d8e731b62014c38a80fb001205e4927817d1ce659dc0c8c715249e255c00083b31c1a36546f38d553402359471640fb80a603ec0c0cd0900020ecc23886830782060479e84991cce1ee474a41818012179472c40fb801205242f89327001205f40298771051e1c22029c0530e0600240a585f7243e0692029c00902ee00240bf8e8f0d160002004c71503220c0c07d835d03220c0c07d80530ede0024c6896a7009a012c38a86052d420c149cd89b3139e17bc72e40098d060604029800908c60c0c00083b308aa105c07081690d2911560c881810d060f046848463071b00041d984712cf906060b68009832200240008d950a063952004c30308aa014c1bd859d01f60c0c029876f032211546e5846303020e3400496a127361c5418280010c0a5ed46f38e5d044610043088a41183a304c0458bdc88ab0c0c0c8800107661154303800107661a4434195268c0f03ec18196a103224e6c38a830508c6014c1558e3f04fa24ec93b8e4c88c7014c07d8303032217a42f984632d421c5418098de88c700041d9845588e2359a1aed6a106010c0e02981910ee667fa0c8c16b060605cc029870300020ecc34886830322118cb1785f306b9064602987030606064490f835dab220aca0c8c30300a60dec3b981730e065a8434887130f821efc2ee81910aea05bc74a8d5d06ba1a4c527997d146d0d7677a8715060a181c304995103025b149fe8e0908aa0e3c5f1430382d60d74029877302e6595c3418001076626c438186050c1656440b794b31b86140c18149b180a617746ed80530ee617745e247038a9a01421c6c12f026a36421aec76f00a503ee3b9805380020ecc30286830c16182402980fb1ce60d741c689b1144e1c0c1e084712cc22abc572967c93631c5403a822d06025fa2381c16d06b90e360b5835d81f60d741c680fb1ce6014c00083b30d0605cc4d89660871b1c0c07d8e7300a6000438a86050c1618241c6924f2cee4e6c4e58c1315ca0edc6048be928c62c2c7cf8c16871b03ec02981731ce600041d98683071a26c6513841900e23b0a1c6c00107661814238838d155e3a3c6848181093235746698c7d0f7a5db40c8435db3fe03ec6d88e7281f70d740b580fb06ba26c40c281832d121dc4d0c870893630d74029800107661814341816b136211c4b3083c1155e3424b3e49b182da)) (q (ReplayFast.packedGroup 6 0x16a459383ad168e166c3a683cb162a0a8457786d90f060a643dd85a7167e066c8528b031f0e491439682f88b530a8c1d68b470b360f2c58a82a115de1b6414c838725165af4ba48b3909a22cfc25b819b20ea24fcc2c913b068a2c0a2cdc2a316760eb45a387bd0f7e2d146478b3e87970a8c1508aef075a2d1c36c8299239e0f2c5938247277e00ec719808903ba2d0c2cd8b3b0b52056459e45a9ae321e0c4568b390b52252459f869d0f3e5e3c5a2459b807607e4123971907121d3c4aa987d2d7a5d245678b3d16722cfc51a871b0f3658345a243cb85460a8457783ad168e0e248e7878314b22c0c1e5800186a600021e5c2a305422bbc1d68b4714b22c0c4f784dd239e0e244a78953054e0a9459d81a903ba07fc5a186bd187211f42d485af167e2cf40cd9069079631e44908853239a166a63cc8b31006158c0c6818f084e04348904c3996862ce4456856f16792966a0682a3075a2d1c9908923249a166e3de8b44875b0a8c35f859b164e0eb4581895785723fa21d6c2a3075a2cec4ab890f167a166cbb68b2692af0a8c2cd8b27075a2cec3d2895505422bbc14c8b1512ae0aec494892f0e8e4bcc401838f14b22cf4274843733522cfcaa8819b168a165c22c92d92c81296627094e68b370a8c1508aef0b360564c238b3d12ae24a495d87c133322cfa2cdc2a3168a0564cab8b3c875b0a8c28682af24fa3b545a242af8f820aba0fed745009e07f2157c3ad0ab60abc1be87a5187a0564c238ba10b6e0a8474f43ad8ab62cec157859b09be0eb22cdc96f0aee166c2cb8df319a50eb6185855b16761ce4949892b125a23341578a59187226a463c8d890c9a0b141be87c102b23ba43a289f509e600a41d6944b2b96192263cc7c1167d296615b8a5898731f045f44a598ef62964bbc855e8c1f183c483455b967630e439c85790ab530e61578b3b0e7230e40ac8739252624ac44e892d119a25bc31d8cd50d022cf46c495f90c9a335c90e982e987315dc2ad4be58c2a06e4a6b455b8a8a51ca157cbe5055e2cec2ad8739252624a48fa87c112122cfa2adcb3b0e724a4c49491f51256227461c921b07922424816864d0b2e11644da86810abe60bc3278b42855f2cec39c929312524aec495889d125a23345f28c3906fe1dec6c484df0f822cfc157921b02120f242ad8597136a38e42af8b150bfa1c8ccb1455b9b122cfc59d87390f4a2cf4cd085790ab62ce47a0866f083a12bcc1e8f2915dd30e661c8b3b0e724a4c49491f512122c0a61cce4516752f9659d87390f8231f40cd92931262218cbf08b26973b15dca394b3b9676333c3e080bc96771e4466887bf01791e463c889c18dd602723c8c6bf0d422702137c2830bf503ce09180f31c1902f666480bd19a264d449888631cd22cea05ece8f0f2231e4664819b0f0609bc3968789017a2cec3a18e6b18720d4c4228389136258546ba91cb0546412a3c8c26f30b21e445ce426f999209bc6678cbb19a22f9459d81591f3e331a5f2cbe5199e31e405e819b198230e41c483811ce532ee5f2826f199e32ec63c82e132a932ee1378ccf17ca2cec8f9891723b61abc39092e12ece4b24bb48cbb173a333450a8c3884df2f94664826f1d22334459d82a32ef230e474a8c7906fa0564c2385b71d3f0aac8804e958d7e0a8c352823d26b6559c47a97e10b8a1b92748ccc90f222e7474a8e9118f109be1378be49d2b0df41c38e7284df33247488c7902b2331c59d8e6910b2476c6f6826e9d230ae459d8dadab9a485c665c8591cd129fec9a91dd1cd128ce2708ef28f23098c66487bd199e02f453f8be50f2228ca53fc2a11d6a4932519ccc90f1228cc0cd82630f1202f41bc8e7302b21264cd947918f7e0654667815909321e4459d4a33999215dc667996b167509be3de8cd0817b31e45ce8ccf017a332c3538a7f274224944918cd110c61efc1cd819b199102f666780bd18f22e7453f8a3304de0d0c1a9974317c928ce3268cb6946347d49798dad06c109be39586cf03aa33447ce8b3a817b31e45ce8243146628c461c82bb06d2214490b9273119a216474882a10d861a84bf6826f32760b1cb7c86e5068e04d405e97cc9d2330e45ce977518f13a3e3de8cce9ce71efc3a18cc9033641943de8eaf199e45742c390a322c261ec2cf4e6b8b0e551c4814e6983365f82733c23d05723b82732c57d27d6158272ec4bb096e32f23a9c7532d9d39663ff81b902b93956a2e82a325bd3946287914a9c9b58f425286d332a138fea0f8dde86731c1c19c4e2d8e921cb46ba95b69c2f517c7004e11974a2fc46739777168d3836a529607249d37fe2fe8725060534c6556999f0055181e27681fb0c0d1f862ff87e0953b286c49649ad846e1a3c34c92d32dbd268e96a8c2c8e2363cc379929285071efc141450182e6226217dc37913f50a0e2c885990b3616fc6ff871119b234c42eb85ed1c2224b4495850105063834708893110c624b446686a32a062ed46f3994f307a33dc3268e091a5a193c694872b2cce1b3a141cd3119b238343a3850d1a62384449688cd10f61afc5508a9d19b215dc4d1864d135a36e46948f85076e195c141908505f6468a4d6cc5f0e8e34c44d68c0f2ef22d924d6c37913ea05b40aa8acf039e4e524d1cd8916c9140669886bf1a1e14047068749119a1a8ca818bb5329e) (q (ReplayFast.packedGroup 6 0x137438b91e9067a1cec39b89f8937f012402782b1135e01544cc855904d646da4ccc2b100aa260c027804b13325c9c3c88a8e93330ac402a89af1ba2056a4c1c9af15ce260c4f18dd11515260e5738abb1b4e6112318c4e327b50156158863115462b9c4d78055157626640524055809e0134024804b0b220cbcb8f8a8b27b2044449589ff113a01542a1876f1ab6600c56c4631856226bc030804f0092019438f89830b7e161c8db8999155618c453b89558aae36ca318c04f009a012c59c87470ede1dcccf2973112aa137438b8a9b2186119431889ed21c60c348a54999803a01942ca83bf2e3e019403085bf0aae013c024816d1991260e15889af13062afc549971f14f64f6449492f3312228fc2ca80a493070ac44d789bf15560124027806100320074025832f130617dc2f885391e5e46dc53b84f309fa04442878fcd13da3a046d8810693070124027804b0032005c4c1899902be361c7ac8f4d25c20dcc49492f3312228dc2cc85fb2e4e013c0268019003a29dc27983cf1b421d643248a9a937f26fc0ad49e3809e012cb9349bf8b2201541e1c159109a283a02ac04f009246dc00e80650bf63cbc27c84fd00aa3f341e183bf02ea1ad4bfe49af8092013c2528a7314de26bc53189bf14be012402784a513c6296c39c871f0d7e61a44ac49e38b2201240258b392be617dc517858b1bc126fe024804f094a29cc025997d2e4e296a4d7c049009e12945378a730a3b1afca26955085631f0428e82b0934b1e840524631809a01243188f2d0902439a4aac04f009246e47b3848123850ac6024804f094a0ac43de8a728563013c02687bd157e12dc15888ab15be439c8d783cf0c622a3c8e1876f167122ae3a291228563017c03189af05620a84809451d8f82012402784a50096147453186bf12aa14e4455854514b52556394804f009a1dbccfc87032e625c7ca318a6b14be269451748ab8092013c252804b0a72296cc6091bb1252481c8fa859d0d6e5c1c31d89bf12b25d64504451d809e013400e8049009601943949025204e5c7c3a38b3933ca150c3b787730e06137438b9463067a0efc02a93ff155e14742bb82a712c24ce44aa451d8a3a28dc1db8a968a3b22ac28e89e2a04f0124027804b065e018403285571e5e25a425b91af0a1e2572812c05f00c60acc1519013809e012479acf35223d40462dc92c50b6d2d0e191960728362d0c1c7500f8866059c2ba4e658d8263f237ec4230de21bf47324fcf89d21e143a38e009f8f1ad48634fc1b1be06227dcc76f29d53826a7592c5044e2ce408b8c1f1c113cd679a8481224d221e05488869f5b17048974953a506254a7d5c4f30e311bee3268cc686c30a84350877f0d86090c37d878d0dda1bc44a783610146214446688e73046107495146fb84861b0c3bf891f122e49cc46692172dbe608c37d80a3095e5ec27cec0a31f190b2639682c90e31072e01082c904fe072a532c049009e2994c878ee49f1b12bc9d84f8587ce52c27b0c74329d607543bb4f558d463d4e25d8ecd9d9a244a0c2c1850601226e393889a8d9b1b349534915910a099c48a8b329e831614a3a4887b29e221c7a0480b90160f84c458a009e831b0420f84b3090d22b636580a911593cf6a4093ee9e631ce46024d47896e1b0487842c18582351a794c6a30d860a84870453f8d7a12dcc04853e9e4722c449697630ac11bbe21186ee9e2b41dc99991849b371afc35282a3047a4d6c6dd88f520f51bbe2d38917239a672442986ef1b353bd622390889de742147a9818b204d3bc683a91d7202d3bbe10d821f0dc53b663aa968b1a993b568fa95cc9d9f035c0d24ec78e4e1384a504ec384720f2a5a1c74d1481149e5a1852729153af62d681d49d5b47dc4844e9f8db20e1cc954e0d871241ba154c3cf055111ee078947c88af10342e9845685df188423d82ee81d303a408f97371c193a463a187189d1f017c03284db014939ce381921e9cd70bd4b644e59828e5d54a5280e924d6497c28d8d969ca304fcb754e21881e428431f909e9c1b146c1754dc588323b724c8ce5122a50cbe4c88f14853b08e414e832e999f0db47104ccdb0ae0dd495c4cc980aa3f3427f8f2e998f1c0cca54cbba73a58e43bb48d5a01e23548084c799b2e0b0c76c4c39831641125a1ca4124fd2a1e0828a868d5f1abca2e975d04b12ce602593b88deb606c37a941a94b3247444a891f10f64db4270858b0d5a1c7c1db950f25362864b8695090a0e08642028faa8c3b3804395862b30360bdc30e4a359482048a4a9c4ad220a128a4a7d03f06c122b62438885330d145e28b81d48f37610c11045a98e8e35220c2c1850609169e90b8dc51f81166e2708c9e87971a9415183ad903a233472c42a7ac92157a085c2a3075a042c0cd815b167d042e15183ad168e166c0858b3d09d216a4593874d07962c544aa90a5160610dc8d985770b2e2d1493e879526325232085c2a3075a2d1c08587bf167d042e15183ad168e16a459385a70f7215642cd874d07962c543c182a7054a16fc0cd90a516061cb43cd847d115a38c475782f91cbe4cd4ca38ecf1fce3c9408598410a8e3af2456c2a30b520eb45a38b270b4e1ee40cd83cb162a4294581879b0e5a15642cd874d05422bbc36c878305f248e23cdc5bf1672134425b909702ce15e48df45a78546) (ReplayFast.packedGroup 6 0x664a02ac04f0096460c80e850f231d0126053996d0a1a005c3d2804f009a01245e9972327aa2da487b87170e160e448ec804d21be0794426805480c3162c51b4053a81a24244a0401d941a213454540198032006c030805f0666006400b87a5009e0124025801d0ace0564c2b838f0722474403581e3002e006c257952503361b2c36285cd14d622f42d591db00a5078e00b8a13156a4b1c49491f5121225a2035c0a70031007600c806100be018c03292b9003a01ac053c5e1003501ae031805f009601840248065199a1e1c00b87a5003616e424a848d0d36177c747401d802e1e9400d804d0baa404400e8a93156a1cdca4e9469157610842ce8a3e803b005c00d84af09090066024804b003a378400c804b0092378400b801b095e013c053853900d61ce46f992930bda24bccbc8a92814f012c0248de10036179c00b87a5014e167477240a78bce1f0a035c04b0092378400b801b095e29dc95588bd00d64b9453d406b8bda006a00ec01b00c2017c71d4019803616442ca8ee4802f056c00d801700322afc257805f00ca136c35e801d15ce5c1c2ce86b713ba18ec5158981007f1a9415186e5315a23da00ec0170d7a006c25786a103c6007456880a732e50076350877908761af42ff80171272006c257804f009a00fc00e80491f8e1dac22f85872aa22b0448f89211d5623343e986e50dc2172403586510ca615249c541e38d42006c257864d0dc2029e22588f68033017c03281e308fa136200bc0a70f7e006c02f804f0032005c024806509b228040af40a78f7e018c053805f0036019426c82ad14ca1ee402480610096069419540a7870e029a0f2c1e513550bf67a8892c83cb2b640f289fe84b7013c02492f6814f0bf45a08b9e814b08e43644055966627840f2898c80a74b1c94987391509006e00d80530f121f0c00d805500be013c024806333de1ee40528a010b5a07540538a6314f62ad41e782b312d20a8c88340a780c2017c0d280490096159cc2b857717d9029602a87b50f72014c00d80a500c2017c0d286a10f120124025826b30ae4cf405385b114be5e3c53140a7809e012425385b4814b0c4435089e9096e2a4a029c0a700361ef40298729157e192c54989a528c637d451f40538f7a0cbc00d805304b60f32029c0550036014c32580a50b6e16743128a568c97165c05246258b562aac2adc5790fae23ca1e6c05300be013c026804900c61afc159896d222e0f340f898fa879b156c02a40538036014c02a432f8f7a12dc197805509760f3452b855b8ab616ac5528a36879b006c12d432f94e6481c2ce86b70c7628246cd895884b7167405240a78036015455d80a70f721ed412d831180c2017c024804b034a3bc212dc04f009212dc25d8a6f206e293a053c01b0f85014e02980a480370154053815b0bca17742eb87c1258e24b4466801b04b636244bc425ba58e24a48fa831115461b1439b825b256e293a12dc64f159a1cac32692c7125a2074027801d009201947e386b50ebe06e44cf8a6f284223bc4bc91ad012626ac88b825a8623056451181ef921225e200dc6a1258e24a4979892d119a236c362801b0dc636240f7892712ba16841e641ef92b20a64027804d009225b488b401ba58e24a4979924d0e6e1e94030805f009e012403180650c9a193c188832f0b4607bc00d935d0c4a51549a446258e5a012402781ef00be0074025806300ca18941df82b311de0e4c195d11721a1006e00d8063139e1cacbd44311a58e24a497983110656168435083cd8e3e27a4a2e8960865f54ec4ac432baa762572188c64f0c9a4b1c49492f3249a24b444283cf044a0cac9ae92c7125a236c94383cf12524bcc495871f062251744a2432b8036018c4e789bb0e561ad4bd440a7814e01543df87c103c60cac5358ad90b46169454d997d15090cae027804d11561d1432586490da61934537899303e25be20f1c04f009a29cc56f81e18da652aa053c05503c6029c56f87c115b21a8436581e085634d6c47a8d8883c7013c02687c111561d14324864d0cb61dc40ad81e305620cac4c48d7912790cae970995f12590ac656689ff13561a7c39d82a11df9078e026804b067a0b0c16592e1125a24a446691f525e6078c51189ab122627620f1d6f9249a26120f0c71f13d22a6c2d08a850e7261a44b840a78f4a056a02ac0550f7e0154cf782b10092013c252804d00960cac5378a6b14c6263c0538a0902b2297c2be8de10a0205cc4f392eb132607947968c391fe1029e0258049009e129453199ef14d6013400c801706be057c4f28a5b014e279c0888713206a40bc2e3876f0e11029e024804f094a67bc5358935009a012c8e789930336425c7f39045211e3c940f181e107ee0f3406080a724e10cae02a832b065e018402f81a513150cbecf7804f0092012c5498ab513ca29ec1e7832f1eb2044405489f1239e266a195c2b112aa260c25b832a93070ac402a8983009e0ac402585430a722a34545498392aa0124027804b065e143425b81d5130e46ba4aaca8d1575015615889af00aa260c4cc89bf32fa2afc2868061009e01240328954937f26641588055130626bc4df8abf151e15f459c85430e3e650a4dfc999056201544c189af137e29ec2be934c937f015415889af1306013c026804b167226fc2bb92bd0ede1d1c3b9973133ca)))) (q (q (ReplayFast.packedGroup 6 0x158248ac581122925a6c588b4683cf079c40987e492c316944a6cfb92c01245656e8b468ef3056c3bc450789c215fc1db8a190266141a3bccbf111b230622e2c4e1047a0ae44ca836710a2214c9b688b323de140c2b0405f80be3d6c2e28f208d93306425d8bf08c671afc210857f0d923c8a2cdc429145912c61fe8ef4883310a4925869a844b14ec38b90c2809b08942cd91cf0f7a30cc0268c9b0e8210642588111033653f2258c58508310136026843b0f7e13442cd87bd044a10640cd843b009a12c484b858502ce46fa026c7bd044a10642cd874d03361b643dd804d166618cc65284330f6662a483646338d7a12ec351819b0af642ec1518b348b371ec420c82250db2166c2d685af0f7a326c6488915118649ea2cdc7bd08320894652857b0b36326c2d88c910336351c59a459b929a106611287bf0f7a32b2112c7bf083210ec38f822519162d3c3609701165d089621d87bf0832089464a89610e3e1d3436c87bb239e1de40269891123e247448b88db25ce166c27488f3193d166e6178b330e7e1af42ff89690ede1d945368c81056a0f241f089070c66166c3278ca904ee06bcbe849698e9a1af43c1981307925bf4319864d0c9e187465449618f7e10641128c950d5a16c42d6883b991627a464f45ab89764b949f688be8833066c20c458f89d2055c00b44198b121ab425d8918844b6244112858912421f4ccb442258f7e51ec64f8419044a322a20cc7bf0e86143436c8783087616bc21991cf3122137c617891d0e82044441e889d062e14545ed83c90e5a20ecad6828f146a0f7c20c9035166508963a186d93122247c442822484cf0be4c4a422584ce67c411243bd8afa475204fc5990656163cbfe83bd013e01822a9c9611732154c5c7999d0b561f04970892d119a25a45ca45ab8aa62e3c4b08b9925c224a49798b970e3e517457645538aa625841c88aed05560a8c887455392c22e642a98b910e7216ac2d192931262218c5ca8e6915d916ae4b08553172616dc4b08b9932ae1f045cb455392c22e642a985ab0b4a2e4c5ca819b0af237b44988aed10c65f822a9c961173225b40078b330d8a1cdc2a9496d92c20e445cc8b9332ae2e5c3e08b9332ae2e5c5ca8df50af264f45c64553a3f615dc2cb8553172d25863df8b950f7a2e5c0cd871f12c125a625b929115d9258672a8aec92bb19f49f949598e1a1c2c6ca95c692ab0abc671494d8336182a4a2c4b7186d25061908de8927b38c44ba49399a6a6574671444189764b949088440866f410c3b8833686530b0c39697551aea0ca4927493583f20e42486c7551b2d22ae34787b724c120a62ce8d9a84db15341374241a92e531405484b904825aec13647d7832e4cec1ce47338ade533a398d0190f7240c2374c7390fa10ac635f82b08d9315ec21084bb1f51074633281d10c5d192e4f588f48c7743d4312c7b9220117ce353871d2ed117c639086ad2c3117b61f385a51f72382429c45e98806101c8d844a78282129a2f3c1b90ffd177e0a08d648bb7175c2f685f10bd209ba2eac2a31cc90b264d997f4802f005c16441cb802e072a137c01704dd172600b8d308507005c1414009802e00222dcc0171051152600b90a884ff005c13f4013802e004a089c0170225141600b90b289b7005c37444d9802e307a266c0171c69093600b824c80db005c03644a7802e298224ac0170a09123600b85da88bb005c6f54437802e10da225c0171a990eee00b83ba859f005c1674417802e1cca1e6c0171afd0f0e00b8730867f005c20b4333802e35ba197c0171ad50cae00b84cc8277005c09d4311802e357a156c0172d8509de00b8ae484d7005c571425b802e2b520f7c017159d079600b8ac883c7005c56141e1802e2af2053c017156d01ee00b8ab280d7005c4864065802e2ab2031c017155100ae00b802a80c3005c03d405f8b86170478f40559d923a6a029c45d067e25d2027d201224d013600b92c529d60f9c14381fb0ede14dc2768e9c809712dc48c40498d7e418200ec69f32e5006e13b85c880331adc6cd401780320074024801700a6012c00d40178092007400c8017139626dc0ac85791385005e02a806100d6005c00e80491426283c00c8577003612bc02f804f009a018c032872909b6518c35f97b5129a059415186a52ef23aec37289e1092a23d4b9e95fa80d7015400e80190aee006c02f80650c761adc26d4061803a006c02f806509b1014e030805280ab006400e805500c3056413540558092007400c8053b3ea288a024c055002e007400c85770036017c027804d00ca012402993211262018435b84d9258e07846cd897080c30074772801a80ab007400d804900975c1c7724049802e006400e884d15763a544bc401d8f82029c00c801b009200740258a8a803b160400d801d009717cc59c401d802e29dc0ac801c8093006400b801b0092056402584c500aa2a8c0718a4e80ab1604030404b8092056400b804b00aa65f452f4055802e4f6449688cd00aa005c365801b095e19bc21186e50546258202ac01727b224a495d801b095e589caee88ad153622ac4cb404b954637445374049802e1ce4cb680490096288c537989f125247d40f7404b814e005c3d2801b009e012c42683c314124f6449688db00aa0e441c791d11666096c5338927079e193481585f90316) (q (ReplayFast.packedGroup 6 0x392c72785c70806393c10880570c0217fc2a588a310da0f54099ce4721a6395a098c21125ad01a603d8dc900d238ac72582111a8a050420981311cb6185c3b4811e82630504065821100ae180c300821f080a04cc6f2822900c23c7406c8d771aa60104017959d00fe04c43e280e5023d04ce10f8211006604c4a45407b80d238ac10881e91c9e104c24a807b0266396c32082291bca522c092c0330bfe17f409281310fda21c20f4c0dd027a01a47158e4b00ae180c2ff840306463afc0308df7041608c411480451cb63794353803311c2239445d805d101e1f9406081e91aa635dc13195308647100c09e82110c0217fc20a84091cb6391c353970911c101a61088d45045e01a2108c211064638f2016c41101c200b2108c6451c9e1aa46c9821109fe390a108ce2b0a4a37dc108830b0c0617fc0f5881110121aa46c986ab1bca53843228e4f102a23943538f051cb51aae30185fd05be0722354c6451c9e38ac18586030bfe14946fb821103d6205447286a71cb635143548e4324d637a43a482ee8d530c2c30185ff0a4a37dc0f5880f008a19147278057006a0ffc3e684f91ca605e40c18dc90186354a353c5ff0bfa087c20386588cdb402c4204645ad8a185e2908e568a4b0cc471e4133844601ea098c5251c8e011c02b812507f6383a092c6010bfe14342928e4707f60f52074c20f0426382c24a8e5a80b317d4b8d40578c0617fc02b80591b9204bc09a81291b2638ac6d780e906160c9c9358df72afa04c2074c0591b9204a46d7812f1b2604d471581371c9e04946a280e880b3016423d86168263180c2fe813080b3016472781330c2904c616b82f50261016602c86179b5e049c30ac1611b2517560ba8d52826307246f2405981e20c2c02c8057024a351430186010bfe58543fe925f0a1a146c7238d9707aa21c440981eb1bee0c9c715926b0262364a2e5cf071efd1716cc791588a174cd479d4509866a0e2a283c71f1ca911d6326866c88a702ccae08a3a888327d46cb838e861319f41e542e58d6a166a171c2fd25c1097e3a39a02839b15ec220410f89e200aa07ec1350fd5025605482a10d8212dc73288f5104621fc94094968023043c0ad87c32f660aac04a81cd03861aac00880810c1a17f473f859d173232bc361823927025ef42bc80fd0c9a2ccc8588c930612418a07ec77d01f907360088b37010239fc5bd87893345043e0e6810f1cfe0202087c081039a1e0404a80110c1a2dd459b82e3046e1f0465797bd1666043c649825f30910b8e0e187ff103621ac4198e7529d2555cbf9425f8d3e23343e085d5195d073604a8011039a32e42c0869f09c21df459b940715ba2474326864f16661d1436a90430c8a30d44af8c9d07ce27a464941cd84be073404a82e505c62d4a172c58105c90b8e2c0936311662484926425f839a0254685825f16f638cc8778d4311624db473a425f98ea1b04211860d16ea097c6a186d516f6070c46795570c9a20d4c1788850792120c25b815b1a75097e63a82b709c218345ba85fd0efa4d5c32787e3119253a45bd41cd812a13843068b750bfa1df412f82e316f631d415b84531a8639d49ab81cc88a72decb0f85fd29d60c0c68f42e384be0254040858105c60b960e19407123e245c40e92e723c619f43ff42e389c218345ba877d164a493448e892312be54544318b5d16f252e41398b6e84bf02042cd869d0c1a2dd4b698a15012a18345bd8d4129d221ac47c8a151a861af46a092b116f503fe4318e68812b00445f0808102b6306404a8e7f1849025634f978e8023020404a801105462c445bd87c116de097c15197b305721e0435b8b6f01fe2c941a298e681ff097c47a80ff0c9a193cbfd40ff8d3e642c5a984290db61a6c11b8ee0802302540088c2501fe1f0460c40ff80222c44028c5792cd2332a008c0810d3e02543068b752efa2dec3c086b70b3a004402881b901fe0d0c1a282df164a1f0439483c10e922dbc2bc82e305562bf47d099cb08ea19fa171c57909c2535412f889111ea142ca8f85091cca0ecc5ae854316a61db40f78ed881ff1f045b7825f10b254aa028c081012a5df45bd82b90d3e0d7c3068b7501fe0b9402887c10c2e2dbc464825f8af259a207fc69f106a20bc9b692170c2a244c326864f15fa2de482188311649014628184ff02b6167412f86b7078239cc1c0859d01fe097c028959084bf44a49b590c881ff076c15990b0812b16043068b750d4e5dca040c9150ef21c9404a808114aa29445a38c850d56070c15c823d0caa0b8c9de99a7043a097c07f97ef05c90b8e15c81c30d561c9440d881f10d620cc3e9861705ca13fc281815b05c6172c671425f847a070c35587dd0fd2114cbbd825e88a7025c21385c4812b02043bc8b4703861aac27089150c9a1c9430685fd0efa0254676837d0f82338c32782a319d6114c62296172aae1d0441a8cd1119a53ac7328cc488a72d1cab68e11103a070642f8e68812b3e7c5a34081922a1de44b2897f12f615fc1db86a908421c94479995d267222c445781c1080e21ec44a8453089e141c06387d90fce025404086dc92cb32ac3bc491592ca1de448a88c929d22d1a48ac9650ef225a464289150846331420e896d188a233c5a3496d8c1a25b4c2386b9145925b65d29381168d245697384e1122a33b43e08ce30af2) (ReplayFast.packedGroup 6 0x5afc0ac838a87ab0dec63787430d4215f41f48c31299e2e24cb5855e878f0dec63787430d4202545c483b9a99e30c4045855e86f70e8c2af837b1862280c61f86b710510dee35f83b918c60dec636855f140e0a8c47a98fb1cfe30fa1dcc7c1074731b41bd8c630d420e8c62d8463187e27a462584c532fa515462987370b4a52dc63543a38d7e05642af8e1f18610dee4268c31118a056462d433982de0dda119c5a50bda4b141f38fb92c6a129429c95a504dd049e03c80710466018422e8d848063049c0184323a1f20fe487e43218f0e24341629261128206dc0aa81ee861f0e4c93042dd86b604144fd4031808600c49e9428b865611ba144c1f732a10236124808d05120a4a13cc2cd314909d670b83c684d71a04247424d8bb61f0a001c7450005004e0b6801283cf507ca05988b00e649020a2c1452fd102060408ce6834f084c0d381e6846358ec80c422f865203ca02fc05f1da108a63278efc844b15f437e922c842309d4155420f8e3e4232106c77f200907b63aa822483d31e142c7409f8d6a027a0e5c029039501562bb8054838f1d5463c41ad8f0e1a4a078c4a101e1060e20a861882f30fe42f441758e161cca0a5c5e320bd051ea7592c5044e0f9c7dc853906621b4c256828704021d4498e806f2d6104f63a2847282670e1c67d40d981b209e2098c4e120a10496b279038823f1df433941158a3e3582078c0d30ba103a66b381da80c7018c12640e78eca2b4a06ec13d1505035e82c8fdb061e4102067d33d03110226380833880fb0ea46a5407b8bf6148c2514069a1ba406c187913e80b706b4ce3405781e20e8a01ace1d2da100b611686212e1e55c2004c0691b2600247278131006a035c0b38dc88013015c0168d770012390c01a841101ae23a42fa8dc880af00d40168d77092e395a016c07b1c8e01f46a9802d1b5e01a46c980e700ae00d40048e430086180c30085ff00fe1f2c3e3881310de033c23e83d901120f4c06b81111cb6016c6e481eb0296037c7af8df6819f00d40168daf00ae01a46c980e700fa354c02186010c0601fc3e487e901ae37248e084d280f700d4004807b1c85022630085ff07f60f4a03ec0091c8600d43b5802307ad01ee1d296d51cad01a603481611b9101a606b8035806a015e018802f1b2605a46a9403580ae372472b807b1ca6159c01a8e4f0ba638f40348e4b0c0217fc3dc8d590b6e11f424e850d1c8e0fdc1ec887301b901ee03480571b9238f49bb8e0b006a393c0048e431cae01ec6a2807d1b260e5471585dd08c101f602b99f280f701a404480091c86351406780af1c7a0a2c786406980ae3724016811f1b5d015e01a8e4f02c2364c0188e4b005a36bc02180570bfe17f40b18d53018e1dcc3b780691c5500d601a8dc902ce394c0b084fd1b2500d672584030b8e00d46c98e57005a36bc01880dd031635dc03d80571152152a01ace4b005a36bc0c58d771cae05a46a9803500f70024721802d1b5e143428796ad1c8d00d62e3840300ae00bc06e88a92221002630085fd00fa002472783ff09fe0ee46c981150012393c27c8e5309fe364c0bc80d71b9100260048d93006a372428181671ca500d601a80d71c9501a672d8059843e5f3201ac6010bfa01f41fe83b9088e354c0048d930a0605c4729400980fa00d430085fd00b2396c20083b900d2372403d8e2b022a00b46d7804300ae17fc2fe80091c16087406481ec80f701a46e486010bfa01f402c8e5b08020ee421d83951c1603a41bd8e4a80d317f4300807d00b2396c20083b902ea354c226806880b3051c03e86010bfa106c03d83b908760494725826b1c161dd4715839500b23722092c5fd0c0201f403d80e90771045672580e9888e11146a981831ca501ee0a386030bfa016c1fe83f51c96391c1358e0b01ae372403d80df10223b5c4048de5038e094c2ea40d7805a36bc0c58d772e56395a03ec035005a36bc43488671026035c6e480e907e6016c1ff83fd08020fd47278e4b1cb6391c03e8d93022a035408fc18b1aed01f60168daf0086180c30080e70f8a062c03e82dd1aed04560168daf0c0617fc0a3845d1dba38acc618df681d3035c6e48857006a03760168daf0086015c0c58d771c7a4ddc70580c900ba086c107821d042a38ac6fb8e5b1bca06ac1908287286d035e06b8e4f09fe185206bc869102601ec42b8867006a00b46d7804300ae180c30081150172037406880d700ba382c6bb8d5301d2086c10a807f1bee38ac6f287c51cd6039c6c9411597f2395a03dc02d1b5e17fc1ff83fd08020fd47278e4b1cb6391c0a580df1b8a16e476b8df71c5608346f2406982f2394a016c211294a364c0168e430c8a13fc727402d805a382c0348dc900f604fc1ca8e2a80f7084499a4069842211ea016c21100d210440168e2b00f6372409e8d5704d6082c1148e5b1bca045472786a711c6202435594a51b25045609e82111a8a0454255811e80f7084403d81252916393a092c069042201ec88e8d93032a0494098c4fd1ca504962a1845f0506181203dc069005a38ac08a8e4f00f616fc2e18e5308be181208ac141094e09ac10582291cb604946f2402d845e00b203dc0690a1a01ec09984071cb609ac08a81308267015c2a5413184220fe4099407b80d2229c45d86a7091a396a034c07b00d204c428680f11b92))) (q (ReplayFast.packedGroup 6 0x4a4425780cb19ca01ec47e909903ba34f412683d90e8a0a74b1f88d281971a94151873b1dfa1afc96a892d119a4a44202893110c624ac41e881d2ef2634c29f8a4513aa0e6c378823f04760d241a380cb06321f643f38809012e072203dc6bf013a089496a892d119a4a44257892923ea4a1435282a30e763bf4326892f10064aec495889d2ef2030c02c8ce519622efc60e87872f2a056439682c5135234a432e8aa521de1384a6185631a66340c2bb841d0db628b410c8d1b0a9a1d1c2d2807b12363e241ee84da8433044428a81930792028c477409d8186016415186a50d7e02741588219041e583c3758efc84330a8c352809d0c9629e204ec05905461e94326821904c60aac04e812b86be603a04ec0c30f4a193410c87c30b7e08e418582a30d7e02745638acb1962056469482e30f5a24b4497893124e62214466880310c623f4cbd929104260304202848d2c660e74095818c813b08e4bb380fd01390866061805905461e9410c82ab177e0934713855321fe05642c08bb28433030c02c956d20860864107953b122e476c35f845f0e6e1e9a10cc0c30d7e387c69e8ead258d083e658956d177d030e02c82a30d4a1afc107823d1b760ac49ad8a032ace57841cd839711ea020c061813525221ca40179463012e290c857420f841e08640ac83ac8773066c25243ad8f8237d453f8d2084331f0453f8ca8841f1f0402c872928c629fc66e40598d7e083c10c8059044a5de4c658c1d06fa2f7202cc3ad00b10e8e54a892d068623346c78cc680b30c2c10787a507462efc3e185bf041e086460e838115962b1c02c82a30d4a1afc0ac8d290f5a2a54bb2892d069a0d2c0cc9273110a23346c49291080a123428797cc874708641c0820f15962b1c02c82a30d4a1afc0ac8e331a5229fc2238d3d1dfa194c3288d7323ca0ee40248a95033204d4210963284330dfc10c83a325aa24a48fa820f06fe0de44848cb084330b0c396820f0d7e0eb41bc8cb12eda34a420889091e56346a107c05905461a9435f820f05ae14fc21f86972c1e1abc202821925ba4b2472a8659026a2394424834e887f016410782d701fb1bb4375853f05461a9435f877b0f4e3bf44968931103a233447388632f4e1ffc9488083087e0e5c1cd80c7043203f229fc2a30d4a1afc3bd8d7913aa4b5439d8349125a24acb0c881d119a20f437686f1148a5e9c9488319018e286c75584e7a07a562a107c20f0e360272107c6a50d7e139c1a18593041e14fa2c9c7890d7e1e9412f871f1c5d14fe02c82a30d4a1afc6008a7d15024934390834d0696247c34b960f25922074cd297cc89cf1c7c96e44e58fb2402c12b4059875a08e411e86a50d7e01642a98cb10e3e4b24c69960f16665f541124059875a08ec11f82390cfa0a8c35286bf06f213945df8b83133a268472a86972c1e4b74964819703320162272c2a30d7e111c3d3892912624bcc431839709ca0e8c1a2953b1839139635f84470f4e24b446686a5054624c443183971dde0e6c0cc81971dfa4a44202881d148a24a497992bb11b60c2c71981590a7e18dc3ec87db108e0d3c9268d290ac6139427387c68a7f34f49268c1a888f1bac39d8737044a38cc04e8d3c875b0df41bf855f0f8229fc6548a032eda337422386b70b26366a12ec2a30b7208f435287a10d6e1ef43948781075a34ac11287490a7e341412e83df2486170c2e984af31b64bfc1278e1b0e31174e76686e72faa2f0212ec7bd0d4a0a8c11e8d2b0b72089429f8d05057234fc35e825d095e1b9476a88f684bb08f415c82a30d4a1e4c049825d102e485cae645c38b4e23d229fc6c1096e108c29f8e651d9a34fc47a8bc123a221fcc6e43ad854608f415c85d30b861af41d688512b99174e2e88e67176d174611e82a312261b0c1d688508b870b5c01b8e671a5d16e61a295d48a471acc29196fd2225163e0e1936d103a53a4059864d2086154a292c7712519148e32d86492d924a32127c2cd059e093c1f191d08a37601c28d85bb1b4609da28dc5a902ae0b3a287c5ff0d8a2b8200ec64f2536231c00e44d3855e3212255c7c13311129e5938b290d6e4bfa252c57b26564fd21f9c3f320b51286a4587491ae9111e2238c0a892b168407b8410891f1ce4024401994060064157448d8332065c120963288e7070c8f7981904ad1186c7195eb03f635b20e4c1c904ad117e3238552875b1a941d6445d926a0cf2226c7bd1821111e2af8ca12eb2485c42c87c11cd2348213cd40b2195092613c89b10d0a09240154445a7264cb4b13441b8e4e509217ec2fd0d990f36487841281ef1c5c16680f7079910567c98415234a140c7e8441589fa1052209c4132a41105627c8fca882716442d095f323f611ecb5a8a99266910463aa8d4888031b0494843ffa26a1ee489843fd809a154a1fdc74d2f0207a21fbc6d925150fd64c8900887e73cdc0c5900287b31d1432443d78a3624321eac16722650b9e39682e70e310f1ebe196fc802705ac009404f809e4152075c0eb05d50ee652e892d258d0dee36d8bc4844b0ee41bd8c6f0f7e1ed43dc87bd18c631b440c819b044a51b4629422586f631bcb79960b1896316c04a82252aa62e246189859179d0ee61dc8c6306f61efc63743b986f631bc1dc87bd18d90ee61bd8c6f0e860ee41e38c4b07aa316c1bd8c6f0e86) (q (ReplayFast.packedGroup 6 0x1bfc4968725095e12ec9b695fd094d04ae0f88d88822b056459b82a30f8232bc2cb8e750d7a32cc94898fb0d66592425789b909a503f62cb871723a210cc166827707620ecc15a91fb02b21decc9a892b125247d407e940d1656226c59940fdb26a24a48fa892d119a4db40ac91ef281a2ccc36285970e2e653416184330aea0b34386870723f61f041518d8901862a5432686b30a365eac1a187772b223bfa059c72d0f821e8c35b84d0813b16b41fd407b8e6e08a2033c2a30d4a1afc11e8dbb0562280cab395e1242a5df40418657072e06741cd401394fe004c02c806700f6045402c86290f821e843cf8cdf1b36681203dc0590026019c03d87c10f421e7c0a080fd0e6a027411c86a50d7e1dec40e88cd312e0a748419291083a1b4c04984af313901ee02c806701fa01ec05940fd8d7e1e9c3e8892d008a207455880fc80f71ce402c8749013a01ec67886d32936050208ac7a5049a1f0c04e862913a22b5c6838ce901fa4ecc381979b032a5d9207ec09d05461a9435f87a71dfa433c7be892d0cae195409a881d119a420c84492908167004c02c86290d7e02cc6389779319630841bc8b328167027435f874501fa02cc369949b125a489c3309292816702742fe82a30d4a1afc3bd8c4f2ef24b5439d98cb13aa2fec496892b1dfa1f44648830d13ea207426e860f016503f615186a50182313cbbc873b13aa2fec77e83430e5a1bea033c0590bfa0a8c35f877b00ce0502060d2c508ea53aa03dc7a50f8602742f681c880cf08e440e8a1b2105004e02c809d047218a42fe86a50d7e01ec3e0872903e23624948864d0182004c07e81151406019ca75911516665de496a8c15125a0b1457085a91a45019e50186a50d7e3124033977925aa2fd449682c515c216a4679411581fa1f0402c81f10182004c6c4864d0e52027408a94eb28c632fa08ac0fd0f821ca402c862928c6337a07ec2630f4a01640f880c100261d1c6c486bf0e5218a415198fb326a24b4494881d23ea5ddc4849463022a2ccc07e8bea822b24b440e977704c61e943a38d890c9a1afc94894eb025649b407ec393078500f662094eb186d004e3e08729002603f408a803d1261045635f92271fca4a4a01ecd890c9a098c3d2809d10421f54990977711fa077448490632a6e322c5fa868f061d004e3d287c10e5218a42fe82a30d4a1afc3088bcb125a24a449891e7103a47d4431817d2eee24240dc8b3301fa3054162803d06020d0c3b9839d032a004a07ec2a30d7e63ec09c40c180b207c46c486550cae1afc94882390c520a8c3bd830b01fa1144c9a892d125624a44988115103a49ccc4b889d23ea218cbbb88fd32f6608406089091666346426e817d037206eca6b81eb1806203c39c87d70f9905f639482350273518c15741158d7e4a442578d890c9a1f043948781013a08e4314892d1252207493991f52eee65ec051890916660b2c5f18139022a4d7460a8aa5181904e667e8aa519e903f63a4805903e236243268729013a1a9407e94eb326a24b4494812b103a49cc14e92bb1a322f8cbbb88fd0d0213740ee83c107b215dc2ae852d1c722fca07ec74903e2016407e993502571afc94887c1013a1a944968929103a0a748fa97770da624245a7970717ad03f63a481f11b12193439487810d4a3464c9a892d24e60a7447e868103ba0f041ec856b05f2542a03dc059013a18a435286bf01fa01ec095982311ea476c4119227252623f46388c4f0e7207749628c568257016404e80fd00f6098c3d287c30c520a8c35284af02563bf439d873918e2313c1198c568257016404e80fd00f6098c3d2824d0f860aac11c82a30d7e1dec32b8655072644343d6892d24e6625c47e997b304210f406091db0b7e1304446884304c60aac151881710b25ddc5589633032e0e74825813902fa11ec2fb8ffc81fb098c3d282ab054604aa04ec6a5013a07c4c11409d8ef6050411c927324de11fccbd407b80f6098c3a487a50f860aac02c82a30d7e32443c382cb0392027467887390f4e24b440e80fd2eee1dcc2aa8bfb06520cf20e4c7a50f86153407e8141925a64d207ec81d119a5ddc6c497e317f501ee13187a5049a1f0c15580590c520a8c03d854d23f616942f68d2d1bea47f44b58ce880f7098c15580590c520a8c35286bf013a01ec3268a7927023bf447c86eb0e7221ac5f28c0480f71d4c03d409d83ba49443e894d71e363cc203dcb3327661e1c3d3892d103a5ddc610872d1c724d740a084a080b31a9402c80c300f6280c04e80fd1962083c11c81c91b1265143268d03047634f48f2842102b234a211dd06329d607743748d1a8393030c02c809d00f6280c07e8cb1041e08e435286bf0ef623dc47a91db25261bcc0ac88eb084234a207ec09d061601ec4e082a30d4a1afc2f887a72c3224b4494893101fa207446692f310c608ec94894dd072e0e6c2248eef026a0d3c3368256813b01ec15186a50d7e0894bbc92d50e7624b449589291dfa2074466883d25e64a4420284bd013a634c29f94dd148a2754378823b08920d241a3831909c9027603d822525aa24b446699450d4a0a8c39d8efd0c9a24a495d9273018610ec35c8a031962340c04e8bbf048e2da44798d28813b23f484c81dd20c634f203dc0c305461a9435f87a5013a089496a873b125a3bf493988cd0c9a) (ReplayFast.packedGroup 6 0x5442db80bf08b205c40b694f3035a316407984f32a160ebc08883a91b1a3fdc75b40bf8d021acc3ce91ed074e053476240bba0ca44c41ca90f4816b0ff463e405980b2157a059d07f190d026e3a28522807f449c7d6912a80331ef404d842d0d6e10ec2cb8159016600643e083c102ca05bc0b5893308e212bc92a80bb007e066c18380b5017e29fc0cd8e231652252c9708485125e24c43e9880310c6173c0c6839b025a0a942a384fd24b23a9205fc19b0d7e1eb4494892f126247d43e9880310c6173c0c6839b073204b410d8a7f16023fa4a4685470a8a0b0205ac019007e056405980bf007e066c04d87c100321adc2cb83c102de11c4257842d08f205ac0b2872902b202cc05a8b53166e1b0494b940d214a3a8c57e885110a62c941a188cd0fa61d242e785430eee193401686e11f02146c82b40b5807e026c00c86b70b2e0f040b78471095e056405a8c930d824a4408ac4671cd102d601f82b91b5900fe04d87c100321adc2cb83c102de11c42578159016602d460c8caf16de3404360803e816b026c3e086b70b2e0f040b78471095e056405980b501fb2f6c6cd8b0a81cf1614a39409b82b202cc3e087bd0136039c5ed8be91616280c60c40e7813600640ac81150f7a1f0405a8caf19c62dbc6809759323e651205ac15900321f0435f80b5252223d48ed935b25c2322a05ac6bf02b21f044ab8b2e813700640ac8597022a1ef43e084d1033602d404d838f20ea461c7f994352212161408540b58f7a05640598019016a02fe5888be1026a2ff205ac0b3022a1afc2429935125a233494885851605026e0cd80190166056408a87bd0e521f04268878101360e4415590751fe612ac05a8f47231216ec27485a9289242fc05f913b05be3efc0bb915c817f42fc88480bf02921dcc18f8771063a0ab48c290172316436c5e88269100d026e0cd80190b2e04543e084d1013641d47f9943502ca4bd4b2083c0813700640598597022a1ef43a4819b0e521f04268878103d6026c3599649324a039c2748a1f0e06112c19a93ad074a14f2073c5bb212d01e63a4807900ea19941aa8777198e155a04dc0b30e921ca43c080e703b2076cb108ddd241601d404d80fd1ae9039e05981150f7a00642cb81eb03361f0426880e70ee21dbc7c1816b1b0107ae3e0801909a2165c7f984ab03d607c40ed866729aa474418885bb07ca09da0f8c59702ca59220f5c4ab0f823fcc0738eff03b5039e394859700321f043c094d5062216ec27485a90636606c66380e71f65075e44383fc839346fc3dc9186822b1ef43e08019016649dc0ac8b4f232e358c27b9758816702cc0ac859706fe26d422c86870aea13a43de811503830e3c8b140b38f8200643de85bb09d21e0407e87470882165c1bf970701660b1415a836b22b906ee2b48436826b1b0425b929111ee47d448440fd8e5216a2049d807049100662cb801880f7137c391820c80331ef400c815901fa01ec58087c117b629fc5f0407b803205648fd87c10f121e04b838459136a0dfc26986810d121a7408a838f01e6024c09a8caf192a32a461782a300261ce4088807b0aa6012480e8ff516660edcbe084af12b20f7c0c881d7202904d60ac970709a626d42c2812b193a32cc8e9819b3315024e59b8b2b1b162cba00cd1fb00321ef40498459136a045409a419d9d5e457209ac7c1026a2c7473e8b6e826b5c1c0cd813516ba04ac59d4135826a05f66c582ae812700643de80fd0f822c2c58891fb160e1ce4949892f0fa6066c2a28f410b9e2c0c25789bc80331ef40ac91fb01fa1f041518019012626d41bf8115071e03cc0be8c692bea345a0bec7c1033643d4994906481270a8c11e87c1180e3064734819b10be218440e87d32f4e024c2a285cf095e11c43644139a3ea0d9208ac37f1da503f63de859701fa045471182b905ae1f0409c8b6f2b9a08f4bbe88511a6a592401b83cb02831af469c413981fa045471182b9033636b4394859723f62d7436d82b90efe05643c08135178a2da46d18237062215bc1b390a5109e2c9444d874916f2093c38c41358a8a1f0435986b70abe39bc5a385cf1126474a095c58515f1045607e82b90b2e47ec0ac87c10f7a045400c812b138e182457b412b9c8a421a08ac7c105565ecc1c890f5022a5754bac823d0686214440e87ff037205ac855411596de2bf40cd8daa81fb056407e8115026a05642cb91fb01fa045435281590aa60a84155812b0f7a603a095c1590aa60a843e082ab0f7a32bc1c8819b20965b840bd84af097611c426941158aa61b0c15082ab05ae1e243d28391022a004c87a8ec31dc624b4cc841158f82220459740fd81fa05640958115026b1ef459b412b8f821ef465741158db6165c8fd81c1119a4db40ac82d70f021ca43de8c9d022a2ccc3a28b3103ee076c65981c30b1e28d461a838f02223faa07ec6db0b2e47ec0ac843308fa1f043c086bf01fa5de453f8c95185e4a9c095892d16664db473a80c30d6659246ec83ca81fb1b6c2cb91fb02b20b5c219847d0f821e045958b2f0e526304496892b119a20f4a838b1302561d2459980fd0c9a193c2af82a70f3e4a3434d8da31f6a3e6cac8877681fb1d24394859723f605643c08e292a6a0abc1e486b701fa368c38c80f9062104ae16b87c1208619340958b2b165e2cc4c60855f20ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1f046938cdb09761ac42c28c610e522edcc1188f711ea21dc41190991a5e06b40608d2b2e0633e201bc009003600643e087bd308e00dc6938cdb176e1ac425d819b2dc100de00c87c1006e29fc66940378ef6611c3e082ab003246d41be87490f1200dc6868bb10d7e08e4009814112de026c0b88d231db617fc54e92c6806f611c1558019236a0df42c2815c80131ef401b817d03d61f0404081f106fa611c5dd82390d8600240f941f18afe0df4c2382ab2f66057687f819b02b900de04097bf010207c43de8df509c200dc1dc41f181021ef43e097bf1bea32ba0d6c6b31bf1061689287a121f505f60be80810976156a0bec0810d621f042bf842109c21df400d872902fa1ef40c28747035a1c9c0f5807918d21acc29182b71a7217fc35e95150e7e1f84a448879037253bc12841eb9bea02020d6c7c1179a306439d9408830b1f0468b8c512ef22ffa0bec08100361ef46fa87c106fe1ac4210877d1a2e31a40be8caf047a4a14004885111ce1b7436086bd1a6a34047c28d3882fb1f043a3857f11e622c443d81411a6a24e436e83b704a10506359833e81031f04040814102fa2fa463e837f030a30f4942932112624b540d64185847a1f04a6b81b90f7a1ffc67188170d7e1ea20bec7bd02fa15e4394801b0f8202f46e38ded0fa624b449888cd10c6042c6c4995b2a5619342a1889e82fb05040288c8482830df400d87c1017a1d1c3948081028215e43de810b0d4a2a945f882c513ea05540f7819b29864fc445888b50a864db4431839d06861ddc180864d0372073c5b88ce68283006c3e080bd01022fa40d687c109c264d44968929119a4aec6c490ef0aba193465f857729d626d4774408180361f0405e8781028202043948a3d14720df408587bd19c61afcbbc8c3d308e0b2c1558ba122025d9454a85290a3e065c0cc834b21fa0c8c45240818282006c3e080bd05ae1ef43a3872709c21df40cd8a7f0102042c291896f19d605746228345271e545442e415d86fa611c1558167209105060a08e6702ba050439387c109c21df466f817d19ba06140dc928d0c9a0ac40d6c7bd19c5061608587c1316e17fc11e82b904b2206c3de89070e6e338a0bec7c102ba05043068ee9316105760a082d70f82399c04d977d19b905063e08c7d0f7a29fc64240e79cde4b92032c81d10f60b5c25d8fa9089e19dc35d86bd07662cc45bc85e7304d00de25d8c84803700dc2a2801b3082006403280e72e0e1134096c0191cfe1ef45b38d2b2efa329a07ecd2f09760a8cca28e6d304633e4326976f2d9d039e03280190f7a2d9c66d8d2b0976474ca1d88970cea2334948406580ca03f408f87bd05721dfc00c8b6719b608f47aa80f301ce2edc630966d113634ba08fc35f0e5e183400c94630f7a09745b340fd803203f4b83844c81fb143403280190f021ef45b38cdb18220a8c11e837f01e63184a7994d71b62040c0dc8e050ffe4ffc410864d120239b2079c23d05460da4425885103722334946864d1cd9039e151881b11f21ffcc908e6c80cb02fc00c806512de15142bb87bd01ce611c630819b0e82459a073c0190f7a336c25d8b670d6225bc2bb8bb730464f8c47f40658032019205fc0190b3a25bc032c7bd194d006e01b8019003603f407980bf01ce16744b7806481cf151439c850d01ce0aba05fc50d023e02fc1d984e30e7215e439394571122660a08fc50d023e0abcc6084d727ed047e3978e7f28c62c0435f98c10af224b4184943281fb006c01b87390a8a2e744da4053a4064a4a00dc0370036143473f817c8037006c01b873901e64a4c286892b112a03f4b8382af23a6014a07eca7f160103ce00d80372eda1ce4949892923ea143400c8d8b055e2424b838b088037006c01b40538186157a00dc7390f4a143400c87c10f02151426f87271c8a362c15786b70b3a03cc2bc811f1466006ca2b8195095e2244cc1951f07660b6c910846f25fe234c2d980530ee64552079c0191cfe019653f8b2c806f01943de803700f214340798141055e1adc07e40f38a1a00643e0878901e625540718b5f0026280c0c28bb1308e327a079c7c11cfe39146548b2f01e65ef4c608b330b1e24b203cc0190f82349c0088d34806f1ef403287c10e52143435980bf01fa06b4a318e7f300e01e45b78caf025a174401b8bba80f31f0428680190f02391459780f331820a8c35286bf0e9201e449688cd02ba51240e98e790e3103f628687c118320504157859d1cfe03f20d6c7c10e4e1acc394850d00322554c5d809b1c0a04b40d68d27195e34e451385ff060631a20d6c0190f82038c0c28d19193d061600c87c101c641320a0c0190f8230240718c18825b1c9c28687c1003263243bf82b91c8a2dbc69c823d0bfe1cf447686a5014903ce3e08caf165e2f6cbbc8c2e817f0064316875727fd01963de80bf0a1a1f045b780191a4e5c1c4aa80652f7e32ba052c7c116de0a8c40e88cd0ffe0504c9b40658f822dbc151970712aa0064693857f316e0b1447988b1119a651468080f31a6a1acc09681cf02824ffcb7e80651a721b4cc174065814a2eec516815100c90506326865b02821b8a096c9b50a4a0612079c8f3116221ec1db83c532b902fe3e0850d2e0e2554071801916be280c64f82a30e7262dc02484af096633cc3e0850d2e0e25541bf80190f02) (q (ReplayFast.packedGroup 6 0x136cb8b826e81870e3c06140e98eb61e143b382f902b203a42b585671b2a5b6c18d831f239e61ec2b3815702ce02dc6ef40e98eb61e143b382f92b2e1e1411580e90ade03f2074c7670ee61e143ad8771062206bc6ca8d490ae636d4115812b03123c3c6ef973501d104ae3df822b1eda50d483e411f9e6a2ea208ad5691bbd03f6a248d9481e700242d791f90f8503ae8ae916522be3bac85c90d71eba069a073d16122ba17048af40c39bfa4582060c405080e3ac205fcd810ace2e6a05ec2cd2c0502ce0c480f901d50296667985681370b2c1c1833a810b1374a63408180122c8c38f80811632021439c95f0810b026c042408180122c8c040809b163a104c2c08b1a8103002404d8b1d16460294592808101662c5c2628b15017a104c2318b1a817b02f40528b2531822c62059c009017a2c8c0528b2501362c749a693d91636104c58c40818166020205ec92925e602fa059c0091646029459286a101362c7405e8b1908262c6c95f8b1701662c8439b94bd017f0024a6e8b22817b0024591846b014a630459240b392c24b141f385a50c0d029604d87bf1639026e00480a501362c8c05e80bf0d4202cc8fd8b1b01025af41f48b12817f0024052809b164616242be8b1531322c6a05ec009164602f42ca8c73163502f600485770b7e2c8c58a859f312224843e980bd241e2c5a05ec009014a026c2d684e90e9a2c8c0ac8b1311a22bfc39681e907c23202052c00916462c9405f8b1901822c6c05e80a50b2a2c54356871f0f163cf4590800f162d029659280c1163602fc58c91fb162e4b8449492f3014903060048b251646030448b8dc081830024591857d255502fe0048b25105a2c8a04dcb1901362c6c052854500122c8c2be943c8137026c58c40bd8012161c59140b3962e029449087d3001212dc591858725c9029600495511645026e0ea80091646161c53895510a8a2c5c49085af0fa64714904859509762c52040caeb01362c4c04081591635026e0048b230d4236a44928085963a1efc592408180122c8c3618081163a1efcc9c8b24810300246398b2280f307e474b4067832a5e043d2815902ca458c1c78391059a1d24bb581f907e20cf46f7834316760e6442c91db25c202ca032c4fd1e15014602886cb0a9a16842c88333004a104c24a978109d266a43aa85370a76042408b806700ca4f12033c5fb032a3c243d640518f0a13a420995f3079a05649ea85a10b2203dccd4841d092a1c6c0288333004a5e043aa8e012a421a8408b878d2592245c90b8067281a5e345fb4067966601963b1843880a300243aa8c9117f6330ca06885126424db44988e011a0655ac38892c7076e184c5d597d51a0d012600495ae806f42e487a82531dd5006e27587050a725cb4ca5401980121f0a008c579096e2a9a004c7bd006e002400d80110f822d5c00c8b550af201241be987716550126394801900121f0401b801b16ae2d54008946300920aba01bc7290022002400c87c10f0200dc5af819b00a21adc2ce97071cfe518c5848b2d0bb2256cc9a8af510b223d4494839923ea0d0c9f98cc7046e19c432686ff321612bc5a5879325fe1b6c22d405180321f045af812b1679012631988d90abd00de00887c100120124b838df5006d012600884e100121f046fa80491cfe5db45978b01128e15e40cd8dc71d8e64d4242893b030e5d944598b13125a24c425f8b290aa6158446d886325c610941cd8b33054a1b7c22a891080931f0401bcaa5167d004600480190f822dbc5b384e100222c4401b8b471cde0ee201bc01916ce1f045b785791cfe20e459b401180322d9c3e08b6f0af21384b838b4727c24b9c45e80e680131ca4004801b0f821ef42ce97071cfe518c0088037009201e465786a5047a49d4052885080935db464a86bf05460e8cc9a40378d6e00643e08d271b36327a008d7070f7a00640088a7f182200dc09640118f7a29fcb8380110af239fc0288c9d0e52518c3818747033639fcb83859d0d4a0a8c0288d47192632cc7718b330d7a42ec257879302f63ae48294037823e02fa004c2a3001200dc03280670b0a006402487bd15f2329a024c009006e019400d804900ce1ef450184bb0b0a1a9400c8d11010a1d1c69580f318c20454c7d86bd01f9019e00c8c7b0f7a08f466d86bf05624d6c033864d102e33542f3928c8093002401b8065003202040248c7b026a32f2040c0190d7e1b0404040498b0a1f0426880191cba01241558184809300640248c89140602063de8cf88093161400c8e5d0d4a020411e804d194e399447b88f5009221dc8ed87372e06268c599966d1941020620f858500321a943de8e6511ee23d48ed8081194e1dec3d386f311d50206501809a80cb00643e08cd3193e280c3de8d26806f1ef40048037003600643e08065010202f461d874702161a94bbc873b25aa2f9c77e892d078605044d4864d119a05541c98cd508c257e466b40818036002401b806500321f0435880811a1a31643a382a32ef21cec96a8c091dfa24b41e181411352193446681550726030c23095f91a45020600d8009006e04ac032c0190f821e046888d2719b61d1c2c286b109760a8c04082470136021436d8d2b0d66050434d8c11083a019442f984c810b007469794eb0c9a0c4c33a8084813700643e08d270336351c67c40818032) (ReplayFast.packedGroup 6 0xd6c1a987850ece1dcc3b881730ad605646898d9505ee552415a80b30382377cbd0910130a2098c36c80b5325635741b1869d02924c84be889231bde1e5416041c180ca05cc2b580350eb61e140ab80f30ee61d9c0dd81c084031d8478c41c1802e0d6c1a98d131736377c70980d504fd02ce01a8353038101963b980a1006a00643c2835b06a61d9c3ad80f31a2628143b880650f7216bc0599569051901960ac878506b60d4c6898a0506b25e0418880212b46005c032987b0dae0e2c1228b69051e0bc417a81cf0402052422d8f0e851f0914c3d84330f0a5f640db828f050e4f3c20586f884030bc4c70406586b60d6418895a30042080403280b70db264ac01080b7048a02c403980250ae6372c19784cf1ef25f6c0a440658e1237846ef82f300c90806ab4816f1bbd043e3c2810f002d028610087730ece1d6c01a80f306a60a0c3df835906b61dc41e685e10656028414185e12f021efc3c2831102b200841c780171ee6030a050c78505e626cc17a82eb1ee60c440ac862b00420e3c0508f8a879b00d41a9877301e609bc2d1875b079a0a0c3b380b32ad21efc0ac838f0f0a36dc146c16f338508063b9875b006a03cc14183cd06b25ed4465826f01671e140ac80b30ade0b9a079c75b006a03cc2b9843681e71e1401a835b0ece1d6c3b9877101e600a40108025002e080414684671d9e06947b68073065e0efc1f281cf0c550f96014835b034a01cc01080251d9e3db419783bf264e118c17a83e4865f11bc1978e1a88cf03cc100828d0ee617940b08f6287cb127c061428d81e600d41ad83592b460d4c0ac838f07161efc1229327127e4ad40d58a1684031d6c01a80290f0a00842b5801681e7059c3c2803507ca119c188835b034a01cc7b6893f264e3b3c1a987671a261e146c8875b006a0b9c17b835906a61dcc3b8801901e646cc3dc87b5006e11ac14682012a6e3d2c1f7846d1f7a46647cc446d89fa457a235d59b232e4572233c56f0621118e06181771f150f962f28310807f00fc7b883c3253e16248df424d8b0e0f92004c0090499097e004825e819f002406744618012668a22fc0091d1511660048de688ab00246ed445180121c52226c0091e7111260049892888f0024743408f8012023a220c009216d08160048204887f002499e443d801249f2204c009255d0fee00492b287e30024aa543e5801263da1efc00931d90f66004956a879700245c543c5801212621e1c00927a10f0600493b6877300244eb43ad801234ca1d3c00915410e8e00489fc873b00245264381801231c21bfc00918650df60048c5e86d7002462b436980122ed21b3c00917850d960048b8486bf00245d7434f80122a221a4c00919210cfe0048cf0866b00245fd432980123492191c00915710c7e0048c9a863b00245ef431b8012288218cc00914390c4e0048ca4861f0024687430d8012319a184c009182d0c1e0048d368607002469d43018012313a16fc00918e90b360048cac8583002468a42af80123382156c00919fd0a9e0048bb8853b00245d542698012347212ec00919d90966004897684af00244b94253801233da128c0090701093e0048c04847f0024607423b80122c3a11cc009184108de004859e846b0024661423380122e8a114c00919b1086e0048c42841f00245f741f78012320a0f9c00919d107c60048a4883d700245a241ad80122bea0d3c00916c9061e0048b5a830b00245a8417d80122db20bdc009166905760048b768293002435c414180122efa096c0091a0504ae0048ce481fb002460e40eb8012346a074c009196100d60ac8009070200d2062c0c526bd036e166987f0ada0c42061c0c301b645fc27e8fba81b713fc27c8fc2818711b48c6409f94d25ba40db406785a600aa030cb9b1ed237ba01ac7670ee200d403087bf00ce027cbc080c302924c9c767923100e61d7c3158b588187019c04f97810ece1d6c3c282c900c21efc01a87730ee21e5c787875f342e10248e795cf00121dcc1a18db51bde2eb468a974717fd027e3b380610f0a14cc2d785ad0f72019c3ad82c90f7e00d43b987710ade365404f814902c64bd49939231266601cc482830b063a5fac1f78fd51e22457477c80ea813f0624ab499c280cf159c3b3875b00ce1dcc3c282c916c101ae3c284ef2425019e2ca803502b21e143ad87670ee2019cd0b875f004e09d2033c061239e01843df81670ee61654b7e95cf0f0a36d46ef91050ada3264a054061801209343e1803502b21e143b3806700e6685c24a8db500d6027c2b785a327f6018204fc0730666535471f406b8bca0ccca6a839122c5019e00487c3006a05643b3877100ce17941ea8163034601ac3af81e10c560e3c7c5406780120514126818900121f0c0ac87850ee6019c6ca856f04de036c0f081c080cf00243b9815902d209343c280350f861c5c9ea8f0f2ad21d9c38b87730ee21d6c17c86f50ebe009c030c31b338500d61159449001203a4126875b0f0a1d9c17c81590ee61dc46ca8d490ade565c70180c300c200d4787406180121dcc11580e90f8609343c28d950ade1d6c3b382f92b2e05646a484ef1b6a030c1ab806100e609dc2b9815b01fa17e47b59621013e019a07ec0090ee608ac07487c3049a1e146ca856f0eb61d9c17c959702b2030c1ab826f03120cac72f406180c2))) (q (ReplayFast.packedGroup 6 0x3abc073803f8b7e3abc01280212f0200d48e782ab0e9e1edcb0a80bd036200fcbc1843303ce12a2179c1d50f2d0bbe01a91cf04a21d3c2ca831105de1edc179858720d50bce0ab98a709e21654bc0842d04a216fcb0a90a702c206c49e484cf03063c3a177d06524a63d92154c28d02b20374128819b0b7e16bc3dc9065214e457c999915d01ce165478b40dd817227bc154856509e20a34161872d03361e0caa8858728da248ccda886301ba0e6c422908685530a340cd8159055251b459542a98172473c146819b28da36a457940b982b20a3404080b90552066c179871305dd0bce146819b055202e4179809d02e641b2179c0b9051a066c154815904a241b2154c0b902b20a342df82a907160bcc274874d3152055c97a815308f60f5401595490a821034d0d85eb07d50bce0ca808102b20a34a3682ef9d422caa154c081051a16fc7f980b90552547496d8743325661ec99994350db22d2425b908722110aa60b398ae817302040ac828d0b5a02e412887b91c92066ca8e900d02222cac6608b0681731ee405c8195051a51b40ca85af0b5a0a342df8b490fde2cec2ca9333096e161c8c340b98f721ec439685ad0f0628d42d785ad01020a340cd8fdd02222d243f78b3b006a165405c42739246218c139428d82b21efc1468af7165e0aa436b85af06c10aa61468b2f169a2bdc1219851292e28c4412428d8f7e0a3427485ad311e3a7cc538081165e2cfc15d86ad1d250a365ab828d010205645488b2e851b2d5c8e785af006a00ec5a68b2f0d420a3458582938e425112146c6c1071227bc7068845219a13745b5810903ba0aa210bc7bf16be085c58487213392248c43189210fa6066c146993b15ea473c5af819b009254449728b55096e16c45a542178f7e2d7c0cd828d13de085c57a8845239e14aca368b54851b0a340408b09068a1c84ce4892310c61efc9c78b5e851b02041468b2d05761efc024871f287d0a36c2c8af5042f1efc5af819b32761a84024993310b5084e20485830b123022093c1271f1107e62be85aa8167084c059410d832e04340c641f589b21d1c2a685a504de50b426d41d78e5a0bbc3bb41bf8b2a0272020c7b90d12010438b94ac80831a243da87b90bae1d0c4fa81bf087e11a40b98155007653d4125804103ae2414b5790f283af53d438381730496075c8e584570eee4b04b88829683af05cc12594f5251600e4b57971100de115cc0d41bf8e8627d415585d70d3a1a243dc8567087e06fc234816702e605540a881d704960ddc02090d301762414a0f90d0837f61441e1978f236906f626f8739083501ee2fe807a82f34aec97983bc81731a8425b85872aa2247c49088cd0fa639942e68299032a1fca020c71705a62b6c015403b8f060e1416581d70db2473c123950330b200ec19c815502a205640fc96c90056010441b87711b2a1d9c0f783af075218ac5cf814908de686427a82928083075c01d87bf2ada61641c282cb2d9207d40ac816502d6091c19c9503239e1e0cb66828f00825a9402fc7f300ab01247a784fd1f4a1e62020c1d72ada05ac0b287830f7e091c8e7828f2d9a2c7c0aa8151007607e4015838505960ce4c2c96c91d4e07d40ac8e332a061b649df82b323965ed405c8a83023a1fec39587630a1a03040208f57042e46345f688a48083030458f8ea7078a01241f880410876017c02a40c19df203040bc91bc80bf3e3c02f86531d31017e27e90c1037e06f46094041808e01047a240558fb201743f38873115201542a58f490c7a3bdc77d84810741015602f863d00a907debf4818883af0a340fb81d7070a0aac3c182f305ee5b3415597ce85ef49ac000975485e7059c0b980bb051f1d9c299428d87861efcc288159236a15f414688b312425372146ce25078507de1c282ab0f7e14040ac910f30a20f0c8da857d2321075e1c282ab0f7e1d0c0eb88990a025afc0ac816502aa02dc0fb41d7870a0b2c3a188370f7e075cb7985ad28160aac3b3825b02ca05cc0fbd0d130a20f0c8da857d0149075e41b87bf0f060b2c6ca8771006a0e143a185b5059605540a881fd262e0d020e0c7210e3a2f72068c719289218aa065c8cd103a0a8c33e86750846109cbd3929111164ac205ac1f70e3e02d464280cb16761ce435f80d0819702d464281f70196309c0e0858118f6243c54f8bd4838307dc38f80b5190a282c3c740cb816a32140fb80cb0be631fa065c1f7164e183405a80cb19090346c348b26816b1efc63e80b51676323c0fb40b5816a034463d40b583ee1a8405a99a918fa46ccad889210fa616b4274816d30fe15dc3a681c129e61cb40f48c8107c22d3c97241c183ee2f54926892310c6034463d87bf18fa066c139993b184e154cc47946d167503463df8c7d03ee1a840688bd5249a248c4e6886318ee066c139993b2832309c2a98b3b0b62473a068c1f718fa15f42ac86a1046e55444e68917124231dc97387d30dae066c97293732832478c2578543167610742d88c99095225d4b7e80d1338a35a20ddc0350eed02d6219842d0f7e02d4219842d0f7e2d3c0e081bb03ae07da0e0c34918ee0ff42c4871f14a506ee35087bf086610b45a780b50336161c48c40b5991602d44438c7c81e7636c1dd40b38082401a050d947338500d6032856700ca165401a875b037615dc05080f306b2) (q (ReplayFast.packedGroup 6 0x61f43df91cb2de601040b993fd078a029401d933480bf02440b88147029a61f436c814b2de61efc02090ed033a00ec1bc816b00bd0676c3e87bf046d05c6b7987bf012213440158b73006e44220a5c16500810246020816502e21d0c0a5803b2de601041bc80910f7e43b4015878706e205ac0b78155033a017c01b84412219017e3df814700724fecb64890500bd067614c82ab239649549fe97af282a4cd423781dd0446615c04b82b3009214f403986a509ba07bc70d93c903f61ad432683f10d361af420e86e311f223dc94492bb0c6a158c375873f2a5e0df20b8c1730081052e36c82ab006e1ed488740df84f614bcb9240cf833a419203fcdff075901b65c0836516fe07e45be40638afa012a020c15900fe55b4bca804100c6161c07387bf0b023164a158c0880c7010403f956d2f2a1efc036806302fa0c34151834521ea505c1ff4063808201fca0782d30e0e5e5436c824b0f7e066c02483c50546018c0ec90651fe60584a1a8147127e3e5a036c7bf047e15e4184404180fe1efc8b0940f1d3e1b64020816702da05c403680ce80ff0aac03ed0f5006f0f0c15180e680575614150802b0f720db4880402b80fa00ec3df8743005600dc88790d10f6a1c3c4a192d7294a4cd4a0e853100ea02ec0ac82630f0e05bc0b9836f1c02537c0ed820700aa080a01bc1590f7e00ac131969d0076502c3a196bf00fa0544a0f806f020e5bcc0ea807109361b5c3c3803702e6241488683c51b86015201bc02b04c65a74002402b84c658a40ac807d00761efc0aa815102ca059c0b1824b005601fc06f803707565f0c1e2910c806f092c131974d0412080c1e2842b0092076401b40df8f7e00ec0b2816702c605440aa824b005601fc03e82630e86037c0a58fc9074a10acba681d91dda080c01b80488297037c0d286810d0e1eec0a583b0834b1a54886840b15b60f1203fc24b04c61c5c0f1977f07520ddc1048689040611e41e2407d80761efc13187430e5a27d4162837902b222ac0d294cb04b6092c3dd815125ae1a242da8e052a1601f4b1481c52b86152203ed0d1283e5a74b95807300fe01f488641a586f222ac0ac874313ea1cb401d87bf04c61e1c3dc81c51a26069486582792d3a507cc45837500e601f4897823708be05b434d82fb1f4611a43b9911b09fe44aa0d2c1c5034a3b3cae1807302aa05440b38161225e09cc17d407d8aee0f1403e846e84e71dc419783c4843b12dc2434129848a04a2109c38904e5015e1098056842b1e1417c41cb80e2072a0e2c37905b9051e1c383f681c30384b9c414594223a7a09bcd9914b104be92f843882530084c5040f38d6a073c079411b9c3e039a080c72b0cb618bcbe88681305d03c62d8814681cb1514c2040db8da65cf2064c2c30e9236c41a984dd20760cf2062c54d05064c2204bd63f2066499203fc17130aa08da02bc20f047e15ec184403181e2046a016c4bb096e08d2005c71701b5001e01a8443328d001605d80050ee6457a002c0bb000a419487a802d000e3bac3b89165054608740178407026e002c06285c700fe45748b1972b1e7d00b6022804321ae3944806400b81ce05f2003c5db017600140a28188800b43d483280bb0016403401881290086032400380570009001e775803721720854003400b8176015c01680370062039c005402d8176419402b872d05d200b4018800480af08743b8916480631dc43b99165080e457a002c2f51f5e04bc77580c9000e0a6c002402d9c82011c022915b21ae14d419381ab2c72190c6db400ba0ca032416b80bb038a0a6c01b82f51f5e00c48068005008a015c86b400581920b5c17a8faf006240340978eeb005e1cb46f18e190fba203c3fa87e902020394002800b012e10ec3b9915f0b8a00b4b7e916522b6568486b9251064e06acb1c91490c464b0a0e2ceeb019209640cb8007805e0b5c06287db1b9e001c4068faf038a0bd485c42f38d3263520a3c5bf129a0f9c9628fb9028e13b429c901f08be10a4a3e893c85df1d0c1c5987a85c30a8c2dc42a98f7246ea146c3890e861e0c3968353108a38b46aa8fb684e707fcb9d8336849b12bc1364217859a0ca475482a683cf1c14c3f40e79b9a1c7c07380b9122e248490b87d31416079c0cd85872a222d740ac8b37287e503415a8b110e5a16a20f3ca0b01ce02e4b5540e781ce06c40f384610e3e373448b91db25c24b1c3d58b4b16c62d542f698d30101079ecac81b181ce06c45b7995716bd06c6073851d08c1039e3df804901bb0374126821703ce039c0d841e7951a2d32073c0e7033603740bc88bf0b9a079c431993b096e2bc4c2c8b04842f093401d808108fa037435094dd123e247448b8923119a20f4973886304e6258c4b3828d0332065c479821715ee6144c1e982330660e5a10bd6bd30b2085c5ab428db276553c57b9859161509ce350978f01b9093606e86a107d25e3c5974217aa0e2c2a0f3c8b512460ef20d8c03b0101039e139949881bb085c05cc0b902b20a340cd80dd09d216b4c47890f314e039c2a98b270b12540449188633275039e073872105c20ae445f81b1049a24dc577920f15e106c6274994d0aee50fa073cae9160616246cf950081bb02e4154815901ba0a348e7825103360bbc073857729ba248449187d310c60e6ca88908681cf16fc18882f3214e) (ReplayFast.packedGroup 6 0x3f621985af0e861d8c10a876f006a473c36b878300161ecc07e84a30952103c9e7813d225a0472080c309054e672c16640fd8c9a16bc8e7802b0f7e12bc01b86e7119a214442f891f0736066c07e82a7303a0b3207ed53b017103ce01580f3020216bc2198115033604cc83687b301f904ce0cd98a901fb03f404580e6822b1efc0798101005630bcc4180b8820303cc01587bf020230bcbb08c58820303cc01587bf020230b4083c08b036104060bc885b1cd2020207ed46d185503ce01587bf061a0dfc0cd80812fc208f409c885a81db12dc3608885119a120ca29990a81bf1a64a4f8ede81a3094456240c7822a0622060c7b90675006e00d81ec814b09448b140758e161c5c03a8126814301bc0fb4091825609740f986290465021e15380a9055901fe97391db2ec6158a036c8f711ea47d497991db25261bac37b873933920d8c18f406982b20e42030c7bf21da0182033c72d07ae149a030c1d500ce14843dc85b100c21cb4ce195691f81019e0ea802b0ede1d942a8854f0e9a1e0c03391b3161a0c44bc091fb09d21a3407b81b3266a10ba033c2671cb226ccca38dde80c307543a6802b0f063af429087b90a3e099c07680a0807b00f43c38783071e0d5c1aa84d9003100f601e806706ae0d5426c806d0ee61dc49ae801900560e247b68251210e61440308dde80cf019c034802b003213143ad876706e61c647808443007a0e4c26e802b003213243ad80350ee2056ca85944b326a024403f4069807a027c1c58f6d0eb61d9c01a8443000e48f40af87af010e486420583ed014a09fc27984c705ce0bac03440a580321d9c01a877109e648d204fc7bf071d019e01e875b0ece00d43b88067003200ac36b8f6d014a08ac06094bf013e08dc17882f504cd030636b86231a11029631381010c5618e4343895280cf00f43ad8767006a1dc43df84c90996019c26281e1014a18ac7818274814b08ac04f83bf04ea0dcc013409f81a239ec0e9403d8ee61d9c3b888270a7213b424983dd092200f4be8822b013e1efc265806709b207848e58eb30725027eacb875b0ece00d400c802b1eda34247ba815f0d6a1fdc0438069846e062201ec7730a720f7441384dd0ee253acb1f803d00fe056c034407f8eb61dcc3b38771095e1dec3d280190012132c03384c503c20b2403f403d8ee614e41ee877129d6143401a847d013e01a42df84cb098a056c0f0871f044a02449638c5d13ee00f409b99c880d31dcc29c875b2c7e1244249882709da1dc4a758767006a00640158f6d0e123bcc6848f7500d20d5c9ae810709fe3c2a034c38b2c7201a414c826a813f1dcc29c84910916124c3ad877129d600d4185895102b60064015838b1afa3dd4b1c9a1904d50246020892880ff0f0404f809100fe105204fc2250702007410d4091a5aa1cec6e9407f8472193c07e406d80323db401587830eb61d9c3b98f95000e432a034cf6d00561e0cb7985b1168614e47b48f952195019e26484cb04fd017e116866680af666c3d640558d6a07441954041a5e6373201dd88d095900e61a9837905f637a44f9975501e638e2018c23f068a0df2015c02b055600ac8e587bf070e0154993814d00561efc02a8387008243b474f87430f0e00e46a88030807301540158039070e01043df90ed23964c4c01d932700ce1d0c382817300ae1a1c74f85b5048e1b6414b822301be0acc3bb83791209015e3c3871702421efc74f85b5048e0e1c516894903c6616404f8bed07e6029402b834500bd019e01c87bf1d3e16d401591cb007604849938055070e010487687430f0e27d4a0a803100d20524516837b0862019ca7a83c50149019e168806680d31d0c3c38e01206604ca018c031258256e40a44039805601543a1878700720e1c74f987d028a05d401a8ebd0076472c0a481210e5638048198133258206ea01cc2ab005705640158e9f070e1efc0a5802b070e01043df90ed1d3e01540a386d90072091c01d87430f0e5af44a4849d029252c43958cbb005200941688faa80bf30f462c8583061900ae3df8055046e00ac3df8055040a00ec01b806900be449425d8aef04663ad44814069840a0a9c5c38af721fe50ac1bc806c80bf00ac3df8055040a00dc757819b20a50156048838700be0244c2c803b0f7e0e1c02090ed1d3e056402a8743134e4b5c5cf86b502e605942da9857092e2fb4c2b85b500fe06c4151910d033e06446a8806918ca2f34bde822480ff0ca418682c100fe0c22031c6a100c50246155802b0f7e015404882a70786066c0608041221a05fc82540c18f7248dc0b3912e81230aac01587bf0076015401b80dd29ba248c4318e69170e50ac5c083790c4a010202ac15902e20244b5e86d703aa0e1c1238e9f0f7e15dc02482a300aa03048e581a5264e2fb2060ce9f070e051c24b910b0b82442202ac1710f7e1b5c04883871d3e5af402081d500764b5c02482a3048e166c35a97c1085211f42bb843b0f0e05941b7816b02de2004753819d0e0a1c6c3b18767029e01540d2846f078e3674a6f80c1033e5e841f88fef04161af40ed96330332031c74441dba45e1a5c18641a5892e131c2618ebf052d01561c38054833b0544020816b03aa1d0c6c18e05018502463df809082e31efc04883871d3e052e02f85b4812300ac220405f8122052c02f814d8556)))) (q (q (ReplayFast.packedGroup 6 0x75401f8389006a26c406088450676094415a80cf1b5a465a060c19b023a35548e590751e9e12dc076403f8e861cac015800b03aa06ec32d95890cca13440cd8783007e1ee4060803511f6290408e8d552a1a4eac0768f4e818300d46bd403f8e861cac015800b03aa06ec32d95890cca13440cd8783006a0304a0580eb2af603bc01f861e81df059c07b403f806a1d0c39581d50376199432d802b071a00fc01b817f0c4903ae4be80ed0e11030647d8a41023a3554a86897d08aa013a005c72b0f0613a42d6988f1f9e03dc005940b02ce458c2848dde803b005400d8089015213443a183d9003a16b4c478db9018208d42288f530539030625b8095233e08cc1db8140803b066c06080ed096e02542a2835f01d62cec43e801d0c9a410c13440ed8a8a0cfa060c1d509a202fc0968235067e474c25d88951182173a05fc4b705523c52054d86303aa02fc05480c1025a0cfc0c285452efa0a3419a40c1817e02a482b80350db20e24094986303aa066c25b8f1501821934c85890110c639a42a281868183075401587430266606c226825103b20cecbaa8e82815302fcc31819b0e86030425b809506be05042a284df0d3e14442e78367118622fc36888cd01da47d4c85867d27e619340998364812b02a404a40c1b0c607540cd8455067e151406087b932c902fec3181d50e861cac05f80e5037619340778cb5053903be04a872b0e8607541af81bb0a8a137c326865b0d8e0d9a072c6b50e56198c3a187830db20e24c47966d006a0fbc12484ef085502fe0cd86a5030a12dc05481ad0712473cc478ebd030e151478a40a98cde19a433882a10152525c415821c81130c041868135010100ee16683130692154c25b82a1012a523c33888890faa525a00dc7bf0056005401d801b055a0ca4166821721de473c45a800126425034184401b8056066c044825306920394c208579067e150ca6188b5100a4c840c6940d02120cd41a989ef0002006a044c02b00220c4c09a81a680e708dc1e284d1039100062da87831ab2000201dc30d06fa00441804023989227a462c401581e601c401180150c9a00ecb79876f0ee21d8c03980ef01ea022405f823f196e2dfa05fce85017d02260cd82b9252e36b457a8c23011103d6326803b0ede1dc43b180ef00e21efc083803b2de6008c03880f5017e08fa07ac03b0e861e0c3b887630c9a1dbc077819b0dae01c401582b91b5a069c2d3940d10b2214c1cd88030532063c05196411a1103be0cd96f30dae64ac011807100561efc3a1878301de0c4c18e831f0c1602d407c817b01ea2cccbde80e901271ad404940f98336154c150854532c903be0cd802b01de5bcc36b992b004601c401587bf0e861e0c0d882a301ea2ccc35e952f05aa1c842be8bd881eb0cdcce091cb1ae901ce079801500765bcc326802300e200ac3df807317b60b34390924d123e4db4597952f29d22ccc32d8ca880e701cc07a9761181103d635082b920e6245c90b95cd036101ce18483290582503442888531166589c21080cb02f900ee326802300561efc36b83890f7201cc07a803b054e0c2408086c3054260b415c86a30dce253c7ce82ae80771a841b0803a81eb154c5ed8265059901ce038864d071200ac3df819b00e6041c077c5531fa65be2039c19b00e2008c1c487b901de01cc0e6819b0af2530c45a92e7100a4c8445e818f281a4b940518f8d041d03be0cd8071004619341c487b90ede00ac3df86d70f060c4c2a9831d054203042a2831f023215e479480b501de198c332841901ea1a940bd40f585421b0cc1e90bb11ea12bc41189ac81df00ac32680e9270205ea060d09d2af644aa05fc0e5049d02260cd80730b4e2164c9d80e506bd01ce22c83691b5608fa01dc2931701005607980230056094401d85b103aa1d0c00a807330360302039c015007601c401586d70e861e0c1aa87b90ece01cca1a97a1338501ce03e82f91f0e057a00ac03b0f060a3c01d85b103aa1efc3a187770f72022405f81ff2f2602ec7ff8e7101f658540398015215902fe1558037017603bcb0a403b8e865afc011802b04a2473c08a40238f061cb41a989ef00464d747b081d50e06145c0e394d7239e0882011c0710056008cb7985b102320e2401d8f752d0100ee01196f3071227bc27684eb0b620464161803b0d0e10a421a8505082e08b4d0380af024900ee4f7802306a61d0c161833d0a5a5bcc1c485b10dae00ea011c2c313de0d4c038872d0dae1d0c3c180bf239e008c19e8d75148203d4037950b09e6500c2564023a39e1d0cb5f89ef0dae0cc471080f909e60ebc01184ad21ca128a07cc22705860d4c0128103071a197c32d9250817f27bc01580f880e31d0cc3d80350b5e473c21987bf0dae03f4099807124d60cc41968753026e328cc5487b31bae10447e7815700765bf43b283dd163e04e41e8988b1ef63b0405f90b503023ba436f8fe082731b5c23e84a907fe564c3208ec122020a841ca97f9177a080209bc035086616bc3df86d703aa4f24c5394ff00de38c47eb40718e8610cc2d7813703aa01c40f381ba826f16bc8e7878309d2209c40581570eca112a038c743006a16bc8e784330dae07549e4981b201e055c19e81530076377c05781fd00e601c41304133921e07549ae40fd8b5e473c3a1987b01fa045615580370c49) (q (ReplayFast.packedGroup 6 0xaeca1f402388921a840158b4f00020aec749402180562d3c011809d24ee1c9c01084bb096e08d43509444804700ac5a7802308921c7c01284df0cd60002012ccef1675008e0158b4f03aa12ec25b90a3046a151426f95510b0e1c7c746891d041a0002010d27705721124393990c803b0b7c1be836b01c6086a00dc5a1002b1efc00a8333004a16440d0801b003a51f4b0a925f01de57cc7e7854d02c236e4787401d803605641999163071e0e443a4803500f1006e0b28015802a548400a8413022e0ccc012859101ee5e04cd484e900161e141368da10ff204bc14a401580161efc00d83330042005405b80691e25006e00a83330b22006c0058021016203542fd80350eb201e43b787bf261a056400e809f01750076a388c548037006c00a815904a2377a00dc01502b23c4c00d8353013d006e00a81591e260ccc3df838f29aa1d2405e4015802a1efc034800b06660084012811d00de02c42c897b900ee17ec00a8123066254f4a6a801b0666091400a85912eaa3ccca9e818901b23f6200dd78102de0384179826b03ce135423c95710d9d0056baa85910666009408e81232f7204fc03b9781002a06a4c5383bf018500560ac8e030cbe0292005c1590b460054005801b003a4f54385870503761934257859108660314011975502d6377cc45813b02b61a7403698f88047131426580d0803b168c00a800b003600d49ea870b0e0a06ec26284cb09921c5c2c881592266055c2668433018a1e1400e8105029e0c1496b8e03039e016c02f80db0292353a00ec4cb09921364089816b0395006e00a84c509965b0200ac59102b2168c89981570866002c06287bf0bf61dbc72680152a9a034c62a40159ed6029c14480ae80171efc21985a302b216440d199a902ca05840b19253001617e41c78f6b078e45848ac85031f5d002e3a487bf0b46056426680ef006a1174b0e4001802a00ac00587bf0036008c00d80010f7e002c00a81b1003a022c01f9223249900fe60486ef17e900760d8802b0e861e0c00e855307fa1b641c491cf016a16d4109803f17b62f5c5ec819b00c500fe59986bd05461a84390924d2f7a5c0449188631076066c25b839f191a0d0c3958092803b0a8c015825104c60aac31d401b80021efc00580150036007405c86a1054600fc703808b10b623dc4e289c917ea0e6c1cb84012bae1b0425c81971dde49a201fc02b17b62f5c0cd86c1012a12dc3f785532e0202d407281c0803b006c01580010f7e002c3508015249a247c48b88cd242e007432680e72eb200fcc1192910aa61af4323403fa49a245c90b97590546247c40e936d00561d0c2578b4f30c616540ea847303761cac6548c8f192d0076015803f01ce0944151801d2206410c155403fa49a245c90b891f119a4db4390802b0d4200fc32d80e70546583ca7495d70cee4fcc646403f805602e400ed24d123e233439086a1054654bcaeb8b33011633f200dc0010f7e002c00a87430036075400e803f044a1cac0dd864d0cb63134040960f25621c8448080ff179900fe01593a1123e4db440e803f095e01042ca80810546012c2398bc680975df40458bcc8083251461e403f8056245c90b803f123e23349488080807f19dc3608c2927e62f2200ec1d500561a843a1801d007e08949d0891f119a608c02083fc807f007439581bb0c9a196c626905d1105006e01580010f7e002c00a87430f0613a42d68035314e006cae78097007e007438f858b14a60ff402082250e5640cc30e806b33610106c488917242e247c43d86a132ea01044ae8bc880830edc2c5844e807f30f43e78c36803b12cc25d8c48803700ac2d684e90e861d943b7806b190243648628153246900063df800b005600543c1872d0002075403387730ede00fc011809d161a006c2bb82b50336537400e8917107e30a201fc70313de0b0c86194d7108a14643cd401b80161efc00081d50e3e1cb4015890f013a2c346178577056a50fa000c72d0f7e002c00a8743007e000402081bb0c9a006c62486c10e3e583c040401b8336005400587bf007e000400d4041802a002c3df803f000200ac011c6a10046066c2c3801d18520fa4623400180564d74326804f0002473c025804111ed013e4f784ef0e860b0c487935d06a61e0c02787b90f6a41c471683250356494408291cb021e40cc30d808d30f1013e9ae89ef0d06243c326872d0e861e0c8e7808711f65d546ba8e771f6254340dc80e7006e114c027811e810f0aac01b8278807f1cb43df800b002a1d0c3c18195007e0d4c4f782c326ba1934043890f09de3554adb833d011206ac13b40898cbe05dc4a04087805600048e7804b11ee2404979886329ba64ec220404b8d425be42a9844107d22e9c4ed8bb0807f065400d800a803b1a84025401b8a0e0202005c7bf003600ac00a800b06fe0b341a4819b0d8212dc04a855302f6623c948831f11fe1514ab2400b80360054044801d00160eb434f803f311e02a41848087026502a6bbe817c810f0e243c18e0d2c9e38b201fc2ad0d820a9c04382a1058e20943ea91f51202244c18497970265002e15686c100561d0c3c1872b0016075416081bb09be193432d8307079e1cf449388d711ba237c81188a10faa0c24064906903ba0e242f782a6803b005400d808900561d0c3c1819b0152134400e872b0016) (ReplayFast.packedGroup 6 0xa42688017000e009400686a3005a00f41c5803b1cc2408415381cd06d100f620f842104a500b601a85ad229d00a600396f3004e0e2a003c0250e9a1e0c006804d0db200b42d896f3239e00fc020872d078a08dc01480071c62344c01e9154800f1cb4003914c8053003425d802906510106012802d0b62473c01f86d9001a0134020804309760fec992832880831d347578e3100824c7411b8060808700fc2d8874d0f06010c3b38007800e1d72021c3c5046e4532020ceaf1c6238540a1850a807f16c42748433006a61fc1ff402d805a16b400b8072805b005c01284d1229e00d4039402580020d0c0068345004a0c241668029065202740b9816d05fe06e4425817c80535efc0be4025801a12ec1a2830b0e9a1a8c0cd80250b5a13a4b7083fd2c8a00a487687b32a92573c2198ecb086e5294b7e83350d2202fa014c00d097608ec27485ad0e9a1cb404e81e91902059c1f084d120cd00960cd800d09761a8cb7083fd2c8a07340d3400d801a009412e8029055e000401680b5057636b40f5402d801a0094015825c804b0094014c00d02b50096012800d19c6554449188630336042c1cd40258e3e00ac05a80012fca039a011c111202d00363c8800d00271e9400c400d80262cec39c800d016a1afc3d3892923ea24240f5400d801a086c0098b3b0e7216fc0f886bf326a24b4495893124e6233444e88630216008c107986d09be08cc3eb81eb00ae0b8c94888fd263e10140594023801a086c3a486bf00262a541a18023046655b4a818383013605ac0a8811d2f72472cbe7402380262cecc9a893110c60e6c0cc86bf152a0d341a585bf073a07c400d8229001608d417181ea803764d449492bb125a233439c84e32c4e36f4337983d208e608a009c0230026083c35f800d04361e943d6892d125249cc46692bb23ea503405a82cb0f0e006c11484e104660a843aa90ef0ac608d433e866f0bda1694138983d30460244051864d095e64c48f68275218d008e009820f0d7e003410d80230f5a24b449488cd23ea503405a956d02ca07ac12692908047006c11485a5046a108c009820f001a086c3aa80230f0e0b2c71981f300fe07ac39b88c91cea36f409584dd1c01008e11485710169004e006821b002661b40114013801a086c0098023816a006cbb68228802708cc161872d0eaa0de44fa81e5064205540f781cf002607aa006c6bf001a2cec00d82290e76489c4958023004a215405a4025801a2cec41e801b04521cec012820f056e0c540ee92c503e617fc5254025801a2cec1858379058a07143a3854d024e07d2011c235001a2cec00d82290616008a006c025244e003411a80290452056405a82bb1fd100a62118630801b0094913892b125e200c44e892902221cec23e800b0452138ca4885150c6219f433c8427084a47fc086890b032606641fc873b073a07c427d97a3057a0afc3e487c5001a1fc43e6887301560a7c84d83d2804b19d43658235001608a431892d48047138410d873b1b7900860228fec80071ddc0018dfa802f00b4224400f801e618c011856f0046005c257800f004216540b1842d08ee4ca497a81650f72590403e4017801e1654257802303aa008421d802b0f0a156400b816b02de11bc1d994430f621ee401a82510e5a369417681bb0c9a009401493fd30ae08c427e85ca80535f3c25780cd163e0a940148f4f095e422c7538fdf0fb620343ee88b70fd2229473184fd0b1a3ddc7528a47013100a615284af019a3a9c58f8f4f080600a40238043205213f47b740298fba1fa415194d31dcd00962578bec802f00fc01187b9001e16542578021002e670c9fd95690141005e0078595095e055c0a980230f621e1400b802907761cb43dc81d5004206ec01a99c705fe05a4ce193fd0009008e00798a7001e12bc0ea80230b2a13bc3858705004206ec012816302d2031c01fd2d7004f0c2c0004025885a11dc0c1846e80471654277842d02de11dc2378183006a4f22010c42d0b5e326465180210b2a05bcbe140218b5e10b464c93b100425a742ca97c2804316bc01a86d732561d0c0ea842d19324ec40568287050a008439681bb314e1c5c03a8a87249d00862168785314e1c5c27793c904ee36fc0db400f80561e1425780210dae16bc2198c992c7a008c9a2800f07c60754012815726ee00d48198027059e05246ae4025895e0084011800f03aa16bc2198c9907c64d1401581570ad609dc01a9033004a052487b8da301be5d5489b4025805609442d786d72c7a1d2c007856b03aa10cc64c96fd006a00944ba8705037618fc9a293770e2e3c3cbaa8169027a440401f839507fd00fe4ef80d7187900960b281611e1d008e01287050045009601085af095e1b5cb1e80250e021c1cc3d9377004f10cc2d7987f0f0a12bc6d0907c804b00842d784af0dae58f40a9843302ae32643c2803f004a17240d781b505020524be8876f004265342d784af086661fc64c96fd02da2d82012c021004a00fc38684af0b5e00ac2198c9903aa06ecb898071004d00fe3c28e90804b1d0c01580210b5e12bc36b963d0e5a008cca6816d086661fc0ab89ef19325bf43c2987b002e1db41ed81d5006a06ec6ae82ff0c36017a011c021095e16bc2198c990e1613a427781d52e2606ea010c001004612ec25b8235004215dc38f802b169e))) (q (ReplayFast.packedGroup 6 0xd340ca81990bc2177485a90fd0806229402e850d111e37d4b72400380021afc3d6892d103a291400087a5001e004400980150006002400386bf0f4a015c326935d0f5a24b44669291080a12bc498886312524aec40e936d0b7e0a8c54a839b0686087c0ca819703321b3c137872b00b205642de847d002e11cc0e191ef325a003200bc3b9047e23ccb19400380021afc007801100261eb449688cd252212bc4988863103a16fc00a82a3000e000c1bc8a95148a0e6c0ca826f02b2000400b8199032e1afc02b821f0f5a24b44669291080a1e9401885bd08fa37d4b19401787465de41dc400380020a8c35f800306862a52001c00f00021e94003801302b2005435f80110f5a24b44669291095e005c13785bd08fa0a8c02b864d001210144988863103a16fc96b8e37152a29141cd821f0332000c018801d019658cc00f834e803b1e9421d80e3003a5de4127400382b212bc2df872d00060bec01081692c6623543d2843b003a37d41ef401780021afc3d6893110c60a8c0ca839a802b005400086bf001e004c3d6893110c60a8c0038787073617743b985df1fc60db400b401580021afc3d2800f00261eb449888630546001c3c3948b073600243b285dd0eb2005400b802906f221d2014c15106da360c7e291911c0a140c8c04017a2023d0c9bb9162801f004400087a500320024007802900a2153415186bf0f5a015c54a892d125224c4326834326da207446692bb10c6331c948839b0e5612bc0ca805904de169400b402980021e940038019005216942a682a30d7e015c54a91010c9a0d0c8e582ab04be55b43454029800200443d28019001e014400482a30d7e1eb402b8a95125a24a4326834326da207446692bb04be4a443958059002f005c25784730386543c0064017847e43bc19a400f8a9a0a8c35f872d00ae23c454a400b8b4a07d426c94f302c209b2003c0010d7e001c08d8001001e004c0288007001637c40c380170d7e1eb449491f51256227433d981d035a00a40de823a805306143c2802902ba474482186831f4d00a639c8a67079e0774064401780021afc0078013001601443d6892923ea24ac003981d1212227441e8081030e06140d6930b03ba01ec793805914520572003c01106320c6c00386a50546003c3c2855900021afc53f82cd00a2002c00a8591063e0d2402b8a950e720bf424784b5097219341a1821f00a6154c25981970fbe22e42c685dd30364f2400b8749208638040474017863e00043d2838f26060dfa009c013000100463c88000801f000400780171bea004200bc79106250046000800f0022066c35f80070f5a24b449492bb09c2032c2b140118002001c35f9306801f003c073976d034d003e35f82a30d4a387c158935b1b76280c11e885911ea00bcbb695e107360e5c94883a70106065c0cc84e6800f039c0bd400188c21efc00b846100560044396800f059a05ec73486a50546066c230802b000e0004185878310be217443088cd113a1f4c732949306920c7c2148ca32de616c4078831307162ccc2bc95f90b9a03a425786b51aba6762007c001061600ac073850703361c7ca9d92dd123e245c1a188cd25ce003c006994511e6013464582ef193d003ea9d891f119a066c0ca82a30056003c0148c9e801f1d0c2ca800f00c219fc373401788c2004400b80010576039c0be802d0066061c0cd800f2926151443285ce8067000415d802b01ce00b40df8006805b039c0248a75034d005e00082bb00561cb415195cd047a59144258dad10a2485c0ca819700664db440e88cd10b21d0cc6297a7072e001c1a18347087600b43bb80610b2a005c194402d86461a9432686e30dce575c35e84b1060e196c1d68723302d005e11e84e124ea47c406588508023118400880171d42000200bc4610002004415d87bf002e0c246d6823a802f0004170817d03364292008c461005a00d400b87bf006a0b34000831d068a00e41a4801106261654128806507fd00e601a831d0e4e000415b83450f0610a40bd8251054639a442e8833107a555c1da9507037203a418f86390d6a5bcc3b8821121d500d600080350e3e672449188630f7e2f6c2c38e6901b900d6a1580e6805b00ac2304029922e4b9c48f947b0196478a013c1432e4d00960b4828a804716640e283790f0e08bc71c80550071005e00b80070b7e006200bc00702b60c0a003c0270f7e009418680070582005c00781110052134401692d70f72008a016d2d7205d00a63df8025061a001c1608111002e075436b85af08664b5c177992b006a00b4757802907920fd46b89001072a3f9a016c6d70b5e64ac007963d04fa3fec151817c80533abc989817d05463fe412a90ca804b00940068017009a0ff41778095069100963df8017000e009471884d11d5e04842d780010576066c6d69609030d00963df8017001e001c01281d5230a111c15d819b1b5a41d4a8e8023030d00963df8017001e00343dc85850336072484b817f22e5005e3df8007002e0ca41be830f07be009471881210a8a075439840258652003425d81d5004a46ec3dc9184804b15141874017800e005c18f87bf001a073416040178002003400b83fd05760034210964d2c4d005e00687bf002e108401284450599009635184bb25a24fda00bc6c304c60dfc186824307960d72003c7bf004e) (q (ReplayFast.packedGroup 4 0x160008003001e020496a892b107a004412b82590f4a00dc1558019035a0e4c2df910f0bca17742f0904b221644240cb81990806001411d99e72a0e077c45240058556000400787a5072600dc00c80070012443c2f285dd06f200140b497ce801f000c00880070f0e00043d282cb001e0de41a88019001205643a4835329e6535c0d38df5001a008c2a6812703ae0092007c00702b2000c008823b04ae096400086bf0f4a069c3d6892b12622274431800f002a1c0c0c3873909c6144c00b8037003206b454a839b0b7e0d2c00940178a86000439c86bf0f5a24ac44e92fb02121d2400387730135005600087a50032003c00086bf0022000c0d387ad12524aec496936d000e005414c803713a60e0ca81815d02d637d487780c3001a06141d982e5144a016200ac0010d7e004400181a70f5a24c443187490476001c1658a9507360d0c1a5834d002a38cc1c1809b02ba555493584e10e4e1194b6482d905b63e4200ac19500021afc0088003034e1eb449688cd110a49cc1858257035a005c0c2801504de12bc262843d0dc900562d28014802f108ca4b88ad0ce2090453c40158b7e069c12b8259030e004e6fa81990035003e00086bf0022000c0d387ad1262218c11d825704b2001c3d280192ada16fc01b82ab152a0e6c88083430696) (ReplayFast.packedGroup 3 0x280010006003c04092d5125e200c49492bb1256227439d8011000e00241bc82c502b207140d38df509c22a94877800d02fa06142628219030e1d1c2a681270015002600280010006003c04092d5125620f400880070476541c0c38013001215340ac817d1baa069a009c0030022003c040800125aa001c0098159034d004e2bb82b70e7604c2004c08125aa24ac41e823b2a0e061c39d831733ce07741a282471262218c496888500260a641cc874702121afc0ca819b031605f402881a70012061436d979b0b4a0a44013826e8027020435f93588013108c6de80850911)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40312 : (runProg 6 (evenMask 217) (s40312,get4 s40312 0) p40312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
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
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h42 h47 h56 h64 h77 h78 h86 h96 h106 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u53 := Z2719
  have u117 := Z2720
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40312 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R Z7235 u47 47),(R u1 Z4 1)⟩,⟨Z964,Z4366,Z964,Z964⟩,⟨(R u4 Z1834 4),Z5384,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6425,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),Z3682,Z7462,(R u1 Z181 1)⟩,⟨Z1165,Z4599,Z1165,Z1165⟩,⟨Z1984,Z5527,Z1984,Z1984⟩,⟨(R u117 Z2737 117),(R Z6644 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3832,(R (R Z7649 u30 30) u47 47),(R Z461 u14 14)⟩,⟨Z1336,(R Z5074 u86 86),Z1336,Z1336⟩,⟨(R u42 Z2152 42),Z5737,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u121 Z2930 121),(R Z6878 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4188 u86 86),(R (R Z7773 u31 31) u47 47),(R u78 Z695 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5201,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u42 Z2354 42),Z6078,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7075,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3534,Z7266,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4415,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z5410,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2602,Z6477,Z2602,Z2602⟩⟩,⟨⟨(R Z277 u86 86),Z3722,(R Z7483 u47 47),(R Z277 u86 86)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z4643,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨Z2023,Z5560,Z2023,Z2023⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6725,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R Z544 u79 79),Z3878,Z7671,(R Z544 u79 79)⟩,⟨Z1372,(R Z5097 u86 86),Z1372,Z1372⟩,⟨Z2222,Z5817,Z2222,Z2222⟩,⟨(R u57 Z2953 57),Z6941,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4231,Z7806,(R u78 Z797 78)⟩,⟨Z1659,Z5251,Z1659,Z1659⟩,⟨Z2428,Z6150,Z2428,Z2428⟩,⟨(R u128 Z3200 128),Z7114,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3582,(R Z7413 u30 30),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1036 53),Z4490,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1931,Z5449,Z1931,Z1931⟩,⟨Z2658,(R (R Z6536 u30 30) u31 31),Z2658,Z2658⟩⟩,⟨⟨(R u4 Z341 4),Z3760,(R Z7534 u31 31),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),Z4673,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2052,Z5657,Z2052,Z2052⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6783 u30 30),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4128 u86 86),(R (R Z7702 u31 31) u47 47),(R u68 Z581 68)⟩,⟨Z1393,(R Z5132 u86 86),Z1393,Z1393⟩,⟨Z2241,Z5862,Z2241,Z2241⟩,⟨(R u57 Z3015 57),(R Z6997 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z879,Z4282,Z7838,Z879⟩,⟨Z1761,Z5302,Z1761,Z1761⟩,⟨Z2465,Z6226,Z2465,Z2465⟩,⟨(R u128 (R u124 Z3302 124) 128),(R Z7140 u31 31),(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3618,(R Z7441 u47 47),(R u68 Z161 68)⟩,⟨(R Z1102 u30 30),Z4526,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1962,Z5487,Z1962,Z1962⟩,⟨(R u124 Z2701 124),(R Z6577 u31 31),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z379 68),Z3793,Z7608,(R u68 Z379 68)⟩,⟨Z1303,Z4729,Z1303,Z1303⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5691,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R (R u56 Z2880 56) u64 64),Z6824,(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z679 77) 78),(R Z4160 u86 86),(R (R Z7737 u30 30) u31 31),(R u78 (R u77 Z679 77) 78)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5166 u86 86),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R Z2320 u13 13),Z6014,(R Z2320 u13 13),(R Z2320 u13 13)⟩,⟨(R u124 Z3088 124),Z7027,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z924,Z4316,Z924,Z924⟩,⟨Z1802,Z5339,Z1802,Z1802⟩,⟨(R u128 Z2488 128),Z6354,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3357,Z7196,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3489,(R Z7245 u47 47),(R u1 Z14 1)⟩,⟨Z969,Z4380,Z969,Z969⟩,⟨(R u68 Z1848 68),Z5390,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6442,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z212 65) 77),Z3688,Z7468,(R u77 (R u65 Z212 65) 77)⟩,⟨Z1174,Z4615,Z1174,Z1174⟩,⟨(R Z2003 u47 47),Z5534,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2741 117),(R Z6662 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,Z3839,(R Z7654 u31 31),Z493⟩,⟨Z1340,(R Z5080 u86 86),Z1340,Z1340⟩,⟨(R u42 Z2159 42),Z5746,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u121 Z2936 121),Z6895,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4196,(R (R Z7784 u31 31) u47 47),(R u78 Z704 78)⟩,⟨Z1597,Z5216,Z1597,Z1597⟩,⟨Z2362,Z6094,Z2362,Z2362⟩,⟨Z3158,(R Z7079 u47 47),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3540,Z7274,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4419,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1900 117),Z5420,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2609,Z6486,Z2609,Z2609⟩⟩,⟨⟨(R u15 Z301 15),Z3732,(R Z7502 u30 30),(R u15 Z301 15)⟩,⟨(R (R Z1229 u86 86) u96 96),Z4647,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2027,Z5566,Z2027,Z2027⟩,⟨(R u53 Z2759 53),Z6736,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3882,Z7678,(R u4 Z551 4)⟩,⟨Z1377,(R Z5104 u86 86),Z1377,Z1377⟩,⟨Z2226,Z5826,Z2226,Z2226⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6953,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u1 Z823 1),Z4246,Z7813,(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5261,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2435,Z6174,Z2435,Z2435⟩,⟨(R (R Z3233 u31 31) u64 64),Z7123,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3587,(R Z7424 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),Z4505,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1939,Z5457,Z1939,Z1939⟩,⟨Z2663,(R Z6542 u30 30),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z351 4),Z3775,Z7557,(R u4 Z351 4)⟩,⟨(R u121 Z1271 121),Z4686,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2061,Z5673,Z2061,Z2061⟩,⟨(R u53 Z2819 53),Z6787,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4134 u86 86),Z7708,(R u68 Z589 68)⟩,⟨(R u32 Z1400 32),(R Z5139 u86 86),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u42 Z2255 42),Z5958,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7004 u31 31),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z888,Z4287,(R Z7849 u47 47),Z888⟩,⟨Z1765,Z5316,Z1765,Z1765⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6309 u30 30),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3321,Z7146,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3639,(R Z7448 u30 30),(R u68 Z165 68)⟩,⟨Z1135,Z4533,Z1135,Z1135⟩,⟨Z1967,Z5493,Z1967,Z1967⟩,⟨(R u53 Z2721 53),(R (R Z6589 u31 31) u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3801,(R Z7627 u47 47),(R u65 Z415 65)⟩,⟨Z1316,(R Z5057 u86 86),Z1316,Z1316⟩,⟨(R u121 Z2121 121),Z5700,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R u56 Z2885 56) u64 64),Z6833,(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z683 77) 78),(R Z4164 u86 86),(R Z7744 u30 30),(R u78 (R u77 Z683 77) 78)⟩,⟨(R (R Z1473 u13 13) u31 31),(R Z5172 u86 86),(R (R Z1473 u13 13) u31 31),(R (R Z1473 u13 13) u31 31)⟩,⟨Z2326,Z6034,Z2326,Z2326⟩,⟨(R u124 Z3092 124),Z7038,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z940,Z4334,Z940,Z940⟩,⟨Z1813,Z5356,Z1813,Z1813⟩,⟨(R u128 Z2492 128),(R Z6366 u31 31),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3375,Z7200,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R Z7253 u30 30),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z4394,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1857 68),Z5396,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2576,(R Z6456 u30 30),Z2576,Z2576⟩⟩,⟨⟨(R u77 (R u65 Z219 65) 77),Z3707,Z7472,(R u77 (R u65 Z219 65) 77)⟩,⟨Z1178,Z4622,Z1178,Z1178⟩,⟨Z2009,Z5540,Z2009,Z2009⟩,⟨(R u117 Z2747 117),(R Z6678 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u15 Z512 15),Z3861,(R Z7658 u31 31),(R u15 Z512 15)⟩,⟨Z1355,(R Z5087 u86 86),Z1355,Z1355⟩,⟨(R Z2210 u47 47),Z5795,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2941 121),(R Z6907 u30 30),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4210,(R (R Z7791 u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5226,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u78 Z2378 78),Z6126,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7086 u31 31),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3564,(R Z7284 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z4477,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),Z5425,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2623,Z6502,Z2623,Z2623⟩⟩,⟨⟨(R Z329 u79 79),Z3738,Z7508,(R Z329 u79 79)⟩,⟨(R (R Z1233 u96 96) u120 120),Z4653,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2032,Z5575,Z2032,Z2032⟩,⟨(R u53 Z2763 53),(R Z6754 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3886,(R (R Z7688 u30 30) u31 31),(R u4 Z560 4)⟩,⟨Z1384,(R Z5109 u86 86),Z1384,Z1384⟩,⟨Z2233,Z5837,Z2233,Z2233⟩,⟨(R u121 Z2979 121),(R Z6973 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4254,Z7821,(R u65 Z849 65)⟩,⟨Z1706,Z5285,Z1706,Z1706⟩,⟨Z2444,(R Z6194 u30 30),Z2444,Z2444⟩,⟨(R u128 Z3243 128),(R Z7129 u30 30),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3594,Z7429,(R u4 Z152 4)⟩,⟨Z1082,Z4509,Z1082,Z1082⟩,⟨Z1946,Z5474,Z1946,Z1946⟩,⟨(R u56 Z2672 56),(R Z6550 u30 30),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u68 Z365 68),Z3782,Z7573,(R u68 Z365 68)⟩,⟨(R u121 Z1279 121),Z4692,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2077 u120 120),Z5679,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u117 Z2843 117),Z6791,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R Z4142 u86 86),Z7723,(R u78 (R u77 Z631 77) 78)⟩,⟨Z1423,(R Z5146 u86 86),Z1423,Z1423⟩,⟨(R u124 Z2278 124),Z5986,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 Z3039 121),Z7012,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z905,Z4293,Z905,Z905⟩,⟨Z1787,Z5322,Z1787,Z1787⟩,⟨(R Z2480 u64 64),Z6318,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3335,Z7165,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3649,(R Z7453 u31 31),(R u68 Z169 68)⟩,⟨(R Z1153 u31 31),Z4550,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z1971,Z5501,Z1971,Z1971⟩,⟨(R u53 Z2725 53),Z6606,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z3809,(R Z7640 u47 47),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1325,(R Z5062 u86 86),Z1325,Z1325⟩,⟨(R u121 Z2128 121),Z5723,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),(R Z6850 u31 31),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 (R u77 Z687 77) 78),(R Z4172 u86 86),(R Z7755 u30 30),(R u78 (R u77 Z687 77) 78)⟩,⟨(R u77 Z1481 77),(R Z5178 u86 86),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u77 Z2336 77),Z6053,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z7047,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z944,Z4344,Z944,Z944⟩,⟨Z1817,Z5362,Z1817,Z1817⟩,⟨(R u128 Z2496 128),Z6386,(R u128 Z2496 128),(R u128 Z2496 128)⟩,⟨Z3385,(R Z7224 u47 47),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R Z7260 u31 31),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4402,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1863 68),Z5402,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2598,Z6469,Z2598,Z2598⟩⟩,⟨⟨Z251,Z3713,Z7477,Z251⟩,⟨Z1182,Z4629,Z1182,Z1182⟩,⟨Z2016,Z5554,Z2016,Z2016⟩,⟨(R u117 Z2751 117),(R Z6702 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z535,Z3874,Z7663,Z535⟩,⟨(R Z1367 u31 31),(R Z5093 u86 86),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2217,Z5802,Z2217,Z2217⟩,⟨(R u121 Z2945 121),(R Z6936 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4226,(R Z7800 u47 47),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5234,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨(R u78 Z2389 78),Z6138,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u128 Z3196 128),(R Z7109 u31 31),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3570,(R Z7402 u31 31),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z4485,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1917 117),Z5445,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2645,(R Z6522 u47 47),Z2645,Z2645⟩⟩,⟨⟨Z334,Z3746,(R (R Z7522 u30 30) u31 31),Z334⟩,⟨(R u57 Z1242 57),Z4667,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2040 56),Z5586,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R (R Z2805 u86 86) u120 120),Z6779,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u4 Z566 4),Z3970,(R Z7697 u31 31),(R u4 Z566 4)⟩,⟨Z1389,(R Z5127 u86 86),Z1389,Z1389⟩,⟨Z2237,Z5846,Z2237,Z2237⟩,⟨(R u57 Z3011 57),Z6986,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z864,Z4266,(R Z7830 u47 47),Z864⟩,⟨Z1735,Z5296,Z1735,Z1735⟩,⟨(R Z2451 u79 79),Z6210,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨(R u128 Z3247 128),(R (R Z7134 u30 30) u47 47),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3614,(R Z7434 u30 30),(R u4 Z156 4)⟩,⟨(R Z1098 u30 30),Z4518,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1954,Z5481,Z1954,Z1954⟩,⟨(R Z2690 u60 60),(R (R Z6558 u30 30) u47 47),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u68 Z372 68),Z3787,(R Z7595 u30 30),(R u68 Z372 68)⟩,⟨Z1290,Z4704,Z1290,Z1290⟩,⟨(R Z2081 u120 120),Z5685,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u117 Z2847 117),Z6814,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R Z4148 u86 86),(R (R Z7733 u30 30) u31 31),(R u78 (R u77 Z635 77) 78)⟩,⟨(R u124 Z1435 124),(R Z5159 u86 86),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2295,Z5998,Z2295,Z2295⟩,⟨(R u128 (R u124 Z3084 124) 128),(R Z7019 u47 47),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R Z915 u86 86),Z4308,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1791,Z5332,Z1791,Z1791⟩,⟨Z2484,Z6334,Z2484,Z2484⟩,⟨Z3351,Z7191,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3674,(R Z7457 u31 31),(R u68 Z173 68)⟩,⟨Z1160,Z4594,Z1160,Z1160⟩,⟨Z1975,Z5523,Z1975,Z1975⟩,⟨(R u53 Z2731 53),Z6622,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z3828,(R Z7645 u30 30),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1330,(R Z5067 u86 86),Z1330,Z1330⟩,⟨(R u42 Z2147 42),Z5731,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u57 Z2926 57),Z6865,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4184 u86 86),(R (R Z7763 u30 30) u47 47),(R u78 Z691 78)⟩,⟨(R u78 Z1532 78),(R Z5186 u86 86),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u42 Z2349 42),(R Z6062 u30 30),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7070,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z954,Z4352,Z954,Z954⟩,⟨(R u4 Z1827 4),Z5368,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u128 Z2500 128),(R Z6410 u30 30),(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3425,Z7231,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R Z7239 u31 31),(R u1 Z8 1)⟩,⟨Z966,Z4374,Z966,Z966⟩,⟨(R u4 Z1836 4),Z5385,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6426,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z182 1),Z3683,Z7464,(R u1 Z182 1)⟩,⟨Z1166,Z4600,Z1166,Z1166⟩,⟨(R Z1998 u47 47),Z5530,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2738 117),Z6646,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3833,(R Z7650 u30 30),(R u78 Z472 78)⟩,⟨Z1337,(R Z5076 u86 86),Z1337,Z1337⟩,⟨(R u42 Z2154 42),Z5741,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u121 Z2932 121),Z6879,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z696 78),Z4190,(R (R Z7779 u31 31) u47 47),(R u78 Z696 78)⟩,⟨Z1590,Z5202,Z1590,Z1590⟩,⟨Z2356,Z6082,Z2356,Z2356⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7076,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z7267,(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z4416,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z5411,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2605,Z6478,Z2605,Z2605⟩⟩,⟨⟨Z281,Z3725,Z7484,Z281⟩,⟨(R u56 (R u32 Z1197 32) 56),Z4644,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨Z2024,Z5561,Z2024,Z2024⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6727,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R Z545 u79 79),Z3879,Z7673,(R Z545 u79 79)⟩,⟨Z1373,(R Z5100 u86 86),Z1373,Z1373⟩,⟨Z2223,Z5818,Z2223,Z2223⟩,⟨(R u57 (R u42 Z2954 42) 57),Z6942,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z799 78),Z4233,(R Z7809 u47 47),(R u78 Z799 78)⟩,⟨(R u1 Z1663 1),Z5256,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z6154,Z2429,Z2429⟩,⟨Z3209,(R Z7115 u47 47),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3583,(R Z7414 u31 31),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1038 53),Z4491,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1933,Z5452,Z1933,Z1933⟩,⟨Z2659,(R Z6537 u30 30),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z345 4),Z3761,(R Z7535 u31 31),(R u4 Z345 4)⟩,⟨(R u121 Z1265 121),Z4674,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2057,Z5661,Z2057,Z2057⟩,⟨(R u56 (R u53 Z2810 53) 56),(R Z6784 u31 31),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4130 u86 86),(R Z7703 u31 31),(R u68 Z583 68)⟩,⟨Z1394,(R Z5133 u86 86),Z1394,Z1394⟩,⟨Z2242,Z5868,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R Z6998 u30 30) u47 47),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z882,Z4284,(R Z7840 u47 47),Z882⟩,⟨(R Z1762 u106 106),Z5305,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2467,Z6294,Z2467,Z2467⟩,⟨(R u128 (R (R Z3314 u96 96) u120 120) 128),(R Z7141 u31 31),(R u128 (R (R Z3314 u96 96) u120 120) 128),(R u128 (R (R Z3314 u96 96) u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3619,Z7442,(R u68 Z162 68)⟩,⟨Z1129,Z4528,Z1129,Z1129⟩,⟨Z1963,Z5488,Z1963,Z1963⟩,⟨(R u124 Z2706 124),(R Z6578 u31 31),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z384,Z3794,(R Z7615 u47 47),Z384⟩,⟨(R Z1310 u30 30),Z4730,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u57 Z2095 57),Z5692,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u56 Z2881 56) u64 64),Z6825,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z680 77) 78),(R Z4161 u86 86),(R (R (R Z7738 u30 30) u31 31) u47 47),(R u78 (R u77 Z680 77) 78)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u31 31),(R Z5167 u86 86),(R (R (R Z1470 u13 13) u30 30) u31 31),(R (R (R Z1470 u13 13) u30 30) u31 31)⟩,⟨(R (R Z2321 u13 13) u47 47),(R Z6018 u47 47),(R (R Z2321 u13 13) u47 47),(R (R Z2321 u13 13) u47 47)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z7028 u47 47),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z930,Z4324,Z930,Z930⟩,⟨Z1803,Z5352,Z1803,Z1803⟩,⟨Z2489,Z6358,Z2489,Z2489⟩,⟨Z3359,Z7197,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3493,Z7246,(R u1 Z15 1)⟩,⟨Z970,Z4386,Z970,Z970⟩,⟨(R u68 Z1851 68),Z5391,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6453 u30 30),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z213 65),Z3690,Z7469,(R u65 Z213 65)⟩,⟨Z1175,Z4616,Z1175,Z1175⟩,⟨Z2004,Z5535,Z2004,Z2004⟩,⟨(R u117 Z2742 117),Z6666,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u15 Z499 15),Z3840,(R Z7655 u31 31),(R u15 Z499 15)⟩,⟨Z1341,(R Z5081 u86 86),Z1341,Z1341⟩,⟨(R u42 Z2161 42),Z5752,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u121 Z2937 121),(R Z6898 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u15 Z710 15),Z4198,(R Z7785 u31 31),(R u15 Z710 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5220,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u42 Z2365 42),Z6110,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R Z3179 u64 64),Z7080,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R Z7275 u47 47),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4420,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1903 117),Z5422,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2610,(R Z6493 u30 30),Z2610,Z2610⟩⟩,⟨⟨Z304,Z3733,(R Z7503 u31 31),Z304⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z4648,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2028,Z5567,Z2028,Z2028⟩,⟨(R u53 Z2760 53),Z6740,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3883,(R Z7679 u47 47),(R u4 Z554 4)⟩,⟨Z1378,(R Z5106 u86 86),Z1378,Z1378⟩,⟨Z2228,Z5827,Z2228,Z2228⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6965,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4248,Z7818,(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5266,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2438,Z6178,Z2438,Z2438⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7124,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3589,(R Z7425 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),Z4506,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1941,Z5458,Z1941,Z1941⟩,⟨Z2665,(R Z6545 u30 30),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z352 4),Z3776,Z7562,(R u4 Z352 4)⟩,⟨(R u121 Z1274 121),Z4687,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2065,Z5674,Z2065,Z2065⟩,⟨(R u53 Z2820 53),Z6788,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4135 u86 86),(R Z7715 u47 47),(R u68 Z590 68)⟩,⟨(R u32 Z1405 32),(R Z5140 u86 86),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2267 u60 60),Z5970,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3036 121),(R Z7005 u31 31),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z892,Z4288,Z892,Z892⟩,⟨Z1773,Z5318,Z1773,Z1773⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z6310 u30 30),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3641,(R Z7449 u30 30),(R u68 Z166 68)⟩,⟨Z1141,Z4536,Z1141,Z1141⟩,⟨Z1968,Z5494,Z1968,Z1968⟩,⟨(R u53 Z2722 53),(R (R Z6590 u31 31) u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z3803,(R Z7633 u30 30),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1317,(R Z5058 u86 86),Z1317,Z1317⟩,⟨(R u121 Z2123 121),Z5701,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),(R (R Z6839 u30 30) u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 (R u77 Z684 77) 78),(R Z4166 u86 86),(R (R Z7745 u30 30) u47 47),(R u78 (R u77 Z684 77) 78)⟩,⟨Z1474,(R Z5173 u86 86),Z1474,Z1474⟩,⟨(R u77 Z2328 77),Z6042,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨(R u124 Z3093 124),Z7042,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z941,Z4338,Z941,Z941⟩,⟨Z1814,Z5357,Z1814,Z1814⟩,⟨Z2493,Z6370,Z2493,Z2493⟩,⟨Z3378,(R Z7206 u31 31),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R (R Z7254 u30 30) u47 47),(R u65 Z22 65)⟩,⟨(R u4 Z980 4),Z4396,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1859 68),Z5397,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2581,(R Z6457 u31 31),Z2581,Z2581⟩⟩,⟨⟨Z228,Z3708,Z7474,Z228⟩,⟨Z1179,Z4624,Z1179,Z1179⟩,⟨Z2010,Z5541,Z2010,Z2010⟩,⟨(R u117 Z2748 117),Z6682,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z517,Z3866,Z7660,Z517⟩,⟨Z1361,(R Z5088 u86 86),Z1361,Z1361⟩,⟨(R Z2212 u47 47),Z5796,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2942 121),Z6910,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47),Z4212,(R Z7792 u31 31),(R (R (R u15 (R Z731 u13 13) 15) u31 31) u47 47)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5227,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2382,(R Z6129 u30 30),Z2382,Z2382⟩,⟨(R Z3183 u30 30),Z7091,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3566,(R Z7287 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4479,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1911 117),Z5429,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2634,Z6509,Z2634,Z2634⟩⟩,⟨⟨Z330,Z3739,Z7510,Z330⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z4654,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨(R u56 Z2033 56),Z5576,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2784 117),(R Z6755 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3907,(R Z7691 u30 30),(R u4 Z561 4)⟩,⟨Z1385,(R Z5110 u86 86),Z1385,Z1385⟩,⟨Z2234,Z5841,Z2234,Z2234⟩,⟨(R u121 Z2981 121),Z6976,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4256,(R Z7824 u47 47),(R u65 Z851 65)⟩,⟨Z1712,Z5286,Z1712,Z1712⟩,⟨Z2448,(R Z6198 u31 31),Z2448,Z2448⟩,⟨(R u128 Z3244 128),(R Z7131 u30 30),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3595,Z7430,(R u4 Z153 4)⟩,⟨Z1088,Z4510,Z1088,Z1088⟩,⟨Z1949,Z5475,Z1949,Z1949⟩,⟨(R u56 Z2673 56),(R Z6553 u30 30),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u68 Z366 68),Z3783,Z7576,(R u68 Z366 68)⟩,⟨(R u121 Z1280 121),Z4701,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2078,Z5680,Z2078,Z2078⟩,⟨(R u117 Z2844 117),Z6794,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u78 (R u77 Z632 77) 78),(R Z4143 u86 86),(R Z7724 u47 47),(R u78 (R u77 Z632 77) 78)⟩,⟨(R u124 Z1424 124),(R Z5147 u86 86),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u124 Z2285 124),(R Z5989 u30 30),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 Z3040 121),(R Z7013 u47 47),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z911 u86 86),Z4294,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1788,Z5326,Z1788,Z1788⟩,⟨Z2481,Z6322,Z2481,Z2481⟩,⟨Z3337,(R Z7167 u47 47),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3651,(R Z7454 u31 31),(R u68 Z170 68)⟩,⟨(R Z1154 u31 31),Z4552,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z1972,Z5502,Z1972,Z1972⟩,⟨(R u53 Z2726 53),Z6610,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3823,Z7641,(R u65 Z427 65)⟩,⟨Z1326,(R Z5064 u86 86),Z1326,Z1326⟩,⟨(R Z2131 u106 106),Z5725,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2920 57),(R Z6852 u31 31),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 (R u77 Z688 77) 78),(R Z4181 u86 86),(R (R Z7756 u30 30) u47 47),(R u78 (R u77 Z688 77) 78)⟩,⟨(R u77 Z1485 77),(R Z5181 u86 86),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨(R u77 Z2339 77),Z6054,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z7048,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨Z945,Z4346,Z945,Z945⟩,⟨Z1818,Z5365,Z1818,Z1818⟩,⟨(R u128 Z2497 128),Z6394,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3413,(R Z7228 u30 30),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3530,(R Z7261 u31 31),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4404,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1864 68),Z5403,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2599,Z6470,Z2599,Z2599⟩⟩,⟨⟨(R Z254 u14 14),Z3716,Z7479,(R Z254 u14 14)⟩,⟨(R u32 Z1184 32),Z4632,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2018,Z5557,Z2018,Z2018⟩,⟨(R u117 Z2752 117),Z6716,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3875,(R Z7664 u47 47),(R Z540 u79 79)⟩,⟨Z1368,(R Z5094 u86 86),Z1368,Z1368⟩,⟨Z2219,Z5805,Z2219,Z2219⟩,⟨Z2946,(R Z6937 u31 31),Z2946,Z2946⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4228,Z7803,(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5247,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R u78 Z2390 78),Z6142,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u128 Z3197 128),Z7110,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3574,Z7405,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1030 53),Z4486,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1924,Z5446,Z1924,Z1924⟩,⟨Z2647,Z6526,Z2647,Z2647⟩⟩,⟨⟨(R u4 Z335 4),Z3756,(R Z7525 u30 30),(R u4 Z335 4)⟩,⟨(R u57 Z1248 57),Z4668,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2044 56),Z5654,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2806,Z6780,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z574 68),(R Z4122 u86 86),(R Z7699 u31 31),(R u68 Z574 68)⟩,⟨Z1390,(R Z5129 u86 86),Z1390,Z1390⟩,⟨Z2238,Z5852,Z2238,Z2238⟩,⟨(R u57 Z3012 57),(R Z6989 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z871,Z4268,(R Z7834 u47 47),Z871⟩,⟨Z1744,Z5297,Z1744,Z1744⟩,⟨(R Z2452 u79 79),Z6213,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3263,(R Z7137 u31 31),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3615,(R Z7435 u31 31),(R u4 Z157 4)⟩,⟨Z1099,Z4520,Z1099,Z1099⟩,⟨Z1957,Z5482,Z1957,Z1957⟩,⟨(R u124 Z2694 124),(R Z6561 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z373 68),Z3789,(R Z7599 u31 31),(R u68 Z373 68)⟩,⟨Z1291,Z4705,Z1291,Z1291⟩,⟨(R Z2082 u120 120),Z5686,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2848 117),(R Z6819 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u77 Z644 77),(R Z4154 u86 86),(R (R Z7734 u30 30) u31 31),(R u77 Z644 77)⟩,⟨(R u124 Z1436 124),(R Z5163 u86 86),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2316 u47 47),Z6002,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7022,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z916 u86 86),Z4310,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1792,Z5333,Z1792,Z1792⟩,⟨Z2485,(R Z6338 u47 47),Z2485,Z2485⟩,⟨Z3352,(R Z7192 u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3675,(R (R Z7458 u31 31) u47 47),(R u68 Z174 68)⟩,⟨Z1161,Z4596,Z1161,Z1161⟩,⟨Z1976,Z5524,Z1976,Z1976⟩,⟨(R u53 Z2732 53),Z6630,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z440,Z3829,(R Z7646 u30 30),Z440⟩,⟨Z1331,(R Z5071 u86 86),Z1331,Z1331⟩,⟨(R u42 Z2148 42),Z5732,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u57 Z2927 57),Z6869,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4185 u86 86),(R (R Z7766 u30 30) u47 47),(R u78 Z692 78)⟩,⟨Z1533,(R Z5192 u86 86),Z1533,Z1533⟩,⟨Z2350,Z6070,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7071,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z956,Z4362,Z956,Z956⟩,⟨(R u4 Z1828 4),Z5371,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2502,(R Z6414 u31 31),Z2502,Z2502⟩,⟨Z3427,Z7232,Z3427,Z3427⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3467,Z7242,(R u1 Z12 1)⟩,⟨Z967,Z4376,Z967,Z967⟩,⟨(R u4 Z1837 4),Z5388,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6430,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3684,(R Z7465 u47 47),(R u65 Z202 65)⟩,⟨Z1169,Z4604,Z1169,Z1169⟩,⟨Z2000,Z5531,Z2000,Z2000⟩,⟨(R u117 Z2739 117),Z6654,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3835,(R Z7652 u31 31),(R u78 Z478 78)⟩,⟨Z1338,(R Z5077 u86 86),Z1338,Z1338⟩,⟨(R u42 Z2156 42),Z5742,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u121 Z2933 121),Z6886,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z697 78),Z4192,(R Z7782 u31 31),(R u78 Z697 78)⟩,⟨Z1592,Z5206,Z1592,Z1592⟩,⟨(R u42 Z2359 42),(R Z6090 u47 47),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7077,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,Z7268,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z4417,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),Z5417,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2607,(R Z6481 u47 47),Z2607,Z2607⟩⟩,⟨⟨(R u15 Z289 15),Z3729,(R Z7486 u47 47),(R u15 Z289 15)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z4645,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨Z2025,Z5564,Z2025,Z2025⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6733,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z546,Z3880,Z7674,Z546⟩,⟨Z1374,(R Z5101 u86 86),Z1374,Z1374⟩,⟨Z2224,Z5821,Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z6943 u47 47),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4234,Z7810,(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1689 65),Z5257,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2432,(R Z6158 u47 47),Z2432,Z2432⟩,⟨Z3211,(R Z7119 u31 31),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3585,(R Z7420 u47 47),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),Z4493,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1935,Z5453,Z1935,Z1935⟩,⟨Z2660,(R Z6538 u30 30),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z346 4),Z3762,(R Z7537 u31 31),(R u4 Z346 4)⟩,⟨(R u121 Z1268 121),Z4676,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2058,Z5662,Z2058,Z2058⟩,⟨(R u53 Z2817 53),Z6785,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4132 u86 86),Z7706,(R u68 Z586 68)⟩,⟨(R u32 Z1395 32),(R Z5136 u86 86),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u42 Z2243 42),(R Z5914 u30 30),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7002 u31 31),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z885,Z4285,(R Z7843 u47 47),Z885⟩,⟨(R Z1763 u106 106),Z5312,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2469,Z6298,Z2469,Z2469⟩,⟨Z3317,(R (R Z7142 u31 31) u47 47),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3620,(R (R Z7444 u30 30) u31 31),(R u68 Z163 68)⟩,⟨Z1130,Z4530,Z1130,Z1130⟩,⟨Z1964,Z5489,Z1964,Z1964⟩,⟨(R u124 Z2707 124),(R Z6582 u31 31),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z387,Z3799,Z7619,Z387⟩,⟨(R Z1313 u30 30),Z4731,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u57 Z2100 57),Z5696,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u56 Z2883 56) u64 64),(R Z6829 u30 30),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R Z4162 u86 86),(R (R Z7739 u30 30) u31 31),(R u78 (R u77 Z681 77) 78)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u31 31),(R Z5170 u86 86),(R (R (R Z1471 u13 13) u30 30) u31 31),(R (R (R Z1471 u13 13) u30 30) u31 31)⟩,⟨Z2322,Z6022,Z2322,Z2322⟩,⟨(R u128 (R u124 Z3090 124) 128),(R Z7031 u47 47),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z935,Z4326,Z935,Z935⟩,⟨Z1805,Z5354,Z1805,Z1805⟩,⟨(R u128 Z2490 128),(R Z6361 u30 30),(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3372,Z7198,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R (R Z7248 u30 30) u31 31),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z4388,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1853 68),Z5392,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2560,(R Z6454 u30 30),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z214 65),Z3691,Z7470,(R u65 Z214 65)⟩,⟨Z1176,Z4618,Z1176,Z1176⟩,⟨Z2005,Z5536,Z2005,Z2005⟩,⟨(R u117 Z2744 117),Z6673,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z500 15),Z3841,(R Z7656 u31 31),(R u15 Z500 15)⟩,⟨Z1343,(R Z5082 u86 86),Z1343,Z1343⟩,⟨Z2189,Z5789,Z2189,Z2189⟩,⟨(R u121 Z2938 121),Z6902,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47),Z4200,(R Z7787 u31 31),(R (R (R u15 (R Z728 u13 13) 15) u31 31) u47 47)⟩,⟨(R Z1601 u96 96),Z5223,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2372 u14 14),Z6118,(R Z2372 u14 14),(R Z2372 u14 14)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7083,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3543,Z7279,Z35⟩,⟨(R u68 Z1012 68),Z4470,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1905 117),Z5423,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2611,(R Z6494 u30 30),Z2611,Z2611⟩⟩,⟨⟨Z317,Z3735,Z7504,Z317⟩,⟨(R (R Z1231 u86 86) u120 120),Z4650,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2029,Z5570,Z2029,Z2029⟩,⟨(R u53 Z2761 53),Z6742,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3884,Z7680,(R u4 Z555 4)⟩,⟨Z1379,(R Z5107 u86 86),Z1379,Z1379⟩,⟨Z2230,Z5830,Z2230,Z2230⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6968 u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z843 65),Z4250,Z7819,(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5278,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2439,Z6182,Z2439,Z2439⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7126,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3591,Z7426,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),Z4507,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1942,Z5459,Z1942,Z1942⟩,⟨Z2666,(R Z6546 u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z353 4),Z3778,Z7567,(R u4 Z353 4)⟩,⟨(R u121 Z1276 121),Z4688,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,Z5675,Z2067,Z2067⟩,⟨(R u53 Z2821 53),Z6789,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4136 u86 86),Z7719,(R u68 Z592 68)⟩,⟨(R u32 Z1406 32),(R Z5141 u86 86),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u124 Z2274 124),Z5974,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 Z3037 121),(R (R Z7006 u31 31) u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z894,Z4290,Z894,Z894⟩,⟨Z1779,Z5320,Z1779,Z1779⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6314 u31 31),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3327,(R Z7155 u47 47),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3642,(R (R Z7450 u30 30) u47 47),(R u68 Z167 68)⟩,⟨(R Z1150 u31 31),Z4546,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1969,Z5497,Z1969,Z1969⟩,⟨(R u53 Z2723 53),(R Z6594 u31 31),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3805,(R Z7634 u31 31),(R u65 Z421 65)⟩,⟨Z1319,(R Z5059 u86 86),Z1319,Z1319⟩,⟨(R u121 Z2125 121),Z5707,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R (R Z6845 u30 30) u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 (R u77 Z685 77) 78),(R Z4169 u86 86),(R (R Z7751 u30 30) u47 47),(R u78 (R u77 Z685 77) 78)⟩,⟨(R u77 Z1476 77),(R Z5176 u86 86),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u77 Z2330 77),Z6046,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨(R u124 Z3094 124),(R Z7044 u31 31),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z942,Z4340,Z942,Z942⟩,⟨Z1815,Z5358,Z1815,Z1815⟩,⟨(R u128 Z2494 128),Z6377,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3380,(R Z7217 u30 30),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z7257 u31 31),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z4398,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1860 68),Z5398,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2582,(R Z6458 u31 31),Z2582,Z2582⟩⟩,⟨⟨(R Z249 u14 14),Z3710,Z7475,(R Z249 u14 14)⟩,⟨Z1180,Z4626,Z1180,Z1180⟩,⟨Z2011,Z5552,Z2011,Z2011⟩,⟨(R u117 Z2749 117),(R Z6690 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z523,Z3868,Z7661,Z523⟩,⟨(R Z1363 u31 31),(R Z5090 u86 86),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2215 u47 47),Z5800,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2943 121),(R Z6914 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z758,Z4220,(R (R Z7794 u31 31) u47 47),Z758⟩,⟨(R u32 Z1623 32),Z5228,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u78 Z2383 78),(R Z6130 u30 30),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7093,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3568,(R Z7290 u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1018,Z4480,Z1018,Z1018⟩,⟨(R u117 Z1913 117),Z5430,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2635,Z6510,Z2635,Z2635⟩⟩,⟨⟨(R Z332 u79 79),Z3741,Z7518,(R Z332 u79 79)⟩,⟨Z1235,Z4656,Z1235,Z1235⟩,⟨(R u56 Z2036 56),Z5579,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2785 117),Z6756,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3930,(R (R Z7694 u30 30) u47 47),(R u4 Z563 4)⟩,⟨Z1386,(R Z5113 u86 86),Z1386,Z1386⟩,⟨Z2235,Z5842,Z2235,Z2235⟩,⟨Z2999,(R Z6979 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z854 65),Z4258,Z7825,(R u65 Z854 65)⟩,⟨(R u42 Z1720 42),Z5290,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2449 u79 79),Z6202,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨(R u128 Z3245 128),(R Z7132 u30 30),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3596,(R Z7431 u47 47),(R u4 Z154 4)⟩,⟨Z1095,Z4511,Z1095,Z1095⟩,⟨Z1950,Z5476,Z1950,Z1950⟩,⟨(R u56 Z2678 56),(R Z6554 u30 30),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u68 Z367 68),Z3784,Z7586,(R u68 Z367 68)⟩,⟨Z1282,Z4702,Z1282,Z1282⟩,⟨(R Z2079 u120 120),Z5681,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2845 117),Z6800,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 (R u77 Z633 77) 78),(R Z4144 u86 86),(R Z7727 u47 47),(R u78 (R u77 Z633 77) 78)⟩,⟨(R u124 Z1429 124),(R Z5157 u86 86),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u124 Z2287 124),(R Z5990 u30 30),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u121 Z3041 121),Z7016,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R Z913 u86 86),Z4306,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1789,Z5328,Z1789,Z1789⟩,⟨Z2482,Z6326,Z2482,Z2482⟩,⟨Z3339,Z7168,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3671,(R Z7455 u31 31),(R u68 Z171 68)⟩,⟨Z1157,Z4590,Z1157,Z1157⟩,⟨Z1973,Z5508,Z1973,Z1973⟩,⟨(R u53 Z2728 53),Z6614,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3826,(R (R Z7643 u30 30) u31 31),(R u65 Z428 65)⟩,⟨Z1328,(R Z5065 u86 86),Z1328,Z1328⟩,⟨(R u42 Z2140 42),Z5727,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2921 57),(R Z6860 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4182 u86 86),(R Z7759 u30 30),(R u78 Z689 78)⟩,⟨(R u77 Z1487 77),(R Z5182 u86 86),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2342,Z6058,Z2342,Z2342⟩,⟨(R u124 Z3098 124),(R Z7050 u47 47),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z948,Z4350,Z948,Z948⟩,⟨(R u4 Z1822 4),Z5366,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2498,Z6402,Z2498,Z2498⟩,⟨Z3417,(R Z7229 u31 31),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R (R Z7262 u31 31) u47 47),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z4413,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1871,Z5406,Z1871,Z1871⟩,⟨Z2600,Z6471,Z2600,Z2600⟩⟩,⟨⟨(R u78 Z263 78),Z3719,(R Z7480 u47 47),(R u78 Z263 78)⟩,⟨(R u56 Z1186 56),Z4641,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2021,Z5558,Z2021,Z2021⟩,⟨Z2753,Z6719,Z2753,Z2753⟩⟩,⟨⟨(R Z541 u79 79),Z3876,Z7665,(R Z541 u79 79)⟩,⟨Z1369,(R Z5095 u86 86),Z1369,Z1369⟩,⟨Z2220,Z5809,Z2220,Z2220⟩,⟨(R u57 Z2951 57),Z6938,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4229,Z7804,(R u32 Z777 32)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5249,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R u78 Z2394 78),Z6145,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u128 Z3198 128),Z7112,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3575,(R Z7408 u47 47),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z4487,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1926,Z5447,Z1926,Z1926⟩,⟨Z2648,(R (R Z6533 u30 30) u31 31),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z339 4),Z3758,(R (R Z7528 u30 30) u47 47),(R u4 Z339 4)⟩,⟨(R u57 Z1250 57),Z4670,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u56 Z2046 56),Z5655,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6781,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4124 u86 86),(R Z7700 u31 31),(R u68 Z577 68)⟩,⟨Z1391,(R Z5130 u86 86),Z1391,Z1391⟩,⟨Z2239,Z5855,Z2239,Z2239⟩,⟨(R u57 Z3013 57),Z6990,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z875,Z4270,Z7835,Z875⟩,⟨Z1750,Z5298,Z1750,Z1750⟩,⟨(R Z2453 u79 79),Z6218,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨(R u128 (R u124 Z3291 124) 128),(R Z7138 u31 31),(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3616,Z7438,(R u4 Z158 4)⟩,⟨(R Z1100 u30 30),Z4522,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1959,Z5483,Z1959,Z1959⟩,⟨Z2696,(R Z6562 u30 30),Z2696,Z2696⟩⟩,⟨⟨(R u68 Z377 68),Z3791,(R Z7601 u31 31),(R u68 Z377 68)⟩,⟨Z1296,Z4706,Z1296,Z1296⟩,⟨Z2083,Z5687,Z2083,Z2083⟩,⟨(R u56 Z2865 56),Z6821,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u77 Z645 77),(R Z4156 u86 86),(R (R Z7735 u30 30) u31 31),(R u77 Z645 77)⟩,⟨(R Z1441 u96 96),(R Z5164 u86 86),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2318 u13 13) u47 47),Z6006,(R (R Z2318 u13 13) u47 47),(R (R Z2318 u13 13) u47 47)⟩,⟨(R u124 Z3086 124),Z7023,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z917,Z4312,Z917,Z917⟩,⟨Z1796,Z5334,Z1796,Z1796⟩,⟨(R u128 Z2486 128),Z6342,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3353,(R Z7193 u31 31),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z175,Z3677,(R Z7459 u31 31),Z175⟩,⟨Z1163,Z4597,Z1163,Z1163⟩,⟨Z1977,Z5525,Z1977,Z1977⟩,⟨(R u53 Z2735 53),Z6634,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u42 Z450 42),Z3830,(R Z7647 u30 30),(R u42 Z450 42)⟩,⟨Z1334,(R Z5072 u86 86),Z1334,Z1334⟩,⟨(R u42 Z2149 42),Z5733,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u57 Z2928 57),(R Z6871 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4186 u86 86),(R Z7771 u31 31),(R u78 Z693 78)⟩,⟨(R u78 Z1536 78),Z5196,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2351,Z6074,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7072 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z958,Z4363,Z958,Z958⟩,⟨(R u4 Z1831 4),Z5372,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6418,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3428,Z7233,Z3428,Z3428⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3488,Z7243,(R u1 Z13 1)⟩,⟨Z968,Z4378,Z968,Z968⟩,⟨(R u4 Z1838 4),Z5389,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6434,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u77 (R u65 Z206 65) 77),Z3686,Z7466,(R u77 (R u65 Z206 65) 77)⟩,⟨Z1172,Z4614,Z1172,Z1172⟩,⟨(R Z2001 u47 47),Z5533,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2740 117),Z6658,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3837,(R Z7653 u31 31),(R Z490 u106 106)⟩,⟨Z1339,(R Z5079 u86 86),Z1339,Z1339⟩,⟨(R u42 Z2157 42),Z5745,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u121 Z2934 121),(R Z6892 u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4194,(R Z7783 u31 31),(R u78 Z698 78)⟩,⟨Z1594,Z5215,Z1594,Z1594⟩,⟨(R u42 Z2360 42),(R Z6092 u47 47),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7078,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3539,(R Z7269 u47 47),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z4418,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1891 53),Z5419,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2608,(R Z6482 u47 47),Z2608,Z2608⟩⟩,⟨⟨(R u15 Z295 15),Z3730,Z7501,(R u15 Z295 15)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z4646,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z2026,Z5565,Z2026,Z2026⟩,⟨(R u53 Z2758 53),Z6734,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3881,(R Z7675 u47 47),(R u4 Z548 4)⟩,⟨Z1375,(R Z5103 u86 86),Z1375,Z1375⟩,⟨Z2225,Z5822,Z2225,Z2225⟩,⟨(R u57 (R u42 Z2956 42) 57),Z6947,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4236,(R Z7812 u47 47),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5260,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2433,Z6162,Z2433,Z2433⟩,⟨(R (R Z3232 u47 47) u64 64),Z7120,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3586,Z7423,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z4496,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,Z5456,Z1937,Z1937⟩,⟨Z2661,(R Z6541 u30 30),Z2661,Z2661⟩⟩,⟨⟨(R u4 Z347 4),Z3763,Z7540,(R u4 Z347 4)⟩,⟨(R u121 Z1270 121),Z4685,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2060,Z5672,Z2060,Z2060⟩,⟨(R u53 Z2818 53),Z6786,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4133 u86 86),Z7707,(R u68 Z587 68)⟩,⟨(R u32 Z1399 32),(R Z5137 u86 86),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u42 Z2253 42),Z5954,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7003 u31 31),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z887,Z4286,Z7844,Z887⟩,⟨(R Z1764 u106 106),Z5313,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2472,Z6302,Z2472,Z2472⟩,⟨Z3319,(R Z7143 u31 31),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3632,(R Z7447 u30 30),(R u68 Z164 68)⟩,⟨Z1132,Z4532,Z1132,Z1132⟩,⟨Z1966,Z5492,Z1966,Z1966⟩,⟨(R Z2715 u120 120),(R Z6586 u31 31),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3800,(R Z7620 u47 47),(R u1 Z389 1)⟩,⟨Z1315,Z4732,Z1315,Z1315⟩,⟨(R u57 Z2102 57),Z5697,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u56 Z2884 56) u64 64),(R Z6830 u31 31),(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨(R u78 (R u77 Z682 77) 78),(R Z4163 u86 86),(R Z7743 u30 30),(R u78 (R u77 Z682 77) 78)⟩,⟨(R (R Z1472 u13 13) u30 30),(R Z5171 u86 86),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u77 Z2325 77),Z6030,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R Z7034 u47 47),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z938,Z4328,Z938,Z938⟩,⟨Z1808,Z5355,Z1808,Z1808⟩,⟨Z2491,(R Z6362 u30 30),Z2491,Z2491⟩,⟨Z3373,(R Z7199 u47 47),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3498,(R Z7251 u30 30),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),Z4392,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1854 68),Z5395,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2575,(R Z6455 u30 30),Z2575,Z2575⟩⟩,⟨⟨(R u77 (R u65 Z218 65) 77),Z3696,(R Z7471 u47 47),(R u77 (R u65 Z218 65) 77)⟩,⟨Z1177,Z4620,Z1177,Z1177⟩,⟨Z2008,Z5537,Z2008,Z2008⟩,⟨(R u117 Z2745 117),Z6674,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z506 15),Z3854,(R (R Z7657 u31 31) u47 47),(R u15 Z506 15)⟩,⟨Z1349,(R Z5086 u86 86),Z1349,Z1349⟩,⟨Z2198,Z5794,Z2198,Z2198⟩,⟨(R u121 Z2940 121),Z6905,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47),Z4206,(R (R Z7788 u31 31) u47 47),(R (R (R u15 (R Z729 u13 13) 15) u31 31) u47 47)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5224,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2376,Z6122,Z2376,Z2376⟩,⟨(R (R Z3181 u30 30) u64 64),Z7084,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3563,(R Z7280 u47 47),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4472,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1907 117),Z5424,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2613,(R Z6498 u31 31),Z2613,Z2613⟩⟩,⟨⟨(R Z328 u79 79),Z3737,Z7507,(R Z328 u79 79)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z4652,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2030,Z5571,Z2030,Z2030⟩,⟨(R u53 Z2762 53),Z6749,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3885,(R Z7682 u47 47),(R u4 Z557 4)⟩,⟨Z1381,(R Z5108 u86 86),Z1381,Z1381⟩,⟨Z2232,Z5831,Z2232,Z2232⟩,⟨(R u121 Z2977 121),(R Z6972 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4252,(R Z7820 u47 47),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5283,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2441,(R Z6193 u30 30),Z2441,Z2441⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7128 u30 30) u31 31),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3593,Z7428,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1070 u86 86),Z4508,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1945,Z5462,Z1945,Z1945⟩,⟨(R u56 Z2667 56),(R Z6549 u30 30),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u68 Z361 68),Z3780,(R Z7568 u30 30),(R u68 Z361 68)⟩,⟨(R u121 Z1277 121),Z4690,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2071,Z5678,Z2071,Z2071⟩,⟨(R u53 Z2822 53),(R Z6790 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z595,(R Z4141 u86 86),(R Z7720 u47 47),Z595⟩,⟨(R Z1418 u60 60),(R Z5142 u86 86),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2276 124),Z5982,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 Z3038 121),Z7010,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z899,Z4292,Z899,Z899⟩,⟨Z1782,Z5321,Z1782,Z1782⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6316 u31 31),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3331,(R Z7160 u47 47),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3644,(R Z7451 u30 30),(R u68 Z168 68)⟩,⟨(R Z1151 u31 31),Z4548,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z1970,Z5498,Z1970,Z1970⟩,⟨(R u53 Z2724 53),Z6602,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3806,Z7638,(R u65 Z422 65)⟩,⟨Z1322,(R Z5061 u86 86),Z1322,Z1322⟩,⟨(R u121 Z2126 121),Z5718,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),(R Z6848 u31 31),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 (R u77 Z686 77) 78),(R Z4170 u86 86),(R Z7754 u30 30),(R u78 (R u77 Z686 77) 78)⟩,⟨(R u77 Z1479 77),(R Z5177 u86 86),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u77 Z2334 77),Z6050,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z7046,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z943,Z4342,Z943,Z943⟩,⟨Z1816,Z5361,Z1816,Z1816⟩,⟨Z2495,Z6378,Z2495,Z2495⟩,⟨Z3382,Z7220,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R Z7259 u31 31),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z4400,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1862 68),Z5401,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2585,Z6462,Z2585,Z2585⟩⟩,⟨⟨(R Z250 u14 14),Z3712,(R Z7476 u47 47),(R Z250 u14 14)⟩,⟨Z1181,Z4628,Z1181,Z1181⟩,⟨Z2012,Z5553,Z2012,Z2012⟩,⟨(R u117 Z2750 117),Z6694,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z529,Z3873,Z7662,Z529⟩,⟨(R Z1364 u31 31),(R Z5091 u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2216,Z5801,Z2216,Z2216⟩,⟨(R u121 Z2944 121),Z6934,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4224,Z7799,(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5233,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u78 Z2384 78),(R Z6134 u31 31),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u128 Z3195 128),(R Z7108 u30 30),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3569,(R Z7401 u30 30),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z4484,Z1023,Z1023⟩,⟨(R u117 Z1914 117),Z5443,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2639,Z6518,Z2639,Z2639⟩⟩,⟨⟨(R Z333 u79 79),Z3745,Z7520,(R Z333 u79 79)⟩,⟨(R u57 Z1239 57),Z4666,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2038 56),Z5580,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2787 117),(R Z6761 u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3966,(R Z7695 u30 30),(R u4 Z564 4)⟩,⟨Z1388,(R Z5114 u86 86),Z1388,Z1388⟩,⟨Z2236,Z5845,Z2236,Z2236⟩,⟨(R u57 Z3010 57),(R Z6983 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z859,Z4260,(R Z7827 u47 47),Z859⟩,⟨(R u42 Z1729 42),Z5291,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R Z2450 u79 79),Z6206,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 Z3246 128),(R Z7133 u30 30),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3613,Z7432,(R u4 Z155 4)⟩,⟨(R Z1097 u30 30),Z4512,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1951,Z5479,Z1951,Z1951⟩,⟨(R u56 Z2679 56),(R (R Z6557 u30 30) u47 47),(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u68 Z371 68),Z3786,(R (R Z7588 u30 30) u31 31),(R u68 Z371 68)⟩,⟨Z1288,Z4703,Z1288,Z1288⟩,⟨(R Z2080 u120 120),Z5682,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 Z2846 117),Z6812,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u78 (R u77 Z634 77) 78),(R Z4146 u86 86),Z7728,(R u78 (R u77 Z634 77) 78)⟩,⟨(R u124 Z1430 124),(R Z5158 u86 86),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2290 u106 106),(R Z5994 u31 31),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7018,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z914,Z4307,Z914,Z914⟩,⟨Z1790,Z5329,Z1790,Z1790⟩,⟨(R u128 Z2483 128),Z6330,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3341,Z7190,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3672,(R Z7456 u31 31),(R u68 Z172 68)⟩,⟨Z1158,Z4592,Z1158,Z1158⟩,⟨Z1974,Z5521,Z1974,Z1974⟩,⟨(R u53 Z2729 53),(R Z6618 u47 47),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z3827,(R Z7644 u30 30),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1329,(R Z5066 u86 86),Z1329,Z1329⟩,⟨(R u42 Z2143 42),Z5730,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u57 Z2922 57),Z6864,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4183 u86 86),(R (R Z7760 u30 30) u47 47),(R u78 Z690 78)⟩,⟨Z1495,(R Z5185 u86 86),Z1495,Z1495⟩,⟨Z2348,(R Z6061 u30 30),Z2348,Z2348⟩,⟨(R u124 Z3102 124),Z7068,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z950,Z4351,Z950,Z950⟩,⟨(R u4 Z1825 4),Z5367,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u128 Z2499 128),(R Z6409 u30 30),(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3422,Z7230,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,(R Z7263 u31 31),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z4414,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1874 53),Z5407,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2601,Z6474,Z2601,Z2601⟩⟩,⟨⟨(R u78 Z269 78),Z3721,Z7481,(R u78 Z269 78)⟩,⟨(R u56 Z1189 56),Z4642,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2022,Z5559,Z2022,Z2022⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6723,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨Z543,Z3877,(R Z7670 u47 47),Z543⟩,⟨Z1370,(R Z5096 u86 86),Z1370,Z1370⟩,⟨Z2221,Z5816,Z2221,Z2221⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6940,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4230,(R Z7805 u47 47),(R u32 Z778 32)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5250,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R Z2395 u106 106),Z6146,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u128 Z3199 128),Z7113,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨Z88,Z3581,Z7409,Z88⟩,⟨(R u53 Z1033 53),Z4488,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1928,Z5448,Z1928,Z1928⟩,⟨Z2649,(R (R Z6534 u30 30) u31 31),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z340 4),Z3759,(R Z7533 u31 31),(R u4 Z340 4)⟩,⟨(R u57 Z1251 57),Z4672,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u56 Z2050 56),Z5656,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6782,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4126 u86 86),(R Z7701 u31 31),(R u68 Z580 68)⟩,⟨Z1392,(R Z5131 u86 86),Z1392,Z1392⟩,⟨Z2240,Z5856,Z2240,Z2240⟩,⟨(R u57 Z3014 57),(R (R Z6992 u30 30) u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z877,Z4272,(R Z7837 u47 47),Z877⟩,⟨(R Z1760 u106 106),Z5301,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2454,(R Z6222 u47 47),Z2454,Z2454⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7139 u31 31),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3617,Z7439,(R u68 Z160 68)⟩,⟨(R Z1101 u30 30),Z4524,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1961,Z5486,Z1961,Z1961⟩,⟨(R u124 Z2700 124),(R Z6570 u31 31),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z378 68),Z3792,(R (R Z7602 u31 31) u47 47),(R u68 Z378 68)⟩,⟨Z1302,Z4708,Z1302,Z1302⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5688,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u56 Z2878 56),Z6823,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R (R u77 Z651 77) u79 79),(R Z4158 u86 86),(R (R Z7736 u30 30) u31 31),(R (R u77 Z651 77) u79 79)⟩,⟨Z1447,(R Z5165 u86 86),Z1447,Z1447⟩,⟨(R (R Z2319 u13 13) u47 47),Z6010,(R (R Z2319 u13 13) u47 47),(R (R Z2319 u13 13) u47 47)⟩,⟨(R u124 Z3087 124),(R Z7024 u47 47),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z922,Z4314,Z922,Z922⟩,⟨Z1797,Z5338,Z1797,Z1797⟩,⟨Z2487,Z6350,Z2487,Z2487⟩,⟨Z3355,Z7195,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3680,Z7461,(R u1 Z176 1)⟩,⟨Z1164,Z4598,Z1164,Z1164⟩,⟨Z1981,Z5526,Z1981,Z1981⟩,⟨(R u53 Z2736 53),(R Z6642 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u42 Z456 42),Z3831,(R Z7648 u30 30),(R u42 Z456 42)⟩,⟨Z1335,(R Z5073 u86 86),Z1335,Z1335⟩,⟨(R u42 Z2151 42),Z5736,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z2929 57),Z6874,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4187 u86 86),(R Z7772 u31 31),(R u78 Z694 78)⟩,⟨(R u78 Z1545 78),Z5200,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u42 Z2353 42),Z6077,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7073 u31 31),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z961,Z4364,Z961,Z961⟩,⟨(R u4 Z1833 4),Z5383,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6422,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3430,Z7234,Z3430,Z3430⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40312 ok40312)
