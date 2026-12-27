import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s36620 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3293467) (lf 90119) (lf 90119)) (node (lf 11342766243) (lf 123154362794060) (lf 11342766243) (lf 11342766243)) (node (lf 127007486189767) (lf 981886979388571706) (lf 127007486189767) (lf 127007486189767)) (node (lf 65427854647335) (lf 1153002877862707212) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7379454317793767374980) (lf 3211601) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709974640019669132) (lf 11543347244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439662223) (lf 8265123247394833252438) (lf 122609439662223) (lf 122609439662223)) (node (lf 7584211023) (lf 140750106034196) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 3359103) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447573) (lf 131955757547606) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 1022424877485293588) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2072821) (lf 1153030366995988512) (lf 2072821) (lf 2072821))) (node (node (lf 14832378011) (lf 981879285827190828) (lf 14832378011) (lf 14832378011)) (node (lf 103916399583387) (lf 8043618184630142189620) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025195727) (lf 140749300523056) (lf 123710025195727) (lf 123710025195727)) (node (lf 14093884496544902529086) (lf 7674701319752812838968) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 1384615) (lf 1135020364855738446) (lf 1384615) (lf 1384615)) (node (lf 14027399367) (lf 8855419042361449857082) (lf 14027399367) (lf 14027399367)) (node (lf 1974441) (lf 1153035863212032012) (lf 1974441) (lf 1974441))) (node (node (lf 9887652990688889487364) (lf 3359067) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071953479747289230) (lf 123157382692916) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843418129) (lf 9371972930014716657754) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510795824) (lf 1153018271696814102) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10256777027746147745798) (lf 12214902838) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 93694038668630720082395158) (lf 138553766936676) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653068487) (lf 124809334931478) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023607) (lf 122058408493092) (lf 2023607) (lf 2023607))) (node (node (lf 14832607373) (lf 981883683739484212) (lf 14832607373) (lf 14832607373)) (node (lf 16980091061) (lf 8265105214304626065460) (lf 16980091061) (lf 16980091061)) (node (lf 53332287299617) (lf 114361826566224) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249067249) (lf 120959433932868) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1105927) (lf 3227961) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 1135026961925505114) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 1080977167783411788) (lf 6107521035) (lf 6107521035)) (node (lf 1941707) (lf 1153012773601722382) (lf 1941707) (lf 1941707))) (node (node (lf 927820697673220230) (lf 3506533) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 132503030833297) (lf 139650191573046) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360086160) (lf 16845865059) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 958547) (lf 140752387751958) (lf 958547) (lf 958547))) (node (node (lf 2214797333) (lf 15033171973) (lf 2214797333) (lf 2214797333)) (node (lf 135802505322647) (lf 9371783753541599313964) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691792317210438467608) (lf 1022424878290599968) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2007225) (lf 1153025969352065062) (lf 2007225) (lf 2007225))) (node (node (lf 87650737709102135901454371) (lf 100064618446902) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 3825606689) (lf 9372026952319524274228) (lf 3825606689) (lf 3825606689)) (node (lf 141302345474257) (lf 1022425980218163268) (lf 141302345474257) (lf 141302345474257)) (node (lf 3178761) (lf 990910678028714046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598057) (lf 3342661) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 1135032459483644004) (lf 95119232770189) (lf 95119232770189)) (node (lf 12249124497688531337228) (lf 1080990361923141708) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389501029) (lf 140752253468686) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805715085) (lf 3391859) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 15435874380) (lf 12282388627) (lf 12282388627)) (node (lf 981902380672499858) (lf 1022413881966198798) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023635) (lf 1153018272367902752) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 17046683653) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 8855419034664868462636) (lf 12416639145) (lf 12416639145)) (node (lf 121510733439179) (lf 1022418281623388198) (lf 121510733439179) (lf 121510733439179)) (node (lf 1711436586065756268) (lf 1153025970023153712) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 125906229436579) (lf 927843786880041018) (lf 125906229436579) (lf 125906229436579)) (node (lf 5167980613) (lf 9371873831031705026614) (lf 5167980613) (lf 5167980613)) (node (lf 811075) (lf 124809469624400) (lf 811075) (lf 811075)) (node (lf 3178773) (lf 140752388145222) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286731) (lf 3277089) (lf 286731) (lf 286731)) (node (lf 15503646887) (lf 126452897726540) (lf 15503646887) (lf 15503646887)) (node (lf 7896134315035445444742) (lf 1144016568389828666) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 1153009474932572172) (lf 15503777959) (lf 15503777959))) (node (node (lf 2885804043) (lf 3375445) (lf 2885804043) (lf 2885804043)) (node (lf 12819243175) (lf 123156845821996) (lf 12819243175) (lf 12819243175)) (node (lf 8781587041621250719886) (lf 8855446079352376918102) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114734831) (lf 1153035863748902932) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013756563) (lf 3473791) (lf 12013756563) (lf 12013756563)) (node (lf 6936804533563976614036) (lf 125358956118106) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110882003) (lf 140752723279892) (lf 122610110882003) (lf 122610110882003)) (node (lf 16980549813) (lf 140752253616160) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684845197) (lf 1080958477495304236) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029082) (lf 9371783757939645825076) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862863) (lf 1022421581366280248) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304358887615) (lf 990899682509619256) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3457325) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 1026938371845161046) (lf 12416589993) (lf 12416589993)) (node (lf 14564270277) (lf 8855446063959214129210) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 140752253452300) (lf 893003) (lf 893003))) (node (node (lf 95117487743115) (lf 3490139) (lf 95117487743115) (lf 95117487743115)) (node (lf 1450033) (lf 138550545711156) (lf 1450033) (lf 1450033)) (node (lf 101553901283135817486237712) (lf 8486529217773582450784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 140750106050582) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782161559) (lf 622597) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091763) (lf 139653412798566) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571270) (lf 1022424877887946778) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1153029267752779812) (lf 16577781975) (lf 16577781975))) (node (node (lf 990895282853200012) (lf 1026919680013271092) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4228341815) (lf 8855419039062914973748) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212121) (lf 14765490275) (lf 123710025212121) (lf 123710025212121)) (node (lf 17249050849) (lf 122059750867024) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 581639) (lf 3440955) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 1026943869403299936) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 1080983764853276748) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 1153022669206519822) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 3359083) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 119859250413626) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1022413881831981068) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 1153029267081691162) (lf 974899) (lf 974899))) (node (node (lf 5972959257) (lf 15301910628) (lf 5972959257) (lf 5972959257)) (node (lf 9076653869361651925142) (lf 1035922479140929580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 124809335013408) (lf 14564384921) (lf 14564384921)) (node (lf 17248755897) (lf 122060555993126) (lf 17248755897) (lf 17248755897))) (node (node (lf 12013887651) (lf 1026920779524898870) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 8043618185729653817398) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 124809469526084) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293449) (lf 140752388079678) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1384583) (lf 3293511) (lf 1384583) (lf 1384583)) (node (lf 130304007577765) (lf 1080990363466727526) (lf 130304007577765) (lf 130304007577765)) (node (lf 12322920481182758551622) (lf 8043744299713359953998) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389500973) (lf 6789122476433113088020) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027071633) (lf 3539315) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 117661569302606) (lf 1482805) (lf 1482805)) (node (lf 7852466245) (lf 1022425976594284558) (lf 7852466245) (lf 7852466245)) (node (lf 2056371) (lf 990893083829141536) (lf 2056371) (lf 2056371))) (node (node (lf 1270064574753816586) (lf 810742499852582956) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 833265998702641304) (lf 8855446056262632734764) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610245001371) (lf 1022425978204897318) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711436586065756268) (lf 1153030368069730352) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8412490009117514285188) (lf 1035930177802911802) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 109964384813188) (lf 8855401025763917086774) (lf 109964384813188) (lf 109964384813188)) (node (lf 1859779) (lf 124809335472216) (lf 1859779) (lf 1859779)) (node (lf 3293461) (lf 140752254009424) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 138547525812300) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 9298086856935755857978) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 1153022669072302092) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 3424599) (lf 11476770955) (lf 11476770955)) (node (lf 16040583345) (lf 138550008840236) (lf 16040583345) (lf 16040583345)) (node (lf 1712209) (lf 8855473100950141190230) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 140752387735572) (lf 16040911055) (lf 16040911055))) (node (node (lf 3556941843) (lf 98965106622469) (lf 3556941843) (lf 3556941843)) (node (lf 9002857884217955877012) (lf 139652607492186) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653084887) (lf 1022408384944848918) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800663) (lf 7969786163542802956324) (lf 8523800663) (lf 8523800663))) (node (node (lf 12684894357) (lf 1144008871808172039) (lf 12684894357) (lf 12684894357)) (node (lf 103916399665325) (lf 1026919677798481972) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699579599) (lf 124809335210040) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445881521099734106334) (lf 990910677626060856) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 106501) (lf 3375413) (lf 106501) (lf 106501)) (node (lf 3020251171) (lf 1135024762902249558) (lf 3020251171) (lf 3020251171)) (node (lf 1777865) (lf 9298185936127558189114) (lf 1777865) (lf 1777865)) (node (lf 909387) (lf 999881590177972238) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 3408225) (lf 1171471) (lf 1171471)) (node (lf 7583703057) (lf 113261912113206) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595529) (lf 9298194964217533874272) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057660081) (lf 999907978994302998) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7896026202252887867526) (lf 13825515598) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091735) (lf 810742496027377708) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 140752723329050) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249001689) (lf 140752253648932) (lf 17249001689) (lf 17249001689))) (node (node (lf 6509830161) (lf 1080962875541815348) (lf 6509830161) (lf 6509830161)) (node (lf 12819325111) (lf 8486511179185817124916) (lf 12819325111) (lf 12819325111)) (node (lf 123710025179345) (lf 17181728956) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162371) (lf 140751985410136) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 1144037459110920197) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 1035951066443415628) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056395) (lf 1153030365788028942) (lf 2056395) (lf 2056395))) (node (node (lf 5435957261) (lf 3285391) (lf 5435957261) (lf 5435957261)) (node (lf 3959840803) (lf 131953878499386) (lf 3959840803) (lf 3959840803)) (node (lf 679955) (lf 1022424876948422668) (lf 679955) (lf 679955)) (node (lf 111830139851395718072385586) (lf 140752387784730) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416393367) (lf 16107044869) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 8265069181109560524844) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 1022418281489170468) (lf 1794139) (lf 1794139)) (node (lf 1040507) (lf 1153022671488221232) (lf 1040507) (lf 1040507))) (node (node (lf 29140078338083) (lf 1080963975187660854) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161584323) (lf 9297996782744185028662) (lf 14161584323) (lf 14161584323)) (node (lf 8302034753247350751392) (lf 124809335324742) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244301) (lf 1153040265016705092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1384581) (lf 3440973) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 1144040758250029158) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 8855419053356566134862) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175177901) (lf 6493992585651732906004) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 3219847) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530132) (lf 126457662455886) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1531272257321074708) (lf 140754333843470) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 9224480056518695862450) (lf 936852087324147744) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111123) (lf 837764097751072812) (lf 14698111123) (lf 14698111123)) (node (lf 11585104751532957909034) (lf 9372026947921477763116) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224362949183415074970) (lf 103365904982064) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139104127525053) (lf 122060556075056) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1368103) (lf 1135009369739460666) (lf 1368103) (lf 1368103)) (node (lf 125357748953220) (lf 9298140897932261146678) (lf 125357748953220) (lf 125357748953220)) (node (lf 13134604257418382426148) (lf 15235530972) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227927) (lf 140752388292696) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 3825606697) (lf 1008919575289135182) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 8855401027962940342330) (lf 5436416069) (lf 5436416069)) (node (lf 1974501) (lf 1153025967607234572) (lf 1974501) (lf 1974501))) (node (node (lf 11476885643) (lf 3227993) (lf 11476885643) (lf 11476885643)) (node (lf 12819161231) (lf 12080218164) (lf 12819161231) (lf 12819161231)) (node (lf 53331750395977) (lf 9371954915616207143002) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958095) (lf 1153011674626949142) (lf 1958095) (lf 1958095))) (node (node (lf 12147957909) (lf 11543085063) (lf 12147957909) (lf 12147957909)) (node (lf 34638441930791) (lf 138553498501216) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 124807187447830) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986667575) (lf 1153022670682914852) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832607393) (lf 98964972601396) (lf 14832607393) (lf 14832607393)) (node (lf 139100906021037) (lf 8265069185507607035956) (lf 139100906021037) (lf 139100906021037)) (node (lf 1144037465621479630) (lf 107764756799556) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 9408965512754617893054) (lf 936853188714823742) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1155205) (lf 3408183) (lf 1155205) (lf 1155205)) (node (lf 10994520700901422022666) (lf 1026940570868416602) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5302214723) (lf 9372080998813587701818) (lf 5302214723) (lf 5302214723)) (node (lf 614443) (lf 7674566188674247294990) (lf 614443) (lf 614443))) (node (node (lf 1216014781350232070) (lf 3375461) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 16174686381) (lf 125356540198966) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 9298194966416557129828) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419117745) (lf 1153035863883120662) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1677910037) (lf 14630469637) (lf 1677910037) (lf 1677910037)) (node (lf 105015642841255) (lf 819749695282135084) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401673) (lf 1022418281220735008) (lf 5973401673) (lf 5973401673)) (node (lf 2105589) (lf 7674674288259443916838) (lf 2105589) (lf 2105589))) (node (node (lf 123156108083344) (lf 1144013270459334708) (lf 123156108083344) (lf 123156108083344)) (node (lf 139650796044470) (lf 8855464075059188760628) (lf 139650796044470) (lf 139650796044470)) (node (lf 141302345490593) (lf 124809469476926) (lf 141302345490593) (lf 141302345490593)) (node (lf 3416479) (lf 1153029269497610302) (lf 3416479) (lf 3416479)))) (node (node (node (lf 335889) (lf 3547567) (lf 335889) (lf 335889)) (node (lf 97318390292645) (lf 1035953267547095140) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386436) (lf 1035953265466703948) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194661) (lf 990910674807488526) (lf 7584194661) (lf 7584194661))) (node (node (lf 9731956877) (lf 3457393) (lf 9731956877) (lf 9731956877)) (node (lf 12148170915) (lf 14362001484) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 124809469067276) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 7231916398394055458848) (lf 2007251) (lf 2007251))) (node (node (lf 14563877013) (lf 16912449541) (lf 14563877013) (lf 14563877013)) (node (lf 3825639449) (lf 8265105209906579554348) (lf 3825639449) (lf 3825639449)) (node (lf 12765696388194831515674) (lf 1022431475628900388) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2089211) (lf 122058408591408) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414891845003001860) (lf 1144014369970962486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 1026920777310109750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746396616225063072) (lf 1022435876628267088) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3211535) (lf 1153035867104346182) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1646737) (lf 3440975) (lf 1646737) (lf 1646737)) (node (lf 6936768500368374268044) (lf 1144052852877934716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122609573945487) (lf 9371954909019137376334) (lf 122609573945487) (lf 122609573945487)) (node (lf 1135039063399366828) (lf 1153018271562596372) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5570256915) (lf 3441021) (lf 5570256915) (lf 5570256915)) (node (lf 103915996995749) (lf 119861129461846) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 1022418280415428628) (lf 1761367) (lf 1761367)) (node (lf 8389566517) (lf 140750106132512) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983751221386) (lf 927836090298646572) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559987) (lf 8412535051706494795828) (lf 105016045559987) (lf 105016045559987)) (node (lf 16980353243) (lf 1022435874480783408) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513899808129212) (lf 936852088934760504) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10846928731713944436742) (lf 117656804573260) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 98530627489893313900199942) (lf 9371981917422762115126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547813) (lf 17181925598) (lf 16443547813) (lf 16443547813)) (lf 3162395))))) (node (node (node (node (node (lf 155655) (lf 3178785) (lf 155655) (lf 155655)) (node (lf 12282290339) (lf 125353251864652) (lf 12282290339) (lf 12282290339)) (node (lf 118211393151171) (lf 1008908577555447866) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219142) (lf 6493974566855176880140) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1006739467) (lf 3244369) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488437388) (lf 113261241024556) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606491791) (lf 8412697199984778100822) (lf 131406606491791) (lf 131406606491791)) (node (lf 8523735143) (lf 990896381558767636) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 138552827412566) (lf 101716973625493) (lf 101716973625493)) (node (lf 12617969311018801217558) (lf 1022431474555158548) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2007269) (lf 990906277968871456) (lf 2007269) (lf 2007269))) (node (node (lf 10403094669) (lf 1008900883591462956) (lf 10403094669) (lf 10403094669)) (node (lf 105015911276699) (lf 8264979113515059462196) (lf 105015911276699) (lf 105015911276699)) (node (lf 140202833862875) (lf 140754334122032) (lf 140202833862875) (lf 140202833862875)) (node (lf 1720444884832141374) (lf 7969849224932702535736) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1204363) (lf 3375405) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 1144027564110495822) (lf 11879653541) (lf 11879653541)) (node (lf 14564270279) (lf 9298140900131284402234) (lf 14564270279) (lf 14564270279)) (node (lf 1080990369708572840) (lf 990910674673270796) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 9887797105876965343236) (lf 3391835) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176731369614) (lf 125356405981236) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62128917192777) (lf 9371981937213971415130) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792661942320) (lf 846777895082197014) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 84023517546404981246148614) (lf 12214919222) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 139653278580836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122609976533143) (lf 124809469149206) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783975) (lf 140750106165284) (lf 17114783975) (lf 17114783975))) (node (node (lf 846764701211852940) (lf 981883683873701940) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16980091053) (lf 8855401024664405458996) (lf 16980091053) (lf 16980091053)) (node (lf 193520556769360) (lf 124808529936464) (lf 193520556769360) (lf 193520556769360)) (node (lf 17249067233) (lf 140750643232836) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 122887) (lf 3277113) (lf 122887) (lf 122887)) (node (lf 1400995) (lf 1144034161046044762) (lf 1400995) (lf 1400995)) (node (lf 13893198019) (lf 1144027563506122828) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 999895883829346318) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 12482871354) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1080987069898670224) (lf 1022398488668962828) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 958515) (lf 1153018271965249562) (lf 958515) (lf 958515))) (node (node (lf 3825410069) (lf 15033475168) (lf 3825410069) (lf 3825410069)) (node (lf 135801968320663) (lf 927836086473424940) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272279) (lf 1022425977802244128) (lf 15101272279) (lf 15101272279)) (node (lf 16443449529) (lf 1153030367398641702) (lf 16443449529) (lf 16443449529))) (node (node (lf 11208532131) (lf 927841587856785462) (lf 11208532131) (lf 11208532131)) (node (lf 175926021652528) (lf 9372080995515052818484) (lf 175926021652528) (lf 175926021652528)) (node (lf 123709890896033) (lf 1022431477776384068) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211529) (lf 1153040264614051902) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 1144039658604183652) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 1144040757645852748) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 140752387686414) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 3424627) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 16107044940) (lf 12550824099) (lf 12550824099)) (node (lf 5973368901) (lf 103363623280654) (lf 5973368901) (lf 5973368901)) (node (lf 2023603) (lf 846777895753285664) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 17046741118) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639129) (lf 9298140892434703007788) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439131) (lf 103365233893414) (lf 121510733439131) (lf 121510733439131)) (node (lf 1711436586065756268) (lf 7674728336952530599984) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 99517413531813) (lf 981886982408585274) (lf 99517413531813) (lf 99517413531813)) (node (lf 6778593349) (lf 8265105215404137693238) (lf 6778593349) (lf 6778593349)) (node (lf 811043) (lf 140751447810128) (lf 811043) (lf 811043)) (node (lf 3195157) (lf 990910679236673616) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548875) (lf 3326241) (lf 548875) (lf 548875)) (node (lf 8486322021408760414342) (lf 131950321729612) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486430125394151096454) (lf 8043708259921224646714) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 7674638245168773726220) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 2885902347) (lf 3424597) (lf 2885902347) (lf 2885902347)) (node (lf 11879637135) (lf 125355869110316) (lf 11879637135) (lf 11879637135)) (node (lf 8781650092566125297806) (lf 9371954913417183887446) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194319) (lf 1153040261795479572) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161240211) (lf 3506559) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 126458467762266) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 140754333892628) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547829) (lf 140752387833888) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832328845) (lf 1135001673023848492) (lf 14832328845) (lf 14832328845)) (node (lf 9224227824150619963546) (lf 927840484519936052) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245099727) (lf 1022424879901212728) (lf 122610245099727) (lf 122610245099727)) (node (lf 141304358756543) (lf 990906279579484216) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597587) (lf 3522861) (lf 1597587) (lf 1597587)) (node (lf 1450153) (lf 1035945571099918422) (lf 1450153) (lf 1450153)) (node (lf 1646789) (lf 9298167921729048674362) (lf 1646789) (lf 1646789)) (node (lf 892971) (lf 140752387670028) (lf 892971) (lf 892971))) (node (node (lf 11610988683) (lf 3539291) (lf 11610988683) (lf 11610988683)) (node (lf 3288703017) (lf 139650057355316) (lf 3288703017) (lf 3288703017)) (node (lf 101553901350691461298454544) (lf 8855464099248444571744) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175177937) (lf 7674701301061115166742) (lf 16175177937) (lf 16175177937))) (node (node (lf 118209782145171) (lf 1089612) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 138554572243056) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 1022431474957811738) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 1153030367264423972) (lf 16577781943) (lf 16577781943))) (node (node (lf 990895282853150860) (lf 1026919680147488820) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8523341883) (lf 9298140896832749518900) (lf 8523341883) (lf 8523341883)) (node (lf 123710025212113) (lf 15235514556) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224686305) (lf 140751448539216) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1171591) (lf 3473723) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 1035951068658057312) (lf 12550758539) (lf 12550758539)) (node (lf 14698504331) (lf 1135026961187029068) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 140750105985038) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 3391851) (lf 5435957263) (lf 5435957263)) (node (lf 3557187619) (lf 123157785346106) (lf 3557187619) (lf 3557187619)) (node (lf 712787) (lf 1022418279878557708) (lf 712787) (lf 712787)) (node (lf 811091) (lf 990906277566218266) (lf 811091) (lf 811091))) (node (node (lf 5973155865) (lf 15301927012) (lf 5973155865) (lf 5973155865)) (node (lf 9076626847213796245654) (lf 1080958476085723180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 140752723378208) (lf 15101272265) (lf 15101272265)) (node (lf 1777849) (lf 846777896827027504) (lf 1777849) (lf 1777849))) (node (node (lf 8338730055520019054755) (lf 1035927978779656246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 8264979114614571089974) (lf 4765294659) (lf 4765294659)) (node (lf 141302345441441) (lf 140752723673156) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326217) (lf 1153030369411907652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1646727) (lf 3342663) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 1135033558861054054) (lf 103915728511117) (lf 103915728511117)) (node (lf 12322920481182758551566) (lf 8265123242996786741326) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315497005) (lf 7674566191972782178324) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 3252619) (lf 14027202705) (lf 14027202705)) (node (lf 29140480991253) (lf 119860592590926) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973254165) (lf 1022431474152505358) (lf 5973254165) (lf 5973254165)) (node (lf 1859795) (lf 999900283083882528) (lf 1859795) (lf 1859795))) (node (node (lf 1270064576834265106) (lf 819749699107340332) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1531963) (lf 9371954890327439704108) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1022435873809694758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 208915598835820) (lf 999913478297354288) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 8412526037914533249156) (lf 1080966174076698682) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 8265123229802647207990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859747) (lf 124809469689944) (lf 1859747) (lf 1859747)) (node (lf 3326229) (lf 140752388227152) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 139646903238732) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 9371873833230728282170) (lf 4899528773) (lf 4899528773)) (node (lf 1974503) (lf 122058408296460) (lf 1974503) (lf 1974503))) (node (node (lf 13624254603) (lf 3473751) (lf 13624254603) (lf 13624254603)) (node (lf 16040468623) (lf 139649520484396) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412365) (lf 8412724223781565628506) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 6789122477532624715798) (lf 1958119) (lf 1958119))) (node (node (lf 3556974613) (lf 100064618266629) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424645268) (lf 125359358771296) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 1022413882503069718) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 990888686051000356) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832378005) (lf 1144008872412823596) (lf 14832378005) (lf 14832378005)) (node (lf 12685107381) (lf 1035926877187440692) (lf 12685107381) (lf 12685107381)) (node (lf 9371954918371161194702) (lf 140752723574840) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445881521099734106302) (lf 999917876880801848) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 172037) (lf 3424565) (lf 172037) (lf 172037)) (node (lf 3959791659) (lf 1144031962157006934) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 9371972912422530613306) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 1153003977508569102) (lf 909355) (lf 909355))) (node (node (lf 1215980696489771014) (lf 3473761) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 11216124826914660876304) (lf 117659958689846) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132506252353743) (lf 9371981940512506298464) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952529) (lf 1153030366324899862) (lf 17248952529) (lf 17248952529))) (node (node (lf 963870386017198214) (lf 13825531982) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 135802505339063) (lf 8043591158634331406380) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 1022407286104293408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249001657) (lf 140752387866660) (lf 17249001657) (lf 17249001657))) (node (node (lf 1297089471455625232) (lf 1080962875676033076) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 140200551866551) (lf 8855446060660679245876) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025179297) (lf 17181925564) (lf 123710025179297) (lf 123710025179297)) (node (lf 3195139) (lf 14899970236) (lf 3195139) (lf 3195139)))) (node (node (node (lf 204807) (lf 3375425) (lf 204807) (lf 204807)) (node (lf 11068532859376786292772) (lf 1144037459580928096) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 1080987063388209228) (lf 42336231399437) (lf 42336231399437)) (node (lf 1663147) (lf 990906276760911886) (lf 1663147) (lf 1663147))) (node (node (lf 3288604689) (lf 3375473) (lf 3288604689) (lf 3288604689)) (node (lf 3959840787) (lf 138550948364346) (lf 3959840787) (lf 3959840787)) (node (lf 6107619411) (lf 1022431474018287628) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 7674584212968361459744) (lf 2023669) (lf 2023669))) (node (node (lf 14563877015) (lf 16107217008) (lf 14563877015) (lf 14563877015)) (node (lf 3825655861) (lf 8855364991469339918380) (lf 3825655861) (lf 3825655861)) (node (lf 1558312547387064394) (lf 103365099675684) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1007707) (lf 855787295105073200) (lf 1007707) (lf 1007707))) (node (node (lf 55528894341157) (lf 1135007170581987382) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624729795) (lf 9371783759039157452854) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397716005191840) (lf 124809469542470) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260685) (lf 122060556238916) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646725) (lf 3457357) (lf 1646725) (lf 1646725)) (node (lf 130304812884133) (lf 1135039056419192944) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609573945543) (lf 9298140911126400680014) (lf 122609573945543) (lf 122609573945543)) (node (lf 16980484325) (lf 6789140490831622602772) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812111379) (lf 3375485) (lf 1812111379) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 131955220676686) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1531287650886631444) (lf 1022405086275698708) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 2007157) (lf 972880884343177248) (lf 2007157) (lf 2007157))) (node (node (lf 12550627467) (lf 94566926090284) (lf 12550627467) (lf 12550627467)) (node (lf 11585104751532957909018) (lf 819754093328646196) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956382669815962) (lf 124807187660848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 140752253747248) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 30239321546787) (lf 1144016568860000314) (lf 30239321546787) (lf 30239321546787)) (node (lf 1630279) (lf 9371927874227233570870) (lf 1630279) (lf 1630279)) (node (lf 107598678076771388835266596) (lf 17181728988) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 17181688028) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1138823) (lf 1138823)) (node (lf 11342766245) (lf 1026933973798649934) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 9371909862027747311674) (lf 5973286981) (lf 5973286981)) (node (lf 1876169) (lf 1153030365653811212) (lf 1876169) (lf 1876169))) (node (node (lf 13624369291) (lf 3277145) (lf 13624369291) (lf 13624369291)) (node (lf 16040583335) (lf 113261777895476) (lf 16040583335) (lf 16040583335)) (node (lf 62127843418185) (lf 8486529214475047567450) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 846767999477399574) (lf 1974385) (lf 1974385))) (node (node (lf 810731505810817156) (lf 11543830572) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638441930775) (lf 139653010145376) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631495) (lf 1022424877619511318) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 855787294299766820) (lf 2089207) (lf 2089207))) (node (node (lf 12684796045) (lf 98965106819124) (lf 12684796045) (lf 12684796045)) (node (lf 16980091067) (lf 8855364995867386429492) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465621446862) (lf 124807724630084) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 17249067261) (lf 120959031279678) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1220741) (lf 3424567) (lf 1220741) (lf 1220741)) (node (lf 1417387) (lf 1035947770123173978) (lf 1417387) (lf 1417387)) (node (lf 6107553867) (lf 981897974504865868) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 990879888481452046) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9731956875) (lf 3391845) (lf 9731956875) (lf 9731956875)) (node (lf 16174686377) (lf 126456051843126) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353681) (lf 9371981942711529554020) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464107209818288) (lf 1153040261929697302) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214797335) (lf 14630821978) (lf 2214797335) (lf 2214797335)) (node (lf 105015642841239) (lf 9371765739143089799212) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287348761) (lf 103364831240224) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248985305) (lf 855787294433984550) (lf 17248985305) (lf 17248985305))) (node (node (lf 2617548835) (lf 837769595174993974) (lf 2617548835) (lf 2617548835)) (node (lf 4228325425) (lf 9371972909123995729972) (lf 4228325425) (lf 4228325425)) (node (lf 123709890961617) (lf 140750239850558) (lf 123709890961617) (lf 123709890961617)) (node (lf 3514795) (lf 1153030369009254462) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598033) (lf 3178821) (lf 598033) (lf 598033)) (node (lf 103915728511147) (lf 1035953267681312868) (lf 103915728511147) (lf 103915728511147)) (node (lf 12248998395249496195084) (lf 1080989262411497548) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389533805) (lf 999917874062229518) (lf 8389533805) (lf 8389533805))) (node (node (lf 10805715087) (lf 3482023) (lf 10805715087) (lf 10805715087)) (node (lf 12148170899) (lf 14630469708) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 140752723214348) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 7674638256163890004000) (lf 2007219) (lf 2007219))) (node (node (lf 12416458905) (lf 16912523388) (lf 12416458905) (lf 12416458905)) (node (lf 11511025036863824265240) (lf 9371909854331165917228) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122610379350227) (lf 1022435873675477028) (lf 122610379350227) (lf 122610379350227)) (node (lf 2056411) (lf 140750106263600) (lf 2056411) (lf 2056411))) (node (node (lf 99517145063587) (lf 102259682131973) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 1080963973643862070) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 972891876976427088) (lf 1859683) (lf 1859683)) (node (lf 3244303) (lf 999917877820325958) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384601) (lf 3457359) (lf 1384601) (lf 1384601)) (node (lf 8707709976289488486564) (lf 98967589650476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405666967695) (lf 9371972923417646891086) (lf 131405666967695) (lf 131405666967695)) (node (lf 1957999) (lf 990893083023835156) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3473789) (lf 10134659219) (lf 10134659219)) (node (lf 103915996995733) (lf 123159664394326) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587159) (lf 103364025933844) (lf 48934106587159) (lf 48934106587159)) (node (lf 958565) (lf 7969849211738563002400) (lf 958565) (lf 958565))) (node (node (lf 10805797013) (lf 963864887183458348) (lf 10805797013) (lf 10805797013)) (node (lf 105016045559979) (lf 8855256909476329340980) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980386013) (lf 124809335144496) (lf 16980386013) (lf 16980386013)) (node (lf 9335178535360133824700) (lf 120958897029176) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10847144904496058220550) (lf 119852807847941) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 98531217785703672605851654) (lf 9372026953419035902006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 1152999579327774732) (lf 15369543845) (lf 15369543845)) (lf 3195163))))) (node (node (node (node (node (lf 286727) (lf 3211553) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 125353386082380) (lf 15503515811) (lf 15503515811)) (node (lf 127007486173379) (lf 1026922976333365306) (lf 127007486173379) (lf 127007486173379)) (node (lf 13208400242012121219110) (lf 7674566187574735667212) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1812045835) (lf 3260753) (lf 1812045835) (lf 1812045835)) (node (lf 12819243179) (lf 117659287601196) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125297862) (lf 9371927891819419615318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449927759) (lf 1153025968144105492) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 139652339056726) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713788950) (lf 1022435872601735188) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007221) (lf 1153035864554209312) (lf 2007221) (lf 2007221))) (node (node (lf 12684845205) (lf 1026915281966759980) (lf 12684845205) (lf 12684845205)) (node (lf 105015911211163) (lf 8412553066105004310580) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025162959) (lf 103366441852984) (lf 123710025162959) (lf 123710025162959)) (node (lf 1720444884832075838) (lf 990896383974686776) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1335435) (lf 3391789) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 981902375571374166) (lf 12416524453) (lf 12416524453)) (node (lf 1646791) (lf 9371927876426256826426) (lf 1646791) (lf 1646791)) (node (lf 909421) (lf 1153040261258608652) (lf 909421) (lf 909421))) (node (node (lf 81000834017446539126980612) (lf 3440987) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176731336846) (lf 126455917625396) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 62128917192721) (lf 9372026973210245202010) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792527724592) (lf 7674674279463350894614) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 100615582834835) (lf 12483338298) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 131956831289446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068439) (lf 103364428587034) (lf 135804653068439) (lf 135804653068439)) (node (lf 17114783959) (lf 990896382632509476) (lf 17114783959) (lf 17114783959))) (node (node (lf 990879889287708812) (lf 1008905281503756340) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1135011022429913260) (lf 8265123228703135580212) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 193520556769312) (lf 118759873077336) (lf 193520556769312) (lf 193520556769312)) (node (lf 141304358904033) (lf 140750777450566) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 188423) (lf 3359035) (lf 188423) (lf 188423)) (node (lf 1532075) (lf 1144034161180262490) (lf 1532075) (lf 1532075)) (node (lf 14698537163) (lf 1008926169741606988) (lf 14698537163) (lf 14698537163)) (node (lf 1958115) (lf 1153018271159943182) (lf 1958115) (lf 1958115))) (node (node (lf 1140973581) (lf 3424615) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 113262180548666) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 1022405085738827788) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974947) (lf 140750106083354) (lf 974947) (lf 974947))) (node (node (lf 5972893717) (lf 15033171975) (lf 5972893717) (lf 5972893717)) (node (lf 7010591510958326464662) (lf 981879282807177260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 1022431475360464928) (lf 123709622509721) (lf 123709622509721)) (node (lf 2105561) (lf 990906278371524646) (lf 2105561) (lf 2105561))) (node (node (lf 12013838499) (lf 981884783385329718) (lf 12013838499) (lf 12013838499)) (node (lf 175926021652512) (lf 837769591349788726) (lf 175926021652512) (lf 175926021652512)) (node (lf 141302345474209) (lf 1022435875822960708) (lf 141302345474209) (lf 141302345474209)) (node (lf 3227913) (lf 122060556189758) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1187975) (lf 3227975) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 1144039658738401380) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535523106831) (lf 1135039055815114828) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315693613) (lf 5903633724897170210836) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 3473779) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 16912449612) (lf 12550824083) (lf 12550824083)) (node (lf 5973368853) (lf 124807187382286) (lf 5973368853) (lf 5973368853)) (node (lf 2056419) (lf 7674674284960909033504) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707979) (lf 17046683655) (lf 50031738707979) (lf 50031738707979)) (node (lf 12416622761) (lf 9371927868729675431980) (lf 12416622761) (lf 12416622761)) (node (lf 121510733373595) (lf 124807187578918) (lf 121510733373595) (lf 121510733373595)) (node (lf 208915598884980) (lf 1153029268558086192) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 125906229502117) (lf 1008908580172857402) (lf 125906229502117) (lf 125906229502117)) (node (lf 6778626117) (lf 8412679167994082541622) (lf 6778626117) (lf 6778626117)) (node (lf 1876195) (lf 140752723771472) (lf 1876195) (lf 1876195)) (node (lf 3227925) (lf 999917878491414608) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3506467) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 131950455947340) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 8265069188806141919290) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 1153018271025725452) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9597722763) (lf 3473749) (lf 9597722763) (lf 9597722763)) (node (lf 16040468647) (lf 126455380754476) (lf 16040468647) (lf 16040468647)) (node (lf 8781650092566125265038) (lf 8486529212276024311894) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974511) (lf 122060555845652) (lf 1974511) (lf 1974511))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 131956025983066) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1022405086409916438) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 846773497975144484) (lf 2023543) (lf 2023543))) (node (node (lf 14832607387) (lf 1135001673158066220) (lf 14832607387) (lf 14832607387)) (node (lf 9224218816401005428890) (lf 981883680853688372) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612375) (lf 1022431476971077688) (lf 140202699612375) (lf 140202699612375)) (node (lf 140204310257855) (lf 999913478834225208) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597603) (lf 3260721) (lf 1597603) (lf 1597603)) (node (lf 1515689) (lf 1080981567373705302) (lf 1515689) (lf 1515689)) (node (lf 14564335817) (lf 9371954898024021098554) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 1153002877996924942) (lf 909411) (lf 909411))) (node (node (lf 11611021453) (lf 3318163) (lf 11611021453) (lf 11611021453)) (node (lf 7583703085) (lf 102266795671606) (lf 7583703085) (lf 7583703085)) (node (lf 101553901350691461164236816) (lf 9298185957018279116896) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177905) (lf 1153025968278323222) (lf 16175177905) (lf 16175177905))) (node (node (lf 819738705199775878) (lf 622599) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107957911) (lf 139654083887216) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 1022435873004388378) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 1153035864822644772) (lf 16577650871) (lf 16577650871))) (node (node (lf 1318945) (lf 1035926879268028468) (lf 1318945) (lf 1318945)) (node (lf 8523341879) (lf 9371927873127721943092) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490653) (lf 14899708003) (lf 141302345490653) (lf 141302345490653)) (node (lf 17248952545) (lf 120960776110168) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1237127) (lf 3506491) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1080987064931844192) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 1144034160575987788) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859787) (lf 990896381156114446) (lf 1859787) (lf 1859787))) (node (node (lf 2214731789) (lf 3457387) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 125356808634426) (lf 3557187603) (lf 3557187603)) (node (lf 745555) (lf 103363489062924) (lf 745555) (lf 745555)) (node (lf 811059) (lf 1153035864151556122) (lf 811059) (lf 811059))) (node (node (lf 10268893333) (lf 15435874311) (lf 10268893333) (lf 10268893333)) (node (lf 9076653869361651826838) (lf 1135001672419475500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 1022408385884373028) (lf 15101272217) (lf 15101272217)) (node (lf 1153056760913395896) (lf 7969822198936891752496) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1351717) (lf 1035927978913873974) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 8412553067204515938358) (lf 13356277955) (lf 13356277955)) (node (lf 141302345375905) (lf 140754334285892) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178765) (lf 990906280384790596) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1187973) (lf 3375437) (lf 1187973) (lf 1187973)) (node (lf 130304812916909) (lf 1135033558995271782) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300615) (lf 8412697195586731589710) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177957) (lf 999887088138846228) (lf 16175177957) (lf 16175177957))) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 123159127523406) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852466197) (lf 124809469083662) (lf 7852466197) (lf 7852466197)) (node (lf 1859763) (lf 1153022670414479392) (lf 1859763) (lf 1859763))) (node (node (lf 1270064576834265098) (lf 819749699241558060) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 34638576050203) (lf 8855473077860397006892) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 140752723427366) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 1153035865627951152) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412526040113556504708) (lf 1080966174210916410) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 8412697182392592056374) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 140752723837016) (lf 1876069) (lf 1876069)) (node (lf 3162391) (lf 122060556402776) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 139647037456460) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 8043744288718243676218) (lf 5436416071) (lf 5436416071)) (node (lf 1892553) (lf 140750105968652) (lf 1892553) (lf 1892553))) (node (node (lf 10403045515) (lf 3490135) (lf 10403045515) (lf 10403045515)) (node (lf 12819194023) (lf 100067638165556) (lf 12819194023) (lf 12819194023)) (node (lf 62127843434573) (lf 8486511200076538052698) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114718415) (lf 7674566193072293806102) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182836929063844724740) (lf 11543085061) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1499191) (lf 126458870415456) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1022418280549646358) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 1153018272636338212) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894349) (lf 819754097153851444) (lf 12684894349) (lf 12684894349)) (node (lf 139100906021045) (lf 1080962874132234292) (lf 139100906021045) (lf 139100906021045)) (node (lf 1008928926708973774) (lf 104466221916222) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 9445881521099733975230) (lf 140752253812792) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 303109) (lf 3473717) (lf 303109) (lf 303109)) (node (lf 3959775267) (lf 1008926172358901850) (lf 3959775267) (lf 3959775267)) (node (lf 5302231115) (lf 9371981919621785370682) (lf 5302231115) (lf 5302231115)) (node (lf 811083) (lf 1153006176531857422) (lf 811083) (lf 811083))) (node (node (lf 9961593089371192508422) (lf 3490145) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879686313) (lf 119858981978166) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573265) (lf 9372026976508780085344) (lf 123709085573265) (lf 123709085573265)) (node (lf 17248952497) (lf 990906277297782806) (lf 17248952497) (lf 17248952497))) (node (node (lf 963870385950048390) (lf 14362386518) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107859607) (lf 8855247897879028072492) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 1022408385615937568) (lf 1777753) (lf 1777753)) (node (lf 2023641) (lf 1153018272770555942) (lf 2023641) (lf 2023641))) (node (node (lf 15100813465) (lf 1135006071070359604) (lf 15100813465) (lf 15100813465)) (node (lf 17114325179) (lf 9298167918430513791028) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490641) (lf 1022424880303865918) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227907) (lf 17181671612) (lf 3227907) (lf 3227907)))) (node (node (node (lf 204805) (lf 3408193) (lf 204805) (lf 204805)) (node (lf 11068532859376786292748) (lf 1144037459110920199) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 59928820162629) (lf 1135030259721961548) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023323630321834) (lf 999913476015652878) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5436088337) (lf 3408241) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 139650460008506) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 1022435872064864268) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 990882088712699936) (lf 2056437) (lf 2056437))) (node (node (lf 10805780629) (lf 16107044871) (lf 10805780629) (lf 10805780629)) (node (lf 31339772813353) (lf 9371873825534146887724) (lf 31339772813353) (lf 31339772813353)) (node (lf 1558312547387064346) (lf 124807187562532) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1007675) (lf 936852088397889584) (lf 1007675) (lf 1007675))) (node (node (lf 88253503491431971867082756) (lf 1135007170716205110) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161600707) (lf 981884780365316150) (lf 14161600707) (lf 14161600707)) (node (lf 9445746397716005126304) (lf 140752723689542) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326221) (lf 140752253911108) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1253521) (lf 3490125) (lf 1253521) (lf 1253521)) (node (lf 130303739076749) (lf 1144046255808168048) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 9371927887421373104206) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906676909) (lf 7231862348601457147924) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 3391869) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447603) (lf 138552290541646) (lf 103916265447603) (lf 103916265447603)) (node (lf 1531287650483863572) (lf 1022408384810631188) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 8389566565) (lf 120958896832544) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111115) (lf 94567060308012) (lf 14698111115) (lf 14698111115)) (node (lf 11585104751532957843482) (lf 8043600170231632674868) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103322218715) (lf 1022424879364341808) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345131196) (lf 140752387964976) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 56628540153895) (lf 1144016568994218042) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151012419) (lf 9371954895824997842998) (lf 56630151012419) (lf 56630151012419)) (node (lf 15906676933) (lf 17181925596) (lf 15906676933) (lf 15906676933)) (lf 3293463)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 11879653543) (lf 1035941173053407310) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 8265123232001670463546) (lf 5973352521) (lf 5973352521)) (node (lf 1876137) (lf 990906276626694156) (lf 1876137) (lf 1876137))) (node (node (lf 7453250302387237781643) (lf 3293529) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780697633505422) (lf 117659824472116) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62128917192781) (lf 8855464095949909688410) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171728) (lf 7674593214670058078230) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1237015) (lf 12080685108) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 126459138850916) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631447) (lf 1022425977131155478) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023655) (lf 936852087592583204) (lf 2023655) (lf 2023655))) (node (node (lf 14832279693) (lf 927840488345157684) (lf 14832279693) (lf 14832279693)) (node (lf 12685058221) (lf 9371873829932193398836) (lf 12685058221) (lf 12685058221)) (node (lf 1144036915530088654) (lf 108864268427334) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 141304359002353) (lf 122058542907454) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1351813) (lf 3178809) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 1080983766396960858) (lf 11611234467) (lf 11611234467)) (node (lf 5302214667) (lf 1008919572671742028) (lf 5302214667) (lf 5302214667)) (node (lf 1958125) (lf 1153009475066789902) (lf 1958125) (lf 1958125))) (node (node (lf 13892722831) (lf 3424613) (lf 13892722831) (lf 13892722831)) (node (lf 16174686353) (lf 131953610063926) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069898670280) (lf 9372026978707803340900) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 974965) (lf 122060555862038) (lf 974965) (lf 974965))) (node (node (lf 3825410071) (lf 14630469639) (lf 3825410071) (lf 3825410071)) (node (lf 100617327796375) (lf 837764093791649836) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 124807187529760) (lf 6510288969) (lf 6510288969)) (node (lf 17248985273) (lf 140750106181670) (lf 17248985273) (lf 17248985273))) (node (node (lf 2886000675) (lf 837769595309211702) (lf 2886000675) (lf 2886000675)) (node (lf 4228325409) (lf 8855473082258443518004) (lf 4228325409) (lf 4228325409)) (node (lf 141302345474265) (lf 140752723623998) (lf 141302345474265) (lf 141302345474265)) (node (lf 3547567) (lf 990906279982137406) (lf 3547567) (lf 3547567)))) (node (node (node (lf 335897) (lf 3227973) (lf 335897) (lf 335897)) (node (lf 97318390292621) (lf 1080989263820882020) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386380) (lf 1135032458745249868) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584194637) (lf 1153040261392826382) (lf 7584194637) (lf 7584194637))) (node (node (lf 11879456911) (lf 3539313) (lf 11879456911) (lf 11879456911)) (node (lf 12550856883) (lf 15033172044) (lf 12550856883) (lf 12550856883)) (node (lf 14698569923) (lf 1022398488803180558) (lf 14698569923) (lf 14698569923)) (node (lf 2056439) (lf 7969786161343779700768) (lf 2056439) (lf 2056439))) (node (node (lf 14563942553) (lf 16912449543) (lf 14563942553) (lf 14563942553)) (node (lf 101717107974297) (lf 8265123224305089069100) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610379350219) (lf 124809335046180) (lf 122610379350219) (lf 122610379350219)) (node (lf 2056379) (lf 7969849220534656024624) (lf 2056379) (lf 2056379))) (node (node (lf 99517413499043) (lf 102259682131975) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167947843) (lf 1144014369366573110) (lf 5167947843) (lf 5167947843)) (node (lf 827491) (lf 124809335406672) (lf 827491) (lf 827491)) (node (lf 3260687) (lf 122060556255302) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646745) (lf 3490127) (lf 1646745) (lf 1646745)) (node (lf 8707655931444491223180) (lf 100067101294636) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609439695047) (lf 9371981930616901648462) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211047) (lf 855787293226024980) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403094675) (lf 3506557) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 125358687682646) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 124807187431444) (lf 65426915254343) (lf 65426915254343)) (node (lf 7852564533) (lf 990896382364074016) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797005) (lf 963864887317676076) (lf 10805797005) (lf 10805797005)) (node (lf 105016045559963) (lf 9371765743541136310324) (lf 105016045559963) (lf 105016045559963)) (node (lf 138553499295962) (lf 140749300326448) (lf 138553499295962) (lf 138553499295962)) (node (lf 2089087) (lf 122058408656952) (lf 2089087) (lf 2089087))) (node (node (lf 88859811120682653817520134) (lf 119852807847943) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 9372080996614564446262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074083391570215076) (lf 5903624713299868942348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244315))))) (node (node (node (node (node (lf 155659) (lf 3244321) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 126452763508812) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023109831) (lf 1080966172667117626) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 990879888347234316) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1812062219) (lf 3342673) (lf 1812062219) (lf 1812062219)) (node (lf 11879669903) (lf 119858310889516) (lf 11879669903) (lf 11879669903)) (node (lf 8191291231262545068174) (lf 8412724221582542372950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735119) (lf 1153029266679037972) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 3441023) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 123159932829786) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 124809334915092) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 122060555943968) (lf 16980549861) (lf 16980549861))) (node (node (lf 14832328853) (lf 1035922481221517356) (lf 14832328853) (lf 14832328853)) (node (lf 9224227824150620029098) (lf 9297996781644673400884) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202833862871) (lf 124807187726392) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358953151) (lf 1153025970560024632) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1597579) (lf 3440941) (lf 1597579) (lf 1597579)) (node (lf 1384613) (lf 1008923973335646294) (lf 1384613) (lf 1384613)) (node (lf 14027399365) (lf 8412724206189379584058) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 122060555780108) (lf 893027) (lf 893027))) (node (node (lf 9887797121270329483268) (lf 3473755) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1071961176328683662) (lf 131953475846196) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 101553310987325458780586000) (lf 9372081016405773746266) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194321) (lf 855787293360242710) (lf 16175194321) (lf 16175194321))) (node (node (lf 118207768879251) (lf 12483354682) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730988573316399126) (lf 138553901154406) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 124807187480602) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783927) (lf 1153025969217847332) (lf 17114783927) (lf 17114783927))) (node (node (lf 990895282853200020) (lf 1008905281637974068) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1564735) (lf 8412697181293080428596) (lf 1564735) (lf 1564735)) (node (lf 193520556703776) (lf 124809066807384) (lf 193520556703776) (lf 193520556703776)) (node (lf 17249050865) (lf 120960239239248) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 319495) (lf 3391803) (lf 319495) (lf 319495)) (node (lf 1400971) (lf 1026943869269082208) (lf 1400971) (lf 1400971)) (node (lf 13893197963) (lf 1026940568519524428) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 7674674275065304383502) (lf 2056431) (lf 2056431))) (node (node (lf 2214731791) (lf 3457383) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 117660227125306) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898621072) (lf 1022407284762116108) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974931) (lf 1153025968546758682) (lf 974931) (lf 974931))) (node (node (lf 3825475609) (lf 15033491552) (lf 3825475609) (lf 3825475609)) (node (lf 9076653869361651925158) (lf 1008900880974053420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 1022435873407041568) (lf 14564384969) (lf 14564384969)) (node (lf 2105529) (lf 1153035864956862502) (lf 2105529) (lf 2105529))) (node (node (lf 12013854883) (lf 1008906381149601846) (lf 12013854883) (lf 12013854883)) (node (lf 175926021586976) (lf 7600896327959819272246) (lf 175926021586976) (lf 175926021586976)) (node (lf 141302345441489) (lf 124809335308356) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260681) (lf 140752253861950) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1253511) (lf 3260743) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 1080990363332509798) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 1144046255204073548) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501005) (lf 6789077440436839301140) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879587985) (lf 3506547) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 17046683724) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5570600981) (lf 1022424877082640398) (lf 5570600981) (lf 5570600981)) (node (lf 2056403) (lf 7969822190140798730272) (lf 2056403) (lf 2056403))) (node (node (lf 1270046982567772170) (lf 17046757502) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12416622745) (lf 8486511174787770613804) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066907) (lf 1022424878693253158) (lf 122610245066907) (lf 122610245066907)) (node (lf 208915598884972) (lf 999907980739133488) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 6641602578041397330052) (lf 1026922978548154426) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 8486466144289054965814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892579) (lf 120960775381080) (lf 1892579) (lf 1892579)) (node (lf 3277077) (lf 122060556337232) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 138547391594572) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 8855364999165921312826) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16175128805) (lf 7674674273965792755724) (lf 16175128805) (lf 16175128805))) (node (node (lf 10403029131) (lf 3490133) (lf 10403029131) (lf 10403029131)) (node (lf 12819243151) (lf 131952938975276) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092016033906830) (lf 8855464093750886432854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 140752253517844) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 1105925) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 138553095848026) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881991) (lf 1022407285433204758) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800679) (lf 7231916400593078714404) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805747853) (lf 1144008872278605868) (lf 10805747853) (lf 10805747853)) (node (lf 9224227823600260169882) (lf 1008905279020564532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202699612367) (lf 1022435875017654328) (lf 140202699612367) (lf 140202699612367)) (node (lf 140203773386943) (lf 1153035866164822072) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1135024762768031830) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 8855464078357723643962) (lf 1712329) (lf 1712329)) (node (lf 1007727) (lf 5903633721598635327502) (lf 1007727) (lf 1007727))) (node (node (lf 774698310208405636) (lf 3375457) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7583703081) (lf 12214435894) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573321) (lf 9371972933313251541088) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419347153) (lf 1153029266813255702) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 963853893275631750) (lf 1105996) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015777091751) (lf 139654889193596) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 124809334964250) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105591) (lf 1153040262869221412) (lf 2105591) (lf 2105591))) (node (node (lf 6509830169) (lf 1035926879402246196) (lf 6509830169) (lf 6509830169)) (node (lf 69823216705591) (lf 8412724202890844700724) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212065) (lf 17181409379) (lf 123710025212065) (lf 123710025212065)) (node (lf 1157564759124345056) (lf 122060287737944) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1368199) (lf 3522875) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1135030260460388448) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1026943867054456908) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859755) (lf 1153029266276384782) (lf 1859755) (lf 1859755))) (node (node (lf 3288473613) (lf 3506539) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 126456320278586) (lf 3959873587) (lf 3959873587)) (node (lf 680003) (lf 124807187365900) (lf 680003) (lf 680003)) (node (lf 679987) (lf 140752253567002) (lf 679987) (lf 679987))) (node (node (lf 10805780631) (lf 15436144742) (lf 10805780631) (lf 10805780631)) (node (lf 9076653868811560468630) (lf 1144008871808434220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905540248) (lf 1022413883442593828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1024123) (lf 990893084902883376) (lf 1024123) (lf 1024123))) (node (node (lf 24741763391523) (lf 1080963975053443126) (lf 24741763391523) (lf 24741763391523)) (node (lf 13624713411) (lf 8855274924974350483510) (lf 13624713411) (lf 13624713411)) (node (lf 9445746397716005191888) (lf 1022435875957178438) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195149) (lf 1153035866970128452) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1253509) (lf 3391821) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 1144040758115811430) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609573945547) (lf 8486484171881704013902) (lf 122609573945547) (lf 122609573945547)) (node (lf 16980517101) (lf 1153009475469443092) (lf 16980517101) (lf 16980517101))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 11363716797751741530148) (lf 125358150811726) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1531287650886631492) (lf 140752723230734) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 1728691) (lf 855787294031331360) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 837764097616855084) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 9371981911925203976236) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 1022418282294476848) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224522429) (lf 1153040263674527792) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412526040113757855876) (lf 1135009369605242938) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125357547602052) (lf 8486484158687564480566) (lf 125357547602052) (lf 125357547602052)) (node (lf 13134604257418382426180) (lf 140754334449752) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211543) (lf 140752254074968) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 963883579015348302) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 8265105217603160948794) (lf 5973286983) (lf 5973286983)) (node (lf 1892521) (lf 990896381021896716) (lf 1892521) (lf 1892521))) (node (node (lf 13624270987) (lf 3178841) (lf 13624270987) (lf 13624270987)) (node (lf 12819193999) (lf 102266661453876) (lf 12819193999) (lf 12819193999)) (node (lf 62128917192783) (lf 8855446081551400173658) (lf 62128917192783) (lf 62128917192783)) (node (lf 2089199) (lf 1153009475603660822) (lf 2089199) (lf 2089199))) (node (node (lf 12147925139) (lf 11543814188) (lf 12147925139) (lf 12147925139)) (node (lf 34638441930803) (lf 131956428636256) (lf 34638441930803) (lf 34638441930803)) (node (lf 119311441649815) (lf 103364160151574) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 7231952429390097743908) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832377997) (lf 837768495663366196) (lf 14832377997) (lf 14832377997)) (node (lf 12685107373) (lf 1144013269854945332) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621479638) (lf 124807321976894) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099197104318) (lf 140752388030520) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 565253) (lf 3522869) (lf 565253) (lf 565253)) (node (lf 3959775243) (lf 1026940570734198874) (lf 3959775243) (lf 3959775243)) (node (lf 6107537483) (lf 9372026955618059157562) (lf 6107537483) (lf 6107537483)) (node (lf 811051) (lf 6493974567954688507918) (lf 811051) (lf 811051))) (node (node (lf 1216014781417381894) (lf 3514795) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 11879686289) (lf 123157516910646) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595473) (lf 9372081019704308629600) (lf 132505178595473) (lf 132505178595473)) (node (lf 16174948529) (lf 999913476552523798) (lf 16174948529) (lf 16174948529))) (node (node (lf 1253401) (lf 14362402902) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 9371756731943835041836) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 1022413883174158368) (lf 6510288983) (lf 6510288983)) (node (lf 2023609) (lf 846777896155938854) (lf 2023609) (lf 2023609))) (node (node (lf 15100813457) (lf 1144013270325116980) (lf 15100813457) (lf 15100813457)) (node (lf 17114325175) (lf 9371954894725486215220) (lf 17114325175) (lf 17114325175)) (node (lf 123710025113761) (lf 1022435875420307518) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260675) (lf 17181687996) (lf 3260675) (lf 3260675)))) (node (node (node (lf 204817) (lf 3522881) (lf 204817) (lf 204817)) (node (lf 11068532857727317475340) (lf 1144037459715145824) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 1144037459110920268) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1153035863346249742) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 3441009) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 13825065036) (lf 12550840499) (lf 12550840499)) (node (lf 14698602707) (lf 124809334849548) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 846773497706709024) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 16107233392) (lf 12416393365) (lf 12416393365)) (node (lf 3825655849) (lf 8043744281021662281772) (lf 3825655849) (lf 3825655849)) (node (lf 1558312547386998810) (lf 1022424878559035428) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2072827) (lf 120958896963632) (lf 2072827) (lf 2072827))) (node (node (lf 88255274378863047984037892) (lf 1144014369836744758) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 1008906378532192310) (lf 14161633475) (lf 14161633475)) (node (lf 9445746397715736690848) (lf 972891875365814352) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3162383) (lf 999913479773749318) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1384593) (lf 3408207) (lf 1384593) (lf 1384593)) (node (lf 130304812884109) (lf 1144052852743716988) (lf 130304812884109) (lf 130304812884109)) (node (lf 131406606508239) (lf 8412724217184495861838) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484269) (lf 1153011674492731412) (lf 16980484269) (lf 16980484269))) (node (node (lf 3422773267) (lf 3416479) (lf 3422773267) (lf 3422773267)) (node (lf 101716973740181) (lf 139651802185806) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531287650886516756) (lf 1022413882368851988) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 1024117) (lf 122058408460320) (lf 1024117) (lf 1024117))) (node (node (lf 14698373275) (lf 927836090164428844) (lf 14698373275) (lf 14698373275)) (node (lf 11585104749883086422042) (lf 8264961099116549947444) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101305051) (lf 1022431476434206768) (lf 15101305051) (lf 15101305051)) (node (lf 9445872513900345000124) (lf 855787295641944120) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 56628540137507) (lf 113258757996620) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687948871) (lf 9371972910223507357750) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676901) (lf 17181728990) (lf 15906676901) (lf 15906676901)) (lf 3326231)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 12416524455) (lf 1080977169327194190) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 8412697184591615311930) (lf 13490512069) (lf 13490512069)) (node (lf 1974473) (lf 999913475881435148) (lf 1974473) (lf 1974473))) (node (node (lf 1155085) (lf 3342681) (lf 1155085) (lf 1155085)) (node (lf 1071961176731369638) (lf 119858847760436) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750395921) (lf 9298185953719744233562) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792662171696) (lf 846773497035620374) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 10256632912558071889926) (lf 12080701492) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307581975) (lf 131956697071716) (lf 34638307581975) (lf 34638307581975)) (node (lf 118211661586583) (lf 1022435872735952918) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023639) (lf 120958896865316) (lf 2023639) (lf 2023639))) (node (node (lf 14832607381) (lf 963869285364187188) (lf 14832607381) (lf 14832607381)) (node (lf 139100905971885) (lf 8043744285419708792884) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 124807858847814) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 140750240579646) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1613957) (lf 3211577) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 1135026961791287386) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 1026933971449659468) (lf 6107521091) (lf 6107521091)) (node (lf 1941731) (lf 1153011674090078222) (lf 1941731) (lf 1941731))) (node (node (lf 13892706443) (lf 3457381) (lf 13892706443) (lf 13892706443)) (node (lf 132503030833321) (lf 138550679928886) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008921229322158224) (lf 9372081021903331885156) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958563) (lf 140752253534230) (lf 958563) (lf 958563))) (node (node (lf 5972893719) (lf 14630838362) (lf 5972893719) (lf 5972893719)) (node (lf 105015642742935) (lf 8043618180232095678508) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 1022421579755667488) (lf 6510288921) (lf 6510288921)) (node (lf 2007257) (lf 7674701309857208188966) (lf 2007257) (lf 2007257))) (node (node (lf 3422904355) (lf 100064484229174) (lf 3422904355) (lf 3422904355)) (node (lf 4228259873) (lf 9371981916323250487348) (lf 4228259873) (lf 4228259873)) (node (lf 123709890961569) (lf 140754334236734) (lf 123709890961569) (lf 123709890961569)) (node (lf 3383707) (lf 1153035866567475262) (lf 3383707) (lf 3383707)))) (node (node (node (lf 598041) (lf 3293509) (lf 598041) (lf 598041)) (node (lf 103915460059301) (lf 1135032459349426276) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124496039062568972) (lf 1144039658134208588) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194605) (lf 122060555796494) (lf 7584194605) (lf 7584194605))) (node (node (lf 14026940559) (lf 3359091) (lf 14026940559) (lf 14026940559)) (node (lf 12282388643) (lf 15301640268) (lf 12282388643) (lf 12282388643)) (node (lf 14698569875) (lf 1022405085873045518) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 990888685782564896) (lf 2023651) (lf 2023651))) (node (node (lf 14564139161) (lf 16912539772) (lf 14564139161) (lf 14564139161)) (node (lf 12416639157) (lf 8486484153190006341676) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350171) (lf 140752723410980) (lf 122610379350171) (lf 122610379350171)) (node (lf 2072701) (lf 990896383437815856) (lf 2072701) (lf 2072701))) (node (node (lf 125905692565667) (lf 102263641702458) (lf 125905692565667) (lf 125905692565667)) (node (lf 6778560579) (lf 8043708257722201391158) (lf 6778560579) (lf 6778560579)) (node (lf 843875) (lf 122059750137936) (lf 843875) (lf 843875)) (node (lf 3326223) (lf 140752253927494) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1646761) (lf 3178833) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486540) (lf 102266124582956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122609439694991) (lf 9372026966613175435342) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523751535) (lf 936852086518841364) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013707411) (lf 3539325) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447589) (lf 126458199326806) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1022421578950361108) (lf 48934106488855) (lf 48934106488855)) (node (lf 958517) (lf 1153025968949411872) (lf 958517) (lf 958517))) (node (node (lf 12684894363) (lf 981879285692973100) (lf 12684894363) (lf 12684894363)) (node (lf 103916399648923) (lf 837768491838160948) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025195735) (lf 140752723509296) (lf 123710025195735) (lf 123710025195735)) (node (lf 1720444884832141422) (lf 140750106329144) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10847144912192639614982) (lf 119855827861580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768226848774) (lf 927843783054819386) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455)) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p36620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23b447186d0913323ac44c515790061f5e47787d6a2ab22648a9c8eb100d4546440914d91e21f3a8a4c15d227b039c0404d0b81d2020236ecdb30daa1b74685861f0e9a44f48a68543229145368a6854ea29f0fdc50d514d9bea16a46fc514b8f9e23c43f7513d8daa1b74685874d0eb644f28a4cdf50eb615f289ec54d227937be51c8a370101373640887c29a171d2c30f86191bde37d40cf8d0b09d637341f8c03f07e1451e3e288eb110545161608080a287012c153514194c62994040513f81be020289ec57d1be9401680283c2a277057c040513984660dd289bc2b9226b1a341514761a0121bdc3148760a267135c1ea8408a2630d3c1a3810302a204ba806c397201944be0bf818d1df943163ac8697218944b64278859115544ae3ac87230d1e1e4a894c755075e22d281bd0371141449e07381b8a1ff43fc3c9489191da224243ec8b710f944960758080a247216442748c791b6231a845c755075e422a890c901108a1e063a887810d920dc288fc8b10b49447681d88f2a2371a7c154829ea2331d541d4908aa22f134c2a9511581d6131c03f82c2a2270fdc6ea51118dda1952887c8f7116142c63ae83b50d2e19542b4844b089242c41c7508f8bbe423a886c70f0d061dfa885c2090541442606e80c0a1630b8c85851078c9a1bac2b8510587ee180a881c42b010144063ae8fff071a400417182e521711fe647787f88f8f1f1c0314fff8eba194c124824b1ffd21060d9835b100e23ac42047bf8f7e208a87fc6e3070d43f633f877e919b233431d50fb8d121e4286bc671088a435a87cc68d053d43de2ba87770db215aa87ac7250f2143ce3a787110f0542de3ae86ef05c60b9485b8572a1e31d742bb81770ade15b432986ef071d1ee63dc88f4a1df1254350509f8ea610dc333909ea1db091432a50eb920622823c2c7510f0943a62038ffaa1cf1a1c3c250278eba409a872c8f511ee215245ac7130f051eee3dd88b4a1c7040c09a50e18cfe437e389877ea1bb14dc28250db8cce434a86cc72d069d14c641182548a5714c4370852aa1af1a2c32a50d5888e110c01750d38ea21d84868d0932199433e20387290c1a0a6424750cd8ea21c3c34187808c0f177c30350cb8bce1a4420387290c194326333876b8dee1daa863c79d0f2543161da8792a1870edc3c948c98f7e232431d48a98f7622a2850c75d2141430633390bf8ea242ec3b090bd91e61efc450890110ad42ee21d86870ea21af4360877f0986154a451c8f7114542e622590b7889200ba85ac77f0987130c45150b381360f5c085802ea1630b9401750af855a1a7a856d091120d42ae2f485eb005d42a6388877e90e7236c43950a78d3e429647a88f711a9428e80188d2a1430e6c3bd509f920a1ee445189010f7e23cc3b086c10aa5427633f909b8ea21e0284cc2ad0d41425e12282a2a12b179433a9060a12741fc480509191da2312465c8cb0c75423e1fb86069127231c46d8892a11b18ec45388db1199422e1678370a113132c280477f8ea21dfa843c55308ba420e84188a0a10b2404841c90310d94206450907f920623ca83ec0fb02351f1e46887c6a0f70b843788107069141e601e821b038607aa189c33106d10c2618486db062541de478880482db135c2b6416b82da001c0b54003820203fc37840018002000c0b3507585ae0e1a839c12d0e5a04ba838c2d506913fee3958ffaa0df1b8c3778528a0db142428886f0a0d700ec0ab80808a4318242128520a0d3070c0f481e70e160c32833c1c303d14196382830c87d717942f483eaa0c7087410d827a88fb11f41e98408a0c31d7411f8654a0af08ec82b4521809e148282fc04f043e020282ec6970771416e2b486548a43082c016840c8a37148428d86f0a0b31acc26350578d260a82737c051084a0202736ce6f0f1639b282ac3690e0a0c4217fc2ff06d1414e0c78195062120464788810a09f086c827505182b606e2827c04f0386082a431c8ef10c51da63df88f30ed1413611f828103160e32825c7570ce61c1c3ba5049885e0202823d0470ed223cc3df884511be0dc431b86d0a08f189c31586d106e2411647188ed1091410e03a854ea08321d431d87bb119d40fe26585370a0140f634c848ea077240c4225039a042168a81bc903115d130e3dc8904897b12f403c84c2a06b124c21a845c9ffb3ff42b950158bba1bf43329014a0670d4c1e2503185ae0c42817c8a1099a0f943df888909dd40b604f81cd050140ae3ab867707461c043ba50298a6e168a813c38907161b6c321877aa04b1fc447587daa0471cb437848578ea21a1c21d877f0d8e154a3dec7bd10ad408680188ae83c7078c040501f8eb6135c2c584450ad540763ad84d70b1611142b950178df219a43b150118ea24072423c751202e1efc4799011108e1ee4482901d8f061e1435e86250ec540461b986c32021406e482901991ee211a80bc751108a24041b986c90f0540560e985f29f430f947d050138926168a808c3750c561d8a807c7511142228c3df87b911e624143b086250efd403611f838aa01718ec48288cb91ee232a804c753099a154a803c3cd083e1c0c1f6500590a6400e48189008ecf19a43b350018ae21bbc1c64fff8ae23ff626e84df005d3fee2f38693041218327fcc7270f313fde21a83f708d13fd603a807b0585) (ReplayFast.packedGroup 6 0x15563a985548ab31d4c2ac45f18bba17c22f9c5dd0be5475602891d488db014423651d38096474a83bc04d20ed245e3ac8916a2f31d648bc51098096442236ec7570db944ce0289132a01b1d748065137847644da87dc75921f543d63ac90f4a0e70134839507d807641f2871c04d21c547ce34390a882db1d6c0b650758eba41d223ec05108f9419e10d90668a430884290420b809e082a206c0510819102e028840a88130144204440f80a2103a3cac7590f291e4e3ac87928f2f1d643cb47918eb21e423ccc7590f313fe63ac8ff883d300f40f4456f8eb615ba2b6c75b0ad90e3e3ae838e8ae71d6c2b9456b8eb615aa2b8c75b0ae11dde3ab8776839717ac0e543d98bd20f62306c5e70c1904be026812e826301340984135809a04d2099c04d0265030602580c0815f00e4057411b8076046a096c04d0259079e01e81e683df00f40f741eb807a07aa0f6c03d03d90fa601f83e887df00fc1f743ed807e0fb21c3c75d070d0e263ae838887171d741c5438d8eba0e3280bc74f202d17f62f285fc8ef71d5c3bd47798eae1de23bac7570ee91dce3ab8772a3b3012c8ec51cb8e9e472a8d2c03d2349461e3389186a20f1d6c88343eb807e0faa803c03f200d1ec63d88010a3e316cc2a744ab88c612aa04bc0970ca947be20685e907aa1bc28f6c6f1021a479a125c64f0496092437891eb89b2136c01751e99df23eac2d08fb0a3cf193c8f34cff89d633fa8f3c64d013a42aa8f2cef923c73dfc1e08f5aa3c311bc25f85830899477e0158023089947761eb844d004613828edc1ab034e023c05746058d0618128ecc0df08e2474a8ebc23b01be0394150904f04f911b623691d587a6102a8e9c0970181474612283b10545473e1c28654a39b19940e98252a3971d4c3a88ca6a387470c8e4c0510a55471e21a849308d53e5e7cb83c11e1546a61b191a8a38b04a48db51c38e3e14ac29683d5081547061e98449237216728dfc5d922d7152c8b551bb82a605443a651b98a9214ba8dbc5490a5546a61b08080a34b01a400f81eaa3230134027834ea21f1a2c25b86ba909f213c42c91908ed31d3c3b4507fa00622e247ad10f11e921163a7907e8f7f1efc42251a38db214343a649019206240486649958bba22e42f8491d8dea19843b1c74f0ec5245e38d9178917f22fc8c38619123a245c4ca89e71352261411983ab23022724845884f10b22434866919d8c2629624cac95b122e461c48e874f0c32198437a876311e6240c4ca9181233a467e1d683ab137546763a786610dea1d8c4798903108a434c30991a9130e46244f449959202245c8c3891d117e265c1d283ab233a3e7a48bc6191292256c8c3891d0dba186445f899523021d3c33086f50ec623cc48188451242245c8c48924932b1a343a789a9132e25a44db86610dea1c6c86189950ed2462248ed1af117e24728cec3a7219a184c4d64f198e36431245fc95b05d2461c03780710dba22fc1d28f1906d246fa78cd1870d1a186439090c3233a3c6453189e707563e7a78cc03d1e323c8c7cf81d3075625ba41ac8351053236c414519d8df2461c30c83a70c26467c37c803d0cc23c648698f2303a6261a78cc03d233a263a45fc95b0df20ba48c3861900de01c436e824523720da48d288bf0dc61c6c38e8387071e06348db8a631392261452c83ad234522fe03782e900e20da430c90c5117e298c4e48353075a3e1a45fd0c500de0ba4038836912b6461c30c91bb0cc21d3c37c876311f6236c45f85dd0c2617c478c81d3075a25aa8ddc06f05d201c41b491baa34b0ed41d386f9230e186430991a5233f298c8cf8984a34b46ec78cc6f90cc2434c01e89871e3246928dfc03b007a46f67918e8105da3dfa8ddc03d13ae263c78cc35303a63c628dcc245230e186436e82dd07620e1c1c7818d129246de01e891703a63cc28dac43b201146ce01d803d236333f46aa82ed1b0d46be1c991ad807600f48d5c705206146a64e486f52349469e3fc8166a34b27244e5866121a51d963a78764a34719a486951a184b619528cfc66921a629628cec1d31e45466e34584b30d7544862698554a0ff1d8c83f912090f7236c43d5199807600e400a80130356068c2af81788ed31da4422519791fe1ef41e151958a161bc2471c1f1053d138e37d86650bba1d548c482cf108a212448188ed1172238c2f786d109ce138c682518f83a6463a8c9c2e70de146063829180a3232434866518f8cca177437e82c706a617c48c6c2ef231722fc46d8834a31308cc88c5187807200f415c823b04f9209e45e88ed104d461616383530645411682286d0a30716142eb5181807600f416a835f061d45fe0e98d54a2cf459c031517d850e0a3c1c7517b80c6459c05351798d121e4a8bbd03b10a522864508903115e168a8bad08308b1231646288ed10f145ce1d590d2a2e3236c45f40b7808602da301c6830c051f1647587c500c5202e44381b310a2202a8a3d14700c537360318dcd03a945be45e88ed11f145b60a88080a2ab45542a0513da29244f43a647ed91de1fb28b5c54d010144f60ad913c91c323dc47086d0a2a706cc8a987f08fc723c43f1516980c602848b3d14d0f8545960788120a0ef054c09647cfa0ee1f3a8b1c4bb01014586025804f0541457e06f82a2a2bb0c94483883b91da20ea8adc6fd22b3)) (q (ReplayFast.packedGroup 6 0xd22474c3b511d14c9e12292dca64b0ed412290c50dc60e3a991c66325c54c861d8931f848a0e3a98ec43708bd4c6e5d98cab03a62da298cc24b070d4c5e33b83990ee94bce39092f2a62b0b741d892caa62708241a75311820604ba987c6c70c62154a192c353058e0c92965c24525954c361af92fca61708fc1cb8386a613242c47e9010a60f303c2498c06a60b19dc3ba530385ba1bc2979c70525e54c060e986fd0be14bfe1639158a5fb0b5483252fba1ce303a97cc6f70ec94bde384877491b71c9c34b88daa5eb1c043a652f386be1d3295ed2bd06ed4bc616a835f06154bbe11d827ea5db08ec15152eb84761952974c1d305dd4b9e2668554a5cb1a5c1da8798a5c70f942f952e183ca0c4296fc39305ae4a2a96ec39320e90e261c98388a5b70b5c125907491d3091486288e90dc606341c752d986fe1bc296bd0d50ca948d63859234a5ab1d8c969d0930f054b46125838ca59f1ca437852858d224a12966c6350aa54b2e1c7818d070d4b26046802ea58f1c7430652c5858e1be495f4c918e2e1c6464852c3829a04b2960c2d707194afe2ef871722b10e2616b8388a57b18e42ab52bb8df21d9295cc13521c604141c452b78f9223ca95ac5df0e2e494a959c1190101437626590dca563194c13f52af859e0dca956c153026520de41b86d091d31a5c12288e8a55718b43bf52a980ea131a953c2d7061949261cb924884e709cc32a52a5829e04b2951c1e5254319d42fe529f8dee483484090c2a53b05dc880529b8cee0e8c3bd52998d32195294bc4cb09dd4a5638885370f0640842d2529386fa0ee2948c23f070d4a3e16b86f0a51b1bdc29b876511ea1692945c2450719451e8a384a8a5130e6c8135287847e41d293ac4cd24e94a162038484a5070f441f452818e461a3c3c8527f8dfe456293ac6f7201f1d848078553120a49d293ed01b0f0549ee3b192798c4a1dfa93bd0030aa649d6318877ea4e722a42aa5271a1261d8a937c1c503cd49b644788fca4d70f342045269a41a124c8ffd1ff11f9499e3b19265a23a0dca931c6630a6e1bec26583e509de1164439888ca4c306dc2ec525f8af61dca780cf051e02119471e525d9146154a92dc70506d1496633987070ee5495e1cd83b8a4ab2384482525391522032928c3e522f5493e38084310e99493608181510259492e1168622a49308fc1c6511f8a6e1d8488f524787260e32922cff5248708a41b452418f8648fe40e81f8a47b140444888a4a47709141c3523985920dca91bc1d313293e5e7cb8f74a1ff198c87f517ba2f6430a91ac1e5061548ce48292319146430a917c6690ec51d8645187b90ec148b61f2922b8a6e132c37d84eea4531ecc3ec5227824648963f687b6a44715ec3bb5221812a442290fc095018148763208772a4371a5c90cc71b0f21485e34b90f48f2f1a5c3cb5037a06e169290ac5ef242713bc908c88f1181483e2bc8772a41b199c3b1520ba1021d92472c49311c9470622291c0a413199c8fd9207a1021d8a902c4450aea15aa901c87b114d480634a90f4a3ff1eec2d151fd845602028fdc4d323f310dc2a951d78d2a16243c851c18aee15aa8dcc22303dd468e1158622a2fb10ec2a9517b89de222c4525165805604b289cc103025944c621b8556a243036c04051178a5614a426d812ca20b15fc26b856aa1ff0f942f750f78d2a1e42243c649090d433e1e6840ca18f22a42a950c3886e40224cac6fd132942c622191c0a10f1a448675069806245ea826c245216140063a990869ffb1d748264ff78e9e411a481c2b723ad23de8c891308ec31d3c3b048f18eb63ff2477c03d20d123b638a910491d71d6c87b48e98eb243fa473c75d200123963428ff68c0b177c30248df8dc2468a46dc759218523663ae917c91a301148b246038bbe180a467c7512241233638f91b8917b1d5489c48bb8ea6445a3b3c74f0ecd0c4e0a88312916f1d6486348b58ea222d217fc22505fd0dd63aa83748bdf17742f74115806604520ebc03503ad076601a81d883ab00d40ea43e7806e0f9a052c0310149028601880a0814700c405140a78062029a091c045024504860228120823f011408f40b3808602ca05ac043016902e602180b883f7011c0fd41fd808e07f20fcc04703f107fe02381fe87f701241fd43fd80920ff21fcc04907f10ffe02483fe8f071d443c1482591ee2092437c8f710dd221647b88ba8f93240c3e4401191a20042409c8d110251f4e46887d2905b234441647dd91a21f72433c8d11109219646888668f6b23ac3da485d91d6217240dc8eb10351fc647587f08fcb23ac3f2485991d6219241bc859106d20ae42c882a912b22dc44a488f916e223a43ac8b710e922b646d88cc913f236c46c483391da20ca445c8ed1115218647688bc90a32144430488790a2227a435c851110d20be428886a904322b4417481d915a207240ac8ad10291ece47887b28ff723c43fd47b191de1ec240bc8ef102d1b4647486d0901b239c36847cb91ca1b423e4c8df0da118ee467863a8473208411c41c1901a0702031c7cb00c51f0e3e480628f831f0c03147b78f82018a008c7b700211ed63da80108f671ecc00851f787ca198c37d845f013e0a040e685f2a3eb243484d50e78ea2439a1b8c75506e10dce3aa837286ef1d541bb45578ea6155a2a9c7530aa5) (q (ReplayFast.packedGroup 6 0x5146a354b3874634f2a58c28f23cd52be37686d70e8e0c32a56c45701a2029aa55c13901e2047aa54c28f19cd529e44f88a69a0b05240a08d04a94b00f401c8280a9470334a50c08501414d7e2f285eb26bd527e2e09462a93b368c2d08da6a93700dc01a8d569b9b06ec6e6549988ae41a2a4bc0cd01aa334aa4ac033006e3402a3dd47b19e5524e181945ca8df108ca374deb9bc216846f554919a0a1684681548f8d6e492aa46c8ad10960ddaa45c0cd010a02843e7c7cf036551762f285eb28b9522609d81209a3b01240228d1ca90f1b7c37585e70bd214bc2968473081552166a48ddd0b4237a2a41c3e51b95518636f86ed28c152062f285eb044e07aa90ac66307ca4852a3fc49d07ca370aa3ecdcb09d637b2a3dcd4128f313ac6a3547788f24db2a3ac4d30aa951ce16086baa8e317942f3924b2346516aa37c5e70bd2143c206546d9bda37942d08d4aa8af00eca2b546b920a40641b954698bca179ca33c06b00d2188aa32cd491b220f046bd546381ca131aa30c12b0695517e07284bea8bb08940f5545b9a96364c1e08d7e9a47374c6f584ff1a4551661168368a8af03f404790aaa8ab17942f3945380fa01ec3115451885e1adc07584c4a89f0e8ca26c7070ef5512e0ba8171005d512604d810902f1182e022860b1c65401e31e86430545182e30587050c16401c39f8e5ca00f41f471684eb200e393aa22c70320f1401e3058049200e394283dc3cd07d9182e0238e41009239446788cef20f6054c28b8423288a04c401593c10c161032a22c04d06860cf430491eea87f1114245507ba87e38f40238e410092394483d8609008e39040248e5119e233bc952802b00520414105852700fe103283dd43f1c7a053c0238e41009239446788cef067e0d0c19e833520f6149c097543f809239446788cef288a50fc293c51f0a4e1bc2a22c0471c8251140248e51067a071ca23c6090415511610e821f288739141e08e48a88320143f18114a87f011c72080491ca214841a183350e9950f610f820aa70341cc9c0812ca0fb053483e543b8386079aa1cc2e304920e1aa1bc2270bf9384e7098f2104a23d62a1ac73d0de11aa635886a90ca942de37790b6a8670ecc7fc543187ca4feaa17c71321354c5e3809316a5ef19bc1ca92f6a85b1c841a4500f8e22134c807542ba4e21dfaa14c1d3106d23b62ef88eca84f053c0975425a1021562a11c763210245f2a10d22f214a42baa0fc2c70e321f22a0ec2ad1afd506e2c68798a8330544099541791f6505644f869ca16f15cc22590b6a827135c2945411880e1ca429451018ace4402981c7210eba4c0aa07d0032219503689191f482db15fc0b6540b8f3a1dd2a04c67d215d501e84d863306e150161568252a15f197c85754038d1243d2a00c8ad0f9520de9ad82c7106d4ffe94183e9079a14a29fed171114d4fee2f7845927f321d446053f78b061e429fac22703dd4fce21583f0a7e30fdc8f9890910f611a29f7c8a911fa1daa9f6c58f097945de8bb83c2a7d71d6439393e985aa1bc29f3c2ad07854f9633f865d093a1a729f1c23306e14f86154869ea7bf07949eec67504f54f6e44288d4a7b305749ebc0e903714f5616d811706194f4e141827f03ba090401753d18e420d7c83853cfa1461dfa9e6c1590a9d4b6e3ae92daa797428c34e53c9a78e054c09790770a1a0cec9e248bf8c4222fc04053c7820a041c9e2c73f0e6a1bc29e1c2ed03a94f0608381050de1003e007800708ca02d49dfc3f90fbf20bc3ef53bd8d260a7a9ddc1530a2e04ba963d2c70c45202e06a880b094d4ee6171824907194ede40381b2a76b20bc40f53b3806203443db53b18bea0fb29d7c6ab0d4e19529d6c30302354eae38585fc891b20bc3fb4487890e12329d4c68f0f314e9e3e1882105654e962d08ff0a71b4e3440747d590a21f529d1c0eb098d4e8603f807b0a9d003608f800d03f14e7e212840ea73b196c9ae539b8cb64e6637c8762a72f0b549ac53958c82194c13d53938cee4e46384877a869b085c01a8045027a1f1a1a2c34d0dc60d129c7c50f0a9d4e3640b81faa6a303649a8538b8fca1f6a9c4c1090de14e1e0e281eaa70b16ec2a745f98bf207aa9c1c337065a1bc29c0c33d0de14dfe2fd83eca6fb11cc2918408a6f707649bcc1fd102e203a3f4c8150fd14dde18e81bb03f9433e1e690cf0c220fb29b8c08326e14dd68a687d8a65f04549978120a6e302d49b887d8a6e703d40b481210fe21ff29b8d14d01454dbe04280a102d21fe43e6536d811a03640604781a00640ec3c0536b8dda1b7c1a553698eaa4d949b3c8ad109624243c053658d8a1b349b1d09b2037406c1b85361847e49241cb82d705c609fc140935f844607aa9aed0a70ec54d6e163835305dd4d663908346a6af039c828535582764d1407a87db0fe20482881c03f22054d4e2fd83f0a6a30234057534f89ae14b29a6c4e10de14d2e312909aa6931b241b8534781ea047a9a2c087016939d60198037006a39d29a1c33102654d068f5852ca67f0434017533d852e1952867c41f219d4cee13381e8a2231d74122869922220e32283c3f30a0d4ce611f838aa6430b749905337899613ca890d12105454cd60a78132a6671a44103860ca6630454997c7e30fdd4cb6384839505ae1dd4321838ca6570b1c95f532985ba) (ReplayFast.packedGroup 6 0x86e10d88eea85f19fca1753a98e4a4ea2685c04d1a15531e0a194c6a9bb032ca6e54cb827e532a052c0cb0149564609d948aa6e303149b853c3842e4f0a867c42b219d07062f181c0aafb038cabe557982a655e20f5c22703d54ec621793b0aa870e54aa145f9844e17e2ac7c14d29e1537e2d894dea88f0884a2354d38e4a534aa27c673289d363631f8d8ca75b055c9d6539786be4e5a476c68511d94df6210937ca6671cac999533b84464cea9a1c151268548162c092048c0b1c3c30248d182722342301c70f0c0522de34488b68c17010c305507b883e41eaac6c42907d54a8e38592a2a4d7107c935446d884211b2833c03d20cd50361d7940d2115402e2ef900b2199562e9c4809b02f1558e16d9562ab1349c4a17558785724bbaac2c3a30ef143ee38d90faab0740ec1b855818986426a9b1c6250c564d8aabfc72b0c194ea634793a90a46183289dc229227555f61118267058555ee11181e6aaf314640985577883a035c3db440f884211cc20747d58d324db20ebc1bb03ad029e0308059014e1f541f3557588ca032c3e887cd10b21f5c005c3f9001602d2ab9c0df08f2487aab8c5430a5555be34c8488a6a710ac9a941eb8bf607aaab6c64b0ca6123aab5c63d0c9609eaab4c71f0a65559e07280aea09308ac82455658136026432a556385b200baa3fc3cd28fd558623c955f81be12faaaec667086e1162685c14f1a1543ee3d090faa51f1d74947555b85b20b6c86a555982e605bc8555557886a1162aaac2ad245e554e85286a0aaa31b64370874c91bf14ac38f88df0a51553e2f485e70dd61b7c29495118842102a152d34501ea544214ec2a50c960a72aa6c5df0cfa2322aa5cbd31ff630d2aa4c7010eed551e122838aaa8b161c2c48ae8a89b19cca265543a0ea1c24aa0c6430ef554fe4829019255d54f62b7857109ae166aa9dc1df039554e616e923aaa6f19642f74fdb89ae16342b542418482027272dce5b1fca11947ed5535a0e652fc37855338a4604baa98c151066204b205cc7d701714e260859388a47f020c06280a28feb48fc3fa426184c21952a97c1bb03f154b601b84190f8d54ae2319344aa53108c040552787f6118c9b654dd810e5372a92c0850062035409d80450f6e1f043f687f9229a047c090816902ce528c05184d3231244b48fc47cf8f9e028aa91c48126d954863e3889b0a81547e4178062aa3b3d4c18d8f4aaa371f1c40481b2a9b353649b647318e761cc49e051f18846057428791f0aa3310a41f45517810a03448b395048507115c405427984f2190c14155158246544e24683fcaa23409408f5441a88206caa87c42b07d15436212840ca88b1c14a22550b810602caa84c3cd083e0fa2a83c4290a9d541606884570145540e04280a2aa031c942c894d6a9ff10541fc51538276454c09054fd845a0202a7dc15d01b606e2a7cc641091d53de04180c5016953d69e0812e86830cec1a086f0922f1e8448b54f388461022a78c0fb025d0cce19983290de153be1138e6ea9db259c4b18080a9d71c1416b906ca9d3005400e8080a9cf004c00d8080a9cb0f3c1f65059885e170482c430584763fd217bc11b05ee0c1437854e38122024c32a54e18a26536aa6fc42d02a6144c2a7537f88564dfaa1dc21b2875537623280b4814b020c22b80a4a8e719c4a3954db82a64c42a6cc47108f61952a6bc6950f31535634c8484a9a7164497254d1875608cc3c052018b2248029c9c713075a0d4c802909a873f0e7c9c954cf87a20fbaa66c57d031a412a143c28705261952a65c4ff024153260728093015d531e07982ed022953160a98513025d530e01681eaa98304ec07a9153023d52fe28e8107025d52f60819076a9731204204504380f2410aa5bc20f03760762a59c481243d52be20f848124d541260759048a93f10bc260549d806e106c3e3547f884e0fa2a30c08701654fc62bc81a891870ef46cb4885910a230a831d06305120d2410553559ae60f046c34cd399a6168466a4deb812a42aa6dcc0c726a934ae69685a11a55363632794b6824b0d7ca2e40ada96619dc36b83a30eea1e6c3d387a90c9e52943bd86ed0af252e4056828126be52bc0c38303022e4924092831323ce2dde026804f26d50c4e147828b26b1049609283b90626365a092c3b9024a365a2edc12506272b541d48ac0824b0eac1d68aac815b52e432794a50dd61bb436b818b015a02ac0ce826724920c44a5e94bf0bb642ac086812504520c4c0a883690256165c6dc89b3952e0eac55545db8bca17a41f7806b135626cc4d3899b293e51fa092c1250dae1bb418885db0bca179c8d18745085e2ddca4e8b83175e2edc5d88ba50eaa0ebc16790cd0e261bec266925496f336342d08d8e96ef17942f483ef16f22dec5b9947f16ed049602690ab0dae1bb418886df0c8a19342f285e728c20d1c092859723461d141158e6f085e0a3c2448deb171e2e845d98bb717622e945cc84370cfe12549f854bf8dae1bb4188864f294a1bac2f385eb009e418c10590ab021a049409580810b2e1d142178deb154152f61338747236152e6327827f04f60674a57948099d7031c67554b38cee1b5c1d1877b0c9e52cc0cb827f2966039c33b83a30dae1dec3ba87a929721bb40c99051061952ee8018782a973193c0cb94b785024d7c13f54b599e6)))) (q (q (ReplayFast.packedGroup 6 0x1114555835316762f843409524a12b2fcc1a98bac9c9b091416b8393071a385e0bb8b1094872f4c00095e70dee196c3b188ff0f7a23e441988fb22e21e8c1cb965117e618745d6835326b60f0c0e682a92ad64e5484a8e168c3b290c522861d1c2f43fc6504c35913e5972000c7a300022b524c8d1710dee43fa000c001186a028eaf387a32c6e0b7439086f70cb61d8c26688f321d623ec44f91310ab2585c3188441262a4c84a9c83b102fe06140c4912f23223a0c70b8141019a028c3e687d7016a393434f82ad055e3bf44c7899116aa41a47c280bd082246a261ac00117a70b741d8930a973b106ca9049d986a62f72000c0010f462b9a158c7471ef50006af386f70cb61d8c47c888b099a592447f87bd11e643ac47d889f10e61e8c2cf913105620f0c1e39653028e06cc40188070ff20004352849b0f8a0d5c56042b18dee196c3b188f321d644c40b0843711f2222c2669649106623ec44f887322e21d3c15482ad055e0ac487f8bd327ba557422e869d07c2528434087d1173a27641cb899116761f141a982c72c312e76b3b8b9c97a72f4cb398c33058e4afc3088c34a7bb125415682a911e643ac898816111f645c437b967513b20e5c54949d98dee2a4c47990eb22620584122838d05ca0b149dc950f27ba0d4c4ec8be12ce22fda9eec8f910660bbc0e693dd164559d6b3a9677872e0e4c59b5675892a43fc5ce967393e627d45c48b410c3a30ca5ced3b925160b5c17289b7166e26e45ce8bbb2ce3435434c9094acdf0ec4878566daca205dcaff8bdd169e0e4c8728353172d59ae88e922eacd312547de56678e323fdab32c35305e1598e02780510c1959863fd8166ac2f1334b0b5651872e5942b2fc43708b9597631890aeac6f05849904f5fac6e3d7ab2dd151094d59661cb9594acaf070c1a54bc7978a12545e353e787265652872d22f21ca4f9aa92c4952a4959562bb817702d9594e25080cd0d4218c422e56518aee05dcaff564fa2ae06ca3e7c085019a1f3a77ec3bb07823bf2b26d331023d592e0798114a88303cc0a09440ac9300cc01b84f49107220c42e83e6ac8f0b141c756458bbe1c543e456438d021a7a420c217028e0334420561d8bbe5872899c2df2265590622285810add58fe015802d232558f61238243005d58ee24a9556ac731bec8b890fe8c3b08ec1ce861ca5e3112c2249563005e077418552b38e0a4bc230ec1e527be1d1c30d861d056e4acc1845637877a3b7ab1ac3a9255d58ce00887f2901b13bc447880cac63113432a562f89ae1bc2a09c57f2825232634288c8ac5b454c1e2562b85c200ba7c4c699088a1604adb82431f1158a63409620ac4f1a642228654ac4b05840b656238e5608241a55211a42213d2b10c4950d39587e9ed869ca2ef45dc9f1561d8e2a4562b0dc0fd0235586608982f0ac2f10ec2ac5615847657de2f28675254657dcb075613ab124e2432a824702f15736ae68178aa1f00f401c82789ff31a5c1db8ff888a3114435053abaa1e4eaab08c3d12a1d583ea8792a298bb197432c8c5cac1b00ac0bc52e18e164b82b05c0e3015d58260c18280ac0f19ac456560583ba0a021e7c3cf0899580e16e930aa50f0e4494350ef8d0243bab00c3b52a8d57fe2b6856f0dde194c1c655fd8dc215ca98fc3b5263d57e637d83e52bf244c28fbd17110e647daafdc7c9117157e69fe85f2abef0f3c32a55f5879e0fbaaa0d541071957ce0d580e323b557c645390c2abdf07840175539876254e2af6cb2d2bd70ab454955d1a86e57441f455e9879e0fa2435c06310d6129aaf3c7a92b8d57960ac811aabc719242b955e1a0ce0a7c15382232b91577e32c940927b64c02ad8c153025d4ef610493bca62708ac1614ee78e564c4a76ecee707760ef476e4f89ab6215aa73dcf911cf613ac7c44f4d85860a8a773cf4d077e3b9aaeec0eb0585576e1eb84e0abb31bbc1bf8570abaf0a7c88482a6abab41bc83b8532a287013c8a155d384060a82ae8c42b286d573e32f8254ab9b009c27055cb8ea6133447055c981ba0b0aa1bc5fd286e079aae3c7a3165d497685484d324ba2412ae2c6710d75570e1049599069e0d1c01595c182a204ba88dc693223541d61229074a42f161c90b55bf8e26400c81d909b0c664462899c2430406072a23ecffb084a44cc23e8570ab7b2474479903b20061bd4330926706ea1b24319909aab77198437a85f0a1731bbc16d90b90ae556e62bb95b7ab66512c2b6856f09be56d6225802eab671374224856aab631bac32a55af85ae4922ad6c68b0b02122aad5c6712b5308fc13d548d8eaa5232ad0c6592b421efc9f155a78cfe0ab49c955a58f46568e38d8792ab43074c1199404ab3f1a4c104911aab3b1d8c479903b07561c4c88c863324e1560e47986332b05566e11d86710ca956667fd9597884a1022acac577253923ae3bc864111d5564e41588fea4e349c484d51638972458a9f1c2c927c5562e00887ff02d122fe30f88bea5a31d7496853198eba4c62858c3d72161421e2f39086a0171d4480555898ca2562aaaac65b2b110bde0ab82f684971d7412551ef80a247ba800c43720015036389940ca52f1bdc94b55258cb65552a75c75d29d5454e07a9152a6cb03d4a925101827606ca007c0cb001d156e2ad9100a4a318b49b2517b899a45ea477c6fb24a1) (ReplayFast.packedGroup 6 0x599cb2e837d0c925a525cccbb3092a2e62b50c7250de15a7eb33905d2cb95a76a688822ad3719bc3ce8772ad33447445e568f8cd65a3a7c1cedd1f0539ee01f803b1cf54eaea7893aaad2f406479288caad2715ac0c68572abff16347fc502782ee15e481395ff0f161ddc36c86db2d255a5626b858d0ae55a4e0bb8579071a194c2b8569182ee4072188c03d00760c42b47c687086a4da2b46c58f29ad5a2e81d93e2a8371c94a0d500b8d06402ab44d2330f054b8e39492d0a16b42d486152118cc6484497156879152430ab42ce8f1fde13ac7ea5683a2b2228c96646d18ea21b42b40d3632b3959fe32f9098ac7b441cb1e8570acfb05dc990567b8cfe196c9385675acea2b2ab3cc4c322f91b4692886d122b2448c4839406a4a318dc928567784760e92b3ac3ab163543b634690ecace73ec47d184eb1d01566e346959aace31b64299566f8a5a14ac26c840aacdb3c247ca83c11ee559a63ac869721d90e260bb8388accf1c942c68794a1ef163c87b4fff82ee3ffab2ec58d21e90e061c08654aca7132c823563d89ba137cb1e8654aca32bb42c88afaa4770b5c1c9923aac9b109c1f8563787ca309aaf7c667189d40de81b91b4abdb03c409c964ca44b489409054a1872a5282af3c399252157661cd9538ab7305740dc523b876a48eaaccc49726e10d7616a811906ba0c32975c677015a4baaab5c42907e141068209556aa97227c45955258e0e19cc2fe55218926228486154f1807e00f42fe53ababde4eaaa50c3b520e950d60b0810f035a068a9eec8d70d4123be26688ee80031eb400052ff84764bb4aeb936d038609f2923c17725bd48d62ef8685087622b2897c12b09b6043288dc72b068d411e3a783a9059e1c648234991932243c632686f09d070b3c37b8e8280031e8c0008b2ca1731c7c38282d704962f82158c3e10561264616c90b89083558c37842b189361162000c7a300022b9a051c70505aa0d7c9e8830f023253c2000c00110821e8caf382b1074e259c4b183a91582028c58286f70cb61d8c47d917111f2264455582c9212a2ca430890ff1645028e2bb857f02da4414adc864d0145425637b874f1e9d264600088410f460ea4560896312ce0e9c15895e70dee196c3b188fb113e45c44c893972bda080c87795b90b022bda420c2b10aee579c37b865b00021d8c479903b11f21e8c3a7884115560b2491c816102da590458284cb2c3a3fdc594871908fa2b02420c2b10aee579c37b865b00021d8c479903b0f4621041b583b915823e6c8c4839d15253d3e265961c88fb566423e95b29e4b18dc36683709d07132cb3342b1abce1e8c37b865b00021d8c47988fb0e9e0ac45888ae721d610dc898836d2c725534726cb231c2f184459442b18f462c4415895e70dee196c000876311e640ec3d18aab05920dc431c86f70cb61d8c47990eb20111f363d887cc85630ac4420c2e9062a579c37b865b00021d8c47f87bd11f620a48b887a30b3e264454995ed046643941e382551082094a4c8c35f05aa0e7491a92b316462b9c0e692e28563579c3d180010dee196c3b188f915820b3c47d874f16222b9c26692bf165226441584c1ba6b60f0c0e682a904f92d6e2a1871f269d028e390875b05be080c47b935909ae50d2000c0010f462b52000c0a300012766102911a87173d7c7a740a3874e028c87881770aee16e42c0861d048a0e3c1c582e305ca5764324844b0892575c027802e8c3b00e401d81a481471e8c57387a30146579c32d86f70ec623e447990eb0c3a27649904b558e0650da4ecd5e70f461bdc32d876311e643ac0b091311621187641983a70dee1d3c5888245099a44c496e8161071e2b045498aab058a4afc9ad8b2903a60ac63088b2281470e9caf3865b0dee40340b08b110ec623cc875913115cd00063d180a30002579c2da85ad0cb61bdc1588c250afe16046048c1b18261a0424a84352cd21d8c1dc88fb062a21ec23483f307ee552a158c6f70ec623cc87590c31811028eaf387a305621874051865b0dee05dc3b188ff0f7a4c840bb824517c257b41e189d9172d028e30e82b10002579c32d87a30dee1d3c62684cd0ec21d8c46a80a311f623e447990eb236a4b9c80481610c6218d41228b550b0a2f848578b3b16b62cdc38c92fe97c30b5c9234b55986a2d5230ec2b1000216e42d687a30c3a08fc1cb817711ce4ee40d492490896112401c82e5142a00ba30ec2b1000216e42d687a3189a0e5caf386f70cb61d8c47990eb11f220cc973816117a656bc92481a717ba2e5c162810f2cc90ac600095e70cb61e8c37b876311f623cc44f90eb21860ac458885812bda43bc57b42b1abce1e8c15882dd0dee196c3b188f321d6430c70b924885630004af386f70cb61d8c47990eb218616e42d695e70f460e5c15881772b5e49240d382e50076046c033959485630e5c37b865b0ec623ec8b8861d212a0ac2000c7a300022b52521c3e52aad000600087a314862f84b378c4c97c32f8452180012bce1bdc3d18e4d0aee59b2726cb6521ca393484a4be1aca2290c00087a31899290e00095e70dee1e8c5218be1225e0b74390865b0ec623fc3de93212a720ec4b3793150726061474183c3175a0bb41a88f2528760d1a897c2ad2cde2d925f0d5e70dee1e8c32d876311fe1ef4af58e4d078642540bb85770ade)) (q (ReplayFast.packedGroup 6 0x5f1e3309422af835f0487f57c58aee4412be1c58700021e421c4c3b507114a5e1d59270a4db0f94864926d252d5f068b790c8af7f02f424357bd84ae033c12957bb842e56ea93bd0eb24ed56068da84c32b015ee63c183a7264d5ede0b092deaf6b100c24255ad888a56b2bd9c3ad11695ec61d59348af5f424c3c257ada7f2555a99bc537266d5eae1d690cd159d4cceb818407250a4ccc09590d4af5340244549308a6931e143c18633269141061f29040af071e94bc157a187ca198cbd057a780fa06e2bd1c4cb2f455e9626683e509e94cc6078813926615e8e29b84eea6cf1d44343843526cd5e862499040af3f430cbced639114d41163a882cf208a422aadec3ab2b7945d632c83e5086e430c24e9174a2531c4c894579b8e2249d2bccc67f0f095e5e24b876b11ea40a2bcac0eb09815e4eb59876aaf2343fc8b78762a8471334a11578f8b1e5e32b40c7132d015e362228572af170584bc357898cb61daabc3d13121024322bc2c049008e181a8d3d1a70fc15e0e34493f6a38316048e057818756426cbbfd09325f15606343877e919f5604467576988765da2bbec2cf11c15dee249843524c55de6380925ea7fb430c9fe9322aeef108c2065775888a163c2b552078cce1b1c35e920723f15dce84f93090f0622a436391f8aee3039c161576f82065db604a8178aed7119475c54fd885e53f2b98c7a92e615da6343925caecf19fc92e520f8cde1e9c380920eaecb0ab48775763892640a2bb0c43f08825d2abafc4970cb6168c47a8762aebb0724173575b858e1bfc47057598e2642d2babc42f24955d562cb84848f331c6c3cc4dcd841e3732006c7f110360032ba9c133025a1c7c9e057518e021dca8abc0c72202455ca30574f9ede39e42758f649f0f0efc7c3574d81c60b0a929c75323f6134c9294fff91ce15e47ff574b80221ffc0b356eda02e074cb7688f8a533091494c574989a645f2ba3d5bb22de2472aaec41b083a5572ba2c8b30b455d0e44f884aacd759ac8c453df84760ae41ce93deae8310dc456573fa0324622b93c4d3208d5ab680c87b9223218ac3b1538d841e4e32b28c6ed2d5943b63ae90ecaa8b5514b2856278eb6589aad6c4b32b5955d620a9574801f105400752cf8eb64b3a991c6fb2645181e387860696b715fc5ad50ff8df643fa62ec65b18b94c06332930091cf15e41cd8177071a1b6cb9388e6a91b10d4a46518d8cca4c040e9918cae7b198caab573b95f242545855739885a12fab9bc63d0ee9561633b95848c4f133496687630c4e18a4b6857358b0e1c943cac79120ba1e52b92c07d2e495236340948cae5f0e84b9757338f3e5cc62bd9258ae5f15ec384572d899a132c642572b8ce653c27edd65d0c9215e47ed555787ca555ab94c8fb10e6555a3dfc7bf06e1410621a9040aaaf124caab57278c821deab92c07509815c8e34084970d395c8633e869cae3f021c9b9506f8eb21c94378853320de054c9e0812cadfb1e94b8f532f82724cba9cac6712b3608ec8c382b922c21aecb7e9394ae3f161ca01532f81e24cba877c65d21dd49969328764ae071ca4b81571d8af61de2b8dc68b09115c6624b86a0ae2f127432e86a0ac6719fc34e4b4d8cba2d32632c49718c907de0fb9632a5af1a2c96b4327808e011419353e1a7c24f7a384c7090eed44a61678755099a44a2b8ac66517715c4e24b849d187d5c1624e8b8aadff5c1448552eb8eae4baa919d233213559e6b3c96feae2316142e748eb8aea23aab87c23b0d1a0ae414f570da246243442688a909a6426cb85c6310ab15c2634682a0ae0f194c150538d83764e340ec57058f76404ab81c4070a655c0622b87ceadff1a1c84d521d8ada15bc36c921cad030b3c1d7968084d308ec150425984b209a432a56fd844e458a406c5dd07ca2032b7dc67f2df31a1c57953ab829a04c2385c66d0e164eaab70d6e10d755bde9b19270a69713349a552eb8d324baa967c5e7259d32a665483e518a15b96b728772add30074b7455fd8b1e1114afe90f6adeb1da41b856f3892a3fa29a5d34b0c4e18b493856f18db25bbe3208570addb20cc17756eb8cb61d8ab74c06702355b9e20183d8a59f135c96756e58db215aaa8fd51f29fd5b8e119940ca59b23e4479915921d64b32b70c9032dc104d69e0813493b3090c4ec56e1885e12faaaac67f2aa95b7e222959aa25344a4b4189070c5a4562b6ec2330ece44741b850278736409ab03c755046610d4b0356db8e52101ca0894bd0a654d2e3a788e122b2241447c934aa5b71c241ca92daadb319fc85456838ea61dfc483968312095b5e833834aadab209c8e642f385920bcab69c02b005257429c8c3a127215b468ac96cf914a154ab66c7510bbe1a0ca0056cba07622e2b64c70907421dd2b63d01927c55a66b4c8766ad8b1e4c3ca86950b29192e325827ead8719c413e56c184060d1ab5fc6ef2c5611242b956bd91f2222c279534ba6961d8aadad5b32b6a15aaa03d0032076501ab5dc63306e95ae60ba844b0ae55ade10195d6ad6b19c413f48c98bbe2322303c6830c0d4ade16492b727315ace84092e6ad63069c0d5808f02f15abe06d80c0ad5b1b5c2f2906706152e665cc8b8ead5705dc92456a981925182b15c2df2c555a9e06381b2908f0eac42356a58ca6112422594a5005d5a8e2bc839eaccf) (q (ReplayFast.packedGroup 6 0x179435b874b24be06641cd946d185a32bc41a8bb6a27b44fc36b80a90f4e188405686df131e264c35b861f0e9644f4a36925f16d5331e054913f0dae1e9c31f87730eea187c1f5819f0332516c3a5836286c317942f59828824b356466384571aad02a6054913f024a51f43a3861f06be0d840ab811b29d2038c99f547db04e51f2be6c6450c7e1d1c35d547d815251963a5874706c54cfe0548125007244fc322864f0c7e1aec072916123514b766678d9b08ae368a1b1d47d1a11049696e80a9227e179431f812506c20d7c1b1933f28ca09341d28d550c3e2f0c8a081d31371519689f80a925ba04941af933f0c9e18fcc1d80a9227e18fc4c98bc2a67f193c31f82bd04fa0e943a38db0a5bb44fc36f86ed07624c848c892dd2ab2461c4c752dd8dbe1bb41d89191264202a432785e5262a4b74aac945d136e298c0e98d5c97870d8c3a388be94ef264c4c7955881532f0c53b982d0152332e0d09464815302a437686d7178629dcbc8830f0c9e18fc13e8a9319964cfc6a78cf705da2aaabc8d82d033e519299fc3c12fae34ca890c6eb0c9e1bb431f85eb0bd209f40cd80ab03124cfa53bd13f224244fc15c80a916ee1bb436b8a77074a5f441878185022e066cc1e4a7796ee193c2f283b126424b74aac8a77136e298c50986f90cc25e425e1c0a9227e2f0c15c97cd308605fc99058438dda1b5c1d28191061d5f3689f8bc322431ad46d84bc396ee44fcc21913f0f5a2ddc36f86ed17860d240a781b900f201dc0369120978744fc3d69847309218fc054864f04f61b5c376830b16ee0e9c19f8bc305325f348d989b6af9b5f340c98daaaf9b1b5c37686df0dd61b948f681971b552f0e36b86ed061617940b0817b23622cdc5dd89b717865f34aac8b88b0931b7c322864f0dda0d2c0a781b901b60a82c23c0a90c9e1bb431f86d7308e06540c8817f04fa0c3c1c783a4b08f193c376863f0dae06540c8827d061e0ec41d258438dbe1b5cc21815d0e99610e322863f0d7603a445f4ccb9ade35441288ccaa8e7085c10c8d4e815317942f594812fb602a41ce86d706b902a689f86df0dae51cc3a686b50bca17acbed861f290200f45bb86ed073a0c3408b80a8a8e7610c89f803d16ee1b7c32285e50c7e17ac36b861f0c425f6c3a294730d7602048dd983eb08744fc3599843308b17249ec46b38dbe1b5c359874cb08744fc35b86b328b545162f285eb007a088c8a281e883c7179c2f48517081902a6855863f0bd24f4c05481e2a32f465c48e5841aab20e32c1fc6df0dda0d24144936ab07b60bc8f352538e2a494ac1dc2b904f960d611394ef306710c496355eb8bd617a4c194c7d8cfa1a0463e513fa27e17942f3924b08561d1c3a58ded1b9636c42758df3033e342292fc63f0dae497aaccc2c905dd51c667b84eb1ae94d5624e9598a27f1b7c36b9455306a60e489f874d08624d540dc94709aff357c6bf825119b54d5636f86d70e9a516c2d98df6a27f00043d7913f0ede60d49aa983928aa06e469e513fb06a44fc0568b2d2bd635eac1cc5e50bce60de03c80770c4560d62f385e50dbe1b5c11591a300f210c4161874d015a44fac19d44b220d60c62f28b22b05f1b7c376828f05160d1ac16d3551a7960ae2f285eb04ca60a611181e88f7f08cc16483c1077a1efc8e6483585921bf411981d3239a20d417758278bca17a41f75825a7aa02ac85558238e9a10c48d14deb820637aa890c6450c9e4482c10c6df0bca179c36b8221303f1d34c0ec4310c4544fe00087aea17f1a44203957ea15b10b489f4edf8cb642fa303d10d215a181a76aced51dbe094470350239e123fbc2d08fe891cb58ac81148c591ca2314476581b8e361e8c9fb58198c3e188404054f98c7a53e27eecfe71cbe11947ee58179fd63f842328e62aad3014402684d72ad1605639284d730115fd622297f4b0274434567581191461ee48fc86c12419603e03580670a9d60361a282e68e471a3c3919662a9df00f4a77580b8e260eb48c25809809a014429958078dee282c86d8a66abab563c98652298dc6575205ad229016960160bb85772c81600e27f8ec0b0030c740fe52c381f64b0aa94c0512a5140360bb900caf4308ccbd0480d8df62032bffd6950c92506ab6dc4d72db55ff62498fe8aff7054498857f9920a4064bfbc3ab27c55c36388970cafeb1a5424757f3ac722422bf8c42108195fbe16486f92de943c63618762a11f1c5484748418e0a1d6c326844b108115ce3ad90f10ae52646382875b09ae163439289912d295fb626587110da15fae37085670f2149fe103957ea0b315e4384c3a10e113fde266927e8ed31da41bb46cd8d961afc36286cd1fed1186072905888b71184314845aafd343248b79322afcf45c498057e584660eac422c8452fca1b0c80d57e5a1361af442257e3875e50ba31dc5dd0cc610d431d57e18cde5b22befc8a9121622ac89197b0afbb18341e99596afb7089c0f4424985c609241c757d98cde1dd2b85d00321d6134cb8590a8afaf0944662508f8d0a423abeac08f005d58be3ad962eafa71b3c36086330c4a5bd2b7bc3ab2b074d8cb7b95830ec55f46382803d00760c3abd0c5dd2f41075655a91b51561001600281d4af9f1e948bc57cd917a447448e57cb9e121e2c78357c9884a102abd6c6632f5a43faac3c6712b0d) (ReplayFast.packedGroup 6 0x6ec5b68d7516fa2e246a08817118607e468d831506322ff40a78db501f6040c8938d011a52167c09984f9298e1fac44385411b8a0a3c2e48ce70196370a5c4cb8919ce03140658cd11b862fdc5fc4bfd862a0c749528d1a97f32df46a080c31b96173435c8ff503712fde1358d9a97132df46a0883d14de355c02b8213051e36d418c835b1b360bb40c88d0096fb0ef406394a91b6929be5378d7516db034c0678b3b9a82334453bc1951b3529bec158d9a94a308ac35a862292c7050408a48d9878235d2461c213063a07e245fc0c701a633821f5c8c31b0d0e1e33f868316d90bfe68980fb19ed02a60548a5307d60e9c322864f054e23641c388bf05fe1bb4528896315560e3c1a98deb1a2a0c7c6b048d98c8a193c8a1438787d60e9c05486450c9e179c46c904f053e0d8494388bf07d60ea42f28c33070e30e437a86610bce2b3c15482b9186e19f49ae48d985fe1bb436b830f117e0fac1d380a90c8a193c46c804f20a60a8c663838f14a1236617f86ed0dae0c3c45f83eb074e1914327829f054e012c66388d914a30ea456a4387815a29bc1c383a1155617ac05685e503da29bc59d864f0dda0fac1d3838f117e0bfcc188a5114ed2cee45f82ff0bca30cc5288b40870f22fc1f583a705fe193c37685e50bd60e1c6198b41167607b45288b889677191432786ed0dae59441858361053d29be1f583a9117f02a456043eb81520fac45f86d70bca2fdc17f86df0e9a56346e583e517b922fe05485e707d62fe42f28bf7196e2ff4330891d11f6227c45f82a90d6a29bc5fd48bf8c9e18fc05485e507d62fdc65b8bfd117e247447d91712b76073459d827d05fe06546654b3b815217941f58bf7196e2ff445f891d11f645c4add81cd05fe1bb436b8b3b17ea4c045be830f03225e4265bc8bf01520fac2f28bf70bd602b459d97db17ea365c65b8d4e9b2f02b41f580a916760ab43d38bfa97eb1ad44db48bf81520fac2f28bf705fe1bb42f586d717ea2ff40568b3b2fb60c2c45f4bf58152179c5fc85e517ee1bd4ba381cd17ea0aa435a8bfb1a3319f49ce4cb783a60e845be4bf5815217945fb82ff0c9e1bb431f86d704f60c2c59d88bfa2fe2df21f5c8bf07d62fd465b8d97227a0ae4c1582ff0dda1b5c1d2830f030a066c08b97d10bca36f468c94b0a27b0bfc890c6df0bca179c36b9822a0a7179c2f5821d0415365e0008cb707d6362635a87ae9a33299453c89f513261bd4b354cb7815232dc1dc8bf597ea22fc1c98aaa97eb2fd41749481117e0bfc2f2839706a6354454981d31645331e01d85eb0bd2025407e802e996f19143278a53053d2fd61a982ff01520ee46c44bbf859e2cde11996f487d722fc1d082ff07d6362445f80a924ad26dec1c931287d722fc2f383eb136e0d4c5df49b78c7e1b5c3b980ad06a60e6c4db43eb917e1dbc17f86df0bca0d4c5dd924f07d6520c5cb4a538bce17ac509c221041522fe45f8d96936f2e2459b91890f4e212c5e0889f281122fe17f8d8714262fd44db91b3117d26de05482ff14a6361c50989b7117d294e3768d870bce1b5c5294bf581520ee2509c04d009e284a537c67d0d3d298e37697d10dae609252ac3b9054d294e185830d209e4b0c5094a5186a6074c6a84a139a320c746b249f380fa01fc1b4498f8bce17aca1e44e399a233542758cc285ff02a42f285e7045a1d2c3a382ff09c651a4a2a924b3072440c217836913e6263c1818a130dda1b5c0ce90530bb1284e327863f05020b0c6f28dcb19b635fc22b8b4e93e7138c116945501520da4180898e93af51c46bc498f89c651a4c1c822d28aa440ca3248bf8c9e1bb4c2044e38e8e1d2c2718a63117e1b7c322864d0dd6179c026804b00a229c4244852f1446444c51948bf917e17943a3874b0bd20fbc1b148bf89c6187c11682bd20d5138e2f2861f0e8e0bfc322822d0c7e1aec25d864f22c241ac3a580a90bce284c8b18369117e45044eb8a6f230e263c97b871709c627ca509c61f0e8e0bfc322822d0c7e1aec25d864f22c241ac2f380a90bd6082c14f82a123361b7c36b806f06ce46ec0ad9481142629441dc864f0dda487c1c64a518c9e191415093510c8a193c14f925f074a0df40d285ab1bed284e327864522c218fc52a42ff8e8e179c05485eb045a082c36f864f0bca18fc36b8a1314a6295c6578bf505fe2944c0c8367237652045db918f16d60ae452ad12104f52946322864f0c7e0af415080df0d750bfe5099839045a32d43a382ff16d60b0ca0e42ff845a02a4a2a836905d2284c2f38cb3196a19f42f2924b085e1044c1c8caf14aa29443a3874b0bd6082c12680ad196e37b46b68de5198e035c8288d4b029237346d882ff1abd331e37a939c94c717942f38a6294271d1c3a585e7015217ac116820b0c8a193c2f28a13053e0a9c06e905128da298e217948e9427193c32285e7015217ac116820b1426298c35b82a101be187c3a3874b198e521c6fb84790b35331e0a894e92a61298e50987470e9651b49ab97cc94271d1c3a585e70bca492cc1c842f20a251b2092d3012d964f8a054c5eb0bca02a4056913f0dae1e9c31081e90dbe331c89e8b77307e493c3a6815307d61adc09282bd3031049637685e500725f44531898f136e074c0928a12a27b331c89e835f06a20aa436b80a90c7e44fc3d387750ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x187478c88db002e1bdc3b288f321d640ec49d84cd0aa618e49208924802f187478c921b00de01b400b859f0372466438d86970f260e9c46d8949125628fc6a78d37074228dc4bf8125134125264f789bb1a9e34dc1d089e712de463c4cb492b92b6464c6a7894922ea24aa8c9c9530c322524bcf892a802f187400b89430e361a5c3c983a71e32236c90b8925003324847418934802f3c6446d871b0eb2005400b80191286256c90b870124be5cbc2709192a4834464490461d8f42254c3cd87a31276256c037806d0372196cbc981610afa187290ac6f70cb6508a8ddc65b2f2d239e12288e6a3671c0c95051ad80de01b4038807329d945fe1ca91aca2bf57b4282513f8e4a4d3a844c3f7211144f64f38d4f13dd417e4e48d4f13a5414e03680130b1e03026f5c3912359378621992ea966f19a459b4cc781060314663950a9ba71bec90a4dcd8f4e5d426e5d6d5260137263d497509b8f1cb438282d52c5d362e1f290149aef196c8694d4f8e0e5caa427c84f27c534de1d1823b0cee5292689c04f009a1bbc370834e9a07013c02586530c920a9a679d23f08ca596a66fc221084a18243114cd9a7861fa63f494c694ef198ca18436380ae0f6c1b144e389c60bfc53b818f033a352253bc4e305fe29dc0be8d8a94ef138c17f86eb0dda043453b8cd919be032c0648d771a8933662718197032a36aa4ebcd4713ae33ca53bc0390bd617a453b49d789d6015a271c2ff00ae0f6c27180cf1a26336469b8d7b0326275a66cc8bf19b12fde36f86eb17ee14ba66ccd1319b2138c06882ff0186015c6a28dd9037205542758d029a27353c27180d105fe35140ae8cd91a25353e0618cd92b72138c06782ff1aed33662718cd9019e0bfc6a78d77917e34da6a7c5cd0b8637ca66cc4e301a20bfc6a28ddd0b5e37825fbc421290d138e5fb82ff198a33642718d4f0b5e335a271c05707b605742714d4f85fe3314689c0c303712fde17f8cc50326335a17fc2ff17ee22fca4b4cebaa2623425fbc0d51a260bfc6758bf71b45344e45f82fe9993179c2f49510917f10bc6a743f987960fe23fac7f5023d0bfe06980d50dd61bb445f8cc91aee012c046803921560bfc08e8d7b0316067408642ff9a26236437686d70dbe1baca3b8573009600e404690ab05fe043c02b83db13ae35ec2dd9351015a15f268ec4150f8d263e6e0898f1a39370e2f285e71b85371611691029b871acc311421f8c8a193c2f385eb043e082c82f832f01d6457a664c0d3019a332268fc1490276347a6e0c049008e35a26a0cd411ba136f60a38d8e9b6b593ca304ceb81aa33aa6cdc28f07d529462f285e714a1365e174907c9b17062469e4d75845a41aa6b3c307290135862d995b89aaf053c0dc4d4f8bca179c35b91a2931f0cd44c74d419bd213fc6904d29899613d202bd82700ad346e3c585989a031f5ca6e4ce78cc21bd48694ce1a04a2342668cde108ca374a665c14f26212366026810311b1331e9ba80a0987304843fb8887910e15025fcc0cd22a52e2636f86eb16770134028852e94ef012c964440d885a153a1b0c0fb2989015e02b8dc6861b012c66341e38bce17a4bf8405780ae34040cf8d9a80af015c1b08d8b021e086410b8d75107a355a02bc05706c2362c0a181e31a3603c42068cd114ee045459d830c94ef0d846c585e50bd60ba41768d571b3609c40f6440d83c6346c07880571b860d846c5814301a20c3408a82e919950c3607880451b860d846c581430066179c2f487e10fce1fb43e38411082a370420684f902460c5418e8a531acd078e1b08d8b03c61f9c1868d57298e30e469448d98bd617a401c97d4861b0d846c5814303c61f9c08786ed0dae5204174830d022a03cc5c48d2883c7015c59d80571b86078c1b08d8b028600cc3e380491b82109401980571b86078c1b08d8b02861f1c0218ce7009237042f385e9081612046e441e38822107420a81e31b89015e1b08d8b0286043c37686d7187234a4079805705d20c3c08a883d0fc235d43eb88d92d52339a46cc361021e1bb436b8057061e20f46ba830d1b1617942f580df078235046e585cd03720e7403d81e880af0d846c580571a82236402b8d4106c2362c5fc8a7719cd2fe61de828f1b6929de02b8d41187234a407983611b16050c67081150fc21f5c3e9c0c728c1015e1b08d8b01d21f4c02b8d6720a660fc0a78bf903711f4e6a78d57187234a407983611b16050c67081150fce1f4c6ba8a7719a2094468a4d4f987234a407983611b16050c67081150fce1f4c08785e50bd620f40f68d75049a345466882711b35345604280cf014133861b08d8b19970bb4a408d56996f198c9fd4c399712366a5fec27d07492fe62e68dca92c703cc4b14bf784d64d425c4c18d1b8d2cee6e180d101aa2cea5bec5b10a9d2db63ec8a6f818a542a1b0c7471b9507e63b981990ee9015e6e58057026e051c0a58d411b8a172c893405780ae29bc5b68213008e17942f58b7d06c24cec1268cd100621f043db914d102e07e400480a096fb011c6ab949b03764902537ca6f062a0c749618d1a96db17942f3841114a2372a537c351107a34046ab82ed0286525402380571b9629bc6e6824d17e929be2f285e7082229420f1c1e31b8120f637686d730560c349af405b902e20f41ad40578426016c02b8a6f1aae) (ReplayFast.packedGroup 6 0xe4188801305ae25a41c3801512e601b403896e312d627aa038c01323021c1449089cf0f4e5f62036c06d00720c4400982d712d2353c03880730d36188a036c0390622004c16b838700da00ec01e80710c260b0c4bb82ad12f624847ad8747061125ee4b48013002a00ec01e895b06a23d324bbc0130c2617fc8c0801512ee5b8c4e749738026460400a867f0d0625dc4b989cf0c26272a4bbc2d713d6184c4f44973802a25be8c49123121a22d24b5c7a72fc125a61c38013230200544e989ef2dc619fc3418a730c2629aa188c039070e004c38280150622248438983ad235e0e844f7823324a25b8c16790450d065fb42668a6b145e4b3c51f495b875a0ab480290e09243004c8c083a113a50e1e1c3801323022482471c613159d0e1e00a8713075a4b4c917406fa33a297201cc01323021c1400a896b075a00e44c586f72aaa26b48cc4039802a004c8c0896b0e261d443af8d4f22fe26144b785dd0df60b3c01c88e3131219648708909120e241443991592b96132c4bf897b203e25cc4bb83e52c7500e6009917f12de46044b589b11a9e261437d91290029004e00a80390bba1bec1c3806f134a256c4b4898b002625ac38983ad058e15e44bf95cb120a4384866913e80270e1c4ad896900721bec00a806d002601c44d482c3131226fc4b783ab05925e64bf6890512f640641b8822f136a261c349820921d2030415049b5870e256c4d48989002a26fc4b783ab2f32241401c89a5131601bc37d85dd0e1e26d24dfc95b070e2694aec898a93530e1c4d2895b131601bc01c86fb0bba00544d48613120a261c38789b5262a25ba4dac9690592572c4d8c57912fd256e4d28d3712b526961c389a5007126b6673913e9353461c00a8613221a261a037c039070e01bc4d2c6610df617b4be0876311f623cc44f900312e6005403880730476461c3118a0b0cfe438491389be933319fc34f406f870e26644ad8d37134a0e1c4718039002a01b403882c3131201bc4d0896f07565e64bf9897280df0e1c037807106d225ac1a98e7b0e8a3e524d2c38711c600e42f6807100e6188a4ccc9691a6e26d2471d1871316139e3378dcc870f00e400a8665070e074c47184e7062a184c4cc89a514d6443448491712646283a4d2c61303a6005480b97e911e6400c8868a0693330054037803b007a00fc03987a70cde37347948e771e660f8c1ef84eb0226044479785a90a9e13e428785131e563a64a8a940f1329139e01c838711c6074c37d85dd00de01c41b484e7137e00f401f83e52fd23ca43d389d289cf00543a8803b007a00fc27348e3870e00e40e988e3049a01b403882c31331139e3898353106e39cc2738f169333074c37d80151332273c1d6935b116a400c418499993321d9c5398015134a299c88697f92bb227aa4d2c015260222e481d97f713d6268612283b127792666bf388fa91c7093400a877d00da00ec01e803f00e21a6c15682c31e2a3c3c7868e7109d63c4c788876f0b7a1eba1c3c24d007201b40388387136a238c16189b1055a26644d8806d007e01cc1f28f650f522694263849d1ec5238e1c389b50f4e19bcba888e3120a228c4cc90c30af226821c3c0390df648bc4799003070e26c4471c0150c2644344d643878df60e1c00a4039802a00e44d48d4f0c3246cc4da89b112d2187637b83878cfe508201cc039070e261430e823b11c634dc52f48e3802a19fc9cd865b11f623cc44f900321c2272488687851fa629621c3c6ff002a00f401f8d4f0c321c0c2fe86112366195c4c3898b070e1c3ca154039802a238c01c88d32006279c6a7861114d61c3c92049e791c6297c00a803911aa4064bfb89e71406239c51b4a038072235445184cd23f2280a01cc8e31256280c471892b14be291c380801500de01b403880730cd600e43d38dcd0eea0e6c2bc89e71bde1334964d7df23f1291e32b866f140600e6126801500da00e401f80710586297433f82ad0d42127452387a91eca115c706492b802a353c92b91ac91c700f401f901711f6231c44f892b25921c0c47185fca59324ac80b88fb113e005492b8a5c9257405c4799003002a1864309892a91c7190c31e875f049a00540368071058619e43089257300e299c1d388e30c09495e33f90aea36700f401f91b2977f0ebc5df516fa02e45bc80a5241802a44343bf8a6b0cfe184c53952279fa61e128d6ca5f0c3229ca8ccc03d007e187430c85fd0cea26228c9c67f215e463e85190e0a2b71bd4906513f9312184c4c35053875a555230ec61d13093f4e1d3959e9e9b0e8418449bb85d613d24cbc2890695254e2758fd29287011491348f7a6420b7487482090e5623da49ac6c721f924c624e94169257443452c49258bba456a30ed18714b9006632b86610cb653c452e401788ae48fa00ad1ad002e005400c8f191249006638d87a100324b9449240198d2e414c3c5892500da01c4122900d1e99005634b80170c3a1e843cd892b126a250c00a858d0b1e24c200ac9430f320e9c00c806f002a04b43a2913e9293063480e49438f36256a49acff92bfe163c4ad8931a5f223f43dd8935205224c424b895292571a5cc0d89428c3b0dac037806d0d2e005cc0d81b90e3601cc46d921b2cba1e4c8cc854f074e1874495493b8dee594a495c01912b5187603780710e020e841b4874c802f)) (q (ReplayFast.packedGroup 6 0x30629aec2330cfe0ab4b4e95cea69f41eca67956b0a514b86b3087d8a4b710dca12920ca04b4094a7b50bfa9c602ba41ac42f098d081e85f8221040e101c39586912cc6496c29497030256054c86a90ad091d0e461c895af047e0b5c970867503ca5822418c5a32a961a723dfc6fd03a61efc41a9599077e5a2c418534b8ea65d02179c6f905e54d061198256a67f1c6c3a6533381ca130298cd7250ba1498625d9260a627160c90d53118e365e0a97fc8f90ec501ce1d5807304ad4bde1d69678a5e315ec2734885910a180a974c3ad21994b8eb83956ea5b7000caf252d78e3e504a179c03500660bca969c6770ef54b463cd88daa59f227c92b5167a7f2405268ac6f7099a59244468873006200dc333931c843f033c10891671a29004e009821ea15b004c85652cd80265562953c0132bd54a7600998189323004c4c848418026210294cc0132a51239600988e4a51f004c94e525b80264cca920c01327cd3ffe0098ffea453004c96b5227802658aa911c0132b6947f600992e2a3db004cb5f51eb80264b6a8f3c0132c79476e0099658a173004c85c51d780264bc28dfc0132be53e260098f88a367004cadb51af802656528b1c01322c5342e0098d0aa35b004caad51a98026558a89dc0132275467e009944aa33b004c9e950b7802642da2adc0130ab5466600992d0a32f004c9a0518d80264c628c3c01323d5092e009824aa303004c8ed517f802647b28b7c01323cd42ce00990b2a2db004c8df516b802646a28aac01322d545260099148a09b004c82650d580264352855c013215523c600988f09cdf004c737402f802600ba040c013010144fe70a82511e45026e04d844ca27b1d64b50512f8a861eb42e751298bba1bf416388e0826b1bac37086e70db204d2892d7af2dd54286009842d2249189e3a786269a3b012468e4ff78ea63fda5dfc669177d298e1ce8a62a1271bbc9144a438cc6290a846c6fb2f8d420e3be97c2919f1c44467505f8df25bb2824c6f7284526fe24a89bea08b1d7494c4dc3885e370a818c6f92b31401632497dc9fa7162cb6d4fcd8df65e927c3c6632bf139ee09c8e7a87f3104c1fc4995888e265227bc70509ed23de1d888f69ec7083ca974f5f89b25b9a7a6c58f2fe93d16170912e86bb1c141ae4f338e0a4a9a797c705251d3cae38293d49e2f1c149f5430b8e0a0c2a789c58d302917e638285f88dab1b5436b86d90da60bda788c02525fd3c3e37b934a9e1b1d4c9664f038e1e5b3277ec72b2b853bb632096a49d97197ca024eb79dfa3d7a75ac3ad2b7d3ac632695889d33004c218822b229139ee07881149cef5114739c60923dd39c6a5f93809a3b035468e409181ca582ca6482c301221aa26f5c457139d373677c83bd1efd353e3dc901905924e643158370981b1c44b7b4347869e0d1c08395c0946f18e431b8753099a3fdcb67467b8096014451b84870cf6165c028804b12cf1114ab7467b92ce012c0288a3719b2118c80f8947125e24fc606895f240e19ea606c4f900ce019400e801b009601343af877b181a06e424e8eb51ca63c0c6dc8ecb073605e233dd09f221a1dfc4a7867b1a9d372e67381a49b6b1c04850477b8e021dea6a7c7292cc534de30c8a7499cf019400d83a3015d336631e8641091130364af8a7389ce255a51bca37128e00840358933129624bc1f6849307ca3f3251fc6d30db214ba51bc933125e251c6068a73147e28dc2cd891f0df249a429a8a5e981b251c2f28a3f009e013449789332ffa124c51b8eb51e8a166c6e38923063a3e2c3a48a5e94e728fc499895f14e6166c51b4a73a4b2014402684d70e3e1d142974a5f80a2013452f4a6b84ca079a52fc4d714bd299e339939094bf1c7c2974a5d89fe396a51fc599147d296675884651d6d291e0338065037128fe4998a3780a2012c7ee4a2f8c26413a507c33b0de1282e0dd8cd8940f120c23f8654861f1c141874a038a264ab2399c73d0e664f024f7c151297e4e0c09681330a4a4f024f5c01329f927a60638db480171f74432800a93cf106401b80d5028e1f0229fc0490a7e14dca8f49d38026412435b8ff4939f0334a8149cb806600c46fe49c98d02227cb1049bf886a1a0423449b5859226c637e82331b9646341dd8124935b26b477f83bb1dd926b61e08f869353054492d9752934b04fc0904995848e02fc04e46c1893a125460644f7872a40c2278c4f70d8213c24c5c245053d262600991fc930f004c8244985802601348b6497f863652aa4bdc63d0f2525de0c68f7292e71c6c3d191d692d34f8c0e9903b1329256e37e92e892575cf484191b4924310ec84691b4870f1c043d49222862345540d940738f02208a038c39b00db19bc380806c80df0bb473c406d8f4e1dd201fc711285500f61638924807743f401cd0932dd500661f2916e802b242444f96328027005401f8013230200e48c392a300da00644e98a7314be4384484917121fe283a00cc013007237ac8c391810e0a005437b8019007627acace89ce807700e40098015230237ac8cf803f25465e24479900321c227241ce803b007a543c18482a906a2465a036cd37007300e40099181002a01b437d86f720be01bc89e917f05ae46b4be8835112b501be00980152302417c1d696e32b7e19fc34188d3125601ba036c0132302005418882d7233e) (q (ReplayFast.packedGroup 6 0x5014a5391fa812f091c04b82a0883f014420f8080824703c4091524fa9ce559a87ac0df2b11415608181308e631cc409749e78fc6279a04cc09905413f460ae95069d931064a8b4eaf8846153a507ca0f02591f7e23294dd0fbe0fe2743c70505fa1bc2723c2672c1504d628e813487ff13fca65848d07fd383e17290929c0313343fa4c41805a50da507c50d141d1ab662091b51891146e7078cc71c8d0ca63568677058507e6b0886f080f301e42bd81f881433fa40508e2883f31e6c380871b00f21dcc31e87910b661d34116815b2e5e07e2050c4571fa901e63cd80a102b601e40dc870900ee07e646d836880f343d4050815b03f21e6c38d87010eae06e49ab8193032e15e40cc807900ee019406180e901b61dd4825806d0c7a18fc32086430cee1e443c9809d13de493c9259055062a0ca4979832f03de55fc89f851b0b2a118c5408fab1fa23a1c2758e009d0f393c7648e871d5e05141524fd19c4a115c7e850558e021dd433b86430c8218f482594590542419c30490550dde0f648d4524f80ca01dc821906d0a12143c19483d923520da287ac79b249d02860fc879b014243d4927c19920964fca87ac79b0e021c6c3a68f31a4b255aa0fcc79b0e020604a1840a18f361c0438d80a10f2618f40fc4e1b9bf6119470d40a18f361c0438d874d02ba02840dc80e91fd21e6c05092590e021dcc33b871b0e9a05740dc80770eee0e840f780db01860e6c0c88195224e0e9c71490f50f361c6c38087730c7a1e4431f969b249e1d340d68757256e4e7483686c1058a08cc1b8903b10a63cc412883c6a1eb2a2c7478f9521ea085c10c8f14a1eb182c0a18fd508320f9483440a18f361c0438d874d02ba493c3ab81b9224e06640cb807700ca030c07480db0eea412c03692b70c7a18fc32086430cee13e487a809d20da142428783d9258e46a4a1d8fab227e392c70a8083014255d47d2513fa27e3d6aaccc3c11ef156569cc9682ab1b5cdc3c95589884e131a91ec4d3247a5d22878c2330cd243c41b851838a86460aa0ac65d2829558e38285e70e564fa2aadc6f921b555662e985cf2a97056c07489eaaa8308eca9fc5e50cea1952a9dd2e721021d9a422c233108942b602590ac8527166c149828f0f2554be3268645091154a623294dd0fbe0feaa8fc0e51107109c25f44a78832220c253549f81d61adca4f54e5851a10ac2fd906729ca09629a6d3c1284d4ade0ae854e981b1d3c95b4b5585921be460641c58bca17f45aa8029038a4d32413c1d3239a209c99155158a6e40e4b6c55138d325d5290ec575243952c601294b0aa1f071c105550b95422b2c5448125162553f631f877296a7124c5a954f18cd625a25f3c7130e1e1c445f34b51893a2d42a64c5a11d1137fe06e80809bfb53246ff80d51bf9532606880cd1cd552ce026804f068952c601182e6a95322bc2d254a58e1e3fdaa4dc2c70e265a0aa4bc04f04420202a41d47d2ba20fa4a4151679f4659347d5502f8df640bc89844b5ae7a0f948b344af896a12bc04053a58c8218f40258051091d4c1e37d86ff1775462e9d28fea97ff1bec2f84b51892a2d424adc95b23164052360c6c1260e30a2360c6c11806125c5ff54959cae29bc710548f8c8618f48a154878e260c8aa41c1c50bf948de3329236a7f71bf4164866321fe0f9445c93fb207618e41b8547d805600b41734bc997020b1c5e44297852e476432a5471afb60c2a78dc70505ae0e54aa04e7d9e363ddc1768e7ca8cb4e5c833940ea8c30b640f4544b9fee229289ec4d7227950c60bf8776a84b0b241b8484188922102a11c3b3122d5076a9f97e2a82f07c4865541380ea0da2a07c2d506be0c3a9b4c65d093a1a92909c3e524264c8a228c67f04660ab41d594d126ba4da4469845091ef0eb438982cf1d6a4d8c479876a87631bfc16497ec812b1a4c12283b104124c8447b95d7012a0a9a954c71b22f244acc0f407d80fa4aa2700ce0108ae3a22a04c227045a0c3aa02c65d093a5c8284cc66b21314fbe33393ef23f500e601c96d8924b0b2449253f9847a54ea9f5c5710202046a9f3c031019e1f1a9eac0db29654f4e09f841709fe150261cc13f18714f0e0689502a5370e349dc86ed05ca48a27e9c5792535081e26b901d0b16081c7e9539d8f3648029ccc6310c5a5b42939c5e50e061bc23fad27311691b1e990870f0fea05dc58586c7164e0e6c9cc46c78e1e058435e86c724b62b829ccc387162a2b84987d68711691fd6388870f05ba1c341d391910fea1c0457f839b23191fd638793212a721fd41cb8a8c8feb1c3c59386bd245e23cc875816102ee4b9c58540b3916a1e0c3c288a9261d003616a830a801300cc0a080d30f6d001e108800d0fb602cc00380090fe94bee0ac9506981f0314b278a6e91c71c4c45a88a90ea213342a986310c6a426cbad8904916b242c3c1890b0f0a242cbcc9309116a1c4c55e890b219a5e6498488b5164a1a1c3888c0e88eb108423a955e916b22d448590cd0c262c9a45ac4e70b3e15442be88b511c601b245ac90b2f32433459290e70f0622d43888abd181f2c048748af291c74bec48590cd109a4d243c188b50e22238c2319799219a2c949cc8c0ea5f7242cbcc884d273a4e649a492faa73b242c866884d2692238e47193998b3e15449c1c39b0af9303e6078bcf21d2) (ReplayFast.packedGroup 6 0x1dd4982832928c207bc4d84e398e361d14b6285950d2a1cfc00487590d3610c42a7945527124adc7358eb11c72584cbb696b10912514c3218cdf1d263fd41504e9384da415a735c37d035538e639f85e50c224e24bb685951d56584cbbb8cd89c5f1c6c67342f585ea0e92701c71b0e8a339e34b879298bb01dc1b449cbaa5e3a721e8c3d109c1189e1a987e512c5032637b8626800f0324003451b8eb21d2c11591210d2e272a004c51b001216a43a28fb49397038c2a6854b22aa545ca738021047609bcb18451b80121d1434d93a12086146c16189cb169b1c0498249cb8e8a1a6c9d090430a36236c95682c304761a5cadc980f00121d640fc81a7034615f4055826f0aba57e228dc69b208658ecadc80090e8a146c82595490e0215e43ba93050b2a18f432184310a9e05640d1935119b2337c15049b1a27e2a2c5438a8922ea2a0228dc0090a36163c34d90432c7656e43a595c88a371d142be8fb4893701a44c442fb8f1e1952149c0e3131103fe0508292801300240cf80fe84e71a5cad240ff8012056407f842d16f9096e12f926e81ff002412d85830b12152c38d87450eb203fc92f80b881ff1d143ac871b033609cc05080ff073a04065a6829281ff056438d87590236040407f927318ba0a4e56b8ae520922b6a139c1592a320fc4941802b24e60bec08d425b801207e60ac963e83932a64ae08a8113622b0a05cc70107424b6a05bc0e319ce2622004c0090b5216cc2c480b7298a1d143ac80b91be64f2205cc7592b4a19149e340b7834a4db43a2859f1e12398476791571d7d00263a2869b2742410c12d95fd00120b0cadc83a30afa3b4a004d0430e361d1412d95fd2d8a4e84b2d80090afa4e0c0cc877107460684a7481c9016e1d14afe96c927421a6c821963b2cb61c6c34a875908621d2c05c81ef03f2146c7b641f99cd638e47498e9483931d6423f88db267902de9d090430d3658ec3a2825b2bfa00242be94e907461dc4b6481992706596c38d96c5074e1a542318759016e10c405c95c12a1612745408ac30f7e2a6205cc7010c2202e424486552a1247bc0e494368173110c82a81c4816f068424d8e0507461dc4380871b0eb238bc4e584310e9609cc71e88db016e07e43ed87d90f8a45341578e0280131d1412d95fd27421a6c821963b2cb61c6cb6284630eb256e40d280b91fd21d1400440b9a6a209dc11d8a068013126c7b997cb0c1639847678e8f055e002404380b884b7410c9d0980f0e361d1434d85952cb21574b30829303421d64161826d04b6236c34b809d255a57e6afc8654acc359640cc869b097a0684a9785950aa21d147028f6d1d123b3471080f3055a4dbab2dc69b0bce1794c0e54e9a98a054c21894e8acb31a6c82193a12342596476982c2acb31d148d0869b097a1d2cb28d52f2ca107e69f9948303f159467c78f6c8c2f185c040564f89020a2c30642f985f249bab24c5892c7f10c42a7563da87e3ac4245563b885a131ab15c4450af9026615080990c9e4e22b10c08f015d146e15683c10a3558362af857c9d3b3a74b06561180060bf40f486f1005a1382b06cab7157e2ac48dd8ab281db525c14c80ec9daf0eec76b5461a8c24192b04c33d054d5186a308308abf31bb437595f8abc746a483253ab81f64eaa130d06506121bb413055c99de254bea188f81092a2bb282ac4292bd13e160a9905487170e2c75b83bf1f09468682195b88f0f09b48d0437f86fe1bb4322857306fa1e621bfc7590de21e1c1bf95e30f3151be1158dfe9eab51bca974ef19eaa3bc2734ce691de156d615b95b4ab330874a87551d8c7e193c140532984ba09bc32a4c77ae2631dcb898495189d4ac631f864f04fd399eacc8ef09ccb1904958464b8c7a192a139ce671cc9097e12f82729f3317742ef8cba9e6f08acae44c7d8cfe31f278ed4e929ce05e2772c69705413a8e1d993289d3f547474f42759d463ddc18f8f3684c309d41304e699cd23de2127c24f198d39fe7bc8e7f05da3c72769c1a504d6069a5a6c65b0cbe2d32749cee505da3b4a705d35f0446099493786f09c0b382c7024e69877a3e62732ce931cca04f47344f81a8622b7279fd74306ed2e6634d8b99092e5c1279cc58d02f1382e0698e0a9c0b382c06b80cf1c093aae013960c86730e0c37842e7838e0ce41734ea58a1e183274ece9d1f023aac18e8f3e9d3b3ce475283191d393ce618d831f1e71126e251849b15b957e608690aaabe717a4b1f55eb855a2a227aacf551ef1399e0a08e668f0f1d643c383790de1570e1568cc6ab832b7c24e8b129eab0f047aa55bf8eb21bc4b348655050a0724c0655b790220762717c0451c5d56d6027821d01015676135974d074a1a5c10e8245076a0a9a6abc0db1aad3b6637094d69c6f127424b89f6813302640bc4e2f808638ba701ce031db2005c71b524f81aa493a749c143028204e47494dff809637faabacec31c1a37ac7b25517a9ce02ba9aad355181d4cf682e933caa0f0c741ad4edb9c8a4dc47064e0b9db6033406a8e0a9db7380c0688edaa07b435481e5431893a125c56b538b818e454a74ace051d2a29bc9c58e7a9ccf051c09d8e66a49f031c72b46a5884e493a351c1b5036e0202312c6a50c4a1a8a7b0cf511dc20ef47b0524f81ca493a9abc6932cc53e3e7c783c11e0917d62fa8678a58f)))) (q (q (ReplayFast.packedGroup 6 0x1064005800f0fe652221bcc06f051e1a6c714826d1e0a1ebc39287590f121cec0378e911da650fc2458e112b3a4b6c2be837928920692782c06f0d320a3ca1f857d1fe53b4e38287af0f121d64769426d80de1a6c13684d71e0a1cec3d787250b1a3c4c1bf85470a923b6c4208f8f856a0e92782c26d1c52135c2a8806f1d2213e4a978f051f1e144c75c813b214e455406e922123a615c28aaceb91cae5c7c7668189030a272a853c18d03423b348aa8e209f1f54bc7f5426d9c521d142be826c9d2305748934e2ba0922c1a63cc6971d460914acc82a68f1b16647858feb1cc638ac3c68e90941f283c63c849718850a4614882890c193d864a48ff29db7135cb494e958cb6429cbc44e298d3601bc21693a2850b0a1414886549aff4bac7fa4ce18cb6554cbc44a0b8cfe19f4594406f8d3638a403786eb0c9a282c3b787af0afa1634b494a0b9c52063434d8e2900de51542189839292e179432298350e96067c0d08d931ada357c6988d091afe282a037ce29033201ba507c49d18f1272e744949519c23ae2435c41519d520c620a95288c47037cb1d42f98796104c1fe425b883221aa037ce29031a1c7c3a2873f00de38a4289850d0e96152434d825b0afa1d5c1d193c7141e4e0417c963b01be0a7223bd0d529a90be67b091cf1f1d096e026871f0eb658bc8ab975280df38a434d8e95097a40742be83a107461d5c3a2920108c658ec06f807709221d2c0cf81a10e7e14d427c89cb0cba0be4237847720da096c03795eb1062168c33f88b124622c4217cce290d3612f480e857d0ee24e0cb1d80df00ca01dc39f871f08623a4c17c943b0bfa188c4ca8205230e5c0a17cc74524021cfc3a5871f08621a6c86586230bfa0be41a583b905393a5671487450342067c27c8edb2a5e40742be83a3239e3b847508e791c1a3a5476151cfabd60ab424e8a809db7388475c8f051eda473c76649cb93963b6a8ebc8d100161fca4a4c9490af9473e07a94890fde453415694a29d2b2fe4468849d1d2946b607a9488a2af5ae48f6494d92ca5e144a65155810a4dca1a4d2270691283e9e08a0ea24b19fc89243478dde0d1a679c41519e53c562bb8f14a2971d4c91a4e0f85ba383a194c22b0651114632e8450a27f196cb915083841e4dda7aac725210538267aa8e08824704e40914ea38e4e3a8a0ebc20f03ad44ae2a192d693233c4c4c84f5f88863d7a88dc68d272933ce0688cf2a1471d6c8f34f898e0a475a78ac75b1f1131e663c849518ad38a63a58e290e8a0644b364e298e8a38a40ca966c9c531d14714817f2cd938a60d294fb1c513b4e2438e11091601448d64eb1877226544724e398e1e42d2037cf151c7201bc7a84eab8dae53f2323c6470ca2123a74ec76b0dee5af2714ce611ee6570c7144e95a296273a749d2832a1214ca747c6d32ce12f167148e8f1cc23a4c75f49cb978a272a749d02511a139ae31e8643054126b64d68f609c733a849978e789c23121c8ca8e098c9a19142454e038eba4b625e2d44307824dc470849cb9c7a4dc470449b19c764dc4703478fac3e17c23c6c14126a917de84e90a3133117d631e8643053d146e913911a856b0adc15a8080870705dc2cb433987560eb45e24241888e090217ed3cf0d4109e632c865f151509b6a978fe883f31c043ba41ef8196035c7224101aada3b92047c5bb09790026004874524350026004808f0306023c0ac9649020217ac047800901fa056408d818503de1794376874b28e10406004808f01fa1c6c3a2875902020bdc78c83048203023c00487590e8a1c6c70181f90b62160c0f7878f01fa056408d8705030a0ce40c3869b04f20c2c377826d0bea160c050810084f31c1407e82fd044e1bc4b0895db060a17dc8e741ef811e00240c287450d3607bca8e92b1292644820f7c0091c06023c3a2869b0eb21c6c0fc854b0b061e3c07e815902361c140c28f192c260c1475586750de253cc0f782792b6a18348d14339830e0614aa442e791b6490a136c6f10706584a0f7c2fd01ff089c9c340998f1a0ce2047c0090e8a07bc2c1858901fe09b43a587590e36023c0bc810902164db434d873f278a146c3229821013103fe3a580fe84db1d1478c40ff8d2e1cfc0f785a90b6606ac3a281ef0b661a6c07f912128b503fe0f780090b0656941be8eab0b6216a438d87592a321d14b0986570d361624a79826d05ce0a2411598332e6603fa173c1ef0012160c75585b10b5254643a280a115020ab47b9426d8eb21c6c00481ef2b4a0df49c48305278a160cbb696130c860e7413682e71dc9159e0af854e84c3031c0668dfa83df1a6c0f790432c7507be0f79043001258840f780090e361cfc3ac869b0862153ca2a9389256e1d2ca7087451c5e1e3c0c489b10ace15a40bb93c504c20b9c8f2826f2b7d26c638d873f0eb24e240478f1902f10c162b395cc83df00240f7855f08624adc0d580090eb21a6c218854f28aa07bc2b393c50e8a53843a5873f27424adc4d8858f0e360c14a2989cb0f1e1d649c4839d07060b9c306840911b651f2182c0090eb21a6c218854f28aa07bc2b393c50e8a53843a5873f27424adc4d8878f0b1e0c144e5cff52ca10c162b4858f0eb21a6ca9f83052ca126c62c7855f2256236c954950f24b2272a0f7c7450e7e002482193a10e9638e40c6857d299a) (q (ReplayFast.packedGroup 6 0x1bdc4b48ad12d022af44ab8dc71f1d25a60078b2c8e770ad40e3c4d712d20e9205dc0bb038e1cec34487a12cba2c1c30c8c2d96265e7c56e473b81760dfe0078b16817702ec1cd80bb038e0dfc24dc7a11e310dfe05d81c71ec21c7c26b858d2cce1cec1bf42db96562c3457991b521024be205dc1c701761e6c7ed81c701764e742a4853505b6186424d8c2d16125eb456d449b8f361a2433786bb092222841ecc4cd236a47e456b42db838e02ec38f939d0f36003c5688b0d0d2e1e4c1d38af3236a0e841d188ab154e2a3c89193e2817702ec0e3858d1db619243a2965c8177071c29a8f610d121e8490080bb0d7631cc248849a817743ec28786130a121a2430c87590a92190432186712ad60e941ec87051e2e41b416d82d922c2284c017929d01760a82639c6191f0231cc64f97ad18953e0657a8b2112562b927b0c1c71e63003c4d04f03876e4f424d0c9a116553b4e7fc859115e646d458649a1a5f223cc58690eb236a2bcc3a2920092d3210476d436f8dee59aa0e3c36f038e483c4d0836f12d23c0c58c86f71da60eb4b3e8ab69da72b743338ed3038d3c0e4b481c713422b2c58c8add07561bdc3338ed3a1a6184c58a49a1963625a61b780b912d2071c29a8f031e0a1bdc97c88f32006443476997b3221a49a457089a1155d3c165728af5202622cc439973d0c322c82781ccb30dee4be4479900320765ec4562926915853b4e3098af099672b4c5728af50756404c81090e692d3071c1b78379965e4be447d887315ce0de405c8af686f35cf430c8b2286df0dbc1cd81c706de0de44b48c55961e4be447990030c2644345854969838e0dbc1bc88c98c26232493a929f0e1e2b82464cb27195a2b921bcc39b1da50dbe46481c70a9214d41b7866f0c2625a462a8a3506f23c0c6354c55899a184c5658947162a0eac38796791e062bb24b4c1c711920dbc2a4896918aa30b6337893f1e062baa4b4c8c9038e0dbc26687a70cde14d4b6483a30c3230b41d597df2592154c54c8a8115be18a44b44c2d958623bc566436f92022c1c3a8853506dd24066168b0f15924be430983ab11e624045854c2d899a30b43b88ca9a53e2b0a616cad325922b92464c1c70a923b4c33788c9185a29147818c74985b14d430c8ae711de2c8a464c613195230b464c88c9196532a629a8ca89da72c445978e39a53e2b9a615c71325ed2e0e6268b65175a00646504b678ea21c3c92a910c86f30e841d1861917060eac1bc8ba519262d74a788c4486f31a1c26691b52cf2229c45286c50e1e0de4b038b66970730745c18c03185632c637f917a995b1a0c71c4c558c2614d462a83a10746186465683ab21ce242c3dd90130b4a2e345a287bf188d32b65678c012dfe4432464c43b0eaa0e841d18bb716d6186462b8233195e19ac46492369953184c1d083a30c3232a46588cad2a4240dc5a787bf18bd32c63aa8ca316ca313465086852f4132b65cb892b177532a66128c09125630ca62ac6131da50dbe266836f0dee4be447c88f31116400c277861918560eac8668613195130aeb1b8c0286df315461586131962177c341870f06de1864656436f899a1bec1f28663205e2034277836f26962232781c745221e4a72769d1b52b025f7c3878ace9d630d940404e0ba17642f43b24857a006215a6dfd277115d071e0078535038e0e6c6df89ca838f1d140e341c995a20eac5718aa7151e072457941c78e3e003c29a8e0b0eae1c0474884d70af2407cb17877324b212f4320956b0cf63b6c2b8850f02e205d41ec802f11ca071c1dc85f49d23003c5968e29961a133456892c915c538463088b249c171e346dfc0b918a32c5c5bacb2b15c62bcc37b926893972cac59692f911e643ac586927525ce1c4c0b09321157925261d688e28f1b2cac5868b2d15a22c5c3b8c3ab0ee11e26bef85528ee31d8448280b28dd30b3c1648b748bfb300459f8c1f00322e02288d29f15ae423456f449ba3fe4be2245c6611515120e571849315e50de65c78c4f188a314416485dd29490b9e3358437099a3c0a0e4c6870cd608cc9f1936722461b148fa40b99292407a037c0ad1fea1e6c1739120801f01bc00785e50bce1a6c2a391a2801f1d1400740b7a47e4dd4537400f8d3601bc00783a30eae1c7c05c87010a8e3fd41d0839b1c5213e405b946f06f21a649ce84830a12144c287906d1c16336424482c50ca6111c22190550bfa0a448a192271396176c0e4849d2a15120e34c85470e3e51bc2438e112c7a122c028850b080e100c4ca865313123ac491380772a1e0a9a1bcc69b00de003c1d185470e3e1c047fa80b70eae02e471484f906f21424289906d069e3cc40508f8113950de634d806f001e0e8c2a3871f06f23fd405b8757017238a490d8ed3034a15e43c643799fea039c24d977085230a448d1434f87420e6c3ab87710af2166434b88db0f2657cc14294b1089909b634d8f36801f01bc00783790d3609b4a8087af0f121444241847f01ba0a2c02585131d220e5c3c386e91b7e0d3c2ed4e9180de1a6c7fa85471311003e13687890b16143c28983792a021a6c3d7806f1d2238a427c8463001d3b4e0c68ff28f1309b434d83792a021ebc7b0437980de3a4413684631c521a6c27c83790a26143c2c8858b0f5e0a3c007d56f20aa15f47308fe91d7e3c247ea8fdf0196) (ReplayFast.packedGroup 6 0x3afc27f8fde97c703d4a654ba19ca6168471d4b6b913e5c5a507c7390e5e1bc200ac0152f311e36507878c868b08241a24b5d98e6381a5acc70527d11efe072962083b7076c185448b8cd2122a1c1cdab18a21efc7b08b5d25a601b41c1944d193232d46578c5716d60ab45ac8f1b02c25e748984b5996d632bc77a8bb687072d74969806d0ef62d6432b86430706550c1d38b170ab35e64967890887072d64a268ba1055a0e0c944838d074e0b742fb87110e262f8a1c1c161070615625d0cc9718a632ac98d93fc8ab32c5c33f82ad160e15646438ba103a63d648dc8f208ab3134cb8590a91046241445185590c7210dc62791cd171d2d76a2692d300da2d746458cb5195e315c5b582ad2c721bec1f28f57111a34a408791be96bb2d645ae8c8902c2305c0d4809f26b9305e64b8c532f3e32aa5aecc1d182e300c7c08c2896b32da45ae8b59168e3e0633f871121693dee38897f90f0532261d588bd22462434bcc8c892e1a325a7b0d28f0f7e3144969806d15962c5c58d8f3195ba114454449698bba1d5416495fb20291efe4b4928f0f7d3c7eaf693369deb074c7ab91b91e3d24963aa89249d6f1274a8a47bf92d2314475b87bf160a1dec33b8ef3958e2c0456c845115093366c1b88348f7f1dec33b944d19b21efc7748ef51e613ba6aea8d7e8f7f14dc7798ad516462aac3df8a9299b31dec33b944d19b23bd47748161034e563c6bf8f3187723e6a77ac3a70bb65194ac793d09dd31c443c18907120a222c80c8ee9117a2b34787922a9dd32a2c9168a809aff0b541af92b30e425b5a66cc7110ef619dc320944d1dd205849f881a70ae254f49a8958f27d61bbc3708d7f00fa055c66c8cdf06960ee41bf4ee99dea3c3c1d5927d1dd13c3e56683e515853bd677a90fd0f063c161d58ad09deb2424482917120323ba454b8acd202a29fa774c3ab117a48e453d4eb780da3142758c65b0cfe5f9263fca0f1969314662887af1f6931464b4928f18fe2b2c63f8c5116362c643098b1515123a4634186692fc9314663f89690eb631447484eaba0321ee48784e91a36608f45ba8e9115962c6c1d58f9c9d2308f41dc868d0572561c9b695d298ff25a49478c7e9c530d9c7584c7f9f6631fc659cfad1dea16847d34c7f9dea3ed435c8f570b360efc1e084b1096e3e6c7bd916b0771315662a8f0698e7168470e4c559fce16847f64c51adbe166a5bac75b21ad272e2cb8ff29373039485f49a18a6e396a4b4c5971f6524064f48e4a9193037cb9c478d98ce124c63f438b85da0944598437f9d6e0e2c77442db899a565205cc68b091d01be2a3871f01721bac16d806f30120dfc789858b0af21e321bfc0b900de179429a892f127e23bc4a5406f85b602e40378579254d01be16d80b900de1d14755406f85b602e42a4854703321dbc03782c106fd01be05c82db07420e6c0078e29015201bc1bfc74b28b50b6e1bf80b900ae179416d86e594920f9450042db8e8a02e416d8df28c9b115c679437980ae00dc2718d21008a0de216dc2db0172191432686eb0dda1b9431f86d70a921c7c2a3819f031a06842be8edb0a2645fcab0874528de1aea1bfc2db0a8e02e432685490e3e0dfc15d8edb0a26162c3c6819f031a06843a286450dd61bb437285e50c7e1b5c310873b22fe24cc4a597ad125d1e369538065097e19ea39dd46f215a1aea1bfc74506fe3c6405c80a905b6232462a437f85b602e41bf87a1120202a21bfc0b90afa37ca1bcc13d01ea48921a7d10d2f622b3a16dc0b9001e14d41bc834f0e3e003c4e592e50b220b6a1a7c0b9069e003c29a83798c9a3b6c2c58c50869f003c4d0878c8577163487d41c78e260eb41638f0e81775ea43b08631120a1e1205cc0b9038e02ec2a48547128e0b020e4c04b00a2121a0e3c37f017302e41cd81c68173072430c8535038e072415d80b9069e163430983970e3e135c79783791e0a4be44799003221a2a945468b1d15e212d4570434f838e05dc26b875d2ad242dc9e242bb8392071c24d82ba857b2c2454f8019150d0aee0e481c701764e0c2a4854705760af404086b70cf507260e3839b03910a463cd8f1883930724007853501722dd20e4c1c7001e0724a6982da8393071c00789ca838f02ec0e381c905221d643d086890cde597438f920122f215242a382bb057a0a1404094e700421132148c1c901760ae40e3871f03921e848bc80bb0a9243ec1d387590a8e0e94382906d058a0aec15e8081124e257cb6e891a8393071c0e48701273a1e6c3ac80bb0e3e151c34b921b0f261424287906d05220d3c92c41c9838e02ec2a4871f0a8e07242c68f130e75072679881c7838e0e8c0e481c709ce15e44b481c9038e0e84309861913720eac6398adb16122a1ca788a9e98e70eac98780b315025fe454c49b9959e1a0c3878ac3216a2b224b4c0bb0392071c4b4866f055215242a382bb057a02044c982330102264c00f80210e020e844dc95d1142a209c8a049698a92151c49382c0838f072405d82b90e3e07244b483a50e0a2404b1782c51b8e14d40e392f911e6176c8018c732dba23dc53e4c73af662ab20e3c95f038e162c6594969839202ec2a4854705760af4a7642c185760af404042bf857e0b0404041c992d21c040078e91165a15e47e983a1203e07224b4c00f01762cac2a485470f1a))) (q (ReplayFast.packedGroup 6 0x434672874c821b09dc322864f0bca179c086836706ca10bc45f924b22c2458a4c7c0e5085e545a086cd050dd6015c13b859f006e1bb42f2863f0bce17aca2e8cd5034a16ac2bd85c1085e22fc116924b233612ec664954f130a263c271810d1a4633dc0258bc3287a26dc5ce8dec99ef24dc8b74ce58b8242ea66ad0bb03423352141cdcf00ad09de2cf86df0dda1b5c1418cf70e9a1eb4a2a983928d209dc686830d28ae586c18594ef14c7015c1ed92dd1b46333c6728cf31b3d0faea8e8bf5305909de36b86df19ee1d343d694690506193c37685e50c7e17ac1c68d0f06165f6c531827f1e5642ac8b780bf051e60bc1f582771a7d343e68682830b3e34cc67b94811a1a193c14186ed0dae1b7c3a687ad3072515466891430b3e18fc2f385eb033a41f408d84e3004603bc057982d14a2418c2128dc119ba347c6878d9f0366200c3f68d112996083c6ad4d0d8506335267cccf909d6363a67bccdf19ee061c6904cf78e8e0a0c6968cdf2926167c67ac5e70bd634cc1af943d258604fc8788cf709c6450c02b80370bce17a43e38cf5113613e4a86951b1a8e34349e98d429a6741f409f8d329a2335a4a658d6a9a1f343c1078d109a67015c1ed8d3d25ba333c3e78d269a5b337c0ce8d218e8e176268fcd33041e34d267bcd5f041e35b2676cd3d0292369a66fc74706c5335602b8da709d633f24dbc0571a9a0de66bc84eb19ed0a0e1418185050637f46b38d210f5a0de44db819f073a0d3683e834c94a734d41098d3886f30a0c6fe8d671a421eb4a348cd10c7e33543d187a90b3e193c2f28e0504fa067c2e8910706f2294c66f9321074a045c855916f017e167427c8d1f19ea33b4a3982151aa1347e0248dd099eb450c02b80371a590de6690828319aa37f40cf85d11c0a359c3d694550b3e0de467a92c3069933d6668914300ae00dc9b580fb2b1e54cc27c8dc11a5904fe68f813e99bb015c01b951b1a9133560cd828299a335bc6de8d4685070a0c661c18d21750a0e2cf914113ae37f48aa8db71a421eb468287a9034a16b41418a5319ea011c8ab914300ae00dca8d4283a286341402b83db0dda451c52889b706261094126947b19a2330c2758dd905063352661ccdd198e330a674c049008633a28abc213041e35428a3c6ed22aa0c3c327863f228e2ff28aac5e50bd652041ce97daa28f4c540d24d2d973a34b46a3514380ae106420d8dd8a283068485d4dfd8e8e34826f4c393259a01a4033836886fb1b7c37692cd06fa4642682cd05296936de02b82ff28f237f267ac0571ad613ac67a4d2d80ae00dc3e08b9d229a37646968deb19a934862ec819f06c533fe02b8cff1b6d0de66a68cec869b138c02b85e70bd237a46978d5d1b22348420d8217069a03d43f98379299613e4a868dd0a21f1734aac874c9adf052c0a48d3899db51cc6b74cd199a233b209fcd47027e3432878c047008a34426a6c2150422353286bc69925c542f60358065098d416e337940aa0271cb45ac851d20e13cee23290129ccb149428e8f2e8907120c73243858eb6416a17dc75d070a0bea345c68b0caa11bc35d4ef78842517a369c6d30dc25bbc3b94dcf8826106c6e74ea788ae0e2a732d52f162d003e00780088c97192c732848880ff577403f97949d371c7c2a192f486331c7c38081f900de1d3213ac31904ea3a9c18e8f3a86371c7caa8852e863309d418d83191d352f1e77b8fae87031d741c04277978e39a2131c26304ee19527f6c52b00a2465a746c6d30db214b24a9ce8d12a63fb2205c027081542ee02b8d0709d637a2853c6c107561e325e7c26b04565d3228ac51523292f1e00083ab075a2f1c5e745478a92151c0405089875a1c4c8ae90de8c2f185430b5081a40626fa82ac7132b01410638b901498ff02b4820478d8f1a31fa820c23f0cee192c73286549f5b01dca094c719892124c638439987323eb2457d10d1649215e24b85a7116222bc4518856a06f1c54844502fa0325092810d27729513bde7d485a11ded4056a2591b4838322a40e04c6589263192786c4d31e19404e20a91469c3b38843b78e1c9fb7235ca02478f8cb21e3a05cc04b00a202e27d6d2eb287243527c7c16124b500f638c803c838b1c0c0e24f838aea139a5b3c5df16cd3df62ee90409ec31c145c34f5d8e2248ca7abc7051ead3d6616a830e9eaf38a43a64ee783e24e5a283cffb0a0e3b9a65bc3e50d1a19c415c86bb092232da790c70f2f013c6e44f90ee99c30ab467046e38dc61d32283c11d0a0d3bee22584491a0600ba77ac6fb14ed3bbe32e89c88c0f0fdc3034c0d8df23032771c719059e456276ec68d0572571276bc399267139661d5946b0f09394e77b8f7d07823d621a4d4b3069132c613080c51c79322e09c8cb12c950c167fa8c8a8217042c1824e4794fe0ea453e4e3b879a4dfa62ec9f300fa31742634c418d725622241d4310905071662081c49c0f462c7854d29884e57a2358d1d90d620a1a046c08d040600ba65ac0e920a1265ea168721132d32ae3908b5899173e0c76e8efb07823d72644c77b0f5d20d607586b710692f263a087370de1099e7238267004a55ea5b4ceef1dae3b8a374c6e917912d465a38b5116d131ce3a6870327e5198633095ee98a310bca314c2987e20fbc03f94c28ed31be4164876897432e8472c4c179fde) (q (ReplayFast.packedGroup 6 0x1436f86eb256e3584c04405780ae029c00285b31be1015e00986450c9e015c45f916080af02a405386ed000a045400981970326015c1ed80ad20ca20f48d892dd133502b63a580a78026001452380a700262e24028804d000a16e44db40a7815a004c0268051171235041a64013814e0014c228012814f004c2f285e7021a029c0868005196a004a086c10d0026001436f86d70b6e443a086c0050026170c9ec810d000a004c2e18dc300f64f5a086c0050026170c65a4013821a004c6d5410d80260014086815d0b7e449c08ac0050326065c3a585eb0c9e18fc13f85e50dda41940f68114821b004c6d5810d0dae1b7c3a68013000a1bb40c9819720ca36345fa80130dda0434002819320ca065ca4081158dda41946c6805707b635cc67e8d55199e4b741c58d86821b1d1c6f98747015b00140c9836280270014056815d00de004c2e4840c802702b400286ed0e961d1474c81ab015206440ca830f002502b60028191217602a60cc80048027193c31f827d00ae35ec6c88d5d1bba335c7538d06800b00143a28df3021a045405680130dda0bfc32791210dae419409f8b770c7e1dd40028187301e15f41c682bb124e248c4af88f70151043608a80ad0bca17ac00986ed05fe0c2c99d88bf027e014402580050b3e043402b83db1bca375466d80a119e633ba17fc13f000a0074af280ad26be004c45f8005027e012c70481152362267417f89a7133602b445f84931bc90bfe09f80ad117e00140258e09133a179c4d780510a86444c4cf413f815a004c00284312242045417f813f1be50bfe3769065061605648a2413f815a4d7c17f86d7002622fc08a863f0eea00142f385eb0bd20c042a481590afa5ddc8cf813e860302b4009800508620b0489042ff815a004c11588bf000a10c489081150c7e19142f385e90b3e150c2a697770e760a4c531428381c6545a0d5c6450bca18fc2f381aa822b00143a2811484ef4e8416141159be6067c08a406f8a8601ba08ac115117e02b210fc3e5163d045600980050e8a087c0c68114843f19142f2863f0bce20f40d5c2270d76607208ac013000a1d1405685e70bd204540379777027f0a0c02b8d4b1bca357c6848d311b26085c4f394c6822b00143a2810d8b5237da056c013000a1d14a2d40138e9600160568dab0026061c00240ad802606140024013802604340568115290a22fcc164115802602b437690652902001436b86df0e9a062c1f5410d8026043437680ad20ca52048d88aa0815b330c002c10d002600142f385e5014d00160028dab015a0014a42801319a2138a056c005033642ea002c013021a17942f38005014f1acc66c4005822a001400986d70dbe1d3410f86b514a251a42128277027e2fd414181ab00ae450c668824d015a54740e682ff1a8e35146a180d108ae52b41e590690fa2029c42c97470a6e3194a7f42ff9b1a045c6cd916e850733a41458dc084ef087c00986d70dbe1d345fa8013000a045410f819d0dae1b7c3a686b528d2363408b916f051609dc6cd8a5284ef004c36b86df0e9a087c52884250d6a51a40028115033a363408b916f05163704126914319a2015c13b8d45198a0344a4c427780261b5c36f874d043e294421286b528d2001408a819d1b1a045c8b7828b1b82015c8a18cd1006e0bfca8d421f822a004cc16413f833a001208ac19f000b004c36b86df0e9a04fc002846103450016009982d00261b5c36f874d17ea1b5c36f80130e9a1ad415486ed20ca52048d88cd1021a0934056821f13ae450c02b803705fe5244695837901e604543f387e31026001410b8b78800b00143e0421f8bca179c5d78bb117662ed437d8d18827f1b5c36f80130e9a1dbc08686eb0dda15f42b9813f1b121e2c009805713ae33fc1de8cf8827f004c4eb827700ae0f0467c4013827e337c0ab80132c360d7c2f385eb287a0c34322864f117e0a82009c7471be6337c09f819d2926067c0ab842f117e004c02b80371b4e349c6768ccf1aaa35cc6b2841b04a2011c10f413f99be04fc0c28dab19be061c09fccdf05060df4a4281a9060241f409f84e380ae35246ee8d2f2e02335a1bec747050651b41be8cdf292633d21bec19f19bd0a0e3a3828286f3356c2d08d588507337c0ce8df284ef0de402b41e38f424fb20d5ccd3198904363768277021a0df46e1807b044e06acb0d8185061506ae1be82771b86089c03488bf0dae1b7c3a685c10f52043432786ed0c7e502496681e311b22ff40d541e386fa09dc6e186d70dbe1d342e08221041a167c2718bf721e2078c14187be86fb09dc45f837d021a193c18686450bce17ac0ab961b06be50f4150437d8e8e0df23dfcd0519b90df63278277117e18fc3df898f0356455413e842f0bca179c92584bb24be0434322837d13f20e921bec37d1bd11efe13b842f0bca179c92584bb117e18fc08686450c9e1efc0c4827b290227e68b08e28931f043413b85c1031a36c21a6c0570bca27e41f28a28821b09dc36f85eb0bd21b5c086898f0e9a370c35985c1085e01a403b8dab033613041a68117132a00ba1a6cdc3044e0d324c7c74704ee04340ab85e50c7e179c21788bf045a492c8cd84bb22c633244c2898f173a16ac0d48bc386025ba25cecb89136f348c49b498f845a22fca4981570c9e18fc0cd827b131d043613b86d70dbe) (ReplayFast.packedGroup 6 0x31345b28ca1003243245d688fb25be0e4c8b881870c8a4c8a466c6690cce2d12205d2d521a623a205dc0f70c2603dc3d685ab0d1a186476e86dd0aee15ec8e5929f08ee23342ce840b074e02ea466c585129911de37b84cd1f322f746318c5f169e1c5ca9d942902c24b7c5cb440b848a4c9c96586db0dde0b8c23b89ef142627cca2c88cd0816575a4a6cbe724e923a63898bee89c70774185440d8dee414a07bc5770af6138c58780f7081a1ace46d85ad1ff1103627180f70efa00042bb86f7156a103457c84cb208e23a456444e381ee1acc271877d0af6571c46d44e38af62cac3be857b2b8e10345818ae512e62bd427191b5114e21cc43d8a4319a626fa359c0f70f461aca36bc3931e651ace07b92170d662b8c37b920916011ace32d8973253e412456b440d8b0e1c9490092810bae5c9419cd117084254448b2966e81ef15ec2bb80f7161e03dc2bb8b0d067203dc2bb865b081a1bdc56d8ac90756434c585861109d35f04584440d8cfe15dc56d90c911e6400c86f931515690ce607b8577162103de2bb857b09d216b42e086d70d6603dc5728b2b15a60eac67940f7af3603dc19c8ae315862b6433f8edf15ae337c7908ae081ef5e6c37b91cb0b3e199c86080f715a22bcc58088f707562af48698cdf164903de86488f3200623ec44f91712182199cbcd86f713b21c8407b840d19be184487f8aee881b19fcbcd8ac70756184420640f78cfe432447d88c710e645c447988f92f0e0584860979b129a334407b8acf15e2114454681bf19de461c67484030a5133be89981cd03be4c8c58e4ce9805e3fb407d8f44837f02ac05f824081ef19fc4458d150cce10dc37b84cd0bbe1c3caa691592f02022c0df80f702ce5d2c3fe83dd113213bc27a955d028a1502668cac71e422bfa4ecc67f077233a42b990e10bb6434c55d9411250a276466846b38af633bc572857b0aee1b5c67791cb165619fc7c08b03262a13343598abf120e2414615883b11462bd4898816121722aa437f932b3016505c5934cef8dae15dc2bd91cb19ea4c546774cf5af365e1c0b08cf5160242e455381c7262a2af267ad0c911e623e4bc381610cce10dc37b84cd19ea4c5486488f3200623ec8b890e11576184487f8ab899eb400c2ef870f219a55348ac83a7045e591a674d0e11565337e34892852822101c93f8cd189b6435236bc00109d315ec36b8ce919be2b942cf84cd16562b4c33f865d1f02114458184e915a60eac9798aa90dfe0b24368870f164e43a430884e319a113a656983ab07721acc55f8eff1f8636ec48489050e260b3c0a488731146572c89884e929164c72679ccf32185337e94f83390dee5e6c5718ac315b2196c76f83ab21a62b5c8748ae086732b8c19c8cde8daf4c5436b4cf39152242cbcc46d799d215ec36b8ae519df2b8c55783ad19bd1b5e674857b218622a4485929f0dad33a66748ae699db5e2c96f4ce98af64a7c5974ce58e3e461c4d74cdf8dee55545574cdd87560ec266dc1d3014d33663ab86730389335e32e866b16e133562c485d699a72c841fb8611164d221644290fe99a32b4c5728aa927f62c82354c2450d5128be5178268870b037c90f4005800a0e12667c0051cc93326002901285f7001417d4cc5800a4eba345c0050d150e0600283808a2b001428a4263800a098a5e4c00517910d0600283408d6300143584cc3800a3a1a655c0051955283e0028a0e996b001499449b9800a26e25bac00516e92d660028b58850b00141424cb1800a380a632c00529e91e1e002878684bf001412f4731800a1cc2620c0052679025e0028096852f001414b4bfd800a4d325fbc00522792fd600294e497bf001485f4bb5800a4b6a5d9c0051ce126a600289a893df00144f74733800a1cca503c005140d02460028090976300148224259800a09625cec0051b8d239600288e497130014b174b79800a5d4a5bbc0052235298e002906e94a700149144a51800a43b24fcc0052ac9279e002966893af0014b1349b7800a566a4d7c0051e5d267e00294ea931f0014a714287800a0a1a4b4c0052711236600294d88667001419942f7800a0bda45fc0052a691aa600286a88a4f00142934859800a4f02422c0051e2d20f600293028f7f00149e3473b800a4132001c00500051bc6002906c8ddb00148304655800a1952375c0050de11b8e32d96328dbf2ac41638a9a8daf2cac33f86b3a1be2afa327c8f3200623ec46390cd0c0a0e9c7734645839a46aa04cc0050eb2026231fc8f72f550bfe338823f05fd18be16a834a8bd72c2c04a8ab48bd3236c5ef45e78cfe5ebcbc445e587562b222b9d0e11561152685296288a7f1bdcb3d451b8cba17da271caf5092a2b9223bc6db0dc50ffe1ff8ae688c31c4457f440d8dee199cbe092710e222bf21ffcb232f822cba1f5c0050e8227ba02bc41900ad0236025808c879f1bf44b44379839211da18cc37906310e2e04f8cb086fb03ac62040a9827a02a21a3c6e1068d024e04983ce86f31ea474d4363a13e481c87e434d8db6520a188c4150a7d03b614480ec861b0524188430180663b2217fc75d253507b631793988357109473b413fa966146a08ac6912c9d043620b83fe815b19a442240a98426541a053c6fb2425015e22b80d12a0a4544256401381d610b489d400580ae029c009806500d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x458a296c61f1472188438f85430f5a1b743a6852d09b21a8c51c86210c26150c3d685d7170a12cc8b19511238914b638f85430dd614b40a8832d16f128e630c854314be1a3a3baca3914765fcc866468f925e24fcbcf894a8a17412449f45098a16135c284806f0a86121432087750afa01bc7da422b80de1c6c825822b303a0a243474cff91ae21845ff4cfd9c820c747194cb5996a582a67cc6952bfa5facbba485990b241da67bc54300111a3e940868f1d492e1604b85d28d7711cca884569ad6215a40d3446f970a2e04bcf8b7e84170ae411d8759136e1e8448b90fb0d121aec14b846f1dca082c0168025089933d6334922f2b26094a677c04d239133a6b1c88fa99a3199c37b82c91fee4bfa247c3db2a121164219848f21ea121265ccc2d0f361c6c5658cb907420e8c5508a8919a2334e1d38ce699a308cc56e9425024a213458988a924b2430c2bc8b0699731e6c56e9549209615e4589979f160d30b63cd839b204e412c6168b0699133224ac24c718c7a0c6261ed30d25e6187c9e64b93874601b25a3c3b727792ce638f8b8893b3067c1874895858e4052447c65f055a227c34f4857a36a4124455862b22464462361c65d2c511ab61568a808be346d44548857077e22d21cfc39f07360e1c56e86ad073e239c56c859f0e2217c4638909d120e224433f869b0efa4974219903f2a2a0fcc248951309051ab61cf88e715b517c61cf839b18e22b64036836b141a3ffc6248c2918a61c443c1890b0f76241445189071122134c2aa97690aa6110429b929521ba40fc2d181b101ea10540b384a910ce1ffa1cfcac3111e22541cf8579272219bc571439f911e0e84036888f074231c456c87110f062424482917120321ab49c88a67073e195c62d8b4b046646241b88bdb0d8617c40e692b28d5b31c456c871118921e0c48587bb120a228c483889109a61df42bd855318a61ab42198537207e168c1f98cb891c31ea4b97489595b21c44638909d120a228c48388911212227c561888f07421d4492b889509960e1c5a390dd207e04741f988e10af2299c6bf8a8b1672177437d977c91c3495c5a38ad90e221df45a2958111762d0c6689514912b1c4484e83a1073e5a8c2bd89051146132c44a8c452ed2154c6f08c3c912b08ec48288a31212227c33f869b05d21d5ca8a889511c222ec314843327c24bac63b48e18476138c62386992bed225648388910e224374265888b120a1d442ee86fb11c20b3c78f488f98e22b643888cd3111e2e5484e8909120a227c451870124ae2cc47e98b8d2b0222ec6f08b8a911f334c6388ad90e22139c309806d0af615e45c983a3171e2e3434190cd166222d4b7189050466223c44a901913b23356361837099a731c41d88ad899a310cc65cc4912a2532460b08e0098e30eb41d58ac32bb22aba614c39b070d2efe266902097071e6c98b4a2fa416154a4ecc4d3137f437429b95ed09e525361d58c4c89c731c424e849718750b6616c84e28f4b0eb453e434186825822005c0cb08ca002a1a7d58f034503b61a793150b3e1e9407b85bd0b5216ec2a1854b0a9a0d3c6fc80ed0e420c544a68f0b1fd61d0c06a8c651d825304768818d1f6d25367db875f074a0ad47cb40ed929a0d7c16a8721033a563c07693d0929b4c340d08df906be0b543828721119a3194076434f8aee1e9407b8543069e00244ec85350e9e25342068b1115ce2c14bc3926d2192133437b8161164623e496f8aab2656385a4a6c94d15810d3e3d280f70aee150c2d485bd0a6a2af44df897325020d3a449c893206d27662bb87a501ee150c2d485bd0a6a27644b9928100122af41a7cc91161a2c04579834f164927663d280f70a8615dc4df89d90dee5cb45608ad5208e2c124ecc6f7129a176caaa49bf965a2c34bcd8b00929b2ad4bcd8ab291bf1c6c3ca40578106015a3d2c613057b0af42d4854d0a961eb416087a4919b1c843828c6527a11e963a58f9681db03b41a545fda50649ca1a7c3f724790af63d6809711b61eb404b82bd0bae12ec25c916b0f5a0af42eb86b71f2d0af630c86f70b560af498a8edd09161d8c94f88f3200640ec1a78ae6857b4bcc30c86f70b5615dc2fe82dd057a19c41cb92491ffa061c61496728bfb3b7446685fd0ec623cc801903b2f622e0a04bc09701ee15dc2bd8619161e13a6572979f1641025e04b80f70f4a15dc30c851109d22b6a3d2c7a50966335215ec2bd15b5025e2bd8097165e025c2bd8abf0af6025c1d6871301ee237c309861915ca48cc341979f1971237e04b85770c8b15ec587440ba1aa5ed4017437989b608141bc40bb805a082a04bc0f70f5a1b742bb809701760ee4205847786723b72205c8cd16221bdc47492d50e262ad205dc0f70f5a02ec2eb84b30c32144219cc9b723b244da05dc0f7012e1eb42d58edd1c721bdc94f8aaf15022efc561409781ee1eb42bb80bb0bae12cc04b868d081619c41cb9587057256a49b68a2e812f03dc3d680bb0bae12e425985770af6472c3098619048a1a3436e8339012e0e9c23b8671072e0ae414b8a2f2b5511de23b8be7099a59e4bcd8ae8812f091434686dd25960b8c50986b70d56025caeb43398dba1c7cb37833902a2237c2368cc488ef4a7c23b40bb81ee1eb42bb85ab01763b74205c6190c26233432286f7081623a61d68ab48c8b) (ReplayFast.packedGroup 6 0x392a054c6270c8a0134719804f1c82189c24f88430151127e0288e511cae1054027804d19fa244c7198e6309fe39747208213027a182c68e87c71c7a16cc4e3849f1381191672b80511ca2013402783511c66398c27f8e5d1c82084c09e872101520d2c42182d51222347471e85b3148d189e0288e51009a38cc27f8e5d00d6019c27c8b7d1cc513f60278e41037601347198cfd09fa38b4b7482e9296e203c40b88c289fb0bb4276d3310245139627f832c895b084c18e8942865b1d2c72e41ef860650ea05dcf73017612b20f6c0e12b7102ee0f68f73035a479405d818d1d8502ee05d81ed83da1d2c7b740bb81763dcc0d091e2817707b47b781ef017605643ce86450a9d02ee05d8e0d02c207b47b7832d1cf203cc3b18ea109ca13f4208842d1eda55d49b287d10fe213b408f44fd83da3dbc0f786450acd13967a88e791c1a0cb427e80310ec63a8405d8f650c4e540c1f087d30fb60584aba8f6d09ca3dd23e9c04501e61f943f887c512c60d5408f46278fa2189c3f886e88ec705840f68f6f035a07bc0a987630f3b07b42188f6e817738340b081ed1ede06b40f78d83085202ec75081530c761d8e2a7806f034502ee07a81ed1ede10a41ed84fd065a07bc32293a10ace4bec7a88e790ec6047c37683151e6a55ac1f486110175189e31387d08ec703d404287ef229a1f8c3fd9503191605a2322c1ed1ede01bc7ad44fd83da3dbc0f78d8301aa03340638f6d1c1a391421684fc8c770564ac792c301f641f4839850d16b113f631d946289db0d5c3a58f5089cb07b47b781ef085a55843e98e4483db3d6c0f681a11ee507b670680cd12ee3b0c7ba8f73033e07b42d08f6d0a6a07bcba785370a7a542432284272c9a3da472283e9079213942318619097913969df934483db39e40798085019a14d41968d811afa51040d987cf29161d8c27684e51006201c3358f690ff2226420b816702d2150411982c9086e13f40f694008ec75424ba746ed863a1ba609d93468dab143417b46a3885e525a0f7cf7303de12b636a8ee083df167c19684ad1d86062c70686a3095a3b0c0d6857703de3a84bb786e9262a44e2374c04d02a64c5404b44ad865a167c256948b0dd112b62568e79033e3d6a256c24d0dda0cb42bd859f095a5102376c0cd018e38349a88e44895b12b4374ce0d03423d6a256c1b310061fe407982e9021e09340b081ad013e02140d1816706d60e920f7cf7303de3db42d58f7483df07bc7b9819d1c1a07bc3748ee101aa04ec2cf81b3100620143f6914d095a54147b295091ed23dd47b981870b523b0c5f18f6e895b3dcc04281871d8507be3748ee101aa3dcc09d859f1b0235f473c80f103de38340d98803100a20243eb87ed229a1f8c4339489295639ec26583150e320b1cbad86ff0f9223544448a6f1c8a012c04b853509de106422b94ad101612b432f964283df3dcc0f78f6f0b523dd20f7c6e91dc212447b9859f0a6a175c0f7818b1d8507be29a80d52202200c8a987d709f213fcba781ef1ed11ba67b986d583323d6a0f7d4af24d639140f7952a8d6f11cc93546a3981e3912322c4790b56109caaf432d9b0605240a3813b02823dbc7a88ea11cf24b0c07d958f066e0cb436a850d0dd518ee8ec89b726a115a61168e6e8a5b296471844e984de4ee486a911088db532474544698b423e4a1c0c2e502de49221bdc70523d6466418dc3a719210af6337879d2d9109a615e831b253e18644b9826886372b9c94f82bd8dee026c3d682bd0e365f3c4b983a706360dec56c8b9f18d2305421a86190592320c59b8cb716ad0dee26586f70e9e236c3748ac912760dec8648bd486f723e4b0e861317dd0c6e38d83b52f9d0af637b874f01363214b968c4d175a199c3b188fb11f245c444586131946587430c8ca107ca26ec99142698a222b6a04dc6130c3e14b404d8adb25e2026c51c861f0c421864351826915be2b948468ad684d31eb4259918281374bc43108a390c3e1a8c04d8613057a18ec234861909d1049e14491e48137188451c861f0d4618ec30c96fd0e3e150c3d6864510f249842ec80811eae1adc353809b063641f409381a723025ac4ab995ab20f209a218dc6b70c42187c18d918120d6479218dc6a70d561adc310861f01021c7c36e831b047e1bb4b5a90b110f90c6e11d86ab0d6e184c36e8cc504f611b48ef8569275a0c6a04dc6a70d56187c38f8f570c42020430986dd06f659dc662846d070242c404d887d931e11321c0c6b70dba0fac09483b913590dee35386ab0d6e187c31080810c261b741cb8bdf10fa33141c0837b034a41ac4d6487d8e3e3d5c236809b07d641f409481a5252626b204dc71f063642c46ba809b034921e63d685430c8a187c3108613225e174c68591c28c8b12ccb88463b8c3e184c296d12b0a5a4754be2452d96b628e43d684b3230656b40a780db253911a630f8a390c421a8c51c86130a861eb423485d9057a1912234c52d0b0a28e430f86130c325bf42a187ad0dba124425d85ab09ce472c6828d0706360fcc8ea8cc5045e11a46518ca7194231d434286671ef911a62348c6d110a31ba234c4350d0e11a443c887d212218ec3018c9a9a0f0fc46ba96849a0b28e43109163029a14b43d685ab0c32187c1f885432d0914b651c861f0c42150c3d6852d1d1a1a8c2eb8b850252)) (q (ReplayFast.packedGroup 6 0x3f92233c7a70e02194423385f18e8a33ba233c04b00a20134296806700d6153c72d87290e7e125c72a8fd709fe119c4be8fd3144a2b6420685f11e351ca64c18a271fa61c44ac08a348ca30194028804d00d2093416186510e5214d429587d3055a29323e9c2ad0e7f14dc516472980a2012c373c7451cb51946028804b0fa63d9a317c35f0c5d191e2cc90cb0b2d1516222856b03025e32284d1ff0ed512be5888579165d121633397290ed50c2e340971884571a6c38d879b00f209fc3c98cf70012003c11591e484ff1c6c3cd92f484d7135c3ad871f24e5081e257869121960884103970302a643a439f827f215a191c135427f890a19445bc42078862432c11087290d22598c103854501021d14308874b00de143437786e70db2118c27c850901d642b407294f92ada09fc18c90670afa0c2c5da8bc48a8b14348db45098db21422257c4312196088439486912cc6151425797bf0101201e865822119de04a42578cde8fa7390c2328f6a8f3b0b141638f610dd51e5e1d491768ec71384375470dabda4372370c70523521baa0edc025235238a40ed46d5a17a0722322c49d2131189e4ec830a8adf1bfc7a7456d8b0615bc2b686490dc24fda2f7c681086a125423545d18cce1a1c90688fb10e621ec293d035198e471a28cd4450dd513f6199874c89db0eac98744e587365c72256c84b12124d2224fd34f1f4110364538909126a154a1f7c0f70ba10f8e3968b3b11c90e2e4c78994865b0ea456842ff92f61dca173c29901390abe308938684e31e6c3cb426b90b2146495641138d2e0ed43cc40ad84d62b2c0568113162e01b4273861307420e8c2bc8b1515422a2465c8add160e0b2437f823305ce2c6a089c0ad022632e458d4113822602b4380826b15960eac33f909b1212227c92b8271151107d6951842b0e8a4ffa089c1f516361c3c58a8613162e09ac5658f31015a07d458d870f162a184c58b870d02261c04138cfd3160e33cc56e41f5997202b2089c0ad04d659d43cd8cd2815b2c6437b826b159602b455082c904e2044c54482330cd259ac55b83b705fe245c58b922f2bd623e467a909503a62c543088b12822708ec126827104d62b2c0568aa105922c6437b832d156e0ea41a996ad1072215481983c301a6044c58a85df0e2e461419281f5027606cc404882d0566196c9338c0d0996454a089c26b15962c640568aa1059209c411d832d156e0d4c1d486f72d5a21541e1903307de034c0568aa1156e0d4c1358acb05922c6437b89451282196cbc482af11f623e48b8883305e2044c308951b16260f8c2f7432d8d2e1c6c1db8ff9122e2c5c32d978911f623e444f82ff212a2c5410493bd2b3e0a9c340811515d90bfe7fc8afb2a8a57fc715427184d62b2c0568aa105922c6437b8b1b2cea560c3878b150c220e2a056c26b15962c6437b82ff163659d40568a8904e20cb2056c669015a434c33f8b1507df184c58b42ff96321bdc1358acb05fe236c55b83ef2cd62a221f7c7590d2e08ecafb832c85ff0bfc58a8611065b2c4c1968b1885ff2c643d08b170cfa0bfc1c5cb13065b5f0456e42ff96321e8458b978911f6227c34b87592c2a42bc544427196321bdc30893df162a35dc58b426b84d630b4196838b09362c5a135cb1b05fe2c5c1388add07de09ac454890b21c2576455b43ef928e2c6c17f8b1704e23ffc583839b0e022b747c08afb0e3e133433f90b923322a8416e86ff29362ada17fc07116320cb437b83ef15ba4324479900311f220cca9c8b1b128e2adc96f90df081a1a1c17f8aec87df1d7c1968177160e05840368b192f0e2b72196cb190dee0e4c1cb8a8907de2c6c1388b170ece23e4479883321d60cb4206ca891542186458981d326b64c8455b43ef8e360e5c544839315422c6437b874f0ece23e41f78ab7058e0d4c82f8b130c221c0c30c8b15162e177c38b932b212a43947fb84c915f60e9c5838cb12ffd0fbe58c839715121d9c47990eb065a4c821c5c27116362c6437b96eb11e643acb00832d82c205dc9738b0684e31df41388ab705ba19fc58c86f7065a0e9c985942115110cb63be8271156e2c6437b8d77012a2c52138cb1b081a2c62135c16102ee44c4583426582064a92130c52721b1079e21185a9271d048e2fd94cf198502a607d81312af21b52048c0911c96066473040919c9602a47248cf11c7a02440918bc31c590246034826101a6493c05d826b0121048e0268e3301e200cc09d81e7062a57b408f82e902461fca0f3c0a91c920144728804d1c66019c034836905d213949974123815239240278e41003e048c3a5820f1cba38fc275864482470144728804d1c6604e40548e490c161f1c20b832c8153013c0268e3319fa02a409181e709da38b20f3c1e71bf600c405480511ca20084132838b04e2104c727937f07de38fc2f684fc84e302a4027804d1c8238cc09e84ad01ea38d40c28e4a84cb064c73041e78336392a091c01f00d20ba424f8e3f03ce048c1388e4a824701a4174801f093e38fc0f380a9009e013467e8e41042638cc09e80511ca2182c6fd86271c5a048c3f98e4b04ca02ec9f384130c8b07ac727462785d25ba224fc2ed1c5a392c0cf8e60815302a4174804d1c6601447288e6309fe397427c835100ce007c034806b0a9e5ba42d98e2d1c7a0bb4a218e3f14d6) (q (ReplayFast.packedGroup 6 0x248c0b2816303ee46b20ddc1bb1266255c227893700a2012c004848700f2257cc0b865b0b06142a243c723129e0fdc2eb8583127e5d24840892e889f014402685872ae10f2e1da8d03291e279a0ddc5890391007e00f84870376245c028804b0c96288c681948f14a20eac4f041bb803e245c243801f00a2012c0dd864b144506ee243801f0d36119c0288021009601ac0488fbf1f7610540dd8e85089e14b41f48fb883770f2c174801f08ce3efc0288fbb082a012c04880cb009e3d040268ead0376121c34d806700ca0104034806b006604e473d8fc90fc21f9c3eb88670f8e4d14254820f1d8e5dcc7e397470abe18646f743cb803e119c7df81bb090e1a6c30c83ca889f032c254887f11021f5c8a69345247e3b1c0c18e188797008403591a51e4e0f2c1f68fb88797013c7a0820f006a01447dd804b0122013475680410796113cb748e848a5b115c7e3819d1c31113e20a80cb0272018c79d86f7105e436c1fd41bb890e007c34d846700ce01440278041003a0084025804d00d60244300866f2d92245c296811b234a0fb473a862f1d5a3efc7a08fbb1d0a3c9c7dc80cb082a03c409c81bb041e0f2c03187c11e761ecc417844f07ca115404483fb20162992317c601122e19bc028804b1a062944b8d89e10756288a300c04b00a2192c51045f180960244028804d0be1121e00f8467090d17c6bb58eb2890f012c0488051090e245c297c06700ca01a403594ed1a06523c52883ab124d121e7df84651f75015e027804d0c5d007e233852f0be2007c510866f2d9214b44ce8a1b00e22e4c4f089b512f1007e2338edd08ce17c430c83a7003e284450289750cde5b24038899b024a277a00fc06700ca01ac034951700420fb400f81e908ce164c243852f0be21984391869b00a2007405080571fb23cb47e783e51bc6298452d866f2d9215e4300811b135637bc74482eb2029015e025809100a211942498e1b00ae3f2a330c46714f2288c337852d0c2601b403892f114ca29c450a83a313ea295c331868513261d5411984931ef917c6243806700ca01a403594ed08ce18642f8894b0dea236c76e89232cd6246a2f8c3b5124d164e025809100a2013c7a184651e8d14b6b64801f0042412c38383a32ba1121e1d3846700a2012c309852d090e605c2f8890922e2186450d90ff13ed14b6296852f80960144b8d84450c321a3a296c0510c261df41d3804d0be22414451852d0cc21a7c03684e70c3215e42c9871f00de14bc264867b13ee46d44ff467ba3f21dd2330c52d25e2288404d852d0c264bc45188a6d074e17c448488c711d914b63be84670a5a026c2ce809b00a2184c1d385f1120a1ee42bb8619123a3f7c514914f14b514b63be852d0b3117c688690e7143914b61d380510c26019c032804b00d201ac30c852d0cf61574b8d859b14be14d4a7686f7125e436c9348a1c8a5b295c52586610dee434a233c52d0be2119c3af87af0c26019c032806900d653b44a7910d120a1ee448e876f8c32252a233c5f10a5a119c028804b0ede3d342c687a112ae02b449991bb126d1dbe2f8893f253e24ba39fd39b0df20b1c78646e78afa19ea325cd032e350f8e00d80211a260f8a2f8c6e712be1e6c2f8852d14ea29343258a3d141a19ec3b7930f075a0eac4e8953913d917c629680ad0f361cfc2f847d391a65c5a2f8c5f10e51192e2bc867a8be317c4380806500a2013c02580690c960b0c86b464b87463f4c497867f127e10dc206865d00a2012c439889f08ba5c5c04f82a90c9517c629685f108cd1cfe24e892e8dcf14b423387a70f421a7e53c861314da293c34f8a310c2629b4886890910e61a0c3878a11216a18645208a610b165cf4510469fa21a241c448868300a2012c29b903714425c6c219844524ba29022f8c67b0af21662296c4670a5a00043d487ad12ae257c32d910d120a1ee4484889f118e1a0c010869f24ae1b9c47696290e7e17c4b07891d140917c64be857f0be11cfe9cd899a8dcf0aa49cd8051009e012c373873f21ae267239fc0210e7e583c4bc473f85520144027804b21ad1b9e2ff94668be31bdc824922f1301153e1cf8a108a5b19444a74501a9a2234c92b44678a9e1e8c0258051090e24cc2a78467015a1c8c028893f129e3c4c49b83f71fae125c3d0895688cf014402586e708ce153c2808051009a14d4295852d0f4228b2296c05108ce013429a852b242a28c2280c5f100960144026852d09f2140424b800914ba3f5a280c5f109a613e43919749114a22443d08a6907ee1c5439f85008be3293c87d92151499153e23387d31016257c41685f12f36295c27c806700a2012c035854e8be320b4233880b12be1f4c2f88a57146633bc29a86f7211a5d7c69b8a648be3119c405895f0fa617c476f8a2d0c2649d43878a2a905b119c405895f0fa60144026882d2ae228cc8608ad8905b119c405895f2f360002405c46712be1f4c0338051009601ac405859f105a17c4512854f8a9e2682416d56900d6019c2cf854f00a2012c72d8537126d202e3e9880b14ae28d4ab48a2723e624143dc90c91401202e3e9893f00a2012c2bb8fdc8fa7012c02884871265119e233879b0e53019c032806900d653b2328c71d26ad119e3d4804b00a2121c026846714321e9c50f87450a56194429b8a168ca3012c02884871c6e) (ReplayFast.packedGroup 6 0x106bbc804e803b007c0278069009e007c00e80410b763fca00ec021003a013c8f989050f72118c00f806500d613043d5895f219224ba020c051009a3fc4c018fe0803b24cc02b804f004200742bd8100803b013c00f84b3015e001c033801d037a010408d81f7009e007c2e68164837b015c010810192be5e6c49f40af809e007c034c5b50b6216ac057401b809e001c00f8067003a006cb9795850236559c0d24057809e001c2bb96411265013e0e48021009e015c0de8579003e42f4080871300d228d45c9806d0c3213344c183a10dca29241e789a680d300840278057037a15e400f90bd020207241d7866f0ebe019c034806d0f4e0e841b483190a9e4c3c4d183b114490726010804f00ae06f42bc801f217a04041d681c913ca277c98789e28393015c00f8071217904063be89c71382271498783a70a5d013e056801f009e00843878683092204040e485350a6e33bc49b4101800e015c033801f27ae013c01081010eae1df42488597221a242c3dd85a30a6a24fc49781b9261d06f60de80568203019c00e85790202046c0fbcdcb034d013e00f804f129d072681c877e80af257c0e4802100ae1be449183ad2aaa255c309894f2ab624ba02bc057123d07260e480072642249a0e4c01f009e015c010891f0df20b244a7870f2ded013e0328051009e01acabf86130d22131202bc05703921a3400f806500d61a6426241c983ee0724010877d009e012c52a41f78476072401081f713e226344ea96e30d06113a0fbc1c9004219440fb89bd12da3a444e641f7845e0724010863f120a40640fb908b12e107de3dc87668393001c96f41018202007a0dec01f00ca01ac27384c682031c249c886af217902e6032806b0171010600f806500d602e49c84007800e010449f801f000e04042d885ab0b6a0584010806700ca01a40358f1d0eba02bc49b85851266585c45481b9261230a44af41b980a2013451f83a7075a0f8c4914101800e0584010877d009e010449f8647129e443448288a30aae10dc497404182c200842af8177124e0eac423895f0082448c486979914e5010691c88bd123e5a8c48d4007803e019c0328051009a001c0c09845037214ac2e680af126d001e010877d00ca013c0258069000e0e9c1d683ab0a5e248c493829d2c060b0a003c16100421df40328051009e012c0268101127e05dc49380411f8a0ee418a8ffb129e211c7a48ebd1cbe3c1c866895f0276001c4828f7120320ca491c9391123d010600f806500d615dc2b28041097d04060b0802102023804056410180a201340809571126d0406010801f0e22134c46796790cfe24cc2598956804300843944089ad8e2352010c0210f461e8400f806500d6131436a86950f160402010c0890e52007c010806500d625cc26041bb9e7a0c747bf4101809e012c034829d054e08ecaee4021a622040400f84b30eb2007400d8021089a05e4354804f00960ed414e4101a64a04020d4c5770ad90406b7e801f096604043ac806700361c6c98890fb0b6e16ac2d881bb03522ddcab341bb804200740dd8705073a1d3427082f5179106ee00d8021089a26dc1d24101a5e215ecac2801f00ca01a403582c309820144027804b0b12040202bc72100ad0596032806b09ce5d4405cd3a50981022600f806500d61ca425f80b900ce014400e8021009648047a680890afa603c270866f2d921d64380827f122e0ccca2c40b9803e019403584c70172139c4af40b9803e02e449b806500d6480478984c5127e24cc846876e817313e4c0780af80a2013460b4089a17a007a020c06500d602e4263401f80821ca423380af003e40ac4af401f803e0594020875f0dcd007e4978165003e255c028804b015e02244b3865d0cfe014450c849d03760aa435088d3200643844e18ffb221a28720ddc67f009e012c82b829d143a0e9c9e590cc811302bc1268467003e255c32e804b0122164c21a84951bc602240dd90ee811319fc3a888d511a6232c8018089037a4384bcc910d03fe0eac40d82388377007c02589570cba013c154829d074e0fb4bcc40af88ce007c4ab804b01220194028804f003601a416180af01760ab486b8979198e07220b2c0410e5224bc233801f008206ec4ab81f702ca0e9cbcc89050f7243220fbc467003e01044ab81bb03ee5bcc49941f78aee07dc50a929f148907de2bb83630ca207da1b1c5770e1e49d449f41f794120d8c51d41bb92ae0f2c0fb857b0aee29e45088a4107ea0aa40dd444f8ca229b21fac051009e012c82b90d714da2884387958083ef0f2c4ab804b00a2013c0fb9585142219740dd82a920ae435c14e8a6d14420e9c86683ed939224220ddc67f00a206ec51090ef11a6400c86f910d13aa3fec53641bb8376059452083a719e50f2e4ab806500360084034806b058602bc05d82ad0d5a26342bd925907da02820fbc1f72b0a29e20fbc06500d20b0c4c982ad01750726028804b1c3638820ddc58103910596028804b1a0655ba020c01f08ce01040dd8957243607dc523816483ef16444994165801202b43918051009e012c7038933129e24dc34a858f091219f449f8433125e22ec86b88a705522daa020c467003e06ec1e5895700960144c0b8a471e0217c42c987230082007400d80ad092e3f64487894f124e0fdc1fa89371e263ce446d893f1d9a)))) (q (q (ReplayFast.packedGroup 6 0x2b6c257cab5231e5c5a07fc3a3169a0abc34d82cb09ca1c2c257823f11ce0e8c33b87570eda13a40e680ff2bce0e340b0818b18fe0aa415b828508661b442aa807d0b9a142c2ab88a715ce282c16646d18dce1b4424e8ae68dcf313424e8c988aab15542cb8fa88aab08fc1c681610e3e1bac264862511aa228c2aa850ba60e313453b8ca081ff12bc07f84e9855e1a6c27282cb0e1608fc47383a30cee56a4140818b070213a43c6850a89cb0b2c33b800109c91b466578f8718ad12be36884af15cd1b46a27857b015912be55582cb055e1274a27857b0d36239c1d184af0a1712f42cc8fa8895f513c2bd82cb047e0e0497586d1015e077c28542cb87461b9416584af0af60004ac244af8dce0b2c157869b0ebe12bc3854789839a4ff459146e787462d343d480ad07461b9416586e715cd1cee24e84370d0246d416688a68dcf0e8c37282cb15560e8c5a687a90da20abc24e823b0cee1dec34d850b0dce55f40cb87471de11b9e1d182af0cee4bbc154936924622352368c2af0d360e8c33b883518a24bba285c3a30cee1dec5a682810e8e067473f4447a36a529c18543458e8e0d12166c89f10e6197422e82cd0d410b2e16586e7088e0e8c5a687a90a164bac21983ab099a02b486388b48a17111c1d18b4d0f520abc1d580ad261e22d428588a90e75142e1d584cd2f321e244828639205d111e56d82af088e1284484889f27c9128633f83ab0f09111e1d18b4d0f521c04157867f174a0eac22384ad282a0aba223c3ab0762320416486ff055e19fc3ab84a1092a31ac97584470886142c5f583531d6a507484488532c59142e874850b192a132438786d085971b9c1658ac88f235c5c166c09f05524bba165c3a3169a1ea4157867f059a0b2c56742cd8c2202b4561917515990b2e26685df0e1e443485a8907120a276c4ee8b7f1fee228c16582cd25ce5d842a942af87460e1c1574775851209ea157c2af01591dbe16a87052b1e319419b90648e7f0674ac3406b80d63baa157cb93055d1cee8da8b8a8e631cb45ac472987ca45c44399323205a116a391c39f18cd1c2e1d1867719110abe1578b0d0dcf1c047e942af855e0e8c33b86e515c6133421b8b2d261e47e445388a90476242c8fb910d164a18441d58c2e855f0e8c33b8757047e2e0c6da86e702c2062c63f828104462b8c89888a912162cb4987910d074e2c949859287055d1b9e1d18b83047e56bc76b838d074e0b7455e86e718ce238c5ca46e7a61e2cb2372c79b16991b860a793d68dab5c942ec46af8b0e1c943cf87910c7a5de2354c3b7122d1a7e15c86712dfa1a3490088db2dc1140633f85008d231274a0a468f8d2e0edcad2420b8ce21884309820a8cf71e6caa44661880e161432888070a5519462c28207880e081a304ca0f084a1ce4304851f23dd17160a9856c8b83073476545bd82a61cc21f7c5ad0b8217142de83ee8c970b3c1b846478b5e03b2317c209068d18a63cd8c710455001e00386e083b7001c0ed43ef800e0fba1bdc00706f513a600384e88c2f001c5c2440b800e102a300c00719c9025e003809681ef001c07b40ed800e03b2009c007002517c6003954a8b9b001c30b4547800e151a1ccc0070731171e0038e288707001c1c142c1800e0b0215fc007057d0ad600382b48b27001caf14293800e0a4a2c4c0071b8915b600390a08acb001c74c455b800e26222a7c00713a514ee00389ea8a5f001c6ba452d800e4a72294c0071081142e00388e489c3001c94744c5800e4902254c00714a51226003870a890f001c913446d800e3bb2234c0072445119e00391fc889f001c8f543f5800e428a1f6c00723b50f8e00390b8879f001c7c443cb800e3c521b4c00723650d8e00391ae8667001c8b14329800e44ea18cc007233d0bf6003898685eb001c8ce42c3800e42da125c0070ab508e6003910283ff001c8cc41f7800e46320e4c007230d06f6003824a8373001c8594165800e45b209fc00722d5040600391488173001c39d40af800e4352048c00711e100be003802e8103001c040406b88d23e32033c06700d501a60348eba80cf019c997806880d711b473640699d2e168475c40679d164cbc75d40518df2482426984f90e9e1d9447c88f321d640ec03288bb02c218e40288ae3122e18641d38adf284a00f45619423155d014637c876511e640ec47c90eb2e922b5c45d863900ce18c431488fb113e134c3a780510096236c3c5932115860b24b0e8ae11ff6567c1048405048e1d1c09f40678d2a1e6487d83a715c650940288ac32866012a032d4750aae10dc56c40518e321cfa025c04b157e25cc056871b0f364e7487b8ab3156a14dc557804fa3f61274450404b8ebe1a5438d804f0f324864025805700a22aca02bc0072196101c14c82050e8a14a426d903c80a325cc056865b0ed623f43dd8aaf093a40a2027cabf0b1e2ad494f8aae809b14ec0d785a4809725cc0568abb155e0106bc488fb113e5012010c67f05f9007eb6c88ae803b1964b90401b9b7e168a003c01d126e006c0278021003e015c00385b10b5616142bf893f1266257c21d97a91bea06e2003c04b003e013c02b8091003a167c0038051009a14ac2e485bb1d9e3c249c58ebe8037013c00f80410036015e2e385b519dd010600e89368037013c00f857b008219bc00d85b70171) (ReplayFast.packedGroup 6 0x10d4340865d10e621ec44f88ad08ba471c127830a88df1e6c03c867b001e408a0d7c359035e0f1222dc2d706f510ce26f802e881b0eac119968e87ef2aac0e98a9284631d4c490408b811608c4ba543d38776094a1d1c3a906a6306a1ccc5850ca250421c3d79f15cd0c2611982c907ca362c413895b11720eecb4542f5a266080c8dc82a0859b2edc24e8b96850319fc21b8691081909061d387f4822f27cc1204041822e1e6c56982811596045c3d08040850b227cb9140418502010414286c1097a377c333874f15a22b1421a8681219223ec439887b113e22b481a91c7049e5c5a142c28100821b0456881170f160a142c68697158a2b24340981110ee23548e397172cfe02c415492ed14fd0a161428ac680830a140208591158d010608b871b050a1a5c3cc8ac715a2015c0208ace855f135cb5c8006850b0a1408b82af0f4246ec56842afa7de432408b87a115a223ec44f82850d2e1d645648ac50a6e49b42228acd2a8229fc1569368850b02b4140c7a3022d09067d694590982056c2ec41dd8b5e0a1208bc6972432045c2c781dd15925e7c56641dd8d2e486408b858f240225cc30c8611159e02b45638ac9258e2b4208bc117159e184434b81dd303659740568ac7158a5dec56641dd91b61a5c08b8acf03ba485c1208280850b16a404b428195924a7c5694241a432077438080790c2618542bd8241098216c499f972f1f5909062ec800915a10776308861327e61b0425e82ae822f0a040ee8ad3158a1a5c2ff811704820a041429217059a186434f866f2d9211bc0568acd096a29fa166d2170bbe17fc46d86c1097a0b3433996c9155a2b2454b871711290b36166956b055d0b3699f822d306e514c11c82af9e1e3f3a142c079243216542bd969b24b23064004822b2eae1762140c1170d2e0a02120c1170d2e0904140d65d158d090638087050db2177c38d88db0eb207745e88c110f3a2e1c8208c2283bb4a7c56441178d2e045c90c8ac503ba08f6c0d80ac83bb13e42ff939f0b2a2b241fb929f15a615ec7ef411783ba045c56241dd8b3e1b0425e84f90bfe4e7c7ec83f71589045e30988c5159d03fe33b83a3055e03fc9c896a30af60b340ee819d0326045c11e828107320c241af824118be313432c828518ae1a6c25e8c430f1a399c2234241850203fc3ab82af0cee4e442bd8cab06be0c241d182d503ba067411e8187049a0e7c0e482f5062609041af82d5132e14742744309850203fc16683a307320e1c0ee810f0eae0c24591439983ca4aca1c3c28101fe1d5c65584c9070e0abc33f865d0cee0e8c9c881dd033a08f40c395af022e15ecb51828525de31dc15486a111aa234c451900323f2128460f4387850203fc0ee810f07461d5c184c3e50df64acc65581cd09924842140c677074603fc9c881dd033a08f408b8119059a15ecb5182af04760a14977828105520adc0e681e50732197418483d30cfe4c8c1c3886127b90f4e0e6823b021e1a6c3c693230e52230444688751f9a290c63a430987460abc07f96a30cee4e442bd82cd03ba046408b819d047a0a1497782b704760a040e681e507320c246578ca10e7631ea184c0ff0cee4e440ee819d074608ec14081e5022e08f414282af0af631dcb5182cd02324bbc15b81cd0732197415487570cfe0c24350871f11aa234c66188a32006132486f91f917d90e661cc8bd9188e317c82a8c3e87330aa437d83870b9a31f43c743878cb21a6c3c68cff133108f611e960486130e7c1c3849d0cfe5454641975917c9077607f83a308660c240ee81e5039a3cac157869b0cee4e442bd82cd07320f4c62f86fb050a310c3c686810f1d0f4e07f83992d460e8c157930d08661b5c832830903ca2b7c16281cd155e1bec32c87510e260b6c60097e3121245c45ff439981fe5a8c33b93910af60e8c98684330dae0c240f283d3073202b422d8bcd09da2fb222dc2af01fe5a8c1d18433061207941e9867f07321c4c85a8b0887330abc1e9867f01fe0e8c219830903ca073436b8677272215ec986845b07324c8c1d588b920061e1222dc49d0cfe4c8c1f288c110c221d446b879108b50f4e33b83a301fe5a8c9c8857b059a10cc18481cd03ca02b40ee8f2b0f12328499188c110ea5cf41428c7485eb009c01180ab05e90e6633f8c27179658e448490de870f0f4c1cc865d09ca10dc9fe838689cb32646498beb0df617cc83f97b2886719dc07f87472d910e661e983e50732324a1e9c39f18ad0e661f28437070f32bcbb38c8681ff03fc166c3a30dc90b2e03e8c5481ff0e8c1c382cb07020e8c1cc93b901fe0a1605792ea81ff0b2c1c083a307324ee4157869b0e1640ac94584e5015600bc0cb8ed7074e03fc47385992f32242448288a3050a1d1c7294285859619dc3ab82a9050a10cc1e98e0f059913961658ed7074e0e8c9dc95d901fe0e0447382af0cee1d5c63f936105520a143088433015e1664bcc8909120a228c2728027059a5f2484942cd913e0abc33f82cb11ce0e8c33b839f2e2e0b3424a90c318d5139601783d31c1e0e7c5f3851a87330abc34d870b0596576407f838111ce0e8c3ab816102e6062c63f84e50732442416583a30eae0abc473838101fe576434d870b02c2062c63f84e50732166412684e98d3612f405694311c3e331c72a44e5855219fc1d380ad1c02)) (q (ReplayFast.packedGroup 6 0x17409181d980a61502091ccfb0086014c6608061082e36741e693b11c76354c09e8811100a5a9c694828719c5017629a8043011a33ec27c889d112e2054431805d00c2105c091405d99f606b42f085df00ba0ff402c81239b3a04f41e6937f1aa502360a682fc8087048c098804309f234ec6d08da50b42107406a805d9b4a0c3469d404380ba338c021805b275633ec01981231a7636840988da50b42107406a808d1b0a014c9db805319821f1410b82131aa62fd46b1405d824634ec0468d85051e0172098c05b1982054c28687bf0261075e3f4813c82530bb49c6412381ce053c215855a811b016c66082291351016e029805b1b4a02346b1812302a204a46cc81d7041a08446b8823905fa039c06e80e31b4234ec6718ccd0b42303a0ebc1d919f600cc0948d99024605440468d63008e016c6d2831500a6178c2f085df03fa207c40b881d105e075c11281e91ae203ac6d0841d27661f0c66680c30196107c67195271b3903ae21380eb130907a609181d7044a0c542f185df011a358c0fe881703b233ec01981291b320cc46ca804700b6369402995771b42109c68583bf1a75075e18a85e30bbe02346b181fd103220440948d990246054402d8da50bba354c0eb824d03d210746d082fd045a35c43528251199907a618a85e30bbe02346b181fd0246076440e8cfb006604a46cc8151008e014c3e180c30b110766091808d1ac60c542f185df0bba03ec83e93ad05d2354c107937a8253048c0468d6303b233ec07d8129041e4eb46a941d980b6069e2758da48247016c6d2812319f6069c2758d98834f36140468d6304260c542f185df03fa2064408812319f604f46a992fd026d04f62f185dd05da0762091cd85011a358c1098cc10252366483e800d0e42048a094c3150bc6177c0468d6303fa205c023805b1b4a014c01b841b0f6e36a40c9819d1a76041e0668ccc811b0cfc6ca83351b0a13a40d3812b02520bf46d081070a3e13646ce813d01960344671808d1999041e02d8da5034e04a417e8da1083a13e40838221067e365419a8d8506860cf466085e30bc2177c2ee87310dd641f4a228cfb1aa60bb40ec880f10c60ff46ce83bd1cde039c69d41a7820e0cd46c28343067a0c540298cc10bc617740d386eb16b2511483e8d5319f60bb40ec8811107e0d6a0d3c343067a330436c81a7027a36742128e72834f0d0c66081a71b4203545fe8d3a834f08842178d0b1a76031c1458ce2827b016c6d284170092041c19a8d8500a633042f185dd027a36645fa800d1aa641f401a8cfb0f820bb4adb413d80b63694024831500a6527442184eb06b6365c67d4107866a361410b8d53027a041c66082191ae22fd46cc81c3051a1b6402c8343067a016c6d2874d0c1236740d38259056e06e405784f91a4a527c1458da10fbe338a0d3c1c30442086c0f4814d0c36069a15bc25908da576a0d3c5e10bba0bf4a3780811b42338c07380e308ca34ec66685a108ae129a02dc15300b6069c1818d63066a361497e82170432354c6b88431292e0adca1d4303834e084c0fdc74b1b09069e2868303062a178c2ef81fb1ac607f440b804700b6536c69d8cfb0066054c02995b10056069ca8c8d990a2e368406a84190f6d145e216938486070c0c286c5131b59142eaaf8ce286070c542f185df03f6358c0fe8819008e016c67d80330bc2332c69280f30f660214666821d832e36a20fdc335067e36146ca81fb1a760c0c6658d2502a617842ef83bb1ae236bc073821d0b964a642b68d571b3a36844188ce2860707ec69d833f1b2a0cd46c2805b19f600cc02985e10bbe13e428b8d9d00920c0c6cc841307fa218c3db80c309db36a42df95b8860710a418184e9877635c2181c21d020107ee19f8d95066a06ae1de8d84828b03540698da11ae208742b6413d9982084c10b8d631aa60cf41a18518826f07ac016937e815308442b28d7080b741f405480551b0a0c5402985e30bbe0ba409b8d6300b607f209bccc106862d64286958e815301546c281531982083410c8213042e35c46b18d530ada0cf41a1907d024610c46618da11b3202046ff850d01c6410c67181ab199a167c3268d9c80bb0ef46ca405586620cd49cb907c80a7178c2ef805d00a634ec0a08147027633ec6c28d1701520c5419a907d1ac64de402a40a980a634ec09d8d17028233ec0a38d850292369409b8cc10151014e02981451b0a050c09e8cfb2586345a0a2c1fb19f605143a58da480ab178c2ee805480a7014c6d2814509d10156174830300a9014e0298d17027213a667d81fb832636a2081c08501df063c66640c1810e017e0bd8d2480ab07646a94053862a0154029805d0bc617842ef80c119c6017c077810301f6349467d808702861ecc6c28819066a07f46b1405f862a017c02e81371982178c2f085df284e4eec83984f90a1a36745ac83fd10d220740fe81fa8183017c02e8137198217842ef80db0182509c9dd907309f214346ce8b5907fa21a440e84e903f7358c19a8d8520fa050c67d40c180be017409b85e30bc2177c01180fb018233ec23181431b0a0cd46b181fb103e20bc1fd85691b3913a62f185df03f513961af8cc8898319c434690fb122e1e8430983b71dba240c21791e0887710ec2698a2e88d71a1c23544b58cba152486444a18ee6496433b8a8a849f) (q (ReplayFast.packedGroup 6 0x466d6805b1b4a00442d48da88023014c00880631a76016c6d28da11b5236bc0c3855f19f6017c6ca87490355017e0218d170f16346c2cb848109f2017c6ce4053802236840218d1719c6023467d80f1016a020c666818b1b5100466d080431a2e349407a801119c6021c05a40119a4a00440428ccd00a61fec0318d3b1b42004c6cc805b1b4a10a431a86bf0d9636a40ce950919f6367420a84ef00c222246d690eb207616a42a9856702d636141de8f2480a7018c69d80431a2e03d46d080d500b636940098d99008a014c3f794890dd213e46d694af1b5e36743a484151b0a0d5c3e0401180c634ec0218d1701ea01142f185e10f6600443f787ff0dd2010c68b80f50c6a1b2c31b816702d24464896855280c7004c6cc805b1b4a10a46d080431a2e011402985e30bc205740318d2501ea0874666803101a202143d980a919c6036c040820d0f82105403b40a98086345c07a80b480c7004c6cc805b1b4a10a403184f9256e16cc6d640638086345c0098d9902f633ec6d0807700bf17842ef886a80b7016c69d8da1015233ec0218d1700c603d402f40639b42016c69d80a919f603046718063019605ec0818d2480c7018c6d640cb8086345c02285e30bc226943f780cb0f6503066d0805b1a7602a467d80c1016a032e01880ee816b032c0098d990086345c02280530bc617843d980b50fde118c23281211b3a13e493540c18152030467d40a9802636640218d17008a00cc0788dad015213e427f80631b3a338c93580cb08c602d40418087199a05f469240b58bc6178405a40a99b5a010c68b80f10066107402285e30bc2177c4688ceb0fde36743d98da9032e3334041808519c64f5469240a580a6221a031c0131b32010c68b84f909fe52bc6ce405b9b42168406a841d002636640218d1700a606cc401886300ee00de2f085df09fe0ff2009c5e10bba004c00b8da5083613ac1f38cfb00b6005c6d28da909d633ec0218d170bbe061c69280f5032634ec0318d9d006e167c04b8315033a041ca604063a9961234054403780c6005c6d284eb19f617846d480431a2e061c69280f5006e01142f184751dee338c66680870f662db2031c0171b4a13ac67d8da90086345c0c38d2501ea177c231810d1b3a11cc6d640618086345c2f085df09f233ac6ce850f1b5901760c38d2480b7368422b8059999a06746d440178e8a36ba009c85f10b6214440e87d70fd6004c2088061083610646d28da1002e33ec02c80df01ca338c5378ccc802f1fb400b40598086345c2f185df02b214bca4b8d853002358a00bc0431a2e52ac73d835303f5004e02d8d3b10b61fb40218d1700ba369402c8cfb02b2005c06980d5028a02946b88da11ac6349400986ed1b09005e01b885100ba36940218d17008a014c031801701c235c200bc0431a2e01140298851006e018c106805d1b4a016467d81590ada368400b8ce3086237fa00bc05d1b4a016467d815910ba1f4442d8863006e04146ce80eb01c6005c66641058bc2177c0944059806e214402e8da510b61fb443180431a2e011402985e30bc2177c07887b100b2018c08280e119c635c40418ccd01c6048c6c28013065236842118d9d025311941fd41238086345c109897f1ac60a246ca405980b634ec42887eb10be20540218d1700b2034c06680d51ae233346d080131cf63614174813d04ce354a082c0431a2e0114029806301c235c4082828f1b2904160218d1729560c7c1458d6281c308640fd405d80ba13ac67d40a989fe0be2052c0cd0306333202ec03710b6016c69d805d1a4a02360c38da880bb1fb40218d17008a178c2f091ad01ea13fc3d88dad1b3a021c0428ce32a46333202dc85b006e01746d284eb00b633ea02ec85f103a023442e87d110a2216c01b80431a2e011402985e30bc201746d084ed0186039c06d80e100c635c46718ccd0152086410a80a50106358c6c28d53049a1ec40f780f119f503ae42880431a2e011402984232532083403180cb01ae338ca378d7080bb057442f881d10b6218c0218d170bbe03a421685c9256e13e417c8d9d0be2525c02e408d8086345c2ef841b0832104c6d28da11b3a057407486a30be20176a778d631b0a420c6a9405b8086345c02285e30bc2063c0bd8ccd1a4a021407a87b08087016c9618cfb0086366409881a68087016c96180431ae2023499a92a5020a01744098023005200ac67d8cc101d636142c98219027a07ac6a9405d80b602349528105004600a4015933500ba34949618cfb19821f9c0758d850b2607aca638d5281d7136c5e4408d808635c46608d3b077e0f046ca8d851b5e1ccca98405d80b64b0c67d8033008635c402e8da101ae014c132924d297a438c69d8d851b4a13e42d08219083a076444e889b102a34743e3813d1b3a011c6a98d630386511a03bd5091b39017621380431ae2023469d805d01d6054403b40eb80b64b0c040913901ca068a03bc3c11b09017603d807700b60172046c42700b6053c68580e900bb4b0c02e85891b09017667d85df0bba089c3518d530252358a021c04300ba34ec0a782fc80bb010c0468d8500b601749d58cfb01d636942e28f85041a088c69281d71aa503ae021805b035a36a429a809710690176021808d1b0a03ac6d2805d0b3e0df46d740eb82a60bf2046c22901d50176021808d09f2) (ReplayFast.packedGroup 6 0x14c7d580171d5200c474080f10272002c95b84f902421fcc3a5932f05d2005c75480311d0204e40228f7f237a004c05d80d7043254b409b8fa280173ed402f8ec500a63eac00b8ea900623a04078818b1c2a3edc2af874b1b9a47947cf828f1c96002c2ca846329ee1f6c3f287f100b9002e00b8ea900623a04078813909f2143c0908fa50fe61054005405f806205840d18ef900623a040298fab002e3aa407881390066017c27c81210fe61f747db850f1f4a537468e8e4b041a03642a3405f80623a0400b8ea90ace017caf691e505d2099c8de405f802e3aa477c8f7f077a018a029c0171d5200c47408139085a014c762805f035a068ca2f846300c2392c06393451b720a943ed84f90fca258c1a985671efd017ec228ef880a7017c27c80171d5200c474080f1027204843f988650fba01dc21684911b66014c0708e1514de392cab984751192500c7d2846308e20fe47da8fa322ce15f4749866d02ee1cb42ed8c411f3d014e2169463097a188c70a846300a501de02f84f9002e3aa40188e8101e204e4aa4806d0316023c3118e1508c6392c812812080bf3ed40c08ef9085a159c7bf83c1106a02ea02cc077097d00c602c8fb7002e3aa477c805f1d8a00c42cf804929820c540ee8fb480633be47db80b500be3b147da819d1c2a03047d891e90106005c7548db3006213e427f8fa5081e11cc210871d081200ac1ea82f71efe0f04a288f5a806302140668031002e3aa409d8045235a4dcc3f787f30aa245343e394a3049a0aac2be8f5b00da4452060c085019a00c400b8ea901ea3ec409d80450f9e56445fc94c1036613ec29c80c11006546c7d187f908a60f740b481670f62154c11982cf03e6073c0e040c19f62005c75484f909fe433c7d240b59f6e02d42d48fb4816b056400b8ea91df204ec05a8fb5030e06747628e15019a2fe40d984f9100a4bec28b914d1f4637ac7d540b59f6a0564b1f8ef9002e3aa40c38ec501ea3edc0ac81e71f4a14d409d84f9235a1fbc3f9819d229a1fec4328e15010a273ca51937302ce19ac2a882330afa412cab58fa307f20be46f5914b2e8902a62a3871f1d1e14cc5da84d903b60722052c315002e3aa43a585210375018e18e8f9f024e3cf202fc1871f69015677c8049819a017c70a40438b763ed201bc5bf1f69005e7db803701aa3dfc0218ec500aa16cc2898361298a3a040a191f11f4a0124a6f8fab002e018c0f68e14802f3dfc1098219042e016c79e8f5b1e46005c7d1406386023f447d14055806e01540318e1501a23eac2db86e080ab015470a806380c600da02ac0551f4a148cac7808daa1259ca02ac0431d8a00c406a8f7f1f62052c01b814f297e36cc024841700aa1f1c3f3808d1d0259cca6393531e450236ac780a52585015606a8f7f011a016cb394043808600de77c80a9006e01548f480b526863e7c0a880c0816b3dfc77c80370b3e01548f483c1106a3d6a02ad4e100aa0d84a628023016a3dfc77c8db303464db43ea847f078232d47ad40b59b661d0c4f740558e963be402a8fa501ca3a040a0803329c23b14725860b02a602a405a8f7f1b9a3e7c0978a0300560cfc79e951904263e8ca6f84131f5634043db405582a600dc2cf80a91d5d00de0548ef901963e9401b97fb1d8a038c06e8e4b13d2050474080552755038e77c80a9006e5fec76280cb1f4a3ec40a4890109024db41a7403781963e9405480e7006e52bcac79672806f032c7d280e71f6200dc77c80a9016a182cac780e281cf3be47bf814701963e9405494e11d8a240406ec423297200aca6240cb81ce3dfc06594e11d8a03947408ef90282054c05a9441036646f440187d729be3eac218822729ba02041e08e4b01ba3d6a073c74b01950396054958e819702a4ac78fb1082e3be402480a9016a038c9a196731f6a3ec420b8ef9016a3ec40a480a9036620244338db3283227bc0568337019603dc2bb8fab0d365f3c255859c81c759cc071805b9efe085c02d40e39f623a040198ef90292546a054c5130a4a02a406a80e280b7016c79140e398e659ca070c18b1f6903566d983ea81971c0cb2640c1877e0bf47ad40b581aa03340638fab1c2a51dc72540a9829a03ec28e8db3025a0296398907c811b053407d8db30426085c79e8f23288a2eca01bc41d006e4df47d540838836105c01b8fa31f4a3edc83d84730d76183c25e407781d2131c23d8db30be23dfc35880771f3e1aac14b4077877602ea031c1971f6901869b684791f6d017e6d980d501a6031c7d58f5b1c964d4412e826f11b1017673d8ea91df23dfc0a38353023d016e7bf8db30426086479e8bf51eb501660c98fb480a753dc725404383023ed201bc41708363e941e68fa2802f0f6c2b296730aca3ec4073815501f603f4a7782fd1d523b147d28fab051613fc3ef8e4a8027088c08040118022005c6d280590086345c01b8cfb01e2004c6cc859f134a1fdca8480a5082e3672008c0431a2e00dc67d80f1002e369402c89a50fde004c6cc85df0022118c0868076802317842f180431a2e00dc67d80f100a601143d980131b320044213951f199a020c2854037802e00440098d990086345c6d280591b5251fc6ce8417006e064c4178d3b0fee46b402e405989f200440098d990086345c27f8dad0d6e3672008c01100a700cc018805919f5))))) (q (q (q (ReplayFast.packedGroup 6 0x17c13f842f022e492c073832f00b60f5430640fd972a301c62d8125169501fe26987532006507c5ee96d917b5000e47080032e6201fc037810101fa03fc9788c291516316c2808c04820303fc9788c2916622e542808b7e81fb30a403f80ff150203ee4da8ac281ef28dc424942480ff15ec3d497510cee139c03f88e100065cc40188c291de63e0407ac0fd154d01fe38080032e621ea404d857b21865e7c01888a709424b3c58f401587560492001c0ff00065cc43d4972f18522a7c5438ac915b60c2458440039f0603d4001807f0afe16dc00a407f8f5248740bf88ea802b1ea42ba801502fe552200ac39f2e621ea42ba80f7032a00543b986410ae2533c05040158db204042b8400381ea15d43d48003002a069403f805f0f5215d40b6839f11ce5cc407f80fb1de603f4388867f0efe152c2a68dc9120e0a4c32080bb0ae20ab42648a8b124a29fa07eca8f163e0c24568407f8aea590400181a5085e4cca00ac7a90aea3c24b98857501ea03f42bf87a9073e040cb9880f501fe03ec47380fd0b020414248807f0f5202ec13c83bf002904160b08ad105925be472c410380be55acaa48189014103f63d485750ba615343d485750baa174c1b480ff0e125cc4081838501fa090c90286ef27ea072a081c7a90aea0da4473973101fe04141dc8102820b090c384913304060bd48dc8e6b0c925b92081c5750f5217546e482fd200d03f610090ac80071ea4001921d030a23aa001c7a90aea1c243ab858101fa586c08d86d30e02000a080d5f5014103f60ac86d481f7239c3d485750e122a5c3d485750e1203fc2738dc90c8244141cf8a7b08a22a9a07bc7772de21de207ac0f515ce03fc3d485750e12239c5498ad506122aaa07ad731164503c68668aa481c35d94b4b88d481b705b42bf80e101b503be228839e81d70eac42740e985aa558c7fd820904c20d1a073c72109f903961ce800a81c72e7406e40df9ebe00ba040c0df0b060202070c6ef05be042423440dd96b6026c06e40df96b61a6c06ec5770afe407c0b68265297a4c6489c40db8e5a2e2206cc7252b66015206bc697212d03565b48f77077e3d2a049c09304c5034634b85da819b2e743b740cb83a64ff2063c49d16a502a6225802e80931a6402440818012185a03bc07706ce046479940778c420b5c382875d00ee1c7c0de81ff16721bac26c875d02e6331429684b7089901de04090fb066601b405482d727ae01dc945408186660b5c382875d0196020425880c681970b5c382875d096e031e2ca824b0dd61c6c2cd40a985ae02a43a5906481531cd40ac842d05ae1c143ae86eb000618ec17e868d048a491c5f0818302e6061c063899f0a2a180405480df0542070c7138e5f1c26331a063d5db1989031638d87a121ed030e1b4802504865adc1018649220a0d1cb4940c19112222c80188f924f502d616f96c0814b442c1dc40998bfa0fc204bc74b0009023e14e87d5053d02361f787ae80ef01dc1c140838ac615f203bc1770af901be1c38c5e800b00140ad8061836e14b2002c7ad00be12ec25c813f012e01bc35386ab0c2e1b7400281a5137212cc04d806104161672030c7ad0dba4c4403040058f5a017c25d84b9027e1d0435386ab0e6e185c2e384b30dba026c4fc896900ee05e40858005179101de0bb859d22f20bec8ee809880df1eb40ab806f00be12ec29d406f8f5a055c0c992610a5900160b881772eba0012031c54b0581018619c83ed0771017e2ec85d700670774359864700be15ec2d485770b5e03dc30c803280bf191c02f81dd0b5e16a42d585ad0aee15ec62580f7262a3b746118b6325e618645d58309193d017e02f85850b5e03b42bd8b0300c216bc076857b03ba134c8fc88ab1152448c48593152f622b4a030c5af01da15ec572405f8efa16bc2d480f70aee026c2ce405d874a002a02dd5970c1901663aa8ee280ab1d6c15740538b6a078a024c9f907150116103941080870ed463c40378ea60b6a019ccbf070e329a018c3871645009e07f8a7e802f1c7c037874c80271ae488a400b8026015400980c3001600c47da9673032e385406880c51f56392c2e1842700b1004e0058fb1002e3aa40188e8101e2004c0138e4b00663eac8f48fb50a6e06040cb8ec51c2a26943f787f3229a1f749e1849329ed00ce7db80330026167c248800b1f6200c4740967309d6109ca8f8fb5097e459c074904b2c1a068a019c0271c96002c7d880171d5200c47408463006600dc7d284ff23ad00de2398fb6806700cc0094027804e3eda019c00b0a7a3ec2013c013001600dc7d280451f5647a406d802708c60124021801300163ec40188e8100a600cc1f483c90621009e00580312d5e009cb39804907d1014e106805b02b60202024c0db0026167cbd3404581be11e42cf800b0062220cb394043801600c4b39401380163ec401b8fa5082e00c47408013002e3aa40788c38806f002c018808c8027002c7d880171d5213fc7d284f90062433cb39400b802e3aa40188e810272002c2cf80371df2012402181b3100620143f687e3295639ec1aa80128087002c01b8ef90092167c00b8ea900623a0409c8033008a546c02980431f55014e00580371df201242cf80171d5200c47408139082a3e940d988030fda2344a5584f9014900de01b800a80271d2c7bf400b8862) (ReplayFast.packedGroup 6 0xeac3c18905114604fc0a2c4d323f20e7a0a1c2792e2a2cd209fc71107561e0c483888b09f2009409f866f0f4e5b241cf922d174d04fe09f871107561e0c483888b09f2009464e922d073d04fe27c8eb7073d006e00d8130827b128c34e413b959e184c782413981fe2a2c08b8c2e803713e41cf8cdd099614dc38880ff1d6e04dc37f88ef177e45ecb4490b5003649dc54583bf08aa115c3198530826f03fc012813700e22d8466d8c9c826f03fc0128b3f19b6307a08cc0ff004a1cbc66c40c781fe000c06340d596d203541de83c11ea503863aa868104660382063d04304ed02267f3878b1f79017e5a880c71686125c5a540278ac214a2012c0890f364164044879b000602b40128027241e12f447380ff0af211bc92c805e81df08cc3aa8681092e0ab4b3f865f11aa237480c88252d2e1ef445e83712b9e10d421c843d078e0b4c16887cd139d022607783a10af2239c07f8025004e139c0448119158a2bcc2808a828233000c0568027004a03fc47380ef074202248738905203204dc24b8118826f2a3c56893e3154d0466012802701fe239c07783a10112000c05690e71212227cb7d87512cfe29fc928824f1501022600180ad15ee2a4c56a8b2d15561a0424b80892cfd03be2bc802700da03bc0018483097a3f9a077c0270af2000c3bd86412a7a058432b806d0906239c07f80250b3603bc16281192df61e144848905113e406409b8a8315023bbc5474137acfe22f4568411995ee2a4c56a8b2d15ce08cc008948c81df1c0459c4025800602b401280270272166c09b870116720b143ab83a70bb61cb407380ef01fe15e4a9e84e702c204641d58b2d15ee2a4c340849704663cfcb3f4119800602b456a8ac515a229fc15684970cbe00843878acf0c22046209cc3a70e021e6c38d857905fd04de1cd80ee82531e6c38d958c81df03bc47385790cf604a2097c041158504a601280270006166c5ce85da81df03bc01380030af219ec3bd86412a7903be012855f01fe239c0ba80ef0cf626ca077c0250abe51341d3802700061c0433d806d0ef6166c2ed90a70c7a190c25e8b392bc2575c1958e6902f639fa012c0ef074e009c47381290bb615e41b4877b004a080c121863d2bad04a61d3827081fb0cb455e40ef8eae009c1d3870104e20e6c2ed872101ce03bc1d58ac52d261bbc26b83471dfa2b1c0f88607159d03be00180ad0e021d5c1d382710736176c390802701ce5a4c57b86ef09ae0d1c77e8b0503e22ca429b8893211d039e329864908961124b5b84871df6137c37540278af2009a02cc4cb0df60162013c12901de239c0138a9701de407c00180ad11ce039c9c8866f15a22b5475b8ac681df239c80f80ef025203f409793908263000c056412f800602b433780ff151e2a4c5408eb71de503f6077802701fe29ea077c12909ce407c013800301fa03bc5558a67025e02b43aa8ac116462c1457384cb0a6e0b3c38c880c81fb009c80f80fc825f03fc1d08ee881fb03fc5538b2d14ce0e8407e8ee91579009e01380ff11ce15e480f84e702522b445968b01151e3c147bd40278af204a42228579203e009c34c812f05921d542bc80ff15262c14156823302162b0409893e306ee0e9c0b0857107ea0d1c33982091646577c59441319526212c42488290ade4734726412f81fe03bc1d583b1150904a63cd8cf8804f009c47380ff02522d043cd858f243504a6473869b020e2b52013c579203e000c01380ad0cbe0ab44738ac70e22008424e839e804f239c01341278b1a0362091c4e12d5605dc2ae82c2823315641cd8119055a197c1d583a1152e26649ed9300823304648c98ab882430ab408fc713075a17da08cc117010e0ab432f8501133223543dc87672a7230c208bc501022e57645664117810e19fc55c90e1075a2424482889f114659fc08b8119000619fc24e8c2711ce324c7ae9131190e05841f1411980060e7c6028c4f248e1c7c16b837b188d045e8708909113e569c00182ad0cfe2ebcb8b8b90810f187404341098dee5082043cb210efa03fc1cd8a8b021a2b3202dc103049a000c08487550466045c92c904b031a06840cf81190cbe0ab405d8611222a3cdc02d8ae7093a395c7668e1d1d1229bc04380f30fb21fec0b484371652046e33e954d0fa5016e156870108a2016c1cf8351002d046659683ab2fee448c48690cd1c21045e58f81090206043656f84511645042e1a987968213040c1268109055a002c05d8acd0006445492c818d0342067c79b810b093a2b0a085ce1d1d123b34a4a808501e64b82084cc37180e30bc92c85791842430c45486111216604a081c1010522040c0838041180d041e3cd824d05d2041a081c61900823012080c2330202040c48b8619074e50942bc884d11522c248618ade82071e6c12682e90206041e15680bb0d2e236c7fa8105a48608aa081c1010466040c571866b05921bfc58f8611164a177c0828af3273a494c58041058bbe1a1411841038af22c32080c79b09ce496458f84e70f360934001846f055a445405d40fd875e25ba00ed0ff27b6007207ac75120064aac3e440e7873e302202dc3ab22ed000e00186af00b600243d480ff2e5e000cb9987010e3615ec2738c2905fe0e9c02fc0f501f9016e2bd87a92ea218f400187010e360bfc27386af12e601e4b99972f0eae)) (q (ReplayFast.packedGroup 6 0x1864551406d828a18645e0405b802a04c406586ff099a1d4c036805a80df4624020406d820601c43098619157230cc65d91892656212202dc0150262032c01e8103165900f601e8031055a1a6c07f879b01763fd434b8104807b00f4339869b000603fc156879b03f202ec0078ff5248609fa01ec131002a19ac21b84cd003f031c45391f8802b006c0018ad9002a007c01e8b8f18060e844b58c5300da2f5c8c49123121a438402d406d8466000c959835f039a18a47658c5710460eac33f8780807b005454c803d15ce007c4b583a100de02cc482901900da2b0c8c48aae80db4acc0e6806c80df0eac561406d899a22d405988a91212154c41486391d962b8a01ec015007a25ac54c403d80362b6457180378f3603fc356862911b6002c05d83a12489007e1cd801b15b20054098829115ce1c7c38084cd08b6007c16282dd05ca0b8c5b98713185600dc5c586fb015e2e443398bb0803f07fc0fb81610481005600180ad002a006c56c80710e3e1c041cd812915ce25245718559074e07dc16e8aae802b1bfc00d8ad9099a2b0c164801f00da00f403f861900de2d9c00a8c5880ff1c9445b83a7029d00f616486ff099a01fc6308b6718ce00f4081407f820e1404573406d9586000c07d8c4f0c32314c280805b9972315a00fcac30006016c309861118a6313cad08cb9003d016e02d86130202184462f811718b5016e309803d95c6041cad0801f87560e1a00dc131003601b401e805b00fe01c448b83a7003e0494097401f807a04c400d806d00fe245c1d380710c26007c02d84d301fe5e7c5a48b3d0e2a0b2449280f680ff016c1c3801e80b7016c03f861918bd01fe08180ff00fd016e07f805b00ff1864545405b8206184c00f875323f6229430c8cbb00e230cc164856e807b01b4098801b003e026402d8119007a013c65e403d8262006c08c809901fe01b4549801f0ea647ec45284d3007a229c02d80ff026e01fcaec8bfa826f0ab409b41198262006c036809900b601bc00f407f96e230dc4da8cbc80b7052c02d87070ce60ba400f84f901fe0094391814d18120e6c00896d302321bfc1e883db107a5e8c03f8888829b03fc5a782c9003e134c3a9861118c6177c38a867d111e1bfc3e5405b8bda03fc8258b4f0736016a0a5c01f23f6229445380ff19ae10dc33982e909a61d4c27c80250eae031c29b86ff22f604fc99583db17f61c840e240c7905221cc07f849d282a1164319867d07b618445b785c12a49026603681310036007c29b80ff0132031c4778a810a6e026406388ef0253041c57140c781fe040c54540998e361bfc29b82e909a61d4c27c80ff004a1d5c2f686730c3618440e2810307b602648bd97a3058a2d24b22888880db01b4098801b003e031c30c8128828b0e1c5dd4129953214dc4778aa2818f04c400d806d018e007c29b84d309f203fc012875702521c6c0a58b95166a47ec47788a511562ee44458891224619cc8258611038a0e6c5de83db00821c540a2414b809e2a62094cb97009e2f02063c0030f361e9c0a682cd178101b6036879b0262006c00f870100da052c1d0905b0a6e03fc063804f0d5a04a413f80bb06ca0a3cba68e5d016e3892027c537009d031e1d0904b0a6e031c571414b8742416c27c800915c613e41d0879b2096002429b80c791de2c7a036c4f90006052c8d084f90296000c1d0806d018e00942cb874b1ca5052e27c81310a6e0e840a5414d803e14dc26984f901fe168c45988b1113e228c8fc88bb169e1c8c318967e8297009400185971f5d05262e092b2828b46248af84f0826f20a444f91cd0c665c5a00fc137003e03fc01287a70f3632945b28c4d194212749169263111a18c444f967e826f04dc00f8025028a05245d34145804a04dc0a281491719051629b84cb1ba504de0a2801f01fe00940a5869b0c2601c448b83a7026e30045a28125188d04de2658537026e1d54164814d029f0494081414d899614dc07f802515162d7c38a880c8297009407f8145150e1c6c0128103020e43146108cd30249051600f8025029205145d641498742002a0a2c0251942313407f8b6500060ba40e98145194a127415680bb222a46e47964145804a03fc5b28ca100e20c24612401f81fe00942f6801f06d605240a2814b16ca186402d414b804a007c0a482c90eaa17b407f81010c3218445af8b61168a15bc7ed41458f360b243aa80ff004a2d9462687a7194a0514308856f1945052627c801f06d6052407f80250f4e1e6c6528b65189a2eb415682330742052c5f992b3039a3b2c41588dd26d1052e11982ad2232212c44f9368829319cc07f80250eae5b245d6871b0c36336446d834d0131051615688d726d1050e0128b10803f009400f839b20961e6c588401f804a30940208c00803704c400d801f004a13e41cf8eb70c322c3209fc6191c21007e27c86190c220e7c00f84c323f504ee0128b0c8037006c09884f901fe009409d8071073e04fc0a181451752134c8fc88a912165eccaec8b7a828b1c4407f80252db21274482802111460ab48fd8b32827f13e41cf8eb709f20e7c0388711004a5ee448389051116228c8fd922d193904ee00d81310e2204fc0a296d90f06443409d414589f2241c4458145074201b41cf922d0271051648288a309f200940a28b80827f006c098871109f2) (q (ReplayFast.packedGroup 6 0x4fc9f14167926248320aecd4f120a4d2488e901082b71e8c0d441598b1e3b64bc74157922e014a0a9cabd00e22c0407e8e828277093c07b405384e604ec07d81532b461e6413980ad28360024029848302aa055c08d80f70a6e5d8c6eb8ddb049e22ca0abc273015a506c24181552f1246ec47d8eef15b1055608c8ae9205223d4bc4413b82a6568c13980ad0276506c3a3800902aa055c08c8ae90e9e14dc38c84cb0dee5e247c88fc11bce23cc18b87c882af09cc05681530276506c00495a30e8e1e6424b8157023614dc0298fe282af09cc056865b092e5e2447d88fd113e1eec18585a7055206b41bf415595622acc8dd81168277054c09d8ab51562485408b413b82a609cc0aa8273097a04ec1d4812e82ab02b40aa8397090612f47d3415582aa046408680e10cbe0ab4223415582aa2bac54186f72f1223cc87590090c6250820aac65b092e1a046709049150d054e0388153161a4a7c571415380e209cc05686f715e6506c580853724d22b8a0a8c8db02a21d1c7514151a642236ca9c83b305ba05fc98a8ff90eb205440a9831306fd054e990875911b63fe40b783b305ba4c2c34b91d11fea1ce445f41518e7a27ba0a7c71b0f4643120a6c17509ae0da42b5820304861924aeb414ba80a42948ad414588c623ec463917109f243a456795370c061814add83f9276a3d8a06dc0db01b9050e33486f704ae5ef4bf485f3010a540c1ef87cc827f08cc33483d3206104ae16396648057003409040238056008c09583488277120c7de40c7842a031a09cc0f3234e592a041c083135d001e3ad8433000d02363a792c48007000c04640838006020a09bc0032c5504c600183fe825b000cb06412980062572092c00312b1048600187ae823f000c5f8411b80062c0a08cc00315e9045e0018abe821b000c587410780062b4a082c003164d040e00183a48203000c55440ff80062eaa07dc0030af903de0018ae481c3000c54840cf800619e2065c0031641031e067916881530b94017409985aa4bf4ac79622801b0d7c006839d25f901fe1eb84df0151003600683070e7e0034183835d2c7e00341838c3d0f4219c41c186b5031e4bba006c35f073a003203cc2df2cad01c60018b2a80df144c2de40698e4a1e8c2c3879480bf1e8c90b405d8e1e17aa020c3992196101c2c28378806f000c02e402580062c3c5888ac911ee2ad200dc33f02590056597800381fe000c00a8a8f002a03fc30c8a8b1502005407f80252f3e2a1a001c037000632e400a80ff004a2a1c34d801b006e005407f80030ea6010490084bd00be378c5408a8300cf093caf840418f3600da00dc01b01fe0054542403d86b2586201bc01501fe00945438037002a03fc00180ad15024c3c1d587a52bb229fa01bc01501fe2a4a010c23307564b2405986cf2035007e76086f100d1005600a80250006007c010866f0f4e5b2430c8037188a30745d28309192500de3d380250cde5b2430c93f30c262a7c01b89b5004a040465080eb193500de07f80251802307c1f281d327ea3ca2010c01502760ab400a801f004a2b2400a801f0036008401b802500de1e6c9ce810700160e845cf4037804a2b64600939d0a023132010c015003e00f400d80250082008456c89fb13fa300461d80ef006e2532020c0250d022baa010c02509c6008460584512cfe31d446a879b2e7e17a2010c02509c6197c03382330082309418588d5004221bc3879557159e184460f4067886a009432f806706162354469900300de30943a8877f0d8a232a037c4510285019e020879b0e36339c1d384350cbe038201ec0250006311460e8c9708a232e464c401f8522005403895d901fe00940a1801f18922f54356865f023d007e00a95d900e2050c01280030cd6007c64b812117d5007e00a95d900e2050c0128b0d004a19fc15684ae802b0054aec803c802b00542668131003e4c3c8fc88a912160eac8868acf0c22184c03f401f80ce2b540338131002a007c30c8030803f08cc00f806d8c2200c200fc387099a2cb433584370ea60ab408d801f1975019e968803c80b70ab4119811a807b0054098803d00b601b403380990e3e25ac59682ad1652127433584370ea619f477a811b0d4208bc11988d5114621bc89891b508ba11640b0809f07b601bc1ca92c080df1d5c6198c132a4a3d7c4ca81e10392001a033c06d007a04c400a8437099a006c3cd82bd2d9219cc2a9979f114e22ac55c889f2246019c6468c8f0cfa1912033c79b00065b2431e92190e361e4c15e939d097a01bc3cd870900f20ba400d932d133e333c0c3806680db00f403694a1007a01b416b8395002a04c402d8705013218442338161226222944458b2327fa3f340e6810f09ed026600d8b0480db0054098803d00da184c02d8611013230cc0868cbc813345d461b8bfb231258e4425406d886e13343cd96c90ce6154cbcf88ab1572448c037405b8036016c04c84cd23f222a4485930f00da25ac457406d8c261c740364099899a47e4454890b22ea438455c406d874e01b422783ab00ff5e7c09c406d875a2fa202dc4cd23f222a4485867305025b2488687a71c2100f6098803d002a4c3cbcf805b050232b409f405b875a2ae201ec03d0262005400d805b00da1e6c03f8b7b17464e745cd892b236a2ee4455904b22460e6c037407faf3e) (ReplayFast.packedGroup 6 0x51402e80e30d36120c25e80fb1f4d0236558811901c65e2447c8a9b0dbe0d4c82f808d0221051657584cd0232038cbc488f90d3602cc012874f02a20e5c1c98ab10dbe2a0c54d92bf06a6417c088caf10c222bba071c11915e6038c01d8af7057618642888aea81c72bcc02e80ad02322ba497c88f911161864577922d15ad02ce37b8118807b1a5c0ab40258232017405692f911f2224444586f7004a2bdc3ac803d15361c140598315076e03a457880e315d24cdc38a870c81c71d641db84e51ff102ce01e8a9b004a2bdc08c92f911e640ec5628ab1127658d457481611322038a01ec11900ba02b497c88ff0f7a23cc81d88f9107620cc47d88730dee009457b8ac5059200f40598ab1075224ec325966b025658d436690330c5618e411b811103622b5c0a2871715e21844577929f07ca4dbc22f4145875233449b983248167046416492f911f202cc578909515d257fc071caeb253e2b5a059c6a915e60edc02e80ad010e120c0aa408791b608249d48344804b2b141d5811900ba009497c8ae911e61c44a5d405d8232021c558805d158a02cc47b8af68167021c558805d158a0b3c08c87a304e65cd482e8ae90e32606c0648aea80bb021c558811900ba2bcc37b96eb11e6400c870814f15ed021e08c805d15e6196c04380b315ee5bec04a86c70dee50aa059c3b304e5021e043868f15ed021e56283ab01662bac07180871535038e02e8af30232038c57487110a7d02ce02e8af302322b147588a83010e2a6c1af839d02e600ec04c408782322d5401d8ae880bb2b5c08c86192f822bba020d00320764434bd88af1012a2b1201dc02500760374020805d25f2382c4798ab121d6400c75a83ad038e1c4c84d8ac5153618c4bdb855680bb23a455a8aeb0e261bdc34380b324e10106012803b01ba010402e977f02e10176020803b00ba1c3c2ef877d0ea21bdc26692f911f223cc8ac9003058a433497483a70bb609141c781612f0e2aba020c02502d6010424892f911f645c444f86110dc62c7c87f8ae280bb00ec55d81c70dee2a94b408acf19da2b8201dc03b028a009433086f700ba065401d8145004a19840c98ae08077017401d80871c162bc2043c05d1c1618440434193804a017486488f32076400c70597b1159e1984562414580ba1c3c93a403b80ba382c2ff802502e64be416e88fb11e643ac80190cd074e4c840b0855701362bcc9858c350075021e0128087034e05fc0c94087810e051456241a78352069c04341a9923a23ec8b890ff15ad069e97c88f320060eac86680250cc233a4570419395de198458e41739c162b140bf8af0828b064c02e4087804a19840a28acd05ba4be4479900302e60e9c985809b2a7200ec0438b1e828b009418a891d0dea069c0a2809b15a1069e0128661123a23cc801805d05ba05cc1d3930b0076026c9908161123a23cc87588fb19d2155c61a8ae282e71b1c01290cd213a026c592405d80ba05ca0d0cac32b7a2b7a0b9c02502e6038c2bf857716b644ac2a1907d2a12254a0b9c0250bca1bdc89281a080bb0c5401281730dee01740d0c09b1619017633f865b00ba50aa0b9d655004902ce3338ada804b009405992f911e6400c0d08172834744342f541a1862a44342f58193a4ea0254363417381664be4479900321d600943be81730242002c1cb803b03425ecc0c98109157906864748ab5285e2c320b9d2f911e6400c88697b30c262aea0b8cb0b25d22ad2059c0252cfa02b497c88f3200602cc80e97b311e6400c47d887315622abc886973d1576184455c40b382ee0096bbf80ad02e2068401290e902e623cc81d97b11592382c56240258efa176c059802482e302b43be875b09ae069c1d385db07561cb45ce81a311aa06a4562858b088a407434c81ab136e00dc081874702e202d42c584d70a8a5ae406a8013081506ae0909693001506a68868acf0c2644fc56841a7a19a439c97c88fb11e6227c81d81a715e2184c57993e515ad069e26b858b203a01140b08acf0c7e48e455d8b9d1549068e3dc92f8834306842f28b0b21a24be20d0c7610ee22414c09419da4360d44555835315821c843a687030261065e04a8afe832b2b842668f8f2641064e3189008831f0e4c005418b836212942d340c783162a1401d8a93018e1bdc9048a808317062c32d848b0c322a3a0c5c03b1526031c3b588f90e4a1d3c37b84cd20922a0c90085912a02062c53e818f00ae2a320c7d2bf02260b3c53f418b80763fe4549417f8d063c8201dc77d152600ec53e92f911e6400cbd9403b952605fc54786f70bce00ec1d5870f14fe0254546417f95022a4c333876b11e6400c88686131519031e54380c702fe1aa4547417f83162a14063817f23762a0c2c78ff8831757fc063418982c24992063ca7d031205fc48a891914fe391c167818b1502199c86488fb11f223cc47f8873106640ec3de96350c96058411b8991203a29ec54186f906a64d6c01e848507c240d406383c2831729f40c48a7f12762a120c4c17703071c6c34b92e526420ed42c7815682ff1a5c11e417d8cea08fc171943903be1dd49fc408981123fa20bcc35d119903363ad835d019905d6a80815682e71d943b586bd24f100ce019812c82df197415840598bba0162060c6f7018213ca0b5c4b3008104fe80b88fb11f223cc41488332076)))) (q (q (ReplayFast.packedGroup 6 0x26c02d40d784d2016a067c47700b50326345805a818f44d402d40bd96ea016a05cc2bb00b502debc1805a816712a402d40a9ae1e016a04bc48900b50236528805a811326dc02d406fa1f6016a035c61900b5019e34d812080cb184c02d40538f42016a024c68d00b5010e344805a806719c402d402d8d363fd2014c2b900b5004e0bb869b001e2c440b0978715cd003e1da8033072e1a5c1da8151011200a479b805b00520aa40358f19076a00cc0a7800f1fea004c0a89127005a2f3c377931f031a010c32081130b2a091434b8065054d010e3ae86ef263e053c0898595048a1a5c1da877d1762281c0dc82a7040a02b45d080151d2a023433e80b715fe4fbc585402d80d6053c089859500523fd478c815102661c6c3ae89af24863cdc01680cf176201242218a0f05c602a2016c71b0eba49cc3088042805300a40bb8151076a1a5c4c58067201a09240678611142500a608983b5029e014c1da8033072e044c0378697131609140a8871b0eba534c50380cf0c221c0c509802d00520b8c3b1408d96ba388a03ec30b0021014e2ca81512a021a5c029406585161484ab74033a0ea5804019827302a23eb462e8e2f0e9202b48288cb3178e09cc096403382a200f4139871b0efa016ca6b85912d1a012c05680152f1223cc875803300fa58040b08065153e2b6c1a9849d1ef100ce02d804b0e36535c2c892b904ea1a540048273015a023402082ad1d3e449c88a9547006632ca046d43914261854a4b82b5017a4bb2043c3b7010d02063d1808080f71c1407440238e5a008a038c397024501be1da80d680cf02e408940618db60d0202dc07125f223cc81d88f912a22554033836b0dee1d3c03d80fd157a4abc32582cf046a08dc02d8b25257e133426884cf2b15016e030806f0d2e01ec044807100b6006c0088ae30c22087c2424089aa02014a03dc06f00c201c497c88f321d657fc769406f80c201c402d92f911f22244445806706d61bdc5808153099614dc99b810f11b60edc0378aa7059242545928ffb068a0fcc08e850280df3fe446d87591e064c341ce806f0119019e033816100c201ec0c18ad080f72b44030806702c201c4990931f076a1a5c58682c501922af40ab871929a62c0203ac4cb283d018603886f70eca23cc47c889100c22cb2033c06700e22b4497c88f911e622440308b2d00d71c6c1da86972d1a038a030c0710dee00ec58084cb00c1019e58680712d664be2031c35f01310186801871100e243cc07a97b3221a0e9c1628abd0a0e2c9202dc0ad00b61e8c03092171601018602d814f15a21e8c27c88db02a5016e03886f7165a00ec97c8b0111e65e6c388900320762c348f9857700220f2cc0296410cae2b4478281612d764a5a00dc591003501561df928c809f0eb4483890d10761ef4a4383c303e20aa487c4045817e037a00ac01d0029010606380e0800b01043d6800b00ae001404b8044800b013c002815f00c5013e04d87ad0016015c0278ad925f223ec46391711e1224b4494859f1f2a051c02a86190c3e184c17e946f27e62b7c5708fe9249e3f54bdd88ed04b501563d6807b00ea015202bc19901d9013e3d68097008a013c03d8075036a01560b284b3293d013e3d68097008a186430f862105fa0afc14193f3014101163d68f9501760f047848041836a018200dc59f008a101c8658207210e136c295801b026e4a94165401d80aa041c3aa804100e203dc00e88db0f4602b424e8ff9076e013caff8591010e043400881050bbe019a027c041003a236c03880f70f4602b47fc811b00ae163c0274057823601c407b80ad00223bbc459976280ab00740208150803b010403880f70d2e007438d814f076a044405680532d1a046c027c04f0219007608b80f70d2e01040388759024a04a408383a901663d54056849d003a004425e843501de038402a810d2cba16343a3805700b6585477a80ca80b702b4020807102020d4c7bc800f033201aa02bc58d01b23e2c1a9810080ab154407d8088803b010403880f70d2e045c08380b31eaa02b424e871b059e1d5432e92010b22540402b81050bbe1c5c00e80cb0e0601540868437099a016c07081f502021bfc7fb883710e2073424792a080b71d5432e805a80ab010403880f70d2e045c08380b31eaa02b424e871b240254042c88057020a007406587030eb2135c2228a632a82100c02a80e102020ab408540b3859e1d5407b8697008201c43ac811b0e32132c08c80ad0a6e013c406810d0196184408288c5280a004446a84452032550405941198996010403880f70cba1a5c4b9981b0022043424a97492002229c455887b224617bc8c48cc682231a5c02083b529a6038e0a88052811b0edc38d87590e0a0d7c78188cd17fa0c12020c6a900820434046811b0936041c08b80f723f622ac105912301674624070408da1f61644008849b020e0104086861901961aa408b82cf0ea6184c26691b50df64ad4082405d8486091c003404180820aec08d404181ee00940568619018a032cbbd8010804b4c44086861901965e7c07b4011804a004457b40258232038cbc488f3200601042b9401181c61a6c012805d015a044457480090a6e05440088393071216547d740119562132c08c80e32f1223cc05980250e9e2a6c046941f15060e5c0084111804a04442c681128223) (q (ReplayFast.packedGroup 6 0x59ac54a872725f223e444588fb113e20a41198669055a573c185809f00220edca80968d153a2a7cbc9911f286a4cda01ac24d06d6001c01080ad006e08cc3349017027e0b243b481d311f623e447988fd02c2227c81d87bb27c60e9c02982ad06160044a808159031600d458486112e76001a01ac0070cd208cc3b4901711f620a415695cf010a23cc875813f006a07440b1929f2012540c21f87d1125a1ed2010c007000a008413983a70f4609341b58007055a236c01b8eab00d21c1442a800907860d4499f4021846609340038049009e0ab47588b290042000437b8767001602ecb3588fb158220a47fd95cf00ae153c2028401013e0fa40508ae68043013c00886810042013e00280068093001c00285ff141600860848006803b001c01d8000802b08ec3ad80890092031c05e803326da3c4407385f901c5001e00e805b004200543a883ab24a2001c02f811b009e3b6cbe2858b015a12b400884970275013e00a800700be046c010804f088a1124225801101ee121c24a865d04d6032c87f93db2c65001e02d836b003a001c081823b02020b2400a83ab00421d6c0278065011202f40828449089603dc008870f090e017ca03811b10da026c13580ad2e7a032a02fc0070202005466e805a80bb3bec0444007803a016c010804f002a2e741ce80e1000e4e5c05190670a0201aa003c04f0e42008416a801d073a03843ad8b5909be13742648b9d02360d7c00a805b0756017402f80070aee189c05680f7039a14dc75b840d014e00440658995012d017602d801d073a0384119804f0e4200843ad8b5909ba058418c83752266078442581cd019645c43328bfe800f008402787210eb62d6426e805d05aa0d7c5ce801d00be01cc18791332b1e01fc00382e7069501ce3ad8b5909ba017426f82d5173a0c1c0d29427069601e414c807f013a001a02fc05b003a0e740708233009e0d7c00a809f03364d747ac8065039a041407b86830cd601ca00ec05b00421d6c0278721002a00740808b9d06be0b545ac80cd25660d2c26e9071039a01e418c8007074e01fc04c810505360a6414a90cd0caa02744848657013e02ac414934101c1007602d801500be0eac00e405f8e8e002a00ec05f05d2016c010804f002a0074a16935920fa0ec473e811b04d641e200ec00b009e1b6c16f82e10116007402d8021002a019c00180db0129017e02d8021009e007400a805f05be0b8419d800b0116019c5ad809599ba046a045c05b00421d6c00a8065020a03ac020846d0111017e010805b0eb600541d8800b0236135c507405b820e00840bb9321009d00860278015021a016c02f809b015a0084045810705ba0e5c11f929106360e32045c05b00be026c056810d002a0eac98780f68043005402d805f01360194082910d120a228c48486830bbe0384056810d0252049407b8751086e47e43358021226222b407c84d50115017e086804f002a19fc07b805f01c2114408380950d8e42d202fc04f00be2f4c083405f802a0eac07b8cf30219016e086805b086e03da02dc11b021a0054bb3925d0d0602da027c015022e1c4c1d680f70152035402d80cb022e013c058811b0996017c262810081ab045c027805b019602c408d80f70996017c06b8100816302c404d80f7009e035408b80d7802a0eb4056930f248e043206ac05b0196013c08b8015075a040402f84cd021a5954056969101ee00443319557210a439a02fc0150e261d44894890500bd02ceb9e80108163005408b8713075a4274484917100b6032c87f80f680b701ac02d80e1002a464c08b408f93ae004202fd7b30029016e047805f009e0e440808675047e1d7408b8015075a1c4c1c0817d01ee02cc00886872136241c41d980b00b60d8c054d6890219016e00a81170e260eb4343909b121221ec21a80ad092611ac058802903e2013c11f805a811f005408b8713075a42744838833009e0e4408082c706a619fc02f867527260aa4ad481cd0dfe0bba02fc397009f007408b8015075a1c4c1dc804f213a2424463889f24ae010405482a90476017c065867501aa18440f2810504fa18140f8808e81ab00540838713075a427448687bd1212227c92b804104760aa4483883b10660404c0581f1011e1bfc1d1405f81aa007400a81170e260eb4027909d020e242444f9257008202a411d82a9120e20ec41982cf07720e74080835330161bf417781f1039a17d402f40d5803a013c08b801501520aa41d683b900161d1c03380d50b723e72054c117009e041c00a8713075a0b3c9b185f6809f019408b801d002a041c75a8853075a013c1e1835302020ee408286832dc60104014839d1ea5013e00a8117020e0b3c00e83ad07720aa403281050d064334b71940d008208bc01980a9009e413c1a9827b073a040205bc0650209017e047827c804b017c3d18973004a003c46f8583016e03fc1a88009267e1bcc00780d70bd212d45ea40d786a62e7cb298b80816f00741a88009267e1bccb7588f321d60f62012c71b0efa02dc06b802481ff03fc1a9811e81fb1d6404440ef8aa216647f9405bae12016a007c69b001d006e34d801a804b009402d404f809e016a002c00500b50036006805a80ef01dc02d40038d36000a062c0c500b503b6354805a81d3130402d40e3ad86016a06fc20b00b5036634d83ee8137) (ReplayFast.packedGroup 6 0x1c9cb468024803702b4003978911f600243a7801b0072008c55583b702b2009654c80111732093a011c4f90012007c0118040803702b4004801f0082006c5ce8023873a002c0668f030055006e0038a9d2bfe407455580110ba22a62004c01f0082001c0108027005e0ea416796ad10ee00d43b286cd24ca23ec47c88f302c221cc419903b223208bc3158633001215440ad80ad0046006c4eb8a990a4e0042011d03b223208dc319862b2d5a235442a8839059e0ea43a78353206606bc095935b05e60f0c06980f3042a05a440087ff10420acc03a813d26e61f1c02383208037190433a96951546016454e4009800e00843b288f321d600d401783a9004e0dac00d80ad004a01a43d182730016417402b8f9512e60014a0c801119ee002475f8fef153e2a7427d917c8037001c01780210eca23cc81d9119046e18e431582cf0752499401a96ad11aa2154013801f00820124b93801b153a00f40118a98803700bc003801f0042009c1d496ad10aa0b3c932876511e640ec88c862b0c7208dc02497270b3e23e441988fb10e61b3401a88d5107201041a99033035e04ac9ad82f3078606b410a805b00962b6401e8697227e05d4008801b15c21c5c7fb404b8096597a02dc10f02c2027c07d81a48097034c24e8499240e0c9c9d34049800e1d9447c883311f621cc54f8939127a0d4c81981af02564d6c1e180d301e608549b781690ffa2b6c3e2849908b900d60038021005e5a0401a9653160900d601783a9000e0084b5688552d02009c555835307860aa481980d312c225941b583b910720b3c00f804109f200d40088045162201240b1876511f623e44798873106640ec11d869905e240c488c829f0282085431c81f106460c845738717244a2ca40b7806480930084003802f2d020ea416792670cce2b9a022c189203900d601783a9000e0084b5688552d02009c5558353078640cc06982cf003e00d42a880dd015a4be493288fb11f223cc439883320760bc488c8ae701e618ac9b79034806b00bc00380212d02215c588402f804e001c54a802f15822d5401d8ab2805f007c020802f156600d401ec0b901bd00d61b5802f156601a40568027152a001c32d939b009623ec1428010805f009c54a800709f200bc32d939b009623ec008889f007a1a5c1d380092e4602b2004c0070cb60084164926702c24e6c47f87bd11f220cc0048759004e007c02080250f460f14178800b035a043c02b8081034a024cb42402f8042007c020802f006a004201bc005015900d63ac8089000e10ec55a8449089603a2017c027152a001c06280511569009e0108007005e1d9447990eb004e2ad401a8ab323f62aba01ac02f004e2ad42668007004200d43b288f321d645f4008804b0b2201ba013c0070042007c020802f006a1d94479903b0e0a00dc5598725024e2fdc4c88027058a058407e837300960e9c01e4037806e02b40038021003e0104017876511f2222cbd183db25462ae49168aae806f00d43be8001262500d60178021003e01041b580070bb62b0401d8ab30e225e6cb3d8ab50066001cbc086870476023a017c021003e01041b580072d020ea4017803507720e740058f9b000203ea01ac01f008200d4010802f0eb21a5cb0a839d000e0b3c49d800700161c6c029803715b24a7c57c4037800e002c056876511e643ac47c874f02ea1e2c01b91b5099a004495f801b253e2b8201bcb0915b603ec24f4035803e01043d180e4805f001c0109681003e01041ce800b000202b40178007073a002cb5688d5059e0ea4932816100a61d1c16c8f2b079e44fc008858f037e0242017c00700425a0400f8041073a002c000875b06d60ee4033874705b23cac02e40238c6618ac00386c302ce00444b980ac80431bdc003401f803e001c1b580210bb63aac48280232dba1b243c14023800e0dbc5604021803e001c0108233006a00ec4b2896125f223ec8b88829006e008c1d396dd2d320b4c168802f039a3b2c0a18048805f0d7c382800700764acc00b806700d604c2011c00700764be447990eb11f2222c47d88290dee09345ce8b11236a1334008802307b613d4087940f0bf65192011c35f00461cb405a86990cd23d7c022802f048e0a8c1548cf504aa073404f92b3281e06144ca4035803e0084119836b006a0eac02d4037803e001c010824d06d600dc5558067027e074c024405b800e02b437b8b05074e093402a8cf5039a028c01b83f700ce01260358b22806b001c01080ad003e4be447c889111161bdc18a82330cd25b74bf786cf0d9200d44df8b04806b001cb6e86c90cd21bdc96a401f8092001c01080ad25f223cc81d90eb11f6227c37b966b006a1c141748759046619a41b5805f00b6486c717871b074e0dc416286c90dd604d400f853715665a7c90081d4803f001c97c88fd0f7623e4448888b0dee13cc28485a52bda12440d690dd003e2aca02fc05f0092008401a8233000e02b497c88fb113e20a4334824d01da0ab476595cf06160734a07809f021e067c0c88e9d26d218942d08ed504da26c202fc007004202b497c88fb113e20a437b966b006a08cc005805b0292014a02dc0070cd2014c156804b00f9012600386f72cd600d41b584c90d9e133426588452dba2ad455980d1074e506a01ac021006a09341b580ad006e040c02980070dee))) (q (ReplayFast.packedGroup 6 0x1c97c88f3200623e444588fb10520104245800b007e1c44879863309964cdc02a80f505d6094a007c009001e00040038005015a2c1429b806b164649b45734009800e000400280ad001e00ec97c88fb10e6002456a800d15ce01acb4880b316450036000800d00d60042006c00700024be447990030042002401d97b3221a003400e900f034500360068ac68023003c0188b10801f00040038005015a0024029806b001e2b3400a8007123a23e4445800100860024b2e8ac7245a2b0a007c00100a63c62005c00715b2006457e40018022003c00d800b0002019a005c00700060044007801b15561be49cd88f91066004c560935b058e002c1cb804107ee0ab459180bb0e061844016803d2486005a009c0110036001c00993208037001c01d80212dd6007c479900321c2006a00fc007002219fca108bd30081006eb6c8ab28023001c32d800300122a5c37c801b15aa19fc01f801e800700240018011025e2b52008c77d0022000c004800700462ab42ed86f72aa9008e004800300462b1c3888011000e1bdcbcd96eb2cf62b241d3875b00f6193c56740118012000c008801d15a9007e01d8ac6803b00744799003001244340328ace803b4be400340118036000e0038393001600440018001003a196c3b5867f11e6400c85490e12a722aca008c007000a000a006c1971565000e001800f00ce063a001d23b072601dc00580ad248e0b5c3ae80030e0a00346598fb30de2165a006c39305ae4a2c0bd87470dad000e006801100061c7c04183e280230044001401b801204ba008c009025e0024003803b15a90036001800d0012001c00e803b15aa236c034400d80060e4c00e800a8007001c0088003002a0e4c006800a802b00240038ca91591000e00882e90012001c0568003158e2b243b088b1009a4be447c88f30dee222c875933728ea22ec220813880070e4c005923b0006165c03b92df030e060436b8749178d00462bb80ad248e001c97c88fd0f7623e44458009158e2b0c814922d093a01ac566400d81b20012004c00d00120054003801d000205fcbcd8aff15b24be447d917121fe184457e400d8012004400a800d000e2c441d5801d15f21bdc388967b0009002600a801100ce00340048b1100d600c2004c01500220034004801f0082001c013803b0055004600a800d0012007c02080070f4602b400d8025076e2b6cbc488fb113e00440148b0902962c2c043862e80531844a028b0a80231e8c05687590d2e2b6c24e823b000e1d3c50782df05c200a458486112a822c2c05785df049e0042014c7590e4e1e8c0568a0f093a3fe434b83b7000e1d3c2ee814b049e2c2c0088b47068a0454030402580a6005200dc01b002a1e8c0088053000e02b43b088d5227d006e266801b0b220054012800700a65e2447990eb23f2001c54c805115b1009600a801b0f16002400f8041073a21141ae94bf27a1006e7fc8008802b002446d801b000e005402783ab0bcd008e01d80068037005400d800700ae002a00dc00d16220054003800b003e01041ce8aab00364aec58288f30a8643ac011858507b1008e020800b073a174c0ce85cf036a06dc29d8f948037134c003874f15561be416492bb11f258740368b28802b003401189cb0012003400a802715562c440128023003e01041648007015a4aec479903b047643ac37c874f1fe64af407790e915ce2ca4333843723f200bcbe9801b006600a4064402f874e0db4aa680ce804f02b400383ab0ee2057454f40259bea008e00680fa802b002c00f839d008100360118007001a00549cd88f3207623ec44f8009003e01041b58025015a15dc0138209005e00dcb2091c102c200d41a340378d260824395875b000e0044802847d0d8655040b081a115cd00be2bb86610afe05b401b814c804f009405685770046001c0068015273623cc81d8009004e00bc005901f0071009e003939b11f2196c16486f9004e00f6003874f165215bc58240398aee15fc0b680c3006f058401ac3a7247100be00e8007002a196c00686f90002009e1d58b5521a62bfa012c0150046167c033800b003e010411d800d0eb600241b580250022111434c878704be44cc0138ffb277a10140528481063202fc0484027800e196c37c8a0b004e059c8b98ae6804f0b2400386f916522d541d5804515fd0096003939b11f6227c89f4023800e003400a939b11f6227c004872711b60edc3d1968d015a44fc008401b8cb6059a00ac009003e010400d8727076e00a400a401b800e00dc006801f008200cc00386f90476275c008801b15ce199c90688fb10e601acaab8b2280370eac0ae400d8012007c020836b000e006c011800d01da2aac4d98a99219223cc801806501e100365ce800c8047013c00dc009003e0104003978911f623cc81d802f004e18cc316867f004a008c1d38cd5003500be003978911e6400c0048577005e1a3c003865b06d62aac4d9909d0d7a1b2438892672c4a2a72017c009003e01045ce839d0046002c1d3800100c642748668460804f001c01386f70035009e003978911f6227c32d8009003e01041d383ab0046009411d85df2b3e2a92011c75b173a0e740bc401b800e5e24479903b11f61d6c004801f00821b3400d816106e61b24b3d8025173a0e74011835d160a0edc4664025815a001c3a78aab076e) (q (ReplayFast.packedGroup 1 0x2b40018a9d25f2132c29b871111f223cc060889120061414bd995ec8017003c004800d004200040038005015a0044035800a802300cc038808c8017) (ReplayFast.packedGroup 0 0x800f0006002c00e4003801e00240008007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36620 : (runProg 6 (evenMask 217) (s36620,get4 s36620 0) p36620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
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
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h42 h46 h47 h64 h78 h79 h87 h96 h102 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u52 := (R u116 Z2666 116)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36620 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3447,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z944 87),(R Z4488 u102 102),(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z1797,(R Z5524 u102 102),Z1797,Z1797⟩,⟨Z2633,(R Z6747 u64 64),Z2633,Z2633⟩⟩,⟨⟨(R u68 Z174 68),Z3690,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1127,(R (R (R Z4909 u15 15) u79 79) u102 102),Z1127,Z1127⟩,⟨Z2021,Z5789,Z2021,Z2021⟩,⟨(R u53 Z2809 53),(R (R Z7136 u30 30) u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3880,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1326,(R (R Z5025 u15 15) u79 79),Z1326,Z1326⟩,⟨(R Z2210 u47 47),Z6138,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7473 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4160,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1481,Z5332,Z1481,Z1481⟩,⟨Z2429,(R Z6491 u64 64),Z2429,Z2429⟩,⟨(R Z3233 u64 64),Z7699,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u68 Z1006 68) 116),Z4548,(R u116 (R u68 Z1006 68) 116),(R u116 (R u68 Z1006 68) 116)⟩,⟨(R u68 Z1851 68),Z5562,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 (R u116 Z2710 116) 124),(R Z6873 u64 64),(R u124 (R u116 Z2710 116) 124),(R u124 (R u116 Z2710 116) 124)⟩⟩,⟨⟨(R Z249 u14 14),Z3733,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1178 87),(R (R Z4945 u15 15) u79 79),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2046,Z5827,Z2046,Z2046⟩,⟨(R Z2883 u64 64),(R Z7237 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4062 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1362,(R (R Z5045 u15 15) u79 79),Z1362,Z1362⟩,⟨Z2232,(R Z6218 u46 46),Z2232,Z2232⟩,⟨(R u124 (R u121 Z3029 121) 124),(R (R Z7528 u30 30) u47 47),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4282,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1545 78),Z5383,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2472,(R Z6545 u30 30),Z2472,Z2472⟩,⟨(R u124 Z3295 124),(R (R Z7744 u30 30) u46 46),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨Z88,Z3583,Z88,Z88⟩,⟨(R u117 Z1059 117),Z4644,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),(R Z5659 u102 102),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2740 117),(R Z6970 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3782,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1224,(R (R Z4965 u15 15) u79 79),Z1224,Z1224⟩,⟨(R Z2079 u102 102),(R Z5914 u30 30),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u57 Z2917 57),(R (R Z7291 u47 47) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4093 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1386,Z5114,Z1386,Z1386⟩,⟨(R Z2267 u60 60),Z6318,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 (R u116 Z3093 116) 124),(R Z7604 u64 64),(R u124 (R u116 Z3093 116) 124),(R u124 (R u116 Z3093 116) 124)⟩⟩,⟨⟨Z833,(R Z4324 u102 102),Z833,Z833⟩,⟨(R u32 Z1623 32),Z5414,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2494,Z6602,Z2494,Z2494⟩,⟨Z3351,(R Z7787 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,Z4688,Z1108,Z1108⟩,⟨(R Z1950 u46 46),(R Z5698 u102 102),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2758 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3835,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z4997 u15 15) u79 79) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2131 u106 106),Z6054,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2937 121),(R Z7433 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R (R Z4117 u15 15) u79 79),Z599,Z599⟩,⟨(R u124 Z1429 124),Z5168,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2326,Z6406,Z2326,Z2326⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7659 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z899,Z4380,Z899,Z899⟩,⟨(R u42 Z1723 42),Z5463,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6662 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3412,(R (R Z7831 u47 47) u64 64),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3472,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z961 87),(R Z4496 u102 102),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1813,(R Z5531 u102 102),Z1813,Z1813⟩,⟨(R u116 Z2649 116),(R Z6792 u64 64),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u1 Z187 1),Z3707,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u87 Z1160 87),(R (R Z4914 u15 15) u79 79),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2026,Z5798,Z2026,Z2026⟩,⟨(R u117 Z2834 117),(R Z7162 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3884,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1335,(R (R Z5030 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2216,(R Z6166 u64 64),Z2216,Z2216⟩,⟨(R u121 Z2979 121),(R (R Z7485 u46 46) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4174,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1496,Z5339,Z1496,Z1496⟩,⟨Z2435,Z6498,Z2435,Z2435⟩,⟨Z3246,(R Z7708 u46 46),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1013 68),Z4600,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1859 68),Z5568,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z257,Z3739,Z257,Z257⟩,⟨Z1182,(R (R Z4950 u15 15) u79 79),Z1182,Z1182⟩,⟨Z2053,Z5838,Z2053,Z2053⟩,⟨Z2895,(R (R Z7256 u30 30) u64 64),Z2895,Z2895⟩⟩,⟨⟨Z529,(R (R (R Z4073 u15 15) u79 79) u102 102),Z529,Z529⟩,⟨Z1368,(R (R Z5050 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2236,Z6262,Z2236,Z2236⟩,⟨(R u121 Z3039 121),(R Z7545 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z702 78),Z4290,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1554 32),Z5393,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2481,(R (R Z6553 u30 30) u46 46),Z2481,Z2481⟩,⟨(R u124 Z3302 124),(R (R Z7756 u30 30) u47 47),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3593,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z4652,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),(R Z5683 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),(R Z6991 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3801,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R (R Z4971 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨(R u57 Z2922 57),(R Z7376 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4098 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1390,(R Z5133 u102 102),Z1390,Z1390⟩,⟨(R u124 Z2278 124),(R Z6334 u46 46),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3097 124),(R (R Z7627 u46 46) u47 47),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z854 65),Z4346,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5423,Z1659,Z1659⟩,⟨Z2498,(R Z6618 u47 47),Z2498,Z2498⟩,⟨Z3357,(R (R Z7795 u47 47) u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3649,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1115,Z4696,Z1115,Z1115⟩,⟨(R Z1998 u47 47),Z5717,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2762 53),Z7071,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3841,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1288,(R (R Z5003 u15 15) u79 79),Z1288,Z1288⟩,⟨(R u42 Z2150 42),Z6074,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u121 Z2941 121),(R Z7440 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4126,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1441 u96 96),Z5174,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2336,Z6422,Z2336,Z2336⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7672 u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z913,Z4402,Z913,Z913⟩,⟨(R (R Z1760 u102 102) u106 106),Z5477,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6674 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3418,(R (R Z7839 u46 46) u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z4508 u102 102),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z5540,Z1818,Z1818⟩,⟨(R u124 (R u116 Z2694 116) 124),(R Z6838 u64 64),(R u124 (R u116 Z2694 116) 124),(R u124 (R u116 Z2694 116) 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3719,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1164 87),(R (R Z4919 u15 15) u79 79),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2030,Z5807,Z2030,Z2030⟩,⟨(R u117 Z2844 117),(R (R Z7171 u47 47) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u42 Z450 42),Z3910,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1339,(R (R Z5035 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2221,Z6182,Z2221,Z2221⟩,⟨(R u57 Z3011 57),Z7507,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4187,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1531,(R Z5357 u102 102),Z1531,Z1531⟩,⟨Z2444,(R Z6518 u46 46),Z2444,Z2444⟩,⟨Z3258,(R Z7723 u46 46),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3563,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1030 53),Z4616,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u116 (R u68 Z1864 68) 116),Z5575,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R u53 Z2728 53),(R Z6914 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z3759,Z281,Z281⟩,⟨(R u32 Z1202 32),(R (R Z4955 u15 15) u79 79),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2062,Z5845,Z2062,Z2062⟩,⟨Z2901,(R Z7275 u47 47),Z2901,Z2901⟩⟩,⟨⟨Z543,(R (R Z4078 u15 15) u79 79),Z543,Z543⟩,⟨Z1373,(R Z5076 u102 102),Z1373,Z1373⟩,⟨Z2240,(R Z6290 u64 64),Z2240,Z2240⟩,⟨(R u124 Z3084 124),(R (R Z7563 u46 46) u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u32 Z778 32),Z4298,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u87 Z1590 87),Z5398,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2485,(R (R Z6566 u30 30) u64 64),Z2485,Z2485⟩,⟨Z3317,(R (R Z7762 u30 30) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3613,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,Z4669,Z1088,Z1088⟩,⟨Z1928,(R Z5688 u102 102),Z1928,Z1928⟩,⟨(R u117 Z2749 117),(R Z7021 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3823,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1253 57),(R (R Z4975 u15 15) u79 79),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5998,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z2929 57),(R (R Z7396 u47 47) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4105 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,Z5141,Z1394,Z1394⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7642 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z869,Z4356,Z869,Z869⟩,⟨(R u65 Z1694 65),Z5429,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2502,(R Z6638 u46 46),Z2502,Z2502⟩,⟨Z3375,(R Z7811 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3674,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,Z4708,Z1119,Z1119⟩,⟨Z2007,Z5728,Z2007,Z2007⟩,⟨(R u117 Z2783 117),Z7083,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3868,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1311 u30 30),(R (R Z5007 u15 15) u79 79),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z6100 u64 64),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u121 Z2945 121),(R Z7447 u30 30),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4136,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1469 u30 30),Z5189,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2346,(R Z6453 u30 30),Z2346,Z2346⟩,⟨Z3204,(R (R Z7682 u46 46) u47 47),Z3204,Z3204⟩⟩,⟨⟨Z917,Z4416,Z917,Z917⟩,⟨(R (R Z1764 u102 102) u106 106),Z5486,(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2582 u52 52),(R (R Z6690 u46 46) u47 47),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3425,(R (R Z7847 u47 47) u64 64),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z987 4),Z4528,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),Z5555,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u124 (R u116 Z2703 116) 124),(R Z6855 u64 64),(R u124 (R u116 Z2703 116) 124),(R u124 (R u116 Z2703 116) 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3727,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1172 87),(R (R (R Z4940 u15 15) u79 79) u102 102),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2041,Z5822,Z2041,Z2041⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7214 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4051 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1346,(R (R Z5040 u15 15) u79 79),Z1346,Z1346⟩,⟨Z2225,(R Z6194 u30 30),Z2225,Z2225⟩,⟨(R u57 Z3015 57),(R Z7521 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z694 78),(R Z4266 u102 102),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1535,Z5366,Z1535,Z1535⟩,⟨(R Z2451 u79 79),(R Z6537 u30 30),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3263,(R Z7735 u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3574,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1044 u23 23),Z4628,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u53 Z1883 53),Z5586,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2735 53),Z6940,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z3775,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1212 87),(R (R Z4960 u15 15) u79 79),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2073,Z5855,Z2073,Z2073⟩,⟨Z2905,(R Z7282 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4089 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1378,(R Z5090 u102 102),Z1378,Z1378⟩,⟨(R u42 Z2244 42),Z6306,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u124 (R u116 Z3089 116) 124),Z7582,(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4312,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5404,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2490,(R Z6590 u47 47),Z2490,Z2490⟩,⟨Z3331,(R Z7775 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3620,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1103,Z4674,Z1103,Z1103⟩,⟨(R Z1945 u46 46),(R Z5693 u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2754 53),(R Z7027 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3829,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z4993 u15 15) u79 79) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R Z6018 u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z7426,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4113 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1406 32),Z5158,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2320 u46 46),Z6378,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7649 u30 30) u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z888,Z4368,Z888,Z888⟩,⟨Z1706,(R Z5448 u102 102),Z1706,Z1706⟩,⟨Z2506,Z6654,Z2506,Z2506⟩,⟨Z3384,(R Z7822 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3683,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1123,Z4732,Z1123,Z1123⟩,⟨Z2012,Z5737,Z2012,Z2012⟩,⟨(R Z2805 u102 102),(R Z7117 u64 64),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z405 1),Z3876,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1319,(R (R Z5021 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2189,Z6126,Z2189,Z2189⟩,⟨(R u57 Z2953 57),(R (R Z7452 u30 30) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4148,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1474,Z5321,Z1474,Z1474⟩,⟨(R u78 Z2384 78),Z6474,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3208,(R Z7691 u30 30),Z3208,Z3208⟩⟩,⟨⟨(R Z938 u23 23),(R Z4480 u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1787,Z5502,Z1787,Z1787⟩,⟨(R u116 Z2601 116),(R (R Z6708 u47 47) u64 64),(R u116 Z2601 116),(R u116 Z2601 116)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3469,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z954 87),(R Z4490 u102 102),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1802,(R Z5525 u102 102),Z1802,Z1802⟩,⟨(R Z2634 u52 52),Z6781,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u1 Z176 1),Z3691,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1128,(R (R Z4910 u15 15) u79 79),Z1128,Z1128⟩,⟨Z2023,Z5790,Z2023,Z2023⟩,⟨(R u53 Z2817 53),(R Z7141 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3881,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1328,(R (R Z5027 u15 15) u79 79),Z1328,Z1328⟩,⟨(R Z2211 u47 47),Z6146,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7475 u46 46),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4164,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1485,Z5333,Z1485,Z1485⟩,⟨Z2430,(R Z6492 u64 64),Z2430,Z2430⟩,⟨(R (R Z3234 u47 47) u64 64),Z7700,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1008 68),Z4552,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1853 68),Z5564,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u116 Z2715 116),(R Z6874 u46 46),(R u116 Z2715 116),(R u116 Z2715 116)⟩⟩,⟨⟨(R Z250 u14 14),Z3735,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1179 87),(R (R Z4946 u15 15) u79 79),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2047,Z5831,Z2047,Z2047⟩,⟨(R (R Z2884 u52 52) u64 64),(R Z7238 u30 30),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4064 u15 15) u79 79),Z517,Z517⟩,⟨Z1363,(R (R Z5046 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2233,(R Z6222 u47 47),Z2233,Z2233⟩,⟨(R u121 Z3036 121),(R (R Z7530 u30 30) u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4284,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1546 78),Z5386,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6546 u30 30),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u124 Z3296 124),(R (R Z7747 u30 30) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3585,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4646,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1909 117),(R Z5662 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),(R Z6979 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,Z3786,Z334,Z334⟩,⟨(R Z1234 u96 96),(R (R (R Z4967 u15 15) u79 79) u102 102),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2080 u102 102),Z5958,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u57 Z2918 57),(R Z7342 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4094 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1387,(R Z5127 u102 102),Z1387,Z1387⟩,⟨(R u124 Z2274 124),Z6322,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3094 124),(R Z7617 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4328,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5417,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2495,Z6606,Z2495,Z2495⟩,⟨Z3352,(R Z7790 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,Z4690,Z1110,Z1110⟩,⟨Z1977,(R Z5701 u102 102),Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R (R Z7035 u47 47) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3837,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z4998 u15 15) u79 79) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u42 Z2138 42),(R Z6061 u30 30),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2938 121),(R Z7434 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z618,(R (R Z4118 u15 15) u79 79),Z618,Z618⟩,⟨(R u124 Z1430 124),Z5170,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2328,(R Z6409 u30 30),Z2328,Z2328⟩,⟨(R (R Z3180 u30 30) u64 64),Z7661,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z901,Z4392,Z901,Z901⟩,⟨(R u42 Z1726 42),Z5474,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6669 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3413,(R Z7833 u46 46),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3475,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z967,(R Z4498 u102 102),Z967,Z967⟩,⟨Z1814,Z5534,Z1814,Z1814⟩,⟨Z2659,Z6823,Z2659,Z2659⟩⟩,⟨⟨(R u1 Z192 1),Z3710,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1161 87),(R (R Z4915 u15 15) u79 79),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2027,Z5801,Z2027,Z2027⟩,⟨(R u117 Z2835 117),(R Z7166 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3885,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,(R (R Z5031 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2217,(R Z6168 u64 64),Z2217,Z2217⟩,⟨(R u121 Z2981 121),(R (R Z7487 u47 47) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4182,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1497,(R Z5352 u102 102),Z1497,Z1497⟩,⟨Z2438,Z6502,Z2438,Z2438⟩,⟨Z3247,(R Z7719 u46 46),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3534,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u68 Z1015 68) 116),Z4604,(R u116 (R u68 Z1015 68) 116),(R u116 (R u68 Z1015 68) 116)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z5570,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R u53 Z2725 53),(R (R Z6882 u47 47) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z262 78),Z3741,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u32 Z1193 32),(R (R Z4951 u15 15) u79 79),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2055,Z5839,Z2055,Z2055⟩,⟨(R u116 Z2897 116),Z7259,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z535,(R (R (R Z4074 u15 15) u79 79) u102 102),Z535,Z535⟩,⟨Z1369,(R (R Z5052 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2237,Z6270,Z2237,Z2237⟩,⟨(R u121 Z3040 121),(R Z7551 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4292,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u32 Z1557 32),Z5395,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2482,(R (R Z6554 u30 30) u46 46),Z2482,Z2482⟩,⟨Z3304,(R (R Z7758 u30 30) u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3594,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z4656,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1917 117),(R Z5685 u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),(R (R Z7000 u30 30) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3803,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1244 57),(R (R Z4972 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5986,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2926 57),(R Z7384 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4100 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1391,(R Z5134 u102 102),Z1391,Z1391⟩,⟨(R u124 Z2285 124),(R Z6346 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u116 Z3098 116) 124),(R Z7633 u30 30),(R u124 (R u116 Z3098 116) 124),(R u124 (R u116 Z3098 116) 124)⟩⟩,⟨⟨Z859,Z4350,Z859,Z859⟩,⟨(R u1 Z1663 1),Z5424,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2499,(R Z6626 u64 64),Z2499,Z2499⟩,⟨Z3359,(R Z7802 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,Z4702,Z1116,Z1116⟩,⟨(R Z2001 u47 47),Z5725,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2763 53),Z7076,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3854,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1296,(R (R Z5004 u15 15) u79 79),Z1296,Z1296⟩,⟨(R u42 Z2151 42),Z6078,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2942 121),(R Z7441 u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4130,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1447,Z5177,Z1447,Z1447⟩,⟨Z2342,Z6430,Z2342,Z2342⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7675 u47 47),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z914,Z4406,Z914,Z914⟩,⟨(R Z1761 u102 102),Z5481,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6678 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3420,(R (R Z7841 u47 47) u64 64),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z4510 u102 102),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z5541,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 (R u116 Z2697 116) 124),(R (R Z6845 u30 30) u47 47),(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3721,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1165 87),(R (R Z4920 u15 15) u79 79),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2032,Z5817,Z2032,Z2032⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7191,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u42 Z456 42),Z3914,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1340,(R (R Z5036 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2222,Z6186,Z2222,Z2222⟩,⟨(R u57 Z3012 57),(R Z7508 u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4188,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1532 78),(R Z5358 u102 102),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2448,(R Z6530 u64 64),Z2448,Z2448⟩,⟨Z3259,(R Z7724 u47 47),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3566,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1032 53),Z4620,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1871,Z5576,Z1871,Z1871⟩,⟨(R u53 Z2729 53),(R Z6916 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3761,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R Z1205 u23 23),(R (R Z4957 u15 15) u79 79),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2064,Z5846,Z2064,Z2064⟩,⟨(R u116 Z2902 116),(R Z7277 u64 64),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4080 u15 15) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1374,Z5080,Z1374,Z1374⟩,⟨Z2241,Z6294,Z2241,Z2241⟩,⟨(R u124 Z3085 124),(R (R Z7565 u47 47) u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4300,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1592,Z5399,Z1592,Z1592⟩,⟨Z2487,(R (R Z6568 u30 30) u64 64),Z2487,Z2487⟩,⟨Z3319,(R (R (R Z7763 u30 30) u46 46) u47 47),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3614,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1098 u30 30),Z4670,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,(R Z5689 u102 102),Z1931,Z1931⟩,⟨(R u117 Z2751 117),(R Z7023 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3826,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1254 57),(R (R Z4977 u15 15) u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2095 57),Z6006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z7405,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4106 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1395 32),Z5144,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6361 u30 30),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7643 u30 30),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z882,Z4362,Z882,Z882⟩,⟨(R u65 Z1698 65),Z5430,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2503,(R Z6642 u47 47),Z2503,Z2503⟩,⟨Z3376,(R (R Z7812 u46 46) u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3675,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1120,Z4714,Z1120,Z1120⟩,⟨Z2008,Z5730,Z2008,Z2008⟩,⟨(R u117 Z2784 117),Z7084,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3873,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1313 u30 30),(R (R Z5008 u15 15) u79 79),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6110,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨Z2946,(R Z7448 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z633 78),(R Z4142 u102 102),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1470 u30 30),(R Z5315 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2347,(R Z6454 u30 30),Z2347,Z2347⟩,⟨Z3205,(R (R Z7684 u46 46) u64 64),Z3205,Z3205⟩⟩,⟨⟨Z919,Z4418,Z919,Z919⟩,⟨Z1765,Z5487,Z1765,Z1765⟩,⟨Z2585,(R (R Z6698 u46 46) u64 64),Z2585,Z2585⟩,⟨Z3427,(R (R (R Z7850 u46 46) u47 47) u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z999 68),Z4532,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z5558,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 (R u116 Z2706 116) 124),(R Z6868 u64 64),(R u124 (R u116 Z2706 116) 124),(R u124 (R u116 Z2706 116) 124)⟩⟩,⟨⟨(R u65 Z219 65),Z3729,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1173 87),(R (R Z4941 u15 15) u79 79),(R u87 Z1173 87),(R u87 Z1173 87)⟩,⟨Z2042,Z5823,Z2042,Z2042⟩,⟨Z2859,(R Z7217 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4052 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1347,(R (R Z5041 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2226,Z6202,Z2226,Z2226⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7522 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4268 u102 102),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1536 78),Z5369,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R Z2452 u79 79),(R Z6538 u30 30),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u124 Z3291 124),(R (R Z7737 u30 30) u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3575,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z4632,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u53 Z1885 53),(R Z5655 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),(R Z6942 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u87 Z310 87),Z3776,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u87 Z1215 87),(R (R Z4961 u15 15) u79 79),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2076,Z5856,Z2076,Z2076⟩,⟨Z2909,(R Z7286 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4090 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1379,Z5101,Z1379,Z1379⟩,⟨Z2249,(R Z6309 u30 30),Z2249,Z2249⟩,⟨(R u124 Z3090 124),(R Z7588 u30 30),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4314,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1611 32),Z5407,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2491,(R Z6597 u64 64),Z2491,Z2491⟩,⟨Z3337,(R Z7781 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3632,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1104,Z4676,Z1104,Z1104⟩,⟨(R Z1946 u46 46),(R Z5694 u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2755 53),(R Z7028 u47 47),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3830,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z4994 u15 15) u79 79) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R Z6026 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),Z7428,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4114 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1418 u60 60),Z5164,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2322,Z6382,Z2322,Z2322⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7651 u30 30) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z892,(R Z4373 u102 102),Z892,Z892⟩,⟨Z1712,(R Z5450 u102 102),Z1712,Z1712⟩,⟨Z2507,Z6655,Z2507,Z2507⟩,⟨Z3385,(R Z7824 u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3684,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1124,(R (R Z4905 u15 15) u79 79),Z1124,Z1124⟩,⟨Z2013,Z5742,Z2013,Z2013⟩,⟨Z2806,(R Z7124 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z415 65),Z3877,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1320,(R (R Z5022 u15 15) u79 79),Z1320,Z1320⟩,⟨Z2193,(R Z6129 u30 30),Z2193,Z2193⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7456,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4154,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1475,Z5323,Z1475,Z1475⟩,⟨(R u78 Z2390 78),(R Z6478 u46 46),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3209,(R (R Z7693 u30 30) u46 46),Z3209,Z3209⟩⟩,⟨⟨(R Z940 u23 23),(R Z4481 u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1788,Z5505,Z1788,Z1788⟩,⟨(R u116 Z2602 116),(R Z6730 u64 64),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3470,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u87 Z956 87),(R Z4492 u102 102),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1803,(R Z5526 u102 102),Z1803,Z1803⟩,⟨(R Z2635 u52 52),Z6787,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u1 Z180 1),Z3692,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1157 87),(R (R Z4912 u15 15) u79 79),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2024,Z5795,Z2024,Z2024⟩,⟨(R u53 Z2818 53),(R Z7144 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3882,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1330,(R (R Z5028 u15 15) u79 79),Z1330,Z1330⟩,⟨(R Z2212 u47 47),Z6150,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7478 u64 64),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4166,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1487,Z5334,Z1487,Z1487⟩,⟨Z2432,(R Z6493 u30 30),Z2432,Z2432⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7701 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z4592,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z5565,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨(R u53 Z2721 53),(R Z6877 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z251,Z3737,Z251,Z251⟩,⟨(R u87 Z1180 87),(R (R Z4947 u15 15) u79 79),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2050,Z5834,Z2050,Z2050⟩,⟨(R (R Z2885 u52 52) u64 64),Z7242,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z522,(R (R Z4066 u15 15) u79 79),Z522,Z522⟩,⟨Z1364,(R (R Z5047 u15 15) u79 79),Z1364,Z1364⟩,⟨Z2234,(R Z6253 u30 30),Z2234,Z2234⟩,⟨(R u121 Z3037 121),(R Z7535 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4286,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1548 u96 96),Z5390,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6549 u30 30),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3298,(R (R Z7753 u30 30) u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3589,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4648,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u117 Z1911 117),(R Z5680 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2742 117),(R Z6981 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3787,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,(R (R Z4968 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2081,Z5970,Z2081,Z2081⟩,⟨(R u57 Z2920 57),(R (R Z7361 u30 30) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4095 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1388,(R Z5130 u102 102),Z1388,Z1388⟩,⟨Z2275,Z6326,Z2275,Z2275⟩,⟨(R u124 (R u116 Z3095 116) 124),(R Z7619 u46 46),(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R u65 Z845 65),Z4340,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z5419 u102 102),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2496,Z6610,Z2496,Z2496⟩,⟨Z3353,(R (R Z7791 u46 46) u47 47),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3645,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,Z4692,Z1113,Z1113⟩,⟨Z1984,(R Z5703 u102 102),Z1984,Z1984⟩,⟨(R u53 Z2760 53),Z7038,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3839,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z5000 u15 15) u79 79) u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u42 Z2140 42),(R Z6062 u30 30),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2939 121),Z7438,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z619,(R (R Z4119 u15 15) u79 79),Z619,Z619⟩,⟨(R u124 Z1435 124),Z5171,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2330,(R Z6410 u30 30),Z2330,Z2330⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7666 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z908,Z4396,Z908,Z908⟩,⟨(R u42 Z1729 42),Z5475,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6670 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3415,(R Z7834 u47 47),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3485,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z4500 u102 102),Z970,Z970⟩,⟨Z1815,Z5535,Z1815,Z1815⟩,⟨Z2665,(R Z6828 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z202 65),Z3712,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1162 87),(R (R Z4916 u15 15) u79 79),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z2028,Z5802,Z2028,Z2028⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7167 u46 46) u47 47),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z436,Z3886,Z436,Z436⟩,⟨Z1337,(R (R Z5032 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2219,Z6174,Z2219,Z2219⟩,⟨Z2999,(R Z7502 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z688 78),Z4184,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1498,(R Z5355 u102 102),Z1498,Z1498⟩,⟨Z2439,Z6510,Z2439,Z2439⟩,⟨Z3256,(R Z7720 u47 47),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u68 Z1016 68) 116),Z4608,(R u116 (R u68 Z1016 68) 116),(R u116 (R u68 Z1016 68) 116)⟩,⟨(R u68 Z1862 68),Z5571,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),(R Z6900 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z268 78),Z3756,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u32 Z1197 32),(R (R Z4952 u15 15) u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2056,Z5841,Z2056,Z2056⟩,⟨(R u116 Z2898 116),(R Z7264 u64 64),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z540 u79 79),(R (R (R Z4075 u15 15) u79 79) u102 102),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1370,(R (R Z5053 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2238,Z6274,Z2238,Z2238⟩,⟨(R u121 Z3041 121),(R Z7556 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z758,Z4294,Z758,Z758⟩,⟨(R u32 Z1560 32),Z5396,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2483,(R (R Z6557 u30 30) u47 47),Z2483,Z2483⟩,⟨(R u124 Z3307 124),(R (R Z7759 u30 30) u46 46),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3595,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,Z4660,Z1076,Z1076⟩,⟨(R Z1919 u102 102),(R Z5686 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u117 Z2747 117),(R Z7005 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3806,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1245 57),(R (R Z4973 u15 15) u79 79),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z5989 u30 30),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 Z2927 57),(R Z7387 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4103 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1392,(R Z5136 u102 102),Z1392,Z1392⟩,⟨(R u124 Z2287 124),Z6350,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3101 124),Z7638,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z864,Z4352,Z864,Z864⟩,⟨(R u65 Z1689 65),Z5425,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2500,(R Z6628 u64 64),Z2500,Z2500⟩,⟨Z3372,(R Z7804 u46 46),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1117,Z4704,Z1117,Z1117⟩,⟨Z2004,Z5726,Z2004,Z2004⟩,⟨(R u117 Z2780 117),(R Z7079 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z384,Z3861,Z384,Z384⟩,⟨Z1302,(R (R Z5005 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u42 Z2152 42),(R Z6090 u47 47),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u121 Z2943 121),(R Z7443 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4132,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1461,Z5183,Z1461,Z1461⟩,⟨Z2344,(R Z6446 u64 64),Z2344,Z2344⟩,⟨Z3196,(R Z7677 u64 64),Z3196,Z3196⟩⟩,⟨⟨Z915,Z4408,Z915,Z915⟩,⟨(R Z1762 u106 106),Z5482,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,(R Z6686 u64 64),Z2560,Z2560⟩,⟨Z3422,(R (R Z7843 u46 46) u47 47),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z4512 u102 102),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),Z5551,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 (R u116 Z2700 116) 124),(R (R Z6847 u30 30) u64 64),(R u124 (R u116 Z2700 116) 124),(R u124 (R u116 Z2700 116) 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3722,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1166 87),(R (R Z4937 u15 15) u79 79),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z2033,Z5818,Z2033,Z2033⟩,⟨(R u117 Z2846 117),Z7196,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4049 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1341,(R (R Z5037 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2223,Z6190,Z2223,Z2223⟩,⟨(R u57 Z3013 57),(R Z7511 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4254,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1533,(R Z5359 u102 102),Z1533,Z1533⟩,⟨(R Z2449 u79 79),(R Z6533 u30 30),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3260,(R (R Z7729 u46 46) u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3568,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1041 53),Z4624,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1874 53),Z5580,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2731 53),(R Z6931 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z303 u15 15),Z3762,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u87 Z1209 87),(R (R Z4958 u15 15) u79 79),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2065,Z5849,Z2065,Z2065⟩,⟨(R u116 Z2903 116),(R Z7279 u46 46),(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4086 u15 15) u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1375,Z5084,Z1375,Z1375⟩,⟨Z2242,Z6298,Z2242,Z2242⟩,⟨(R u124 (R u116 Z3086 116) 124),(R Z7577 u64 64),(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨(R u78 Z797 78),Z4306,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u87 Z1594 87),Z5401,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2488,Z6570,Z2488,Z2488⟩,⟨Z3321,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3615,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1100 u30 30),Z4671,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1936,(R Z5691 u102 102),Z1936,Z1936⟩,⟨(R u117 Z2752 117),(R Z7024 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3827,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1265 121),(R (R Z4978 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),Z6010,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),(R Z7407 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4107 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1396,Z5147,Z1396,Z1396⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6362 u30 30),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7646 u30 30),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z885,Z4364,Z885,Z885⟩,⟨(R u65 Z1700 65),(R Z5446 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2504,(R Z6650 u64 64),Z2504,Z2504⟩,⟨Z3380,(R (R Z7814 u46 46) u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3677,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1121,Z4720,Z1121,Z1121⟩,⟨Z2010,Z5731,Z2010,Z2010⟩,⟨(R u117 Z2786 117),Z7087,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3874,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1315,(R (R Z5010 u15 15) u79 79),Z1315,Z1315⟩,⟨(R (R u42 Z2161 42) u46 46),Z6118,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 Z2951 57),(R (R Z7449 u30 30) u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4144 u102 102),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1471 u30 30),Z5319,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2377,Z6462,Z2377,Z2377⟩,⟨Z3206,(R (R Z7686 u47 47) u64 64),Z3206,Z3206⟩⟩,⟨⟨Z926,Z4420,Z926,Z926⟩,⟨Z1777,Z5493,Z1777,Z1777⟩,⟨(R u116 Z2598 116),(R (R Z6700 u46 46) u64 64),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1002 68),Z4536,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),Z5559,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 (R u116 Z2707 116) 124),(R Z6870 u46 46),(R u124 (R u116 Z2707 116) 124),(R u124 (R u116 Z2707 116) 124)⟩⟩,⟨⟨Z225,Z3730,Z225,Z225⟩,⟨(R u87 Z1176 87),(R (R Z4943 u15 15) u79 79),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2044,Z5824,Z2044,Z2044⟩,⟨(R (R Z2880 u52 52) u64 64),Z7221,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4058 u15 15) u79 79),Z493,Z493⟩,⟨Z1349,(R (R Z5042 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2228,Z6206,Z2228,Z2228⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7525 u30 30),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z696 78),Z4272,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1543 78),Z5372,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R Z2453 u79 79),(R Z6541 u30 30),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3292,(R (R Z7738 u30 30) u47 47),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3581,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),Z4636,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1887 53),(R Z5656 u102 102),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2737 117),(R Z6945 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u87 Z317 87),Z3778,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u87 Z1218 87),(R (R Z4962 u15 15) u79 79),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2077 u102 102),Z5859,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z2914 57),(R (R Z7287 u46 46) u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4091 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1381,(R Z5103 u102 102),Z1381,Z1381⟩,⟨(R u42 Z2253 42),(R Z6310 u30 30),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u124 Z3091 124),(R (R Z7596 u30 30) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u1 Z823 1),Z4316,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 Z1612 32),Z5408,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2492,(R Z6598 u64 64),Z2492,Z2492⟩,⟨Z3339,(R Z7783 u46 46),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3635,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1105,Z4678,Z1105,Z1105⟩,⟨(R Z1948 u46 46),(R Z5696 u102 102),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2756 53),(R Z7030 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3832,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1274 121),(R (R (R Z4995 u15 15) u79 79) u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2126 121),Z6030,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2935 121),Z7429,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4115 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1423,Z5165,Z1423,Z1423⟩,⟨Z2323,(R Z6386 u46 46),Z2323,Z2323⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7655,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z895,(R Z4375 u102 102),Z895,Z895⟩,⟨(R u42 Z1717 42),(R Z5453 u102 102),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6658 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3386,(R (R Z7827 u46 46) u47 47),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3686,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1125,(R (R Z4906 u15 15) u79 79),Z1125,Z1125⟩,⟨Z2014,Z5746,Z2014,Z2014⟩,⟨(R u53 Z2807 53),(R Z7128 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3878,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,(R (R Z5023 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2197,(R Z6130 u30 30),Z2197,Z2197⟩,⟨(R u57 Z2955 57),(R Z7457 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4156,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1476,Z5326,Z1476,Z1476⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6489 u64 64),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3211,(R (R Z7694 u30 30) u47 47),Z3211,Z3211⟩⟩,⟨⟨Z941,(R Z4483 u102 102),Z941,Z941⟩,⟨Z1789,Z5508,Z1789,Z1789⟩,⟨Z2611,Z6733,Z2611,Z2611⟩,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3471,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R Z4494 u102 102),Z958,Z958⟩,⟨Z1808,(R Z5528 u102 102),Z1808,Z1808⟩,⟨Z2639,(R Z6789 u46 46),Z2639,Z2639⟩⟩,⟨⟨(R u1 Z186 1),Z3696,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1158 87),(R (R Z4913 u15 15) u79 79),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2025,Z5796,Z2025,Z2025⟩,⟨(R u53 Z2820 53),(R Z7151 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3883,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,(R (R Z5029 u15 15) u79 79),Z1331,Z1331⟩,⟨(R Z2215 u47 47),(R Z6154 u46 46),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2977 121),(R (R Z7483 u46 46) u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4170,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1495,Z5338,Z1495,Z1495⟩,⟨Z2433,(R Z6494 u30 30),Z2433,Z2433⟩,⟨Z3244,(R Z7704 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u68 Z1012 68) 116),Z4596,(R u116 (R u68 Z1012 68) 116),(R u116 (R u68 Z1012 68) 116)⟩,⟨(R u68 Z1857 68),Z5566,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3738,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1181 87),(R (R Z4948 u15 15) u79 79),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2052,Z5837,Z2052,Z2052⟩,⟨(R u116 Z2891 116),(R Z7248 u30 30),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z523,(R (R Z4068 u15 15) u79 79),Z523,Z523⟩,⟨Z1367,(R (R Z5049 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2235,(R Z6254 u30 30),Z2235,Z2235⟩,⟨(R u121 Z3038 121),(R Z7538 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z701 78),Z4288,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1553,Z5391,Z1553,Z1553⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6550 u30 30),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R u124 Z3301 124),(R (R Z7755 u30 30) u46 46),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3591,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4650,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u117 Z1913 117),(R Z5681 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),Z6986,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3789,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R (R Z4970 u15 15) u79 79),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2082 u102 102),Z5974,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2921 57),(R Z7369 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4096 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1389,(R Z5131 u102 102),Z1389,Z1389⟩,⟨(R u124 Z2276 124),Z6330,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u116 Z3096 116) 124),(R Z7622 u64 64),(R u124 (R u116 Z3096 116) 124),(R u124 (R u116 Z3096 116) 124)⟩⟩,⟨⟨(R u65 Z851 65),Z4344,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5420,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2497,(R Z6614 u46 46),Z2497,Z2497⟩,⟨Z3355,(R (R Z7793 u46 46) u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,Z4694,Z1114,Z1114⟩,⟨Z1990,(R Z5704 u102 102),Z1990,Z1990⟩,⟨(R u53 Z2761 53),Z7042,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3840,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1282,(R (R (R Z5001 u15 15) u79 79) u102 102),Z1282,Z1282⟩,⟨(R u42 Z2145 42),Z6070,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2940 121),Z7439,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4120 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u124 Z1436 124),Z5173,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2334,Z6418,Z2334,Z2334⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7670 u47 47),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z911,Z4398,Z911,Z911⟩,⟨Z1735,Z5476,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6673 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3417,(R (R Z7837 u46 46) u47 47),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z4506 u102 102),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,Z5538,Z1816,Z1816⟩,⟨(R u116 Z2693 116),Z6833,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z206 65),Z3713,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1163 87),(R (R Z4917 u15 15) u79 79),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2029,Z5803,Z2029,Z2029⟩,⟨(R u117 Z2843 117),(R (R Z7169 u46 46) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z440,(R (R Z3898 u15 15) u79 79),Z440,Z440⟩,⟨Z1338,(R (R Z5034 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2220,Z6178,Z2220,Z2220⟩,⟨(R u57 Z3010 57),Z7504,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4186,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1499,(R Z5356 u102 102),Z1499,Z1499⟩,⟨Z2441,Z6514,Z2441,Z2441⟩,⟨Z3257,(R Z7722 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z4614,Z1023,Z1023⟩,⟨(R u116 (R u68 Z1863 68) 116),Z5573,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨(R u53 Z2727 53),Z6902,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R Z277 u102 102),Z3758,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R u32 Z1200 32),(R (R (R Z4954 u15 15) u79 79) u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2061,Z5842,Z2061,Z2061⟩,⟨Z2899,(R Z7271 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4076 u15 15) u79 79) u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1372,(R (R Z5056 u15 15) u79 79),Z1372,Z1372⟩,⟨Z2239,(R Z6278 u46 46),Z2239,Z2239⟩,⟨(R u124 (R u116 Z3083 116) 124),(R Z7560 u64 64),(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩,⟨⟨(R u32 Z777 32),Z4296,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1566,Z5397,Z1566,Z1566⟩,⟨Z2484,(R (R Z6565 u30 30) u64 64),Z2484,Z2484⟩,⟨(R Z3314 u96 96),(R (R Z7760 u30 30) u47 47),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3596,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1079,Z4668,Z1079,Z1079⟩,⟨Z1925,(R Z5687 u102 102),Z1925,Z1925⟩,⟨(R u117 Z2748 117),(R Z7015 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3808,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1248 57),(R (R Z4974 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5990 u30 30),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2928 57),(R (R Z7394 u46 46) u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4104 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1393,(R Z5137 u102 102),Z1393,Z1393⟩,⟨(R Z2290 u106 106),Z6354,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7639 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z865,Z4354,Z865,Z865⟩,⟨(R u65 Z1692 65),Z5427,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2501,Z6634,Z2501,Z2501⟩,⟨Z3373,(R Z7807 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3672,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,Z4706,Z1118,Z1118⟩,⟨Z2005,Z5727,Z2005,Z2005⟩,⟨(R u117 Z2781 117),(R Z7081 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z387,Z3866,Z387,Z387⟩,⟨(R Z1310 u30 30),(R (R Z5006 u15 15) u79 79),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z6098 u64 64),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u121 Z2944 121),(R Z7444 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4134,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1464,Z5186,Z1464,Z1464⟩,⟨Z2345,Z6450,Z2345,Z2345⟩,⟨Z3200,(R Z7681 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z916,Z4414,Z916,Z916⟩,⟨(R (R Z1763 u102 102) u106 106),Z5483,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2581 u52 52),(R Z6688 u64 64),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3424,(R (R Z7845 u46 46) u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),Z4520,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),Z5552,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 (R u116 Z2701 116) 124),(R Z6852 u46 46),(R u124 (R u116 Z2701 116) 124),(R u124 (R u116 Z2701 116) 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3725,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1169 87),(R (R Z4938 u15 15) u79 79),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2038,Z5819,Z2038,Z2038⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7201 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4050 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1342,(R (R Z5038 u15 15) u79 79),Z1342,Z1342⟩,⟨Z2224,(R Z6193 u30 30),Z2224,Z2224⟩,⟨(R u57 Z3014 57),Z7514,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4258,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u78 Z1534 78),(R Z5362 u102 102),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2450 u79 79),(R Z6534 u30 30),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3261,(R (R Z7731 u47 47) u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3570,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1043 53),Z4626,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1879 53),Z5583,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2732 53),Z6934,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3763,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1211 87),(R (R Z4959 u15 15) u79 79),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2066,Z5852,Z2066,Z2066⟩,⟨(R u116 Z2904 116),(R Z7280 u47 47),(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z546,(R (R Z4088 u15 15) u79 79),Z546,Z546⟩,⟨Z1377,Z5087,Z1377,Z1377⟩,⟨(R u42 Z2243 42),Z6302,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 (R u116 Z3087 116) 124),(R Z7578 u30 30),(R u124 (R u116 Z3087 116) 124),(R u124 (R u116 Z3087 116) 124)⟩⟩,⟨⟨(R u78 Z799 78),Z4310,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u87 Z1597 87),Z5402,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2489,Z6582,Z2489,Z2489⟩,⟨Z3323,(R (R (R Z7767 u30 30) u47 47) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3619,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R Z1101 u30 30),Z4672,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,(R Z5692 u102 102),Z1937,Z1937⟩,⟨Z2753,(R Z7026 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z353 4),Z3828,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1268 121),(R (R (R Z4991 u15 15) u79 79) u102 102),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2121 121),(R Z6014 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2932 121),(R Z7424 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4108 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1399 32),Z5157,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6370,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7648 u30 30) u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z887,Z4366,Z887,Z887⟩,⟨(R u65 Z1703 65),(R Z5447 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2505,Z6653,Z2505,Z2505⟩,⟨Z3382,(R Z7820 u47 47),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3682,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1122,Z4730,Z1122,Z1122⟩,⟨Z2011,Z5732,Z2011,Z2011⟩,⟨(R u117 Z2788 117),(R Z7094 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3875,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1317,(R (R Z5011 u15 15) u79 79),Z1317,Z1317⟩,⟨(R (R u42 Z2162 42) u46 46),Z6122,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z7450 u30 30) u47 47),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4146,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1472 u30 30),Z5320,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u78 Z2378 78),Z6470,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3207,(R Z7688 u30 30),Z3207,Z3207⟩⟩,⟨⟨Z932,(R Z4472 u102 102),Z932,Z932⟩,⟨Z1782,Z5498,Z1782,Z1782⟩,⟨(R u116 Z2599 116),(R (R Z6706 u47 47) u64 64),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1004 68),Z4540,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z5560,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u124 (R u116 Z2709 116) 124),(R Z6871 u47 47),(R u124 (R u116 Z2709 116) 124),(R u124 (R u116 Z2709 116) 124)⟩⟩,⟨⟨Z228,Z3732,Z228,Z228⟩,⟨(R u87 Z1177 87),(R (R Z4944 u15 15) u79 79),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2045,Z5826,Z2045,Z2045⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7228 u30 30),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4060 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1358,(R (R Z5043 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2230,Z6214,Z2230,Z2230⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R Z7527 u30 30) u46 46),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z697 78),Z4280,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1544,Z5382,Z1544,Z1544⟩,⟨Z2454,(R Z6542 u30 30),Z2454,Z2454⟩,⟨Z3293,(R (R Z7740 u30 30) u64 64),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3582,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),Z4642,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),(R Z5657 u102 102),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2738 117),(R Z6958 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u87 Z323 87),Z3780,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1221,(R (R Z4964 u15 15) u79 79),Z1221,Z1221⟩,⟨(R Z2078 u102 102),Z5862,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z2916 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4092 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1384,Z5107,Z1384,Z1384⟩,⟨(R u42 Z2255 42),Z6314,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u124 (R u116 Z3092 116) 124),Z7599,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R u1 Z828 1),(R Z4322 u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u32 Z1614 32),Z5411,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2493,(R Z6600 u64 64),Z2493,Z2493⟩,⟨Z3341,(R Z7786 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3639,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1107,Z4686,Z1107,Z1107⟩,⟨(R Z1949 u46 46),(R Z5697 u102 102),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2757 53),(R (R Z7031 u46 46) u47 47),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3833,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1276 121),(R (R (R Z4996 u15 15) u79 79) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2128 121),Z6042,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2936 121),(R Z7430 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4116 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u124 Z1424 124),Z5167,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2325,(R Z6398 u64 64),Z2325,Z2325⟩,⟨Z3158,(R Z7656 u46 46),Z3158,Z3158⟩⟩,⟨⟨Z897,(R Z4376 u102 102),Z897,Z897⟩,⟨(R u42 Z1720 42),Z5456,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6661 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3390,(R (R Z7829 u46 46) u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3689,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1126,(R (R Z4907 u15 15) u79 79),Z1126,Z1126⟩,⟨Z2018,Z5749,Z2018,Z2018⟩,⟨(R u53 Z2808 53),(R Z7131 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3879,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1325,(R (R Z5024 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2198,Z6134,Z2198,Z2198⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7460 u64 64),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4158,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1479,(R Z5328 u102 102),Z1479,Z1479⟩,⟨Z2428,(R Z6490 u64 64),Z2428,Z2428⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7696 u30 30) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z943 u23 23),(R Z4484 u102 102),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1790,(R Z5521 u102 102),Z1790,Z1790⟩,⟨Z2613,Z6742,Z2613,Z2613⟩,Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36620 ok36620)
