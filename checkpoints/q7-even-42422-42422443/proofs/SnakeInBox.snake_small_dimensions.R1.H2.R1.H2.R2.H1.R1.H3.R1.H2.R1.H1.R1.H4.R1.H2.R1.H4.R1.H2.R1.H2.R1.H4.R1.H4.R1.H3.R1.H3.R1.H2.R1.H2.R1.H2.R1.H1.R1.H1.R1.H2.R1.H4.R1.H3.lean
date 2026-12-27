import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s19006 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139646432870446) (lf 548869) (lf 548869)) (node (lf 1062946280492531852) (lf 1026938370838528086) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 745559) (lf 972881983049498644) (lf 745559) (lf 745559)) (lf 3227941)) (node (node (lf 1812045835) (lf 112155286782004) (lf 1812045835) (lf 1812045835)) (node (lf 1414197357163462698) (lf 1022405085873045518) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 66527500755045) (lf 7674737335355692335136) (lf 66527500755045) (lf 66527500755045)) (lf 3318163)) (node (node (lf 819738705199775878) (lf 8855464076158700388406) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 5302231115) (lf 140752723427366) (lf 5302231115) (lf 5302231115)) (lf 17114734831) (lf 131950455947310)) (node (node (lf 11208532131) (lf 8855401037858544992332) (lf 11208532131) (lf 11208532131)) (node (lf 5973254165) (lf 6493929531958414721038) (lf 5973254165) (lf 5973254165)) (lf 17114783975) (lf 1144026464464650316))) (node (node (node (lf 1204363) (lf 139646432919598) (lf 1204363) (lf 1204363)) (node (lf 16174686353) (lf 8855473103149164445786) (lf 16174686353) (lf 16174686353)) (node (lf 53332555800657) (lf 855771900197208086) (lf 53332555800657) (lf 53332555800657)) (lf 3309875)) (node (node (lf 1679501) (lf 119852807864372) (lf 1679501) (lf 1679501)) (node (lf 13356277955) (lf 1022408384810631188) (lf 13356277955) (lf 13356277955)) (node (lf 893027) (lf 104464745463846) (lf 893027) (lf 893027)) (lf 3375473)) (node (node (lf 12416393367) (lf 112158508154938) (lf 12416393367) (lf 12416393367)) (node (lf 100344827939107644646129676) (lf 124807724646468) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 141303419314385) (lf 131950321729588)) (node (node (lf 1368103) (lf 8855464088253328293964) (lf 1368103) (lf 1368103)) (node (lf 1108004270019068102) (lf 6789122473134578204686) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1007707) (lf 1026938371845161046))) (node (node (node (lf 1105927) (lf 139646433083438) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 1080987064193646688) (lf 1499191) (lf 1499191)) (node (lf 811075) (lf 1153030366324899862) (lf 811075) (lf 811075)) (lf 3375425)) (node (node (lf 5436088337) (lf 1026943867054456884) (lf 5436088337) (lf 5436088337)) (node (lf 56630151028807) (lf 1044959918186889238) (lf 56630151028807) (lf 56630151028807)) (node (lf 1958115) (lf 140750240546872) (lf 1958115) (lf 1958115)) (lf 3219847)) (node (node (lf 1319067) (lf 1035947767908483130) (lf 1319067) (lf 1319067)) (node (lf 62127843434513) (lf 1044959922079203408) (lf 62127843434513) (lf 62127843434513)) (lf 2007267) (lf 119855693643834)) (node (node (lf 7046766631) (lf 1008926169741606990) (lf 7046766631) (lf 7046766631)) (node (lf 123159866687640) (lf 855785093800067086) (lf 123159866687640) (lf 123159866687640)) (lf 141304358904033) (lf 123154363023456))) (node (node (node (lf 1253511) (lf 1144037459110920238) (lf 1253511) (lf 1253511)) (node (lf 9076626847213796245654) (lf 1144040757646032998) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003074085041039229124) (lf 1153035864151556122) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375437)) (node (node (lf 3422773267) (lf 918834384776822838) (lf 3422773267) (lf 3422773267)) (node (lf 5973286981) (lf 140752723378208) (lf 5973286981) (lf 5973286981)) (node (lf 16175177957) (lf 8560181070686570725444) (lf 16175177957) (lf 16175177957)) (lf 9060122670)) (node (node (lf 221199) (lf 131949717749818) (lf 221199) (lf 221199)) (node (lf 1080987069898653840) (lf 7231952416195958210572) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8389566517) (lf 112159246368844)) (node (node (lf 15637881001) (lf 131949717749838) (lf 15637881001) (lf 15637881001)) (node (lf 68725718605901) (lf 936826793993306126) (lf 68725718605901) (lf 68725718605901)) (lf 3178765) (lf 131950321827952)))) (node (node (node (node (lf 548875) (lf 1035927976698888238) (lf 548875) (lf 548875)) (node (lf 11142328842871013457958) (lf 1080981566635507798) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8523538511) (lf 1153035863748902932) (lf 8523538511) (lf 8523538511)) (lf 3227943)) (node (node (lf 10403029131) (lf 123151745237044) (lf 10403029131) (lf 10403029131)) (node (lf 11585104749883086422042) (lf 1022418280012775438) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66527500738601) (lf 972865486616985632) (lf 66527500738601) (lf 66527500738601)) (lf 3391845)) (node (node (lf 1253401) (lf 1080963974449463350) (lf 1253401) (lf 1253401)) (node (lf 13758980291) (lf 124806381666352) (lf 13758980291) (lf 13758980291)) (lf 62129856716849) (lf 139646903238702)) (node (node (lf 8338730055520019054755) (lf 8265123241897275113548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12544308438262711205908) (lf 7969669057857863204878) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 16577781943) (lf 123154228576334))) (node (node (node (lf 1597587) (lf 1008918473160097838) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 1080983765390327898) (lf 3959857203) (lf 3959857203)) (node (lf 12986944727638820388896) (lf 8560009908611962896406) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3408183)) (node (node (lf 79174434898054) (lf 8053702708) (lf 79174434898054) (lf 79174434898054)) (node (lf 14161600707) (lf 1022425976996937748) (lf 14161600707) (lf 14161600707)) (node (lf 909411) (lf 1153022671488221232) (lf 909411) (lf 909411)) (lf 3482023)) (node (node (lf 12416458905) (lf 126450682937402) (lf 12416458905) (lf 12416458905)) (node (lf 8707800064226900869260) (lf 1022431477776384068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9445818464107210014928) (lf 8926494772)) (node (node (lf 88859811120685952419553286) (lf 1035940072535146572) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1108004270018969750) (lf 7674566188674247294990) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1711436586065756268) (lf 117656670666838))) (node (node (node (lf 581639) (lf 117656066375726) (lf 581639) (lf 581639)) (node (lf 105015777091763) (lf 1035953266674679908) (lf 105015777091763) (lf 105015777091763)) (node (lf 1859779) (lf 1153049058022850582) (lf 1859779) (lf 1859779)) (lf 3522881)) (node (node (lf 11879456911) (lf 1144037459110920244) (lf 11879456911) (lf 11879456911)) (node (lf 98531217821732469624815622) (lf 1022431474957811738) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859787) (lf 1153030368606601272) (lf 1859787) (lf 1859787)) (lf 3441021)) (node (node (lf 1319061) (lf 1144034160575987770) (lf 1319061) (lf 1319061)) (node (lf 101553310987325458780586000) (lf 1044959922616074328) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023635) (lf 125353251864634)) (node (node (lf 3825606697) (lf 1144034160575987790) (lf 3825606697) (lf 3825606697)) (node (lf 1794139) (lf 1153022669206519822) (lf 1794139) (lf 1794139)) (lf 17248944352) (lf 125353252028516))) (node (node (node (lf 1253509) (lf 131949717749806) (lf 1253509) (lf 1253509)) (node (lf 66524279136309) (lf 139646433460344) (lf 66524279136309) (lf 66524279136309)) (node (lf 9003074083391570215076) (lf 1153011675298037792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244369)) (node (node (lf 12013723795) (lf 9371864823832450269238) (lf 12013723795) (lf 12013723795)) (node (lf 7047159881) (lf 1022431475628900388) (lf 7047159881) (lf 7047159881)) (node (lf 1941709) (lf 1153049061109858372) (lf 1941709) (lf 1941709)) (lf 112155286683653)) (node (node (lf 270353) (lf 139646433460282) (lf 270353) (lf 270353)) (node (lf 712787) (lf 1153029266142167052) (lf 712787) (lf 712787)) (lf 2007268) (lf 981896878013235276)) (node (node (lf 3959775267) (lf 139646433460302) (lf 3959775267) (lf 3959775267)) (node (lf 8389369933) (lf 1153049057485979662) (lf 8389369933) (lf 8389369933)) (lf 3293453) (lf 139646903238776)))) (node (node (node (node (lf 1138821) (lf 117653516009518) (lf 1138821) (lf 1138821)) (node (lf 11142328842320922066958) (lf 1144031961553010774) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12913288357932333449294) (lf 5903651740395191353366) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3162411)) (node (node (lf 11476885643) (lf 139646432919604) (lf 11476885643) (lf 11476885643)) (node (lf 2080959) (lf 1022435872199081998) (lf 2080959) (lf 2080959)) (node (lf 132506789404901) (lf 1153018272636338212) (lf 132506789404901) (lf 132506789404901)) (lf 3539301)) (node (node (lf 2214797333) (lf 1144014369366966326) (lf 2214797333) (lf 2214797333)) (node (lf 1679437) (lf 124807321944120) (lf 1679437) (lf 1679437)) (lf 13577312605488510795824) (lf 112159112134708)) (node (node (lf 10773348921001831055364) (lf 981896877006602316) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5973401623) (lf 5903651735997144842254) (lf 5973401623) (lf 5973401623)) (lf 66527500640313) (lf 131950455947342))) (node (node (node (lf 106501) (lf 1144026463994478638) (lf 106501) (lf 106501)) (node (lf 12282388643) (lf 1144034160576233562) (lf 12282388643) (lf 12282388643)) (node (lf 141302345375905) (lf 1153018271696814102) (lf 141302345375905) (lf 141302345375905)) (lf 3277113)) (node (node (lf 1140973581) (lf 1080981565829988404) (lf 1140973581) (lf 1140973581)) (node (lf 6778593349) (lf 1044959918052671508) (lf 6778593349) (lf 6778593349)) (node (lf 811051) (lf 1153030368069730352) (lf 811051) (lf 811051)) (lf 3539315)) (node (node (lf 6107127827) (lf 139646433083450) (lf 6107127827) (lf 6107127827)) (node (lf 44535523139655) (lf 140752723673156) (lf 44535523139655) (lf 44535523139655)) (lf 974965) (lf 100064618807350)) (node (node (lf 819747502366670982) (lf 1144026463994871884) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8120901719) (lf 1153009475066789902) (lf 8120901719) (lf 8120901719)) (lf 2089087) (lf 119855693889626))) (node (node (node (lf 1630343) (lf 1035947767908483118) (lf 1630343) (lf 1630343)) (node (lf 101717107859607) (lf 9372026978707803340900) (lf 101717107859607) (lf 101717107859607)) (node (lf 57731139018789) (lf 7969714100451206758426) (lf 57731139018789) (lf 57731139018789)) (lf 3260741)) (node (node (lf 14026940557) (lf 1144046255204073524) (lf 14026940557) (lf 14026940557)) (node (lf 1035945575462789254) (lf 1022413883174158368) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9224444023323630321834) (lf 972885284402954308) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359103)) (node (node (lf 2214813719) (lf 123153624596538) (lf 2214813719) (lf 2214813719)) (node (lf 123709085556937) (lf 17181728860) (lf 123709085556937) (lf 123709085556937)) (lf 1728691) (lf 9060679738)) (node (node (lf 11879653543) (lf 1144037459110920270) (lf 11879653543) (lf 11879653543)) (node (lf 104576584816600607743361050) (lf 104463134851086) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3547567) (lf 1144039658738401380))) (node (node (node (lf 1384593) (lf 100059450884148) (lf 1384593) (lf 1384593)) (node (lf 8120639513) (lf 1022401787203895308) (lf 8120639513) (lf 8120639513)) (node (lf 128108608413863) (lf 7231952427191074488352) (lf 128108608413863) (lf 128108608413863)) (lf 3473749)) (node (node (lf 10182836929063844724740) (lf 8265105215404137693238) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 15638012103) (lf 140752723410980) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 972891874896052304) (lf 7584211023) (lf 7584211023)) (lf 117656670355502)) (node (node (lf 15100813457) (lf 1035940071326990412) (lf 15100813457) (lf 15100813457)) (node (lf 14430134419) (lf 140746884349964) (lf 14430134419) (lf 14430134419)) (lf 8121147479) (lf 1026932874287022156)) (node (node (lf 1450155) (lf 981902374833176662) (lf 1450155) (lf 1450155)) (node (lf 6510272591) (lf 1153009475469443092) (lf 6510272591) (lf 6510272591)) (lf 3227925) (lf 3892740142)))) (node (node (node (node (lf 1138823) (lf 126450682773550) (lf 1138823) (lf 1138823)) (node (lf 7583703081) (lf 1008926171620704346) (lf 7583703081) (lf 7583703081)) (node (lf 6510321697) (lf 693636812161368086) (lf 6510321697) (lf 6510321697)) (lf 3244337)) (node (node (lf 9887797105876965343236) (lf 1008918473160097844) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 21475295264) (lf 140754333843470) (lf 21475295264) (lf 21475295264)) (node (lf 8855486620552901755048) (lf 7674728330355460833316) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359083)) (node (node (lf 5972959257) (lf 1008918473160097850) (lf 5972959257) (lf 5972959257)) (node (lf 44535388872717) (lf 124806918537272) (lf 44535388872717) (lf 44535388872717)) (lf 132507191877809) (lf 123154228576308)) (node (node (lf 125905424130211) (lf 1008918474770874444) (lf 125905424130211) (lf 125905424130211)) (node (lf 119311441649815) (lf 7969687072256372719630) (lf 119311441649815) (lf 119311441649815)) (lf 113643491687329514818043960) (lf 139647037456462))) (node (node (node (lf 1155205) (lf 126450682937390) (lf 1155205) (lf 1155205)) (node (lf 31339638464533) (lf 1026943868396666976) (lf 31339638464533) (lf 31339638464533)) (node (lf 140752589553824) (lf 882809990636142614) (lf 140752589553824) (lf 140752589553824)) (lf 3473723)) (node (node (lf 2214731789) (lf 1080983764853276724) (lf 2214731789) (lf 2214731789)) (node (lf 918844288368394372) (lf 1022424877619511318) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958125) (lf 1153049059767681072) (lf 1958125) (lf 1958125)) (lf 3424633)) (node (node (lf 14698111115) (lf 117655797940282) (lf 14698111115) (lf 14698111115)) (node (lf 1712209) (lf 1044959921408114758) (lf 1712209) (lf 1712209)) (lf 811059) (lf 8926117946)) (node (node (lf 1384489) (lf 1080981565829988430) (lf 1384489) (lf 1384489)) (node (lf 123709622509769) (lf 7674593210272011567118) (lf 123709622509769) (lf 123709622509769)) (lf 9445881521099734106302) (lf 1035951068658057312))) (node (node (node (lf 598041) (lf 1144034160575987758) (lf 598041) (lf 598041)) (node (lf 135802505322647) (lf 1080990362728530022) (lf 135802505322647) (lf 135802505322647)) (node (lf 134705812644037) (lf 855785094605373466) (lf 134705812644037) (lf 134705812644037)) (lf 3227975)) (node (node (lf 1204243) (lf 1008906378532044854) (lf 1204243) (lf 1204243)) (node (lf 5436416071) (lf 1022431475360464928) (lf 5436416071) (lf 5436416071)) (node (lf 7584194637) (lf 118760007237720) (lf 7584194637) (lf 7584194637)) (lf 3473791)) (node (node (lf 270359) (lf 1080990361923141690) (lf 270359) (lf 270359)) (node (lf 132506252353681) (lf 7231790286609372577804) (lf 132506252353681) (lf 132506252353681)) (lf 991349) (lf 139646903238714)) (node (node (lf 12416524453) (lf 1144039658134208590) (lf 12416524453) (lf 12416524453)) (node (lf 1126020317460381850) (lf 882783598464761870) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3227913) (lf 126452897906790))) (node (node (node (lf 1646761) (lf 1008906378532012084) (lf 1646761) (lf 1646761)) (node (lf 101717040758936) (lf 1022431474018287628) (lf 101717040758936) (lf 101717040758936)) (node (lf 8781695141208057757862) (lf 936853186835775520) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473755)) (node (node (lf 5838659603) (lf 8265123229802647207990) (lf 5838659603) (lf 5838659603)) (node (lf 14564335817) (lf 1022431475763118118) (lf 14564335817) (lf 14564335817)) (node (lf 8523735119) (lf 140753058463836) (lf 8523735119) (lf 8523735119)) (lf 125353251864622)) (node (node (lf 2886000675) (lf 1144026463994495052) (lf 2886000675) (lf 2886000675)) (node (lf 5973368853) (lf 5903624714399380570126) (lf 5973368853) (lf 5973368853)) (lf 8523800631) (lf 112159112495180)) (node (node (lf 11879620749) (lf 8855446079352376918102) (lf 11879620749) (lf 11879620749)) (node (lf 794703) (lf 7231952420594004721684) (lf 794703) (lf 794703)) (lf 3211543) (lf 126450682724398))))) (node (node (node (node (node (lf 155655) (lf 100059450884142) (lf 155655) (lf 155655)) (node (lf 26941189349415) (lf 8855473100950141190230) (lf 26941189349415) (lf 26941189349415)) (node (lf 8523571279) (lf 104463537504276) (lf 8523571279) (lf 8523571279)) (lf 3260709)) (node (node (lf 2885787659) (lf 5234966580) (lf 2885787659) (lf 2885787659)) (node (lf 1414197357163462682) (lf 1022407284896333838) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 66528037642343) (lf 7969930276531855818784) (lf 66528037642343) (lf 66528037642343)) (lf 3490145)) (node (node (lf 963853893275631750) (lf 9371972910223507357750) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 6107537483) (lf 1022424879364341808) (lf 6107537483) (lf 6107537483)) (lf 17114718439) (lf 8926461998)) (node (node (lf 12013838499) (lf 963882478497087564) (lf 12013838499) (lf 12013838499)) (node (lf 7852499013) (lf 6789077437138304417806) (lf 7852499013) (lf 7852499013)) (lf 17114783959) (lf 1144026464598868044))) (node (node (node (lf 1335435) (lf 112155421147182) (lf 1335435) (lf 1335435)) (node (lf 131953274978448) (lf 1035947769116541018) (lf 131953274978448) (lf 131953274978448)) (node (lf 53332555800609) (lf 7231844335302459260950) (lf 53332555800609) (lf 53332555800609)) (lf 3375413)) (node (node (lf 5301985295) (lf 123151745400884) (lf 5301985295) (lf 5301985295)) (node (lf 13624713411) (lf 1022413882368851988) (lf 13624713411) (lf 13624713411)) (node (lf 1007725) (lf 140748629180454) (lf 1007725) (lf 1007725)) (lf 3408241)) (node (node (lf 14563877015) (lf 1144026463994478650) (lf 14563877015) (lf 14563877015)) (node (lf 114912724033677) (lf 16845881436) (lf 114912724033677) (lf 114912724033677)) (lf 141303419314353) (lf 131950455947316)) (node (node (lf 56628540203047) (lf 1026932873280389196) (lf 56628540203047) (lf 56628540203047)) (node (lf 972895731106496662) (lf 855771899660337166) (lf 972895731106496662) (lf 972895731106496662)) (lf 1007675) (lf 1035945571099918422))) (node (node (node (lf 122887) (lf 1008923970718318638) (lf 122887) (lf 122887)) (node (lf 31339772698647) (lf 123153624793184) (lf 31339772698647) (lf 31339772698647)) (node (lf 811043) (lf 1153035863883120662) (lf 811043) (lf 811043)) (lf 3408193)) (node (node (lf 5436219409) (lf 1080987063388209204) (lf 5436219409) (lf 5436219409)) (node (lf 56630687948871) (lf 1022405086678351898) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056431) (lf 7674728341350577111096) (lf 2056431) (lf 2056431)) (lf 3375485)) (node (node (lf 1269909) (lf 1080983764853276730) (lf 1269909) (lf 1269909)) (node (lf 62127843418185) (lf 140752723771472) (lf 62127843418185) (lf 62127843418185)) (lf 2007251) (lf 119855827861562)) (node (node (lf 3288670245) (lf 1080983764853276750) (lf 3288670245) (lf 3288670245)) (node (lf 119311374549144) (lf 7231952417295469838350) (lf 119311374549144) (lf 119311374549144)) (lf 17249059056) (lf 1144037459715145824))) (node (node (node (lf 1384583) (lf 125352647884846) (lf 1384583) (lf 1384583)) (node (lf 9076653868811560468630) (lf 131949717815408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003074085041039229092) (lf 140747823874074) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457357)) (node (node (lf 10134659219) (lf 7896125297933001785398) (lf 10134659219) (lf 10134659219)) (node (lf 7047028805) (lf 1022408385884373028) (lf 7047028805) (lf 7047028805)) (node (lf 16175177933) (lf 1153035866970128452) (lf 16175177933) (lf 16175177933)) (lf 8925954094)) (node (node (lf 188431) (lf 1144046255204073530) (lf 188431) (lf 188431)) (node (lf 1080987069898621072) (lf 8560117989505461846028) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 958565) (lf 963882476215304197)) (node (node (lf 3154468899) (lf 1144046255204073550) (lf 3154468899) (lf 3154468899)) (node (lf 6510321741) (lf 1153035863346249742) (lf 6510321741) (lf 6510321741)) (lf 3195149) (lf 131950456045680)))) (node (node (node (node (lf 286739) (lf 100063880069166) (lf 286739) (lf 286739)) (node (lf 91277957880799342247591950) (lf 9372026971011221946454) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 712783) (lf 1153040261795479572) (lf 712783) (lf 712783)) (lf 3260711)) (node (node (lf 10403045515) (lf 126450682773556) (lf 10403045515) (lf 10403045515)) (node (lf 1564854) (lf 1022424877082640398) (lf 1564854) (lf 1564854)) (node (lf 66528037642313) (lf 1153040262600785952) (lf 66528037642313) (lf 66528037642313)) (lf 3424613)) (node (node (lf 1677910037) (lf 9372026953419035902006) (lf 1677910037) (lf 1677910037)) (node (lf 14698520779) (lf 1044959919931719728) (lf 14698520779) (lf 14698520779)) (lf 62129454063665) (lf 139647037456430)) (node (node (lf 1351717) (lf 8412697194487219961932) (lf 1351717) (lf 1351717)) (node (lf 12544308438262308438036) (lf 675618015605342222) (lf 12544308438262308438036) (lf 12544308438262308438036)) (lf 16577650871) (lf 123154362794062))) (node (node (node (lf 1597603) (lf 1035940071326973998) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 1080983765658763354) (lf 3959873587) (lf 3959873587)) (node (lf 141302345441489) (lf 1153009475603660822) (lf 141302345441489) (lf 141302345441489)) (lf 3424567)) (node (node (lf 9664848006) (lf 8322138164) (lf 9664848006) (lf 9664848006)) (node (lf 1613893) (lf 1022431474555158548) (lf 1613893) (lf 1613893)) (node (lf 909387) (lf 104465416552496) (lf 909387) (lf 909387)) (lf 3359091)) (node (node (lf 14563942553) (lf 131948912164922) (lf 14563942553) (lf 14563942553)) (node (lf 1062963875027697804) (lf 1022435875822960708) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 9445818464107210014896) (lf 139646903238708)) (node (node (lf 100616656707747) (lf 1080976068808933452) (lf 100616656707747) (lf 100616656707747)) (node (lf 1108003719927611542) (lf 7969714093854136991758) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711436586065756252) (lf 117656804884566))) (node (node (node (lf 1171591) (lf 1144031961552699438) (lf 1171591) (lf 1171591)) (node (lf 105015777091751) (lf 1035953266943115364) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859747) (lf 6789122479731647971354) (lf 1859747) (lf 1859747)) (lf 3547567)) (node (node (lf 14026940559) (lf 1144039658134208564) (lf 14026940559) (lf 14026940559)) (node (lf 963880284776317062) (lf 124804905271322) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1859755) (lf 1153040264211398712) (lf 1859755) (lf 1859755)) (lf 3473789)) (node (node (lf 1319053) (lf 1035951066443415610) (lf 1319053) (lf 1319053)) (node (lf 101553901283135817486237712) (lf 140752723837016) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2056419) (lf 131950321729594)) (node (node (lf 7046832169) (lf 1080987063388209230) (lf 7046832169) (lf 7046832169)) (node (lf 6241869907) (lf 882809990099271694) (lf 6241869907) (lf 6241869907)) (lf 3162371) (lf 125352379449351))) (node (node (node (lf 1384581) (lf 8322482222) (lf 1384581) (lf 1384581)) (node (lf 8120639543) (lf 124807724097604) (lf 8120639543) (lf 8120639543)) (node (lf 57731273252903) (lf 1153012774809681952) (lf 57731273252903) (lf 57731273252903)) (lf 3342673)) (node (node (lf 14161207443) (lf 1080963973643878454) (lf 14161207443) (lf 14161207443)) (node (lf 13490512069) (lf 1022435873675477028) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 936857580318883910) (lf 1957999) (lf 1957999)) (lf 112159112134702)) (node (node (lf 794657) (lf 981896874993238092) (lf 794657) (lf 794657)) (node (lf 745555) (lf 7674737324360576057356) (lf 745555) (lf 745555)) (lf 2023543) (lf 1008918475643289676)) (node (node (lf 10994520702000933650442) (lf 8265123247394833252438) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6510305367) (lf 5682272796012252938260) (lf 6510305367) (lf 6510305367)) (lf 3326221) (lf 139646903238780)))) (node (node (node (node (lf 1204357) (lf 119852807700526) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 8486511200076538052698) (lf 1450033) (lf 1450033)) (node (lf 1843297) (lf 855768601662275606) (lf 1843297) (lf 1843297)) (lf 3408175)) (node (node (lf 13624369291) (lf 112155421147188) (lf 13624369291) (lf 13624369291)) (node (lf 17047216310) (lf 124804099964942) (lf 17047216310) (lf 17047216310)) (node (lf 132506789404841) (lf 8560118002699601379364) (lf 132506789404841) (lf 132506789404841)) (lf 3359079)) (node (node (lf 3825410069) (lf 112155421147194) (lf 3825410069) (lf 3825410069)) (node (lf 44535388921925) (lf 1022424879901212728) (lf 44535388921925) (lf 44535388921925)) (lf 13577312604388730732592) (lf 8926117940)) (node (node (lf 88255274414891845003001860) (lf 981896877275037772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48934106488855) (lf 6789095451536813932558) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466164312) (lf 9060679758))) (node (node (node (lf 172037) (lf 117653516173358) (lf 172037) (lf 172037)) (node (lf 12282388627) (lf 1144034160576266330) (lf 12282388627) (lf 12282388627)) (node (lf 140752589619408) (lf 855785094336938006) (lf 140752589619408) (lf 140752589619408)) (lf 3359035)) (node (node (lf 2214731791) (lf 117655797940276) (lf 2214731791) (lf 2214731791)) (node (lf 6778626117) (lf 140752723279892) (lf 6778626117) (lf 6778626117)) (node (lf 1007659) (lf 1153035865627951152) (lf 1007659) (lf 1007659)) (lf 3252619)) (node (node (lf 6107127819) (lf 1008923970718318650) (lf 6107127819) (lf 6107127819)) (node (lf 5436465223) (lf 1022431477910601798) (lf 5436465223) (lf 5436465223)) (lf 958515) (lf 100064618840118)) (node (node (lf 1035920284480454790) (lf 981902372551442510) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8120967257) (lf 7674584203072756809742) (lf 8120967257) (lf 8120967257)) (lf 1720444884832141422) (lf 119855828140122))) (node (node (node (lf 204817) (lf 1080983764853276718) (lf 204817) (lf 204817)) (node (lf 105015642841239) (lf 125352648048740) (lf 105015642841239) (lf 105015642841239)) (node (lf 107598678076773038304280644) (lf 720660608948895770) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293509)) (node (node (lf 11879587985) (lf 8322482228) (lf 11879587985) (lf 11879587985)) (node (lf 1035945575395639430) (lf 1022418281220735008) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 107764890959940) (lf 1941613) (lf 1941613)) (lf 3383707)) (node (node (lf 2214813711) (lf 1144037459110920250) (lf 2214813711) (lf 2214813711)) (node (lf 132506252353741) (lf 140753059471464) (lf 132506252353741) (lf 132506252353741)) (lf 9224480056518695862450) (lf 8926494778)) (node (node (lf 12416524455) (lf 1035953265466703950) (lf 12416524455) (lf 12416524455)) (node (lf 137453652033738) (lf 140750240202766) (lf 137453652033738) (lf 137453652033738)) (lf 3383707) (lf 1080990363466727526))) (node (node (node (lf 1646737) (lf 100060793061428) (lf 1646737) (lf 1646737)) (node (lf 94300641405253634983526424) (lf 1022413881831981068) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135805189808295) (lf 8560118000500578123808) (lf 135805189808295) (lf 135805189808295)) (lf 3490133)) (node (node (lf 83572884127876) (lf 8855401025763917086774) (lf 83572884127876) (lf 83572884127876)) (node (lf 14027399365) (lf 124807321796646) (lf 14027399365) (lf 14027399365)) (node (lf 7584210991) (lf 1153040265822011472) (lf 7584210991) (lf 7584210991)) (lf 119852807602181)) (node (node (lf 123156108083344) (lf 1080976068271784012) (lf 123156108083344) (lf 123156108083344)) (node (lf 14698569923) (lf 1153049057351761932) (lf 14698569923) (lf 14698569923)) (lf 8121147447) (lf 1035940073541779532)) (node (node (lf 1400997) (lf 9371927891819419615318) (lf 1400997) (lf 1400997)) (node (lf 8523620439) (lf 7674638249566820237332) (lf 8523620439) (lf 8523620439)) (lf 3277077) (lf 119852807651374)))) (node (node (node (node (lf 1204359) (lf 131948912001070) (lf 1204359) (lf 1204359)) (node (lf 7583703057) (lf 9371954915616207143002) (lf 7583703057) (lf 7583703057)) (node (lf 6510288977) (lf 1153006177068728342) (lf 6510288977) (lf 6510288977)) (lf 3309873)) (node (node (lf 1207006482650996740) (lf 1035940071326974004) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 21475229728) (lf 1022399588717477908) (lf 21475229728) (lf 21475229728)) (node (lf 1049465172316979368) (lf 1153040262869221412) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457387)) (node (node (lf 5973155865) (lf 1035940071326974010) (lf 5973155865) (lf 5973155865)) (node (lf 51132727140365) (lf 1044959920468590648) (lf 51132727140365) (lf 51132727140365)) (lf 141303419347177) (lf 123154362794036)) (node (node (lf 15369281699) (lf 1008918475039309900) (lf 15369281699) (lf 15369281699)) (node (lf 135804250415255) (lf 693632414114856974) (lf 135804250415255) (lf 135804250415255)) (lf 13872496542763149099064) (lf 981902375571374166))) (node (node (node (lf 1220741) (lf 131948912164910) (lf 1220741) (lf 1220741)) (node (lf 11363716797751741530148) (lf 8855473106447699329120) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1153045214162190496) (lf 936853186164686870) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3506491)) (node (node (lf 3288473613) (lf 119854821228596) (lf 3288473613) (lf 3288473613)) (node (lf 1026930679425286276) (lf 1022425977131155478) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941731) (lf 936853188446388280) (lf 1941731) (lf 1941731)) (lf 3449251)) (node (node (lf 119857170497674) (lf 117656066375738) (lf 119857170497674) (lf 119857170497674)) (node (lf 53331750412365) (lf 140752723689542) (lf 53331750412365) (lf 53331750412365)) (lf 679987) (lf 9060335674)) (node (node (lf 2751782949) (lf 117655797940302) (lf 2751782949) (lf 2751782949)) (node (lf 123709622509721) (lf 1153012773601722382) (lf 123709622509721) (lf 123709622509721)) (lf 1153061709118619838) (lf 123154228772960))) (node (node (node (lf 598057) (lf 1080987063388209198) (lf 598057) (lf 598057)) (node (lf 135801968320663) (lf 9372026979807314968678) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705812644005) (lf 1153022670011826202) (lf 134705812644005) (lf 134705812644005)) (lf 3260743)) (node (node (lf 1543675923) (lf 1080963973643714614) (lf 1543675923) (lf 1543675923)) (node (lf 5973286983) (lf 1022435873407041568) (lf 5973286983) (lf 5973286983)) (node (lf 8389501029) (lf 127556100358236) (lf 8389501029) (lf 8389501029)) (lf 3539327)) (node (node (lf 270351) (lf 126452159529018) (lf 270351) (lf 270351)) (node (lf 1080987069898653896) (lf 1153009474932572172) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 8121131061) (lf 139646432919559)) (node (node (lf 15637749925) (lf 126452159529038) (lf 15637749925) (lf 15637749925)) (node (lf 6510321755) (lf 1153029266276384782) (lf 6510321755) (lf 6510321755)) (lf 3260681) (lf 1144040758115811430))) (node (node (node (lf 7379454317793767374980) (lf 1080963973643681844) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 101717040758936) (lf 1044959917515800588) (lf 101717040758936) (lf 101717040758936)) (node (lf 9076870067985174806694) (lf 104464342810656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490139)) (node (node (lf 84023517546404981246148614) (lf 8855419040162426601526) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 15638077641) (lf 1022435873809694758) (lf 15638077641) (lf 15638077641)) (lf 8523735087) (lf 126452763508782)) (node (node (lf 3422871587) (lf 8265105227498765598796) (lf 3422871587) (lf 3422871587)) (node (lf 6241804309) (lf 1153002877996924942) (lf 6241804309) (lf 6241804309)) (lf 7986798679) (lf 112159246712908)) (node (node (lf 1450125) (lf 1008923972597448790) (lf 1450125) (lf 1450125)) (node (lf 1040481) (lf 8560117993903508357140) (lf 1040481) (lf 1040481)) (lf 3326231) (lf 131948911951918))))) (node (node (node (node (node (lf 286727) (lf 963870381587218478) (lf 286727) (lf 286727)) (node (lf 26941189316623) (lf 1035945570093285462) (lf 26941189316623) (lf 26941189316623)) (node (lf 745551) (lf 7674728321559367811092) (lf 745551) (lf 745551)) (lf 3309861)) (node (node (lf 2885804043) (lf 117653516009524) (lf 2885804043) (lf 2885804043)) (node (lf 1414197357163397146) (lf 1022408384407977998) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 66528037642341) (lf 936836689597956128) (lf 66528037642341) (lf 66528037642341)) (lf 3514795)) (node (node (lf 963870386017198214) (lf 1035927977907241014) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 6107553867) (lf 1022431476434206768) (lf 6107553867) (lf 6107553867)) (lf 1974385) (lf 8926494766)) (node (node (lf 11476983971) (lf 963882478765523020) (lf 11476983971) (lf 11476983971)) (node (lf 6241689621) (lf 855766402102116366) (lf 6241689621) (lf 6241689621)) (lf 17114783927) (lf 117656804573262))) (node (node (node (lf 1597579) (lf 963882476215304238) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 1035947769384976474) (lf 1466419) (lf 1466419)) (node (lf 53332555735073) (lf 7969714098252183502870) (lf 53332555735073) (lf 53332555735073)) (lf 3391797)) (node (node (lf 81605370723237347941498886) (lf 126450682937396) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 14161584323) (lf 1022418280415428628) (lf 14161584323) (lf 14161584323)) (node (lf 893003) (lf 855785096081768496) (lf 893003) (lf 893003)) (lf 3441009)) (node (node (lf 10805780629) (lf 119852807864378) (lf 10805780629) (lf 10805780629)) (node (lf 1062963875027697860) (lf 17181728958) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132506789224625) (lf 8926462004)) (node (node (lf 88858040197222780681601030) (lf 9371972922318135263308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1108004270019068054) (lf 7231844330904412749838) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2089211) (lf 1080981567239487574))) (node (node (node (lf 188423) (lf 1080981565829988398) (lf 188423) (lf 188423)) (node (lf 11437512781245968695334) (lf 1144037459111116896) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1876195) (lf 1153040261929697302) (lf 1876195) (lf 1876195)) (lf 3440961)) (node (node (lf 9731956877) (lf 123153356161076) (lf 9731956877) (lf 9731956877)) (node (lf 98530627489893313900199942) (lf 1022413882771505178) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958091) (lf 8560172056890246201400) (lf 1958091) (lf 1958091)) (lf 3391869)) (node (node (lf 1269901) (lf 119854821228602) (lf 1269901) (lf 1269901)) (node (lf 62128917192781) (lf 118753900331096) (lf 62128917192781) (lf 62128917192781)) (lf 2007219) (lf 123154228576314)) (node (node (lf 3825541157) (lf 119854821228622) (lf 3825541157) (lf 3825541157)) (node (lf 1008925627905540248) (lf 828740402936217614) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 17249059040) (lf 1035953267681312868))) (node (node (node (lf 1646727) (lf 126452159529006) (lf 1646727) (lf 1646727)) (node (lf 1515577) (lf 1144046255204139120) (lf 1515577) (lf 1515577)) (node (lf 8707908163813707907236) (lf 1153049058291286042) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490125)) (node (node (lf 10403094675) (lf 8855355989767643299894) (lf 10403094675) (lf 10403094675)) (node (lf 5973352521) (lf 1022424878559035428) (lf 5973352521) (lf 5973352521)) (node (lf 1974509) (lf 1153040265016705092) (lf 1974509) (lf 1974509)) (lf 3892690951)) (node (node (lf 1318945) (lf 8322482234) (lf 1318945) (lf 1318945)) (node (lf 8855446076609772716176) (lf 1153022669072302092) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 7852564533) (lf 963882476215304199)) (node (node (lf 3959808043) (lf 8322482254) (lf 3959808043) (lf 3959808043)) (node (lf 8389402717) (lf 1153040261392826382) (lf 8389402717) (lf 8389402717)) (lf 3244301) (lf 1144046255673950320)))) (node (node (node (node (lf 548899) (lf 112155286781998) (lf 548899) (lf 548899)) (node (lf 11142328842871013457934) (lf 117656066654294) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1040471) (lf 140747421220884) (lf 1040471) (lf 1040471)) (lf 3309863)) (node (node (lf 11476787339) (lf 131948912001076) (lf 11476787339) (lf 11476787339)) (node (lf 17047216310) (lf 1022425976594284558) (lf 17047216310) (lf 17047216310)) (node (lf 108807456308923179341512744) (lf 140748226527264) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457381)) (node (node (lf 2214797335) (lf 100063880609846) (lf 2214797335) (lf 2214797335)) (node (lf 14698504387) (lf 140752723509296) (lf 14698504387) (lf 14698504387)) (lf 13577312605488510992464) (lf 100064484048948)) (node (node (lf 55528894308389) (lf 8486484170782192386124) (lf 55528894308389) (lf 55528894308389)) (node (lf 1761367) (lf 8559964868217642598414) (lf 1761367) (lf 1761367)) (lf 66528440295481) (lf 126452897726542))) (node (node (node (lf 7158066364012550996100) (lf 1080976068271767598) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959840803) (lf 9372026973210245202010) (lf 3959840803) (lf 3959840803)) (node (lf 123709622460577) (lf 7674584207470803320854) (lf 123709622460577) (lf 123709622460577)) (lf 3473719)) (node (node (lf 9597698182) (lf 139646433083444) (lf 9597698182) (lf 9597698182)) (node (lf 4899512387) (lf 1022435872601735188) (lf 4899512387) (lf 4899512387)) (node (lf 909355) (lf 140750240481328) (lf 909355) (lf 909355)) (lf 3391859)) (node (node (lf 14564139161) (lf 8053702714) (lf 14564139161) (lf 14564139161)) (node (lf 1062962225558880396) (lf 124807723843652) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8892402629997261095088) (lf 918834388602028086)) (node (node (lf 127005875314855) (lf 9372026965513663807564) (lf 127005875314855) (lf 127005875314855)) (node (lf 1777753) (lf 720654011879129102) (lf 1777753) (lf 1777753)) (lf 14020088513050675347548) (lf 1008926172358901850))) (node (node (node (lf 1237127) (lf 1008926169741606958) (lf 1237127) (lf 1237127)) (node (lf 105015777091735) (lf 9371981942711529554020) (lf 105015777091735) (lf 105015777091735)) (node (lf 1876069) (lf 855771900465643546) (lf 1876069) (lf 1876069)) (lf 3195205)) (node (node (lf 10805715085) (lf 1144040757645852724) (lf 10805715085) (lf 10805715085)) (node (lf 1035937878814244998) (lf 1022407286104293408) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056395) (lf 140749837140024) (lf 2056395) (lf 2056395)) (lf 3506557)) (node (node (lf 1220749) (lf 1080987063388209210) (lf 1220749) (lf 1220749)) (node (lf 101553901350691461298454544) (lf 127558583386204) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1859795) (lf 131950455947322)) (node (node (lf 7046897705) (lf 123153356161102) (lf 7046897705) (lf 7046897705)) (node (lf 6241869851) (lf 891817189354029070) (lf 6241869851) (lf 6241869851)) (lf 3416479) (lf 125353386279012))) (node (node (node (lf 1646725) (lf 139646433427502) (lf 1646725) (lf 1646725)) (node (lf 8120639541) (lf 1022395190134030348) (lf 8120639541) (lf 8120639541)) (node (lf 108203214782563847118798918) (lf 1153018272367902752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375445)) (node (node (lf 12013756563) (lf 100063611830326) (lf 12013756563) (lf 12013756563)) (node (lf 14027399367) (lf 124805576359972) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 1153035867104346182) (lf 7584211047) (lf 7584211047)) (lf 112159246352430)) (node (node (lf 6509830161) (lf 1008918473160114252) (lf 6509830161) (lf 6509830161)) (node (lf 14698602707) (lf 1153035863212032012) (lf 14698602707) (lf 14698602707)) (lf 8523817079) (lf 1008918475777507404)) (node (node (lf 1400995) (lf 8855419057754612645974) (lf 1400995) (lf 1400995)) (node (lf 6510305359) (lf 5903633724897170210836) (lf 6510305359) (lf 6510305359)) (lf 3162383) (lf 139646433460231)))) (node (node (node (node (lf 1335429) (lf 123151745237038) (lf 1335429) (lf 1335429)) (node (lf 3288719377) (lf 8855446081551400173658) (lf 3288719377) (lf 3288719377)) (node (lf 6510321753) (lf 7231817313704694988822) (lf 6510321753) (lf 6510321753)) (lf 3457327)) (node (node (lf 7453250302387237781643) (lf 963882476215304244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825606689) (lf 1044959917650018318) (lf 3825606689) (lf 3825606689)) (node (lf 1080992019110461640) (lf 1153022670682914852) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3457383)) (node (node (lf 5972893717) (lf 963882476215304250) (lf 5972893717) (lf 5972893717)) (node (lf 44535388921869) (lf 1022431476971077688) (lf 44535388921869) (lf 44535388921869)) (lf 141303419363537) (lf 117656670355508)) (node (node (lf 10773348927599102173188) (lf 9371927886321861476428) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5839052823) (lf 855768601125404686) (lf 5839052823) (lf 5839052823)) (lf 13872496543863466164280) (lf 8926494798))) (node (node (node (lf 303109) (lf 119852807864366) (lf 303109) (lf 303109)) (node (lf 31339638579221) (lf 8486529217773582450784) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709555343520) (lf 828744800982728726) (lf 123709555343520) (lf 123709555343520)) (lf 3391803)) (node (node (lf 3288473615) (lf 117656066375732) (lf 3288473615) (lf 3288473615)) (node (lf 97926681079912863791333380) (lf 1022405086409916438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 614443) (lf 1153040263674527792) (lf 614443) (lf 614443)) (lf 3375481)) (node (node (lf 6107389979) (lf 1035945568885194810) (lf 6107389979) (lf 6107389979)) (node (lf 5436465167) (lf 1022435875957178438) (lf 5436465167) (lf 5436465167)) (lf 974947) (lf 112159112134714)) (node (node (lf 8486322021408760414342) (lf 1008923970718318670) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8120901705) (lf 1153011674090078222) (lf 8120901705) (lf 8120901705)) (lf 141304358887615) (lf 1026943869269082208))) (node (node (node (lf 335889) (lf 119854821228590) (lf 335889) (lf 335889)) (node (lf 100617327796375) (lf 1144039658134372452) (lf 100617327796375) (lf 100617327796375)) (node (lf 107598678076773038304280612) (lf 1153009475872096282) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342661)) (node (node (lf 14027071633) (lf 139646433427508) (lf 14027071633) (lf 14027071633)) (node (lf 1646665) (lf 1022424878290599968) (lf 1646665) (lf 1646665)) (node (lf 7584194661) (lf 936857586895552582) (lf 7584194661) (lf 7584194661)) (lf 3408255)) (node (node (lf 270363) (lf 125352647884858) (lf 270363) (lf 270363)) (node (lf 123709085556881) (lf 6493893502061884063756) (lf 123709085556881) (lf 123709085556881)) (lf 8389599349) (lf 9060712506)) (node (node (lf 15637749927) (lf 1080989262411497550) (lf 15637749927) (lf 15637749927)) (node (lf 137453652033690) (lf 7305793436785970806798) (lf 137453652033690) (lf 137453652033690)) (lf 3178761) (lf 126452763656294))) (node (node (node (lf 1384601) (lf 963870381587218484) (lf 1384601) (lf 1384601)) (node (lf 12416630952) (lf 1022418279878557708) (lf 12416630952) (lf 12416630952)) (node (lf 9076870068535266394310) (lf 1153022670414479392) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211609)) (node (node (lf 1237015) (lf 963870383869182006) (lf 1237015) (lf 1237015)) (node (lf 14564270277) (lf 1022424878693253158) (lf 14564270277) (lf 14564270277)) (node (lf 8523735143) (lf 140751447752784) (lf 8523735143) (lf 8523735143)) (lf 119852807602183)) (node (node (lf 2617548835) (lf 112158239735884) (lf 2617548835) (lf 2617548835)) (node (lf 14698569875) (lf 5534689832924518449166) (lf 14698569875) (lf 14698569875)) (lf 8523800679) (lf 1080976069681348684)) (node (node (lf 1400973) (lf 8412724221582542372950) (lf 1400973) (lf 1400973)) (node (lf 794711) (lf 1153018271562596372) (lf 794711) (lf 794711)) (lf 3293461) (lf 123151745187886)))) (node (node (node (node (lf 1335431) (lf 8053538862) (lf 1335431) (lf 1335431)) (node (lf 11216124826914795094032) (lf 8486529214475047567450) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510288929) (lf 6493974572352735019030) (lf 6510288929) (lf 6510288929)) (lf 3162419)) (node (node (lf 13758472331) (lf 1080976068271767604) (lf 13758472331) (lf 13758472331)) (node (lf 175925618933792) (lf 1022405086275698708) (lf 175925618933792) (lf 175925618933792)) (node (lf 1080992019110232232) (lf 1153018272770555942) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3539307)) (node (node (lf 10268893333) (lf 1080976068271767610) (lf 10268893333) (lf 10268893333)) (node (lf 51132458639373) (lf 140749837197368) (lf 51132458639373) (lf 51132458639373)) (lf 141303419347153) (lf 125353251864628)) (node (node (lf 15369314469) (lf 9371954907919625748556) (lf 15369314469) (lf 15369314469)) (node (lf 118211661586583) (lf 1153006176531857422) (lf 118211661586583) (lf 118211661586583)) (lf 1024123) (lf 1008923973335646294))) (node (node (node (lf 1351813) (lf 8053702702) (lf 1351813) (lf 1351813)) (node (lf 11363716797751741530132) (lf 1035951067919859808) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 827491) (lf 104463671722006) (lf 827491) (lf 827491)) (lf 3522875)) (node (node (lf 5435957261) (lf 119855089664052) (lf 5435957261) (lf 5435957261)) (node (lf 1026932878448541828) (lf 1022435872735952918) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941707) (lf 972881985465417784) (lf 1941707) (lf 1941707)) (lf 3539321)) (node (node (lf 10805797013) (lf 1144031961552699450) (lf 10805797013) (lf 10805797013)) (node (lf 62127843434573) (lf 1022435876628267088) (lf 62127843434573) (lf 62127843434573)) (lf 111830139851395718072385586) (lf 117656670355514)) (node (node (lf 3288670247) (lf 117656066375758) (lf 3288670247) (lf 3288670247)) (node (lf 123159866687688) (lf 7674638246268285353998) (lf 123159866687688) (lf 123159866687688)) (lf 1153061709118554302) (lf 123154362990688))) (node (node (node (lf 79791760605869320014184452) (lf 123153356161070) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 9076653869361651925158) (lf 126452159676518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 128108474179749) (lf 104463940157466) (lf 128108474179749) (lf 128108474179749)) (lf 3293511)) (node (node (lf 1812111379) (lf 100063611666486) (lf 1812111379) (lf 1812111379)) (node (lf 7047028807) (lf 124805307924512) (lf 7047028807) (lf 7047028807)) (node (lf 7315693645) (lf 17181425756) (lf 7315693645) (lf 7315693645)) (lf 9060073477)) (node (node (lf 1812127759) (lf 1144040757645852730) (lf 1812127759) (lf 1812127759)) (node (lf 1008921229187940496) (lf 1153018271025725452) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8389566565) (lf 139647037456442)) (node (node (lf 12416589993) (lf 1144040757645852750) (lf 12416589993) (lf 12416589993)) (node (lf 6241869901) (lf 891790797719519246) (lf 6241869901) (lf 6241869901)) (lf 3293449) (lf 131950321795184))) (node (node (node (lf 1138699) (lf 100063880069172) (lf 1138699) (lf 1138699)) (node (lf 12416516248) (lf 1022398488803180558) (lf 12416516248) (lf 12416516248)) (node (lf 1908841) (lf 140750240350240) (lf 1908841) (lf 1908841)) (lf 3539291)) (node (node (lf 118209782161559) (lf 981884782647132214) (lf 118209782161559) (lf 118209782161559)) (node (lf 15638143177) (lf 124805710577702) (lf 15638143177) (lf 15638143177)) (lf 7449731119) (lf 126452897726510)) (node (node (lf 3422904355) (lf 8412679180088710447180) (lf 3422904355) (lf 3422904355)) (node (lf 6241853509) (lf 5682272792713718054926) (lf 6241853509) (lf 6241853509)) (lf 7986798647) (lf 112159112527948)) (node (node (lf 1351821) (lf 9371954913417183887446) (lf 1351821) (lf 1351821)) (node (lf 6107619407) (lf 1153022669609173012) (lf 6107619407) (lf 6107619407)) (lf 3457315) (lf 8053489710))))) (node (node (node (node (node (lf 155659) (lf 981884780365135918) (lf 155659) (lf 155659)) (node (lf 61026184060967) (lf 1080981566367072342) (lf 61026184060967) (lf 61026184060967)) (node (lf 1040475) (lf 1153029266679037972) (lf 1040475) (lf 1040475)) (lf 3162407)) (node (node (lf 9597722763) (lf 119852807700532) (lf 9597722763) (lf 9597722763)) (node (lf 11585104749883086422042) (lf 1022413881966198798) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66527500738633) (lf 1153035864554209312) (lf 66527500738633) (lf 66527500738633)) (lf 3375461)) (node (node (lf 963870385950048390) (lf 9371981917422762115126) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 6107521091) (lf 1022435874480783408) (lf 6107521091) (lf 6107521091)) (lf 62129856913457) (lf 9060712494)) (node (node (lf 12013854883) (lf 9371909871923351961676) (lf 12013854883) (lf 12013854883)) (node (lf 12544308438262711205956) (lf 7231799294908138962958) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 16577781975) (lf 119855827861582))) (node (node (node (lf 1335443) (lf 981896874993221678) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 9371981937213971415130) (lf 3691421747) (lf 3691421747)) (node (lf 53332287299617) (lf 720658409925640214) (lf 53332287299617) (lf 53332287299617)) (lf 3424565)) (node (node (lf 79174434898054) (lf 131948912164916) (lf 79174434898054) (lf 79174434898054)) (node (lf 13624729795) (lf 1022424877485293588) (lf 13624729795) (lf 13624729795)) (node (lf 892971) (lf 7674674293757002055728) (lf 892971) (lf 892971)) (lf 3457393)) (node (node (lf 14563877013) (lf 123151745400890) (lf 14563877013) (lf 14563877013)) (node (lf 936861435992506508) (lf 1022425980218163268) (lf 936861435992506508) (lf 936861435992506508)) (lf 141303419117745) (lf 8053489671)) (node (node (lf 88859811120682653817520134) (lf 8855473095452583051340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076770979996205891734) (lf 7305631307199385174030) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056411) (lf 1080981567373705302))) (node (node (node (lf 319495) (lf 117655797940270) (lf 319495) (lf 319495)) (node (lf 11437512781245968695318) (lf 1144037459111149664) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1892579) (lf 140747555438614) (lf 1892579) (lf 1892579)) (lf 3473729)) (node (node (lf 10805715087) (lf 123153624596532) (lf 10805715087) (lf 10805715087)) (node (lf 98531217785703672605851654) (lf 1022424877887946778) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958059) (lf 1153029269094957112) (lf 1958059) (lf 1958059)) (lf 3416479)) (node (node (lf 10805747853) (lf 119855089664058) (lf 10805747853) (lf 10805747853)) (node (lf 62128917192721) (lf 124809066020952) (lf 62128917192721) (lf 62128917192721)) (lf 2023651) (lf 123154362794042)) (node (node (lf 7046766629) (lf 119855089664078) (lf 7046766629) (lf 7046766629)) (node (lf 123159866572952) (lf 8560117990604973473806) (lf 123159866572952) (lf 123159866572952)) (lf 141304291786976) (lf 1080989263955099748))) (node (node (node (lf 1187973) (lf 131949449314350) (lf 1187973) (lf 1187973)) (node (lf 3825655861) (lf 1144046255204171888) (lf 3825655861) (lf 3825655861)) (node (lf 9003056068993060733092) (lf 6789140497428692369440) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211601)) (node (node (lf 10403111059) (lf 918834387595395126) (lf 10403111059) (lf 10403111059)) (node (lf 7047094345) (lf 1022425978070679588) (lf 7047094345) (lf 7047094345)) (node (lf 1941733) (lf 140750642446404) (lf 1941733) (lf 1941733)) (lf 9060171822)) (node (node (lf 270361) (lf 139646433427514) (lf 270361) (lf 270361)) (node (lf 1728595) (lf 104463000633356) (lf 1728595) (lf 1728595)) (lf 958517) (lf 963882479503720524)) (node (node (lf 3154468875) (lf 139646433427534) (lf 3154468875) (lf 3154468875)) (node (lf 68725987057741) (lf 140747018567694) (lf 68725987057741) (lf 68725987057741)) (lf 3260685) (lf 8926494840)))) (node (node (node (node (lf 77978150488493595035746308) (lf 5234966574) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328842871013425166) (lf 1144031961552978006) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1040463) (lf 1153049057888632852) (lf 1040463) (lf 1040463)) (lf 3326247)) (node (node (lf 13624270987) (lf 8321974324) (lf 13624270987) (lf 13624270987)) (node (lf 17047216310) (lf 1022431474152505358) (lf 17047216310) (lf 17047216310)) (node (lf 108807751456828358694338600) (lf 1153049058693939232) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506533)) (node (node (lf 3825410071) (lf 1144014369366933558) (lf 3825410071) (lf 3825410071)) (node (lf 14698504331) (lf 104465953480760) (lf 14698504331) (lf 14698504331)) (lf 13577312605488510992432) (lf 8925954100)) (node (node (lf 10773132748219717271556) (lf 8855419052257054507084) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5973401671) (lf 1153003977508569102) (lf 5973401671) (lf 5973401671)) (lf 66528440164409) (lf 131950321729614))) (node (node (node (lf 1089541) (lf 112158508154926) (lf 1089541) (lf 1089541)) (node (lf 92484965266054652776169490) (lf 119855089909850) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 141302345441441) (lf 1153012774138593302) (lf 141302345441441) (lf 141302345441441)) (lf 3522871)) (node (node (lf 1187857) (lf 1008923970718318644) (lf 1187857) (lf 1187857)) (node (lf 5167947843) (lf 124804502618132) (lf 5167947843) (lf 5167947843)) (node (lf 811083) (lf 1153029268558086192) (lf 811083) (lf 811083)) (lf 3424627)) (node (node (lf 1269787) (lf 8322138170) (lf 1269787) (lf 1269787)) (node (lf 1062963875027648652) (lf 1044959921273897028) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 9445818464107209818288) (lf 100064484589622)) (node (node (lf 127005875298467) (lf 1144026463994839116) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510288983) (lf 8560009904213916385294) (lf 6510288983) (lf 6510288983)) (lf 1711436585663037532) (lf 1080983766262743130))) (node (node (node (lf 1368199) (lf 1026940568519524398) (lf 1368199) (lf 1368199)) (node (lf 135802505339063) (lf 1080989263216902244) (lf 135802505339063) (lf 135802505339063)) (node (lf 59930430971941) (lf 7231844337501482516506) (lf 59930430971941) (lf 59930430971941)) (lf 3227973)) (node (node (lf 11879456909) (lf 131949717749812) (lf 11879456909) (lf 11879456909)) (node (lf 8486466154191170060422) (lf 1022408385615937568) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 1153049060304551992) (lf 1663147) (lf 1663147)) (lf 3539325)) (node (node (lf 87971266199692) (lf 123153356161082) (lf 87971266199692) (lf 87971266199692)) (node (lf 101553901350691461164236816) (lf 17180680284) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1859763) (lf 8926462010)) (node (node (lf 11342766245) (lf 123153624596558) (lf 11342766245) (lf 11342766245)) (node (lf 6107521051) (lf 936853185627815950) (lf 6107521051) (lf 6107521051)) (lf 3514795) (lf 1144039658604183652))) (node (node (node (lf 1253521) (lf 139646433460270) (lf 1253521) (lf 1253521)) (node (lf 8120639529) (lf 1022399588180606988) (lf 8120639529) (lf 8120639529)) (node (lf 108203214782563847118798886) (lf 855785095008026656) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597)) (node (node (lf 7748434236364146507923) (lf 100063880265782) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14564270279) (lf 1044959919126413348) (lf 14564270279) (lf 14564270279)) (node (lf 8523751535) (lf 1153040265150922822) (lf 8523751535) (lf 8523751535)) (lf 8926117934)) (node (node (lf 15100813465) (lf 1026932871938031692) (lf 15100813465) (lf 15100813465)) (node (lf 14430134467) (lf 1153040261258608652) (lf 14430134467) (lf 14430134467)) (lf 8121147495) (lf 1026932874152804428)) (node (node (lf 1400971) (lf 981902374564741206) (lf 1400971) (lf 1400971)) (node (lf 794715) (lf 5903651739295679725588) (lf 794715) (lf 794715)) (lf 3178773) (lf 139647037456508)))) (node (node (node (node (lf 1597573) (lf 125351036928046) (lf 1597573) (lf 1597573)) (node (lf 7583703087) (lf 1008926171352268890) (lf 7583703087) (lf 7583703087)) (node (lf 6510321745) (lf 7969687076654419230742) (lf 6510321745) (lf 6510321745)) (lf 3522863)) (node (node (lf 1206973497100812292) (lf 981896874993221684) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 21475295280) (lf 140752723230734) (lf 21475295280) (lf 21475295280)) (node (lf 1080992019110461608) (lf 104464611246116) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309929)) (node (node (lf 3825475609) (lf 981896874993221690) (lf 3825475609) (lf 3825475609)) (node (lf 51132727140421) (lf 1022435875017654328) (lf 51132727140421) (lf 51132727140421)) (lf 141303419363505) (lf 119855693643828)) (node (node (lf 11342749859) (lf 8486511192379956658252) (lf 11342749859) (lf 11342749859)) (node (lf 119311441748119) (lf 7231817309306648477710) (lf 119311441748119) (lf 119311441748119)) (lf 13872496543863466033208) (lf 9060712526))) (node (node (node (lf 565253) (lf 123151745400878) (lf 565253) (lf 565253)) (node (lf 29140480991253) (lf 8855464099248444571744) (lf 29140480991253) (lf 29140480991253)) (node (lf 140752589619360) (lf 1153022669743390742) (lf 140752589619360) (lf 140752589619360)) (lf 3440955)) (node (node (lf 5435957263) (lf 1008926169741606964) (lf 5435957263) (lf 5435957263)) (node (lf 125907840311491) (lf 1022418280549646358) (lf 125907840311491) (lf 125907840311491)) (node (lf 109412288176133264657432618) (lf 140749300269104) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3408249)) (node (node (lf 14698111123) (lf 1080981565829988410) (lf 14698111123) (lf 14698111123)) (node (lf 5302181903) (lf 124807858061382) (lf 5302181903) (lf 5302181903)) (lf 974899) (lf 112159246352442)) (node (node (lf 1035927981061849222) (lf 1026938369496236110) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103972048137830297584074776) (lf 7305658328797149446158) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1153061709118619886) (lf 1026943869403299936))) (node (node (node (lf 598033) (lf 119855089664046) (lf 598033) (lf 598033)) (node (lf 105015642742935) (lf 1144039658134405220) (lf 105015642742935) (lf 105015642742935)) (node (lf 107598678076771388835266596) (lf 1153018271965249562) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162439)) (node (node (lf 14027202705) (lf 139646433460276) (lf 14027202705) (lf 14027202705)) (node (lf 4899528773) (lf 1022425977802244128) (lf 4899528773) (lf 4899528773)) (node (lf 8389533805) (lf 114361960726608) (lf 8389533805) (lf 8389533805)) (lf 3441023)) (node (node (lf 2214780943) (lf 1144039658134208570) (lf 2214780943) (lf 2214780943)) (node (lf 132506252353737) (lf 7674485122781442850828) (lf 132506252353737) (lf 132506252353737)) (lf 8121131109) (lf 139646432919557)) (node (node (lf 11879653541) (lf 125352379449422) (lf 11879653541) (lf 11879653541)) (node (lf 137453651968154) (lf 7674728318260832927758) (lf 137453651968154) (lf 137453651968154)) (lf 3211529) (lf 126452897874022))) (node (node (node (lf 1646745) (lf 981884780365135924) (lf 1646745) (lf 1646745)) (node (lf 12416630936) (lf 1022424876948422668) (lf 12416630936) (lf 12416630936)) (node (lf 9076870068535266394278) (lf 882809991307231264) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359067)) (node (node (lf 5838675991) (lf 963870384137617462) (lf 5838675991) (lf 5838675991)) (node (lf 15638012101) (lf 1022425978204897318) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 140751984623704) (lf 7449927727) (lf 7449927727)) (lf 123154362794030)) (node (node (lf 3422855203) (lf 112158508171340) (lf 3422855203) (lf 3422855203)) (node (lf 6241853523) (lf 5682263785514463297550) (lf 6241853523) (lf 6241853523)) (lf 8523800663) (lf 1080976069815566412)) (node (node (lf 1450149) (lf 8486511197877514797142) (lf 1450149) (lf 1450149)) (node (lf 8523620431) (lf 855785094202720276) (lf 8523620431) (lf 8523620431)) (lf 3162391) (lf 125351036878894)))) (node (node (node (node (lf 1597575) (lf 8321974318) (lf 1597575) (lf 1597575)) (node (lf 16174686377) (lf 1026940570130219098) (lf 16174686377) (lf 16174686377)) (node (lf 6510223393) (lf 6789122477532624715798) (lf 6510223393) (lf 6510223393)) (lf 3277107)) (node (node (lf 1187981) (lf 1144026463994478644) (lf 1187981) (lf 1187981)) (node (lf 4765294659) (lf 1022407285298987028) (lf 4765294659) (lf 4765294659)) (node (lf 909421) (lf 1153022670817132582) (lf 909421) (lf 909421)) (lf 3285391)) (node (node (lf 10805780631) (lf 112158239719482) (lf 10805780631) (lf 10805780631)) (node (lf 100344827939109294114947140) (lf 140752723574840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057660081) (lf 126452763508788)) (node (node (lf 1026913085091496068) (lf 8486529206778466173004) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 135804116066455) (lf 6493974567954688507918) (lf 135804116066455) (lf 135804116066455)) (lf 1040507) (lf 1026938369496236039))) (node (node (node (lf 1613957) (lf 8322138158) (lf 1613957) (lf 1613957)) (node (lf 11363716796102272647188) (lf 1080987063925211232) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 843875) (lf 140750240268310) (lf 843875) (lf 843875)) (lf 3350935)) (node (node (lf 3288604689) (lf 1144034160575987764) (lf 3288604689) (lf 3288604689)) (node (lf 1630279) (lf 124804636835862) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 104465953423416) (lf 1941675) (lf 1941675)) (lf 3187075)) (node (node (lf 10805797005) (lf 1008926169741606970) (lf 10805797005) (lf 10805797005)) (node (lf 62128917192783) (lf 124808529150032) (lf 62128917192783) (lf 62128917192783)) (lf 2023669) (lf 117656804573242)) (node (node (lf 3825541159) (lf 1144031961552699470) (lf 3825541159) (lf 3825541159)) (node (lf 1008925627905540248) (lf 1153018271159943182) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1148555360443678910) (lf 123154228805728))) (node (node (node (lf 1187975) (lf 123153624596526) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 1144040757646000230) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134705543946405) (lf 140750240301082) (lf 134705543946405) (lf 134705543946405)) (lf 3342663)) (node (node (lf 3422724115) (lf 100063880101942) (lf 3422724115) (lf 3422724115)) (node (lf 5436416069) (lf 1044959918857977888) (lf 5436416069) (lf 5436416069)) (node (lf 8389501005) (lf 7674737355146901635140) (lf 8389501005) (lf 8389501005)) (lf 8925904942)) (node (node (lf 221207) (lf 131949449314362) (lf 221207) (lf 221207)) (node (lf 1080978823225868432) (lf 855785093665849356) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 1024117) (lf 112159112151116)) (node (node (lf 15637815465) (lf 131949449314382) (lf 15637815465) (lf 15637815465)) (node (lf 8389369947) (lf 1153030365788028942) (lf 8389369947) (lf 8389369947)) (lf 3326217) (lf 131950456012912))) (node (node (node (lf 1006739467) (lf 1144014369366392884) (lf 1006739467) (lf 1006739467)) (node (lf 32439015923739) (lf 1022399588314824718) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129454243941) (lf 1153029267484344352) (lf 62129454243941) (lf 62129454243941)) (lf 3277151)) (node (node (lf 118209782145171) (lf 8486529194683838267446) (lf 118209782145171) (lf 118209782145171)) (node (lf 1663051) (lf 1044959919260631078) (lf 1663051) (lf 1663051)) (lf 16175194343) (lf 131950321729582)) (node (node (lf 87650737709102135901454371) (lf 8486466156383682871372) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6241853461) (lf 5903633721598635327502) (lf 6241853461) (lf 6241853461)) (lf 7986667575) (lf 112159246745676)) (node (node (lf 1941645) (lf 8486529212276024311894) (lf 1941645) (lf 1941645)) (node (lf 8523571287) (lf 882809990501924884) (lf 8523571287) (lf 8523571287)) (lf 3195173) (lf 8321925166))))))
set_option maxRecDepth 524288 in
private def p19006 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10c05241a7808e069a0d2c0470349065601a81948353011c0d442c780920b1a164c04905910b1602482c488df10fc23746858d8e1a22308c6d30c21196e36986928ca31a7c328460b8d3e182a301c69f0c05179e34f85e68cb31a7c32d464f8d66193a304c6b30c1117c635985f08c971acc32c462f8c9618ba339c6850ce5199634286648d031aa434d417f8d5205fa337c6a90d4d19ae35d86b88c4f1aec313465f8d7619ba32ac6bb0d1518fe31f86548c9b18fc33546218c7e197a2efc6810bbd187e34086968c371a0430d460d8d021832302c6810c091876360864c8bfb1afc2fe41eb8d7e07aa007c6bf001d181e35f86068a7b1ac429e46118d5614f225bc69d096d08be30f822e8bfb187411745df8c4208ba0f5c61103d505fe2fe817e80bb177c02e45dd8bba01722ebc5d700b917562ea805c8503168c14042838b460a0a143c5a3050d16b62ce85ac9a07167468143d18b420f4222ac43d08a9115e21e84569b4b01446d24da38096368a69bc04d1a6d35660258d5898e7111c6394d9989c63662341c5a50d0535562d28d548d8b16943624d49888a3522696c03b1a5934ae0288d2a878301341e04d258b4e3492238c1d508e106ce02781b2836b013c0da41b7809e06da167c051059d0b4e02882d2859b014416642cb80a20b2a168c05105a116ee2d285ba8b7316942dc45bd8b4a16f22dbc5a50b6d16fe2d285be892f169424b43d78b4e0f5a1eac5a707a90f4e2d383d287b3169c1ec418988960622056c04b015911ee223847a820701340814107809a041a082c04d020902ae02580aa8153012c05440f3807603ca080c04d0201118e222846288cf11142334479888e11e223bc44708ed11d62238474833f00f40cf42b9807e0ae215ec03f05790aee01f82ba88cb11142324469888a11a26d3c04b1b4d35762d38d5c8d33013c34c45cb82d631b2007c5cb001d029e053808d011e13426d6c86b042e298a6d5c2cf08920aa42a94da986de0dc40164da78196368a6d2c2a70599368e04780a8937b103c20689bc9b4301441d14c4f974a308c0ae8c4e98a7314c613815d1759367e21f84f70afa367a6cec1e51b39367e0d1846e9b3b13ec319c59d0c6508fe2ae84db087a167434386230d86115c11f83850b59366e2ae84db0b5316742d44d99807200fc1a9832e9b2f079469c45ab8b3a16aa683c1e51a0d34c60d08213041118ce2d48d310c6536560b582989b271b3c32482969b2308a411d462d8c5a363e11382670489363630a86389b170b946c24aff83762bfa6c2cd8500b9333e02e8d8501351efe0b587be992b00e401e852b098e0802639c4ff08ed31c66678c9508a2331a633c03d007e319c639845118e136261b086408d1b1aa434645d98d66176402e4d779aee01726bcc05d1af2063a6bfc68b0d761b222fbc6bf0bed04a60948d7e8d5b1b1c356853c9b0f017404b8d858bc6175a4c4c3e91311264e4c983db07ba266a4c9ca1907c6264a6b7c35900f518ae35d862a8d5f1aec357853c8c4b1b1c31245ed8d7e17b24f8cd851ade27c26c2c3ff0812271a2f1c6c10bc5360e148825c9b0304ac6bfc0d300f535f606a807a936f0ffc20189b69af701740c88d798bfe175a6bbc5d90d6619a26bac22100f5180635986009ae71f3c3e8807a9ae304b403d4d6f880626f26afc5a707ae0f542628d5e9adb35741ec84d106ea0dcc0f78d6b83da00b26b4c0d502e601dc1b14d67828231ea31ec63d0c9619f26b2c5a50b02140c2dc4d6381a605ca368c64b0c7918b631686958d521a52319c6d10c6616ce2cf85b30a6e0a026b0c3610d85357e2a485be9a73168c69c453b8b4604d467f8283096a14ea6aec4c90a9a0f626adc2c308d9356606480a89aaf077413e45db8bb6017234dc69b096d355628085b69aa716742af85a88d8b160c2db45cd8b9a1b126a8c33d0a2119de36986768d0714042de45cf8b9e1a0a1e0c0e7020d0ef61de807707810ea6459840b11510e8e1d485490745353e2cf85790b6535362cf857509ea16ca6a5c4df0b5f157c2d74d4983aa073c2314699888e112c0d945d38ba61a6425b4d47896e1b0c36986988cf7173c33d4d458892112c01646638d52198a6a1c50f1a831b1436386a29a7f167c2d94d3d8142080230bcd310da117462e886169a7710144544d3984560a0269bc1230201130e26284c307a534d620788a89a6719dc698c6d30d85185635486149a5f02b4055802100de040a696c0e301e506c602781b08bb71a7c2ed425f8466154c075825e9a570a841664d29807a073c0c0819e9a4f013c0e881b09a4b0db41ea447188e20bc468f4d2385d60bb41924d1f809e347a690c30b09a1347e0da802b059d3476647850b190d17fe36085fe9a33073c68c4d1b825205ca68cc04f030206d232bc6bf0cad14ee29d83d09a2f0bec03d4d159a2216b4689c6c30ba618cc3558281096214f2688c4a1094e14f414086af0d7618da687c06f077d0d8636986328513167c1158579051234242d9435b86b601cc1b04d0d84ce0a62230c44508c119262e886489a1704d41444d098daa18d636386349a0f08a41404d0582d609b414c427785ee127213ac27700ea09d2681c55509be16a2680c55b04da165a67fc5a1026a0a1267ec6d30da133ee1ec837306ea00b224bc5850b7d125624a8079092d) (ReplayFast.packedGroup 6 0x61e0238bbb08e209540c386b11c062f22358c2951a4e2efa238c1d103a62efc14a8bc885532f940238bbb00922f7c54c8a970d622f6c1548d1908e22ed42338be908a21e7c1d887ca85530aa412b825b04a2097c08142a980ee01d41678d1f0552096c70d4d2d823a34b26dac47b1b6a11d25adc55716b5147e0638d108a33147c28c84d09c5f0c2c1eb4c8f8566323a716c4e306a614a2715c11f020538a62d68db10b25389e2368593057e0eb41d0469789e210fc24186969c4b1b2c337850c9c470db41d04e219a7e12b41404e1f8c4e19ac357823d1c3b0de42cb4dfb8cd61a926c8c26d1b2109fe258827f0d5937ae28086c49b1337ec69f4d6984da08a435686b70b29323e229831f0ccb19943474c6b844e1842634c3a50c5603d412346a39b120a5a342c6850d4520ce2428455106616525adc48508a520ce34286b68c4303540b945fb84a634da2f6c0eb01d2154a197c1231c390c9e19784bd064d172e273846284f304840e9825104f10d9625f84cf06550d1e31085fa841f140c2df41918bba186c10e416d83221272052c3f902da085c052883282db17b40528505082605b4188834506ca083c6438cb3083a33cc30083be841f104c1a3820e86cb01cc03c822318da32cc20e82f919690d1e06b8364841f104c6368cb3083a0d946878cb482db17b4052850502da05ac2098c6d019e083c643841b1916088c03c819180ea0efa0b6c5ed0a0a104c0c8816d068e31b41078c86832317b405285050b9606440b58bb102c2058c62a8c2b01ce040c300c0751bd506462f68505082606445ad841f041e2db20c8c0c90a0a088c0ee81d103ae077c0dc85ed013617946b48c8f18d231ac63a86010c1205d40c84d6981921414111807500f20294209841f083a083c1df8cf28b9717b42e5483387ea20ca6a1c12b02e517b66b485ed1a8535a605284130779350e6a1841b082e33da6a1ccf3082a33d22fac4b9098a0caa2f6c4130a0a35a2052c505082602946b485f5042e1b1426285ed07f220fc67a8dc507ce208a2f6c5f5042e1b14262833f068a371441143ed86c2190414c40a58bea1b1426384b9014a0fb42f6841f083233d22f6c2170426321c68e833f068a076c69e882287db02942fa8dc70a0a05ac6438d1d0836322c17e849c814b17d410d82170b0616ec282841306b60c446a1816b07da0d8c06580d117622d6c03f80990bc217b41fc80a487db0bec17682f9191e0e8464583a306da381463a859110aa0fb441e4d4380f201c41b145f58a0a104c6a1820f0bea32d417c836301aa172a6a1c5051a8605ac70f8c87082e323270fc41301a6088c03a8172832306440c7847f04ce069a6a1ccb3082e32da355c4d71a850b7616e85d88beb104c20e8d6918d9083e06b8363041301e411141e789ae078e2b085a883070b9c2858209041e078c0f380b70d55016e06580a880b3060c0cf400780b2015c02d818f0c0a17d42f480f1000e025a70ec3990205386e12a85529c33117415d40a580fe0292062c087018a02a22d9ccfd06c216ca70bc54f0a8e098229ac5350a72385669f8d099a120a02709c1d7033d350e6a185ac9c23157c1f285aa9c1f0f941ef8a129c1b0db41d2469d84561a72705cd7f08a5382659a8afb08d62d22703c07100de09f2702c24d1c07048413d4e019b520e926ffc1e5041937f604380a88d630bac3584dfb8cd61b5a6fcc175031d37de01f8039065137d608f81049be7031c0554df18c4e08f26f7c5550b55115e26e84569bdb08a41414deb80de088a6f4c3030641379e0d0820e9bcb039c0814de392560cec48e4de1844e1aba6efc55f0b5537762b786ae9bb707943494dd98172026a22bc2b308ad17461358596896f028c18082110ba212da6ebc0870059375608e81009ba713f42e94dc1814613f41064cfb8c221b0a475c07900ea0f1a472c55519f521ee11582828d8f048c08246b982560f1c0398172844b242411288eb0a860f540978dcb11ca157c26f88db1b7208a443d4225921223ac363822507d223946e5836d0d7108962af85ab0d860d8435c85a706da34942c183d3025e13242a982251b81374608f81009b9f0c2c6e24d778cbe19ac3578389046a165a1a5cd770695373604680ac9b970c2c1e94dc9854a0ae26e3c5810a0616da6e2c4e901420caa6e1c64b0cd1370614188da9b7f185c2d44dbd845236e26ddc2a1059536e62d48d61050519c633186709b6f054461f4db583aa06c2475c8eb080a23ea34bc6970b2636ce32d86b48d8f1b1c4854db18b9a1ada6d7c0e7024204026b6c557090216526adc08b015903e626e80f89a6734cc2d64d2f81f617dc2ea4d1581163562688c08b0151342e11482869a0f114c1c386730d1d33ee1f38ccf89be16b2479c0cb01551b4e0ef84988d8f103c47546c181ce040235fc5590766164a35dc36d07a51ae6479840b11d51ace06480aa8d630a8416740f98566114a07bc0f701f21aae00785d48d530ec42c946a78062333a34fc5a71ad91a762ce8d14814f012c053469b8b4e33ea251c4a31a211a5e2bd8d5a8d27168c685468b8b46341a094c1dd02511a260268d2e850b168c1424453887a114a078c03301e111b621f846c832300d40c84193806a064a0c7c035031d0ad601b82b4812f00c404b40998062026204dc031013503ee02280fa814b)) (q (ReplayFast.packedGroup 6 0x36cc4ad4d6b86d604d41ee83031ad633fa72bc1a108ed248672b89209d4f0d4415d4e579cae2552752c961042e207a014c0290275395e15986849a43138c6904de18ae63782611c47d0922308a613c40513d1308e2ca856f14c12e965d281631845309661281631755307e0738e569017242410b880a97db233c10b87fe975b2eb40b18c2697072e0c60f816317412e0e0ac815b17052de65f6816316f135461bf8cbc994b09d443e8ca4983b13c46a84b9f983a058c5cf4b8182b2056c5c0490d834636ca038c07100de09ea43ec87d11a6099c486487d84d621f2531c8bd04da28ba527ca63149e120452c4a5d890a2972600c38518013a8e1b58ea2906713544194ea386060f42342c4d5090a17ec342850e9d4313141924e9f89e6143a151c2a305713a7602e864d06913a6e4d7826d113d3a6645f826d14613a4e2b883b10b2d1a8674988d504ce243a32dc65b0d413a5e09181029cff39fc1e94e9589062932749c26d04d621fa748c36b07a10ff651889e707fa283a6d9c56f09da120c2378db30b2937e618d8df89a9316841b586ac90fb09b443e42779a92118c13b84688d2f156434b4d3189fe14b46988c729d1f04840814e8d890a12ca2bcc57919fa0d8469f84ad1a713a2e6cd86c306c233f42ae84db1b720a1429b84ad1a7d115626d855d08a912ce27984b29d130dcc13c83d507ae0dd4743c30f00593a160d7818886e70dcc18683d29d070c2c0508e8189d20cb234fc5730d3d39fe2a684d09cfb059421a4e7b8aa20f4a73ccdbf1cc71b0c2568e749c7f0db46e54dbf9b7e34fa6b7c3571add38ce0f18d610d1512de27e84b681ef011407b4df9817a38fa000c049000136ae0288daa8967135c731427f896609fa0b6c2fd02d914d625485349a9f13bc6a74d7d809a35f26b6c1131c65110e2b78d6c82ff110c0bf43c585ea0f0a127c12b0789047608e824e96b706ec6fc45fb89aa2d6a074c0e90bf5061e0218186841f16041074d2b85d634aa6c9c2170d45364610b8d9303cd35ae31d867b07a11a7e1358594856f156c6c8413781421114185869f065a134409b8139056e35aa351c6a30d1539de36886cf0b5539d61b082809ce718f41434e71893e129c70a4e6f8b1211ea736c2fd078d35c60ee8d709cd70be41e140cb81963442734c4e50a592aa6282835e8127077c554409181260244268462384521a2c311823c9ccf137c18183e1063d35f608f8d7c819306bc23b40a78192029a732cd410a21398e10b850e9cc31124223854d0a8e0e8472fc2ed059927ce72f89bf080a27ca72fc40b0802272272ec11f02060dd41e94e5b8336062234bc57b07621a5a144c1e50511396627f84749c7f38f41998e3e9caf048412681009cab0c6c728c07f1ca1394e03a807102e539460588098858b0ccc1624e4f82ea0692726c50506b5392e120828a9c93020405e8d851c6d0d1e07d834705910bde17b82ba9c8f031c054425b84b6067a165c2f105950a8615082eb057138de05e8e369c8b020404c4e3f8cd2199c32585e31c7e0b1616c82c49c8717b4081425984a609642a9424f81c6040a124c24f0492154a720c5850b750f1617c842d078938fe004809885bb012416e4e3d85b20ccc1a44e3b80de01cc1e34e3983c2126a70cc2f71c3138de18c80989c6b048c6f249938aaa16a24c4ce3513260f944c44e3587be264a719c0dd047203c2718c60d034d386e0398071057600ac0cf4d0f81ce34da32cc0731a1d064e0dd81750325000632c85db00020b12709c36306ba36ee271832c9a2f0bac6dd4aa981ae345a550caa108d62aa2701c3931581367e0458d44951f02cc5474d2780ca01841e34d07825a0be41e34aff888e2bfc15989ab135311fc4d44aff890a120415989a695df341c59782df1681071e0e38aff15dd347e29184949a33020404b4ae3888a112c70941c7838e07045714d0785ce0b8c5944bdb82ea35e25ddc0b9018229e23e5c50b0f952ed65548393153528ee1358878946f111422381e1093601dc13e4a35946e28d42428a3a946f12042418a368c470d843114b7b88a22b5258dc121161b151c2a6844708920b341d34b0b96a62d2c2c88b1e8e4f2c2c56e872715b52c2e5858427084a2d1a585cb3f08462cf20edc4450896076c0cf4a9989ba0acc68349b5888a112415d47cb840a0642316c57d1b3e068c316479f84862ad2393c42115b10aa601d82a88d632bbc5588239163511ce58d8295161511c656e8b19052a2c22230c0d106b9117e20789b488b31594228823a873f2b8458f829516190e760e881b2855303940448d4484f304e409b802c84bf13bc2b68d3e830f01140c38b8e84b7139c230418780922f7c0c3825b17c9061e6968b7b00922f7c1c08bdb05d634b45bd818700922f7c150827908b2097c5f4427985420aea12fc187008e2eec13c8bc90b221c9c1c0823917b62ed422f82ba830f01245ef818704b7048c1cc825585de0f0a0c3c1871762047c0238bbb00922f7c54c8a9704aa096c23985ed0201096e0238bbb00922f7c54c8a971ba200a401380e9036a0e7403c82ce84ab061c5d8811f008e2eec0248bdf15322a5c12b825b04aa094412f839d0205061e0238bbb00922f7c54c8a97030e0e74154839f04ae2f4a1cfc04917be2a5c0c38a99008e2eec23985ed020e0e761ce839f0aa5) (ReplayFast.packedGroup 6 0x1b2c337862881c3139c23240df848209fc2af800f1bd2037c13f855f09ae16b4364862b0ae6165c1d6869f08fa37a452c8d8f09ae36b206fc3e912360176145820e801f135c2af86b70b9a16b40f383e91101003614a8c7a801336cc231827f02f6104c06f818304e209bc136855f06d6135c1ef85ad0d861b2c34a866f0d9219ac30583110d9e19243728009001e144c00680c10535003e2af836b09ae0f7c2d686c30d9619bc36486e504e209bc136865f045e0c442ce8485091616442c683870712037400784d700ba1444278880e80bb0d04407400f80ba177431f830505690026138826f04da157c1b584d707be16b436186cb0d2a19bc364866b0c160c4432f821b001200362af84d707be16b4364866b06d6197c11786cb0cde00341da8593070e0e2429b82df05620ab406e850d095a04cc07885ef0be6181c0078603035206540bf400d879e157c26b83df0b5a1b241b5865f045e1b2c34686c30b3a175402e85db0bba193431f85f30c0a12ac2c7800d09e204c40708441056a0f441c540e18c22174c070817d0bf904c62ce843d08aa18440bb818e801b157c26b83df0b5a1b2432f86cb0cde1a34361836b0b3a0d242868131095203c4308838b0bfa00340bb83068957157c26b83df0b5a1b2432f836b07120f4606e80f0860f115415a40098abe0f7c1b5822f09ae1674242848b0b22141c2ea805d070e18fc15a84410012003418381eb0ba5060e138826f04da157c1b584d707be16b436186cb0d2a19bc364866b0c16197c11786150b3a12cc10b84f3091616442c6851107120374445858108fa140c23b81a109e6082c02180b703061774182c441001a177c308417b82f61014407422f806600dc1c5417b84fe157c26b83df0b5a104c06f86cf0c92085c0bd420d8cd2193c15a420b8a0616046f3847682f7055414e40df8abe135c1ef85ad0d8619dc1b583d1096a12ac182820d07be0dac188855f09ae16b4361867707a212d425584af060e0c14407826d0abe135c2d686c90cbe1b2c33786150d86167474684b3042e122c2c8858d0a220e1c1c48611056a037c30e8651045e199c0bd8349016e082a106c80f0abe135c2d682170d9e192436586150419182e2ce843f09da120c2b7846f1bd212cc308817b04da09bc07081a50c1608ba6f4c4830ade16526d9c27f0abe135c1ef85ad0d9219ac13585730b2e0eb434f848308fa29643158dad1b1f204440c85830a0611dc0d08d8f0fe1083614e815b041936b636786490d9619bc10b84f30a220a7419c8e7c88c7118c13f4d6b890612ca65ec26d052d118e2318cbd110220346abc26d1b2132f62af84d707be16b436786490d9619bc65e826d1a93055414c4cbd89ae18a63f8821709e6144419e888288c7157c26b83df0b5a1b0c33b836b12aa0f44182891286a30c2c27480a11d0637141aa83511b963a241b982bb0a8607b40cd820108c6077c1114379887e18a213fc37904fe29a2349c3610d25308e0508dc506ca0c9c10083091c310a160f2828484ff09fc1bc85c306a637144f4830b14c310145194a5782a2091a332c1e51ad512de3328c6e84ff0de44b488d704da09fc351886e8887062c15b427f86f221bc1bc85c309ca09fc4d887ef0fd625a446b826d0426168c2ac81e50d1618e431b868d0c4e19ac15b8a59031628442c5844314ae308c23185431ad628cc1e98373098a237a221c559087a0acc26e8453088611f45308c73034212dc4f4427f86f225a446b827504fd237e2728e6906ae3a2415c819b08c909fe488826d051a09fc46f4ca586da154a637c3dd1bd12fb6119802c8d5315643544a6382a60a6a52cc5591d2524862ac89208d0b13c434249218c4e19ac11e837f0b3517ee15985fa91a704bc69248638ae21652354c5710d511a1619e850c8c5f39cc4aa46298af61aba312c5030b0211da1bcc5c10d0a259446989e510d636b40f2868b1b1a370213fc22904da15642b988630532054412386290c5e18d431286bd1a7208f42cb837904fd218e2b9822904da168c3228643101618d42588d389017156470f46858d0a218c40548b585ea0ae2431c5590b8229640978135116a09b44908d2510c62826504840b13c1218e1368d9318de1c1c382884903163a242b888330336218a45ac8bd1a4a22d420588aa94b3168c2ac85c114c62fb413682291bda18dc313866b056e08f40c58c6f0fc61f8474481ed04623a1452c843f0ade38743574c6f84da364c38387051d1207b411881891d0a06846d9886497db1ffc5f681e5050a18e430a8dc11155298e652826d18de298a652c5c1194a37b41b08641052e2484202883f042e2782652c8bd18df1014455480b8b820a2c13a887d101632946378c591abe04d442b86a31179202e4058bed11be04bc09a8d5f124328ac6c9885691bf2c3c2d1855918b237b40a18637197e2fdc1bd8de08d0b2484109888f04da17044b08601103e355c2798685042609b42ac828b11be2c3c113857318de31646af89471a9218a4321824702a20a72637cd1518de10bc09e8cbd197e0dfc5fb495587ba3a8a490c88f04da17044b0881f1d4a13cc65286858d0a3aac4a346858eaa1d4c2ac8e8903da3aa40cd895512421a141558e829d5308c40c48e8503423aa2755c405125d32961458ca498532ebc0b18c2898df31bc0ad8bc09d53))) (q (q (ReplayFast.packedGroup 6 0x166c1d68434845b131435d893c801f00042e08371146208b41a9827f001e3a6445f88590452138c2ce81e51c661a2c351849f094218e431b821310161854611856b0ade34c4513437184fe092c00740ff81fe0dc4077422d84fe003c00085c10abe11042d586c306c208b445f868b10b108b613f855f001e00042e084410459141e21f8ddc801f003c00085c11291003e00085c1001d12be400826d10d912ae20288ac801300242d5446f880a25e2220c3e907be2652208c32b1d4e0cb21dac59d045615fc2518d130b510e26183868086a3157c2ce836906f10c1e258853905010ad622882b4860b0f7c74840c985ce1762007c4051261002636786490d8619dc00782988003170c13f8009000203242af83050b561b2c3618361041628a4433859d03ca0a14140812f0a7238bc4d584df07ae0bfc34084fd13bd0c163ef87dd07d20f7c4d58351145104ce18086808193092c06487010dfe214c1a8882d1a061b0c1b08133025e34944228225881620ea099cded0ff503260f2855f019216ac3618361050214e4142812f0d161b2c125859d11720c141eb84df05fe1a0427e88a68193092c11280c9092e131410781330d860d843458285025e357c45c413387d216744c984a1076a09b4114868b0c6e19ac4058a590ade288435d8a0281930fa412585b501921b0c1b0830681930fa412582250b0a16942ce899309a6127c25083890c7218dc30a866b03ca0ed4136822912422964405847d0ade10441b980c9061638fc7178e7f0f4e1e9409940c98eee1dd44d380c91d1110465108477138606840518210876b22e444e8e83007e1c8c1a8438987d20c1e3458285025e0c1645c8e2f113908962af83050b560f3c1124305844a0b6e16d83cf094e264a16dc55f04d615cc1158d39079e18dc4c9866b09460ddc2cb424b8abe0f7c116c24b0b55000613f8009000208b20b4c4d70b521b3c32486c306c205a4365426f866611b2116c3070abe135c2d486cf0c921b0c1b086cb02d22154116812f1a4a211c205883c845b37b43fe41698c2a118a000c00902d209bc13f855f09ae16a4361820b0d9618541b086cf0c92118c209820f045a0004237426f84fe157c26b85a90d960fa4361820b0c2a0d84367864908c6104c107800110a2357c3fc812f1bd905a613f85a500120c142c283070b6a157c26b85a90d9e192436183610d9219ac31386cb0c2a1a34231826f095a05a416d83890d52104471f86f106a105a62c284ad062217ec22083b508fa1aa40b484ab1d1112b6027805108f512ae035803d0072019c37c86f10446139c35d84a9899e08021dac1ed04623a140c5819b056e1fda0b4c6f30dea1fcc1368229056e08f414c82970b360a04088816904320ed40f48d7a8883161423b8475009e06bc15084411d1200f4245c0e10df1110642787f309ce110c2324411888e1bac37688251d120db40f682311d0a154c0cd856885b71b2c30a86c306c21b3c324846305b50e2636586150d860d84367864908c6161423e8477009e06bc16d8e89007e3a0c37542db88821fca137c00904fe157c26b85a90d96185436183610d9e19242318307082608b400084410ff100062af84d70b521b2c364866b0cde1a5427684830ade37a423686ab0a1a1aa42c9826f04e2086c19982db000219fc208422d8abe135c2d486cb0c2a1b0c1b086cf0c92118c20986c90c560e2433786950b3a0fa4116846f90a21bec37e8351105508b6335843f09da120c2b78de901be11b4287850d0b2609bc10d83770d5e08b40d2860f0c9a38f2231c21709e60a145318dfe860b0a2c13f8009060a157c26b85a90d860d841e784630d9219ac107848b098a11bc35d88068917157c26b85a90d9219ac3618361079e118c10785bf0b0611ba231c28508c604bc6af430584fe157c182800888df202440284830d51110636786490d860d84220446389ae38cc43b444184da0f466a48dec879f1b3c32486c306c21b24315838984d615cc115887b14ae0a62183c55f060b135c156c5a904971b0c105c3610cee0f7c29d405d8ae61a72004c00900ba257a0d4ca29080a277a02ec00904fe082c3a5874d0b4a157c1a88e89123a008c22581ed07d2137c2d686c90cd601742c28231111a09b452c893706da1aec2a98569033606240d484c5092d06a6495881b015a028c1258bc480bb236c0d4805d12b1082e0ca8942835310fc2af859d04d622340bdc17b0d9216aa0cac4051255060e1368a5882ff22e420288a682f715cc0bd417d90a6101441d417b844e202a004c27f00122074279821702ee1d443a784d70abe05ec2d686cb0cde14441a8891f067a24b20bdc7510e9e0fa41a8891e82ef2514202892c801f05544aa400984fe003c0044131830206ca06fc4ed090615bc237400f84da135c00786cb1325003e3f8866f0c2a085c27984b308fa120c445820b0146220a004c00904fe003c0bb8dcb06ea05ec06f8dfb14b1037e26b8373061613a42d2813101be20642818e7f03de07b437386e3005905ee71f873f0e7a0d420bbc8131b22221a099c1ed04f1037e26b821709e6037c288413189da120c28680df86723712007c00904fe037c098880d0abe003c6f481311032135c1f485ad0d961a342fd880310261b8c40b86e71d1207b4118819b1d0904c66c888811b22157c26b83e90b5a) (ReplayFast.packedGroup 6 0x19ac1bc800f06ee32fa113c0090b0604cc44481f311b2089c2b9826d013624641b6855912a205ec2ef86c9075a31a20f9c009026620542c5888904da026c48c87450e8e0db42d3855912a205ec3678d910c92253414b84e504260f4c26784c9061a0c3c0e1855303e615a20bdc3e9199d04ce0bd813304ea0bfc14685c519810bfe0bd861a83e734947448145033608020e1c23117d905ee0bd81c30ab207cc1e88a470c2621820f9c7f5118e07cc46441c3813626741e8889882f700242c5836d0ab20f4c25e84cf098a1b142e481c305fe05ec136830710be1a2c35186370426189c15b818b0402051469243078452137c4698db885ff00241b683d3099e12f41f48d25118e217c0a2826d0d161a8c31b82130c4e110c10041c38b46026c2ac8899133620a44b6826d04521a2c0f28e3309fa028c31c86370da2128430a86cf101608442d5856f034224840e1899682f7168c3fa88c703ca333c26f86c306c205ec183812f0c520bfc6e988a28cff1b14332c4c50d7519462c185528c9f0a2c1bd463f881e25b230dc583051616fa2efc09b0ab224644a883e90bbd16fe2dd861b0b7d18a61b683d88c47160c2df461b8a0217220f9c4df1b39002604d89890ab207cc4448951127e2464136800883e7026c4c481f313362864332885e83e715640f985aa8c27137c719460b981a33dc1c08ce68c0f150c1e945358b3e14d22fec3690bf501762ac805c8bf716642b5c5a30c6a15aa2f4c4fb1a7d141e3618cfd04bd127e2c48c728137026c24f845f0ab227f44a985071191117e206845e8b1b04bc717449f9c7e127a1e8c56d0b3e0f4229ec6370b1914d629a853d0d5e1b442c6c6d71c410f46136822907a2202c29ac4b10a690f4613686370c8a0f4224fc09b06df0dbc207840713810dbe50d840513a1082e73b868a83e30e941d1836f0599026e0f8830b0b1a026c35d820b111225446ab88148417082c26b89930d961b2436186cf0c2a19ac1b08649093e118c3fa45998d6e29622c6c09b0b1a0ef44fc83b1118609b42e4885b1396332c0518e0701562f922c6ce3f03e10dee2c185ba841301cc10443799112378446c41f1813607c44a8894d0b1a355c30541f183e2026c105c8c71482144c42f41f1813607c40f9c20b0d8507c62ac85ab13260f7c26b8a14813707c404d895083e314041bd86c5077a026c2ac89fb06d20ec40f882750266332a0f8c5010d8a27ec2c285710b46231c42f89cf04da08a42fd81e50d1613f405186130d6e18dc108859906f2068423e8c731479070e23e8c7282f70a146f687f481370dec0bd809b0a021b142d283bd1266205449383b101462d2c5f28dcd1a41026e0bd830b0d760ef41bd84e30a0214142d283110ab217f41b483b10ae22d2c69081f303ea07c46e68c9b16de14ac65a8be5038602ec04d847d0bd21aa430d86b7043a17ec05188a28bfb0c2c2fe879d115e210c71984db026e27d22dcc5850b7105ee2ce837b0ab2181c1de861d04ea04cc58e8ccb076227ac45788f107be05ea30ec5851aa9181e280837b0d89141e13683690ae229642fd86b686f715641bd88c704da141c18586bb13f60da42b88a590d6e25442fdc6350b4608a42b5c3070d59141e1bd85fb14310dee1bd830b0d76181c1bd830b0d76167427185010b4a17f42838d9b1326129c2508e831b8a345c290861d045209b414086371016188c2b584748c4719ac4058a590ade27da30ec71b026e2302283c37b06161aec36486c30cd60d841e7849f84da1a2c52c8842879f22bc20588a286f70dec49f8405124d0dee1e785010b0a16742ac820b0d86264c2d584a7093e0f7c45b884d138208a4136868b0c46028c31c863706f618544908507042211f472b8a1284170d8410588b70d16213202ec36b07be01721e7c559079e16ac1ef82db11f10f3e36183cf041623e2305c84d080a20da2c6c58d116d060e49981831111181e499840b124d17f6036803f0072019c7098df68bf710144e745df92a223642d58db1001d174633b84ae8b6b00042e4458d880a228a11ec381047915fe2b98c6a8a77085c74f43ed84da0fb43454389842e0e22289c26d1b2512be09a8954871313cc288427f8b060e82116c6bd0c923652099c26d1475003e2b985d0800300040078389045a00042e0827f135e259c2af84df07d216b436183610d96167443681e5060e04cc4f3422d801e0004116838986a6373a180c2db079e16aa116c00f095e09fc11680010b8234941808e9b1a4a0c041c486c306c21b2c136859d09be0c1c40088ad03ca04ce27e81328713340c74d43018b3a144c36586c90d8619ac1b08a591096261c4df81e509be13f418083888a27157c6818993130e0da42b884a30452227a257c12f04fe08b400085c10a263a6c68186c306c20a14257451380021704116812f04fe157c28985ab0d860d841428ded1001144e007827f045a00042e083e90f021e0c41882850c6e1b441b0866b0d9e190452c8d9b052e261c4d282130d760dcc262889f11be08a423e892086e30dc4364422d801e000413f822d06e614541a985210a4e0ce42e0855f12461d643ae893107d2137c18088df0b5a255c36582b30cc60c7a1b8c66b14b108b60078dcf001e00042e0827f0abe248c68186c90d9e19ac324889104da296414b8299042605941168e6908fa)) (q (ReplayFast.packedGroup 6 0x230e445847d0976130446147d188fa12ec44584c10fa2230e3a2852a8fa31d143e8888b08fa12ec260852903ee2bc42288b3111830bcc4da47d1911611f425d84c10e8a14a40ee8445088e112c52687d1167611ac0d98b008fa311143e887cf01ae07742a3854f0a96111c2a082ed1ae635c458d8daa916f111c225839d1c2d228e5bd8acc813b132425d809c84f3112c22482788e471c8c229488b9116170c45148af95e22c7c11c8ab285e3111c22482f09147167c22388a284f309e46ae48a39146121423f8a5e914711142238e9514a92276576845116591fee26d811101721fec353488b888a29442238a5b035212042e1859e9103039c6cf47f585f6126a3aec09b0305109e6468cf7084e33d20d7c02b035e0b323a8c425084633ca3a6c6e50b2d184e30985ac8e87137c2aa84831c4a333a39bc8810e8e0eb43aa87370e76217c71f87510e8615541ef84030eba21ec02e87a50fea1d3239bc73711161d7239fcbe7188e055c64647378e7e1d3439b805f00ca16c439d835f067a16d4028804b11332f8c19b8cec911b15543fa473f91021d1c445875d0b821cfa445c40f0e751cfe39d8deb08161cfa444c58306da216a440c4131a4d0efe0328061077d21ee28185810959217e03080650785141e26b85071325216e026805107551ef6206840f13711abe3578963081e24aa357c6af129a0fe449546af8b6224ac2058937000219fa30dc0e31ba9185e26784bf0c3506a64ef83f9035115f630b8dde8353060c2be81a88a6313ec298445b8d5e116c23b457d8afa299420789de8afb16c400089df0cfe102c50344d385da0b3a0c1c85f142e169c3de87bb1486216c43d857d09a6136c26b8a39030628fa2bec8c5148615f44a7487b9486253c4cc84df0afa231242ec3690a6b15dc29a457d9c662172115c57d045518ce0f28dc11b1a33fa04ec09d065914ce21e84db1a8e366a24dc447088a126a298c6330a6214cc68445319a7e14c4319486789ae16a2153c47b08ee0a9c165423b84521a2c2b0823a90b7216c522485f880a273242dc40f13990226044802c90a7169c65245c78a0a171a427ce710cf6398c2d4484d91ee002449d4777808e1dda425c4e91a79212627f8db485e30bc416648438ade389a17bc74505ed20de516840513c520c61fc89c8905b00042db4829925e091c47744f989f213ec4074819880e205e20789c4901317046aa4805900a28ba1c5c36b05660f741c546318c0618c2403c3af1419201620289e48ffb035c1af47fb87d21c8c07c426f84de14323fbc2851ac2264a17bc0a109d20bda261c5430a7e130c2db47f58ade135c2418e2889671b2c33784b28fe716c400047dd890611fc52947a592b61e9449a840b12511e963ee891b1c7e1e944a047df85de0b3a3eec17b0d9619bc494840f07f2252c3ee840b12691f764ae805d12b2206410b82da8f4b1014494478384da156c2ca4781842e0a6a3bbc1bb17b512de07c82b3096d1d1600085c48e7b0c0c340459f888a167a15ac2e305691bc62d38d2088af158c22b417b8abe05ea07cc56301f11abe1188e848587156c6bb424590922194161883e845708ac1228d968d3b12e425e86718b6e0cae2a483d286130be41ae42f786a60cac19385f506120bdc716453d86a61abc219816f0a7918ae14585ba80e301dc03845798ce20c822b9cda50d7515ae248846486cf0df4603430180de0d72116c3e3136101c6037835e80bb17046f54009845a017400482470002392c341400984d60904004809b0b8a0a3c03840098012091c000855906cd00260048559048e0c04519405d845a1564123800100ba0d9e2b9822b0af218d42b5887b06ce1bc22fec1e505010176004826b048e000402e8559060228ac2ac8dc7144a243442b405d80ba08b6116809a85b7136460e405d80ba170c1358559048e15cc11582db0bfa15e434e8a1080bb170c123805d05b628ca02ec24700ba309a0f8c3a305da07c22bcc26b0af1002612383ef07920024000836b04d615642b9822b0ad615e632186b70532003c0b2857885b709ac12082db04ea3332116c26b045a18aa2fec5590bf91c8e6bf85ac8c570ecc2ac800e80e305ac6608c7d00e2346a11dc23b0c6d15e61d684368a7b0f0c271835305fa0bd47508e2c848f15e4115857304d614f431582470c82056414c469d8c6a1a7469246f1825e0f52372c3b301351b5e35e812d086d1af621b8e6b087111e627f84788d5f0d4c21c428989f60a22355c58707491a76097887a8cf739c46df46659ac216b211dc627047518ee26b85ac8c3700fc01c832c8c2737c43644245834618dc31582448bf70bb41ae45df890611b22cfc447092a2d4a221c2290ada0f3e27d81e51c290de6332862286ef04d41ef8cff0c761b4433d86cf0b5a1294182437189ca0802183c55103860c341ec42ff86e63a1c1e9422799fa0d84710413982720c3c1ec41f3845239c473c81e28307140409b4133845233ec0f1409b83e6254404d81f3123204cc2ac817b1b62060a0f9c1330ab207cc17f8229060e0dc43458843044e217a1b8c5590c6e1b4433586cf14b205ec4fd4307813615644bd83690ae217ea17fc09b0ab2226446388af044f0dc40bd41f3826609b41e74133826607cc46c857304ea22241368559044e254c2cf8815051a13ec5878d3f0dae) (q (ReplayFast.packedGroup 6 0x380c59c42cf960a0a5458a42bd8862149c2e441c58982111425d8447092a23642974003800623040e28002840f047c0b941db888a111c29286d283a72d1c1c98abe838b13246e2844508920af2072c55d09b61c8a06cc0d9071e0e4455d40d9966a0e5455e4089823e379203cc04d01ce0222001c003154e03645638079027a2b5203cc07903b5036603c8161151501e603c8ab90096000c55380e5038901e60e98b290096000c5538079165a0364209803b01c6351403e808714ee231405e80990bd6193471e8b2704070bbc46141d380f203642158b30838b2b1c0e2815115a901e60e28ad500f22b1c0e9815311e62a2a0edc15b1515074e0e2843501b1071600186b0833f151c2a6804d00a20e9a0c8ce0f147a0f6c51240fb81f6060a0c7c04b1bad03ee2228447146903c60718d4481bb148424a40d9899212ec06c832d165a15341e9898881b3000c0a68aa680f3000c0a18aa6800f111c22484d28007000c0e98b130392071458181f715c9000e00381d31626044c0018ab901b6036453b80dd01e2240c03c40dd83a62c4c11c81fd15c903660018ab901b601140038b2903a62c4c089803314d6130422284bb017a01e4078823915ca07dc69481db16062bd470b8b2f15de14b4121850b0d4e24040c88909062a081c101853280f3036c0228b2903a62c4c0898033088e11242f785f30bee176c16a8aef05b22c9c167838d01f6090412188cd15e9000e0038b2903a62c4c0898033009a037403c85f311d2000c54580430bae178c0c78ae5047235b40788ac701b2067c044c44b089200e4044418f800e2ca447480dd0006063c545419f94ee2444728418f83a607dc58180431626044c01984451a52076c57a87cb165d000e0038b2911d201e42f980dd009a074c5898113006611140c78b0300062b9401e8881158e34a40ed8af5165e07f41398a770bc617e2001c0790be6001c59488e901ba074c5898113006608e40788003001635e20c7c1d3162607dc5728d6d1a2a2b1a03cc0071206001c59480dd03a62c4c08980330bb6011c57a818f00f21a620c7c033000e2ca406e81d31626044c2ed804911ee2c9a06ec2d505ca0b644838b2a800f074c589818f15aa143c0038ac701ba074c5898113033e03c42f9860303ee2b94223844b073a2d6c57a418f83a62c4c08980d505ba063c57a8935116e047c485817285bb001c56380dd03a62c4c089819f01e217cc2f38b03029617e453b419f800e2b1c0e98b130932044c0198445088e112c224823915ca07dc0cf81db03fa2c0c03c8b2f14ee02ec68c85e505ba1f7a003c79f000e02cc318400783a62c4c0898033088e112c14a8b0303ee05141ce8ae514ee2bd411c8175000e1dda24cc445088e06e40e681c9165e2c0c29282fb093123e635b859283a723e40e98b2d06fe341c59548f99662074c21588f8921710c4598479f82822b52318c0cb151517e605d8d1883a700cc0e98af5008e240c48d8b03037a242c56a81110c62081454580c50bf118c659486310f3e064248dc1fb0bf317e44858ad50bc629dc6ec8911918a2cb2485c14b14ee17e448185e302822b1c59688c51c89240e59488e9817a030453b814b15a91e7e16a879e83a7074c34c47df859a2c9a3cfc445088e1e7a2fccb210bf20a2a3cfce3915dd18c622284470a0a142c24a8b2e8bf317e41268b208bf309042fc8ab90216036c07d838d088e11241c8839516561f7c5934273808e07042eb418f831e09041458b20831f063c3cf88e9165e16444998b2a831f2b8c5728175037e240c1398631031d241e4618b2692072b8c57282390d6123a63cf8b2f0b222cac2178b308f3f11142238d1f16611ac60a48aa68a1f0a54581447f816602fc5434473890211fc0d44455925a05440a98a7e851b143c6a088668347068c239828d1649068e23984470346241c22289030d6211f448884db1b361b2c33784550426148c3cf890a89972a9414a8aa288ab132c25d8473088a068c48189110d6211f46cd86cb0d1a11540c58201123613242a6814b0142051423883d908811ac623984470346241c22289030d62120448746b188e6068c48884730346111448184db0aba366c365868d08aa114c0c588e908e6246c358887e91d30aac23984c9097605345a68a7b065a0c744744935888e112c0e881b4926704ac6b141b7836e2b4a496cab502ba2a02072c03b0896112404580e50059068e0d1847312360a34588826710012336223844b03aa06d23cfc4ed0a1d06de3cf8ace8347111c2258473036e0a3457981a312362c4413388cc92532a84558492192422cca48fc91f15ad24865a0846b15f1247e567846b15bd246e2398274921b24345568385168d24361c0837d155d23e6595837f165923de2238449059923c6593845115cd23be5758381153d237e21583c691b72d4c598845115e11fd617e8e6d00ea126a1cfc2fd11b1078626084bb0a5614bc1cf81e10fe923660ef849a918b29dc18d8b288fa309b435144738e8a11cc3e88b5288e728dc23988c50e8a0e7a463c2fd0935222e0e8869888e7111c2258473073a151c2a78d8288e711cc26584bb02960802239c7d111162b8c0ed84c1097614ac2e2847315be130425d852b086214b20ebc03d03ae35d2461c44708920e6416747d18fa2230c462c88b0a8e153c10f86991b05) (ReplayFast.packedGroup 6 0x1b0c1b0868b0eb101fe05987e90fd600ec01f87db0ade16543a286b7198e2ff42e683850b5500be01e803f036d004e01e803f002606dc035806904fa02fc017870300fe1f22009c06b00d209f405f802f08fa004c04d87c880271c0c2b080690026005401e803f00d613840ed846903661f5429f85450c5a1cbc130810300ba1d3c0c183e50415026e017870300ff366c36183610d161d3a017c56104da026c26d8d9b0d961b2434686270cd600bc23e859508a6166c29b823c805f026c136803d007e00bc2e08c70805f09b404d8d9b0d9219ac313856100d2019c01d8039002200f401f80a902e6319c0178c9316c633145fd8bc70b36063402182e10ff500be136803b007200bc01f8489090e0ad45fc8b611786044405c804300fe361a15ac26d08b214dc3728d00813700f401f809b036e026c13682b50f6a1be40b582990c8618d43458748856b09b42808039007e17047168cc716ca1dbc18e8ccc813709b404d85c100ba00ec5fe803f198e01a403683c30702332a04dc09b04da11f42b086e501de384205fc7e704da1c1427287530d160d8432080bf056a325410986a2856b1f9c13687050ea61a2c31b83610c8202fc23e82b51bd61ea215ac66b0ab609b443140bf8b821efc14c409b81361eea005c00b17ae0ccc5ea40b381661f9c05987530ada0af405983cf04521ca2059c0bf056a02cc26b828305da0c2c3a084030e710bb605982b50abe219c365866f09ae02fc2748039007e0ca419c8388817f157c05984ef0dc61c0c36f856d017d0ad617686eb016605ec3618cfd05690bb605984d705060bb4059817b0d9619bc10b82db0e710bb605984d705061cd215ac25f0e050a0e0f2853083b7138415a40b38166157c17687030e9e13ec0f28d9d0b66137c36187791bbe076c14142ed85da1b8c1e886de85db15b42af84fb0bd236fc36a84df0b9a38443ae8d990e6a0f4438842bd881e1bba059c6ff01661b0c67e85e90ada06a2059c6ff09f600fc0d4856d02f61dd474180b30f5d0ad601e803f0ad50a0e1ef87b083bb32bc18c8b5c83b700e401f830b1b7506de2708464808b011469741a782be2dfa0c7c4e9040105d62c18e0c81df36c42cd40d98ac62a62060c2290ace0fa426f8665050502fe114867a81670f7c2be8d3e80af1034207878480ab101c207878680a71374647400b866e0cd466f4007810e000c003800b156a051c55f83851535002e003814d000e021c001800b027e2a741c28adc8017001c043854d0a9e03bc00580530a9a153c0778057000e00e405784c907b202cc05b80b500aa10b417c80bf03b60e44060815d1595030600182ab088e06444c4809d1a8a01444948385000502fe0ae8ac48167000c0058a7d070a2a4a02bc90d000501560ae8ac880a71154561400b8072112c224818e800f02fc05d80b3000e2c1c001837d1611001e0d380b30182001c0ba8087015e000c1558445088e076c06c800b048224d468d8ab515b62b7c48f8ad7072627fc0fb88a28017222c06c81a703b602cc060800702ea021c029805700aa02bc00181b71a362b6c567891f15ae0a7c1c982c9068e19740058e30836f03640ba8087015e346c55a40d9834e076c05980c1000e05d404388b7126a06dc06c8ad3088e2b6c56f891f0b22241206cc8b703b6030400382bd1616036447a41b7916e24d40db81dd1ac503062a3854d01820e9a0eec8b7126a076c03b8125161a07dc00381dd056a000c55e838115350ad615a8003088a23bc1c086e515622ed42288a00856b2c5c1218afa83bb000c222844711de077470482b51691077600183810dca2ed447a41a7834e02ce0ee80bf017a021c56c812b02ea02ca15ac45111fd077605781751a860be40ba80bf0176021c0578ad106c6149c5704175817e02ec05e808700060aac26484bb088e05d415a81dd085a001c55a8ad115ae2b740ed888b072a0c7448f832d12fd077605e808703b90ad60ee85470a9a0bec1d541dd95b210bc5a141758a8e15341d280bf0176000c0ba81a7056a0bb40ee837d157d0bb60018447160e076c44580d9168e382418e897e856b000c1558269899212ec19641dd8176021c0018445088e07745688ad703b6222c1c9891f12fe0acc4ff41dd800610c41be8b50834f02fc05e8b3d00060df459f4175888e112416940c185da2c3205fca6f015e057c0b18a711a2229b2059c0af02e5021e04380b9016629b44798bba810f021c06080af1bf9021e22580bf088e0e74059808702ea0bec5468003017e076c54a81f9150611440578a8508d6069c0ee8a970a4e088a0d3ca91152a11142238a890b2229220bac0b3010e0bec5468003017e076c54a844503f22a0c2288039015e111c17c817514fe0e44542846b0f8a35c445b8a89048623fa0bac2f9000602cc04382fb151a0a7c05f81db152a11140fc8a8308a200e402b80af0a8e111c02681231ae201ec54481d1150a11ac4e981750ca60ad4188846106be202432e81a308120b220bac17500ae015430686050c3e069c0c98269091d0e4602789351ae222da043c0871ab202fa17dc4470892397a0edc2fb03b502fe23f80c5017d0376222844701b90e3e2228447090a120c3e240f1809a03c205fc0bf017229ca18ac049008e2bda0e9c1d3166d0b763f985c2838f06e434c81c68183030454742d59692))))) (q (q (q (ReplayFast.packedGroup 6 0x119a104c15302a22e3a07ac4e118ad01b610480f500da314a017c02f195516ae68e8c6c8b37056c0ac8b8c864b12ec264832485470bd4151458180e601bc1e1457f85fa127403a83c28afb1fcc1de420981ea30620d9c2090c020f0a006c00d197d06060c081b2805f00bc5e845798ab61ab447c4575890a120c4cf42d185de0b422b5c26711d9023e04780ac895312f425441fb83f6053a2b1cba9066e32022aec4d71c4a079a2a2c7dd14ba292a021c049008e010c5db45118046151212dc033006e00c45ac405984b60164288455782ae2f3a014c025005100e616c80388a8b009c09d4533972e055c60a453182b62df2292c0910059144622585528a1f013c0e8807a89f7031c10344f398da2efc0ab8c3089c331b40a88c3089a72f4c63e8157187d12de62a8bb102ba30aa247c459091d12ce5f18157188512b65bc815b02b22dd224fc16f02e201ea144c7070e660a243f7428d89ae155414644999b361574705449398c2321c0a88c42891f2ddc5f7815717d50bae02882eb00f5122e624815717d111fe1f7883088cf0b7c724410184ae0402232cc9f037a32a2064c1cd019103be2aa826d01de264a22cc155034f11640b081a688b32e440b18c108633116418c8b71062e2da218cc3190636339a230c8931046244c6c9897288bf2efc62b815d186111666718b6d063a33d222ac33506662f7a229c48310850f3e1458d64874f133c26386708267167409940b98452158405c4239992e32fc11c8c0281eb03d4629815102ae2e6a1cec4f309e213b441c433f8ac6159c4654015802a378c4a64015802a246419f89128727315c630850b18c90e461fc83f5137d0e2e1fd845e871315b43c1428184520a021bbc5590e990d962b3822910b90d1e25687d6857707b472d42a5854a0aea19ec04f03020ca2098c1cf026106b60d68493093d08be2d0873c80e301c421a40f1806200dc1ee830309b215e41b5822e817702ec0de8d850bf1002e00580f084f3002c13c41c38016070a17fc00b05fd0c1e00583068653002c7444311801635ba176c00b1af90af60058d70826f002c09b40938016024a15ac00b1c010a9e0058da88253002c094426380161a6a016c00b005901ee005807a84bb169432841b38a0606ca11ec5b1105908ce26282a6841f158c1c5420b89ba12da0ddc1bb1c9d03fe11980fe840b157c1bb41df8ac2082a0eec55b0afd076e2ab8832801b003465541b795fe000a0d8c00b05fa077c6c040eb98fa056c5e940bf8b9a18d411481e3094e0a0205cc577109d02ce131825d01d63a3a04dcc4702ba2f9a036c153171501ae1ed83e50f6501a61fd875c80cf018402f8172807f093413a403d86ca17d4193820108ba39a201dc56d0aea288a01cc2df05ce3382017c205194100561a2833d124d004e1ce82608023157c1ef8d330609002e005801300221df2009c01508fa004c005809b005e02cc01e803f00221bac3ba875f03ce135c365866f07120cfc3b580390ede119c232853f097220b201cc00b0022004c3ba8015090a1de200ac013001600540088774802b0054033806b0026088c01780b300d2085c00b827d0fce09b42da8ca88023019c0358013044600e401e8010802f12cc0f3401580ce01ac0098223001600e401e86eb002313a430b82008017004400586ef00261e3c279879509be00bc05981e7042e1b2c3378511068a00043c440118026019c01c803f00d6004400a822303b9005600580130f1e085c37740118016004c3c786ef042e019c009806b0446004c033806d06220d7c659400b802602fc37f833d00ce01b4188835f005e01a401d803d007e01ac0058c99180a08e413e8cc28017026c005820f002602fc37f833d09e21c1426f806700da0c441af8011015200bc00a803d00d602e4365866f0a1a11f400b8625176606c412b8163185902e626f81e2802f00f401f847d08a2122a005c013017e1bfc19e84f100ce01b4188835f002202a400a8017007e01ac0d982cd0df6002c0db8337002602fc37f833d09e21c1426f802f0ac2019c036831106be004405480b9177216b42358e24836f1c1401c8b6b063a1d0c38140bf817e004c3f084df005e38cc3a540bf80ce01b4009831106be0044054803d067a02fc0518bb2817f004c05f8067007601ac111821717e502fe017801300ce01ac11c80bf0446085c65340bf80d201ac13e40b9807200fc5eb831d16ad026e059802f0e121fac00987e50136079a03fc4d71c6500be00987210dbe085c033806b0446004403680a90e26028c202840b0e2e1c5471f871106be0cf45de401380261c9401780130e5200e401f80b90a4a01fc26f83270e2101fe009807f0e5102e60098729017201fe4c980130e52155403f86c90cd61b7c38786c306c217f429b859301661cac35486e500ba1c5205cc03909ca00f410080130e52137c30b8710805f004c394802f0e3a02e435b85cd1b3502e600987290e4a00bc38e855d09b601fc059872b0dbe01a403380110d3e1c342c280b90e3202a40b9816b175e1c3c0b087f68173004c05988090e5501fe0098725002611f4017871d01661cac240871f0b02202438c83f90e25004e059806900ce01ac036827d00261c243f5807f08fa00bc05c8d7280ff02cc3f587e904da158405f87cf03b601fa05fc0b30fd61c2405ccd9b0137) (ReplayFast.packedGroup 6 0x14140018037055613242a68add168e021c1708119086a037429383d3169a0bec7308b09036627c459b8471039637bc02485dd0d86016430f8cfd113a3534246456b888a111c0d281b707d20f7c4c544e380060df45a442d585ba09ca15ec0030b262d1a139c0030ad62d420c9c19f08ca01440268445088e1e9c3e387d308e60b52088c003006e2b845a98b010326021c08882e30bfe09ca06bc0d705f20af2249c19f00a2013400184450a8a124c27181d28b2f0c5c5a1459387022aba2b5c37d1695152e2b5800285af000c16b82df16650446088811715491506445831480b3000c15585470a9a152c222854103b201622b5c37d070a2ab22b1c08715b2030c5684545800611143b382b30f41107e59f841f15b9054656e8acb02a22afa286c46b0f4513460c187b709021ee2232c06500c6126a087c46515a6043c55a4465821a045c55b41c9875e07220dfc1bf08c9023e04784d0858f0b641638dc30699126669182cc88db15b46c48596841b0b7c106834e8217042c23644178c1218620ffce3b082d07d60fa81ff09a10ad61d18051056901b6286806c86630cc424c856a851b0a3445d450d86660cd45ee446788ce158a236c0db00890d0643a826b11650cc624c88a88583099c13688f4851b221c004887684df13c4241826e83d325d412388e0837b213450641a58a8a293a08dc82913c9037e21f859d09ae1554241856f10ce0a3436586c90d2a19bc33580df08da14346f48593037a0b041a0833102361774340860d03ca07a400481a48af308a42bc45db8ab635a2099c5610265170e25e84c50a510ece2738c4c83930ecc4dd41bf837e072464e45b38766201a243c3e307230ebc1d989828563121c15883908b5712f4262852c89c70f941f1877e88d3138c234459b8a4e18022c3c159182512fe25f84c70a59139e0af8c20832f065c0c4438b871627f420589d0849f139c127457f9802334228ec38518150d6e185835a845b0f9411644238a4a2622210cb511696108c5704415882a1082213c55f10cd105e20b84268413171410444218842107420f8cf08843322420d8c84860301dc180441983da00b220bc751191610846434415882a106420b8c828a2b145428e457d897a1314297419380060aac5788b01115e236c0c945758b0e212218ec003063a0c5c53c453387b60f8c4c841c5898212ec0e285288a4b000c15580a104d1147628e84d08a233104624846b185d00a6288802901ce1492298c2fd05f214b2285c2f50c05138600182e305ae2ce2259c0bf0c86343224cc26b04da21ca249c7b705661db2247c21f044201ea245c98d05662872234c5f50a59119e19a8333174d0e4e1c98bac88c305845d1440997a630fc0ae8c5e8593195c16441a78812069c0ac8530860f04e4183445988b22d421a4c0d10691116613c89888167154405941d183a2088a204c12f08b10e4626d8498847b0fec1c841cf8b0608f20c0c1cf030104de2738136807b139c01e43fd8ac2184a1c9c15902b62e2a1b7c36f07f611fa035c06b0f820f7c3d643239b920a841d542ef97ce0cd467a42d185de0b3212dcc3502c62f1204cc575013106ce1fe81b308060ffc4dd41b3938a10244f7416d82da31540af8c2a82db0554302414783ce36c468040999352268a01cc5f70071010e4b583df12ed00e61de8043024e15f401c81470d7900e61de857d0086049c35e8043024e0f0c17a857d0a0a371c2bf8e6b077a0b4409e811d082637cc2e185ef0726020401c406d813233aa021c06d024639ac2be825b0296010a036c043014215f403681b30a0a095412d40d182b605645c7406d82da0be42be80430366034428280c506be0c8c036416d8afa010c0d98dc70a0a10e40b680c5091501b60a2806d091e0e1429941b38a0a06cc230445588aa2262230c043019a04ac6a1842d0afa371c282857f008603142be85db0b8618c41c283c305ea33a42858cae849f066c23440b7816e030c5df40d18cb2034421c4043849e048c2598042849f17dc127857d00860ef40a7843906aa344436b861717060a541a4424f808604ac12784e0878b166c61443499856058c5d840438bee010a12ac2f90ff9010e282804305f216041af404380861a242be8dc70a0a15fc2be825500861604688849284b710e41de404384aa15f46e3850505a20d240918e350d8e0f14720824d04b6095c021857f0b56176c08884670b650d262be8dc70a0a15fc2be848b04ab37cc127857d0a0a04ac1e182f504aa0d2418c845512ea224c13684608ca3161414546319886058c5f1462d89ae3994433461797022e7a2fcc42d0be917ce18180108693302467a838519c5026619b8be0807317cc2f785f9063602642f5864d007211541a4460582b2306a259c3c31cd612ca301c2f9064d12ce17a8326891716ac24584f30a1612ca2fcc0bd018602dc5aa44b38966321a270c3c5064d119e2708219052a2d94663846718b513862708c9c8bef14140d945f397c631840ae8c428137026c63144938b560e4c0a8849301ea142c62445e78bce31f22f7cb5d16e6142c5b645e79b6e317a2edcbf5181e142c604415382a62f4a2e1ccf5196e142c67c4533989e14cc0a98151170d12de65b8bf5070a32ba104c4b704122e740ab8c1a8b6716ac1c9815317c51386023825b16ba32bc6548c57037e)) (q (ReplayFast.packedGroup 6 0x48c0818e3506ea0f620c4cc7502b230da0b3c40102a3102c4e1408f93e6023c20389f281ff23f45178009128d038e4a181a9001223ea016c02d056a038c07f4011826a157c11485ad00221b0c25a8692829b07946ed8539045d036e0f4891281670db41ab858b1c460e9416680fd01b501662068058811f103c05940038006023a09bc00303e904b600182588233000c28a4029800600a208bc0031c850446001825c821f000c429409180060242086c0030de1029e00180a68213000c12441058006146207dc0030bd90376001855281b706b418840d783ca342a04cc86b10d221941228098819f041c082802100de02a2012c02500560c3413140bb93e228442008a32816710344d9409d8782134a04cc56f010f13b42ef407d97060f142c88079984a056c0ac8b8880eb10fc24185788027004c2c383b280d706640c44059881e26ea022c04508c23132022c15502b62e52021c2c1068101062a88306806f169c09b401382aa139a005c5490165001e01880ba8007004c032806100160f1c00980990016001c00182ab092601ac134813f1ab9004e00982790016108a009c00b0082004c003812b098212ec1e38d630a61004e3fa8b4d01f6001c0958003055611141e382f9064a2cfc03c81b7068a0cec4ea400b800e000c26084bb006e004c0058013000e05242a54013802601060038149057900de003800305560c94218842d04e5002e217842d001614a42cb80ce8027001c2178b508017111c2228495000e10bc21682fd0389001e22380130016013c0288465000e2b7448f87b90fb20f9c2928772800f1494003800b088e004c222803709a20f8c03a40078016004c04c8007071a0efa01bc00b08ca013402582e0800f119402884e1009a001c0278041000600dc55f8afd166e2d3408681c1053e11ac16485d4801714940218013001601f43ae400b8086002c0098e3b11d6231c56f804506122d02022c4250eb9010e56e80870016004c1de8e3b11d60e343ae804300f60be420f40438006231c5a682e3006e111c2258109024e04b40918aaf16322afc06d81cd008a090412181b515f9002e00980030556010c3ae805904d2002c1f283db0a960aa46ae8445088e28bc0c88481143d002e00182ab00b209a45a38381155e0aa404e800b02a1016600980430eba016403ec3e30006111422383db00fa09e408b407d84f214ca02cc0130eba2b7420e8b468087010c0098b4d04f2108a021c01300060aac021832501ba10843ae40438026010c06e84588087004c393875c8027151c2a6801300b201f400184450132035c1a9804307d20acc3e640d781321194028804f0006151c260819309c60e3c1be8e09068d02660cf846500a2013c0268447169a2bf459b81d30a19016600985470a9a016403ec85b10bd01d622284470ef61dcc240877080b3000c155832500a201340cf854503a6010c18b837d1679010e0288465033e151402784470ef61dcc1d88e0880270264021805900ea01f417d842b0976130429580d706b2151c2a682f9002639ac0eb850f075634b408840138a8e153c223844b024e048c0fb8013126a044203ec4c90976111c224807d093201f4215854700060aac2a683851566049c73583ab013a002a03ec42b099215341e9807c819f01e42cf40998086111c222849500b210ac1cf81e080eb0164021842b16a1010e02c844708920b4403a811900060aac1928445088e010c56f8ad915ae0c5c199897112de12044ba4079888e111404c89a108e6269a021c4c9098215341e9843900ea046400182ab064a01642a384450976111c021856b0b8214b40d1810f063a0c5c06781f915d211440a683bb07720eac287807912422b241e68a1c829b0fa44f8410f8976130403a84c90a9a0f4c08c800305560c94021856b0a5a10e42e08059088a111c1c2810f1556049c0a683b903ae2ba444584511242267a0a6c1a30006111422381b313e20f7c08bc48b0902262a087c00305560c9408c8075008612ec26084c90a9a0f4c2b5852d0a8210e42e08505010e2bbc02c8413006e072c334810f07760ee40eb81c702ce1762087c50503ee068c264854d07a6000c1558445021e23c44db898a821f13242a683d300060a7c10681b3066612041634043899215341e9800305560c945a08b39062e0ccc021407d8ad6167a03ac11900060aac1928059082600dc26084c90a9a111425d8447073e125417e852f0ac614142e08e390936068c0dc81d507a601d456c8acf05be0c5c0e580470cd2192c2ec810f04062b5c14f8333058a0ffc4b5407585e2016417e849b03aa06e403a8447088a12541cf8e390a0a0464209831505ae15342b180030a8e0f0c1d5838509960534005831d00fa0b3c0018037069e19a433385d90bc6045c71b8a748233016456e8087023210e416a820302b22afa16ac003167e0b7c2098b37053e0ccc16a85050b820d340d186690c96103416242d5967e0ccc5a6800305560c941d68413088a111c0d282d501320acc4eb888d13a50b56001829f088a06a4163848113a904662228447073e0bf45848e39052a2c6202cc00304e60b542e08059086a0d4c2938e61023213242a683d30346000c222844707060df45838295036627c423683df09ea122a170cac102ae2a520e5c317069d04661be8ada80b309cc16a85c10346) (q (ReplayFast.packedGroup 6 0x6600e80190b62012c02680670411007600e804f00321cec1fb8746803b013c0978019003e017c03280611bda1b4436d8d4d00ae0d8c2d88051003a069407b82890aea3a2c05c87a080c300641fd871a80af00641fd87b8809f007c025804d009e06b4216805588560d22027c057003100fe00c8769037a067a019c019071a015a00dc79b07be1eaa00cc033000206dc0198001010a007c03081b30b82018402f81730036006402a85c100c6018413e801f0a42017c027804d00ca0d74185803f0b0a39ec130403f80c2017c2e08173007d015609d8190807f018c030827b0096013403e81c0806701b402a80fb003e0ce443d8051009e012c026810b039a135c1ce803f00661b8437e86e70ac208a42ae8db908fa0572085c0990fc61ecc3aa87070f2e085c31940fb81f6355207bc051009e03da036c06d009600fc0e3879680db01b4025803f036a1e2a036c3e500d903de2488478810b007c02f806506c501b6025801f00c20134310873e80ab07143cc401f80da072c0ea806d00aa074c0e681d70066017c03182230062086c10c86ed0dba13bc26b859d009600fc030804f0036007c026806505720fa40bd8b4f19ea328c6238ce70d961b0c1a182af062633f43408d4f01e602140bc8c0d01ee042a0eac051009607520ebc1cd00661c1a0e9c06d0396012c02881d303ab11543cc41d39b9e0144036804b080e11543c341cd8f22012c01f80a30e01072e02a806d039621ec3c6806300ca1274028804f0096013401f81630a21072e028804b08a90156036804b00a211543cb803f009a072c0e6805d0f3201540b181bd07d2311a0e6c06100ca0f0c21941cb80a2012c22a879300c201440268065078e1b941d18c4519de0e543c241c781461c1a0e2c04b007e028c385415d82ba14420e0c06300c209ec025804d0e6204fc5c141bf842632f2036c06d0fe601b40df8067009a012c0d3878b0036006409d888907ea1e120dfc06d080a0fe43d6888908161e720dac0a30ded01b603687ef081e06d2036c1b500a2012c0df83e500d906fe3ae81b5081e00020dec051009a06b41b68e3f0e6e0eac3bd82470b161cb20dac7990f2e06d43c581bd0f0e015c025804d035a38fc217876107d20e4a0dec799079201520dac799036a104c0308065078e06b20dbc7c307f21e620dac3f30f090696028804f09fe39ba0c8c04b009a069a019c50500be018c10b803283132e940ad8159170d06062078a6082a71244312413f84d6099c07a413d9c221d72084c051004a0b4a068c3d707aa13142a485b681331fcc6e3867f0212140404c8961125e1e9449d869712c9026608484c507ae1fcc1e985491ab604bc2a885431b8e0dcc33f82d30d3a04f404c80d104ca04fc130818104ee069424a8be902c6312209fc67f0322397421b40d187ae356c33f829901a205940c884368133191c32186950c6a0a1404c40d181a20a6209ec27510fa0f040de8cc9072a30da084c7f30cfe169c2db85bd0a7e15242c2810907aa21f41e0814103110496280810c823f2214205888281f7194434140f581f634ec45d80f50cfe0ea207ac0f5030634d400040fb9a6a235207ac3f91151033663c8557187503260b583ec818f31d405bc15518b502c663e815318bd02be07d839b0d8d022e26f85f28093039c6e8403f809a2e3c0248141007d01260268348807f057c5ce4033844600c6024803f011631b4019803108be031c092817280672fd40458c6d0062012422f80c7007e350c0198cb6809332dc0458c6d027a2fd401f837f0d7232d2019c37f196900c66968bf5023e00fc27d8187177e32b41038e530c4203347028cb316ba32a4089803318ae1b0465b8257037e00c471d8cb48067047c01f84fb040e18846598bbf019a2d7401985e5036900ce6968bf5195a00fc7298e051952044c103811f0c4232cc05784fb030e00cc2f880c91ada32e464884b708ba386a018c0b10062362c72a403f995a01240e08c311a5a2fd4089803f1951012607a81b7196a10b465981c1186207141cc8cb106660b640248cb70826071c62b813d1a1e2fd4019851f016e32b460f8257037e04fc74e41c7838230c40db8cb5038a0e64658838d085a32cc65b841302c22efc6fc80c516b907160e08c310112315c715802102c2391c5df41b7836e07145fa413f863604fa0e0c0f50382147c0b18bbe827f04fc5ae41c5838a34b461841c5811631b409e81c182be315a07acc6d0117022c0b284f31ab603d2045c08b02aa315c0a18cb517ea06de1bf8cb6836b395465b408b8246056c0aa8bbf18ae039c6f2832f072e0314658838d02b62efc0aa8c5701162d740b5813b07a632dc6d38df9196503ee07d8d3683670be446f41ad809a36820d1c40d033f24544128985033e068c4be898309b61d943b1899305061b2c36486c30d9a1b3c4c3866f0cd60d842e786490b0a3a342fe89810a6e20244bd816b07220f9435f837705620a6c214848904e208541fc834a8347209448a898303461f4444a41a3930a24544c18825042e26040d1847d092225fc2b781ad04da22520d6c5550b2a1adc05f88948347168c44a822904da1a2c719823b0c6e12840c585cb01c214fc150880b1cb215bc4bf419f922a238c00489828007373400140758ade01d2084c10904e906662ad826d08d9064e0f784188323) (ReplayFast.packedGroup 6 0x4540858551021e0b6c229826d1135005e432883f105e115415f801681271fcc6f981871b8e160c33f81650aaa219c36786490f02024c032832306321ba4411801d105501963f98df30d8a131c25c8433077201742c185a502ca03a41cb8399029603742b48065033a080410981330352115441d88a707da24aa099c7f308aa0a6c08580698c861734213400f8012159c1b4800f0ae208a42518068823f16f42dd84c5065501a611481e302661b0c2588e74801f003c3ae800906d2159c03487f31b8e0ed41b4838d120a10fc2bd813309be135c473853d035101a6004822906d2159c0348535121d01a600483690ace0ed2007c00906d2159c00783b507e223b2007c00907ca384436483690b3a0e3420983bd075e15c45a282c2801303d4034800910e6003c205887480d3047c007c0f50ab201a43ae86e502ae223c438800f1b6238420abc0f500d21d7400483f910e501a607a806902ae160c0ac415d87be22320acc7f30c5501a60ac8069081a2212034c407051a000c034415981ea091c0ac8407051a000c1fd887882b303d4123840d10e9055e448800910fd05562c28808828f23cc6f9843a8277000c69283730276051c03681410869051e00180ed0ad21aec02b8d2507760ee40a2819b00ce12a209dc0031c7e349435d80ed00ae037c2b48141028a066c21b843904aa12a2093c23d071503de07b8bcf066e335206dc50501bd02be05780db1d2d046e0938e6a81c71614071410f98b60f3466640bd817a182c28e8ce4809b10e4219857d0b8604ac02640ed9a4a036e02f810e819b06044e3840713d101c62a48dca80bf154411880ed00bd000e03880030d76193c6928da70252051c216828f01d501c6001843108560dcc09d80710a4e34943f9828f1c7e1d146d7840f01b6046c006c3e90019000e00180cd086a343c69240cd80923492001c003019a0b7433f828e819b000c02e828e8007000c05cc1411a49000e21a8e3f0b4e1aec1bc8439097a1314151874500060e4c06680b9081e0c5c06d414786e60db435583a31cbe10ca09dc36d0d560e8c72f843480e338fc69280491a1e01c436041298092343c21b410f8b16043a08ac8bd10ae28bc2898946821722ac4f2883f0a2624ba00fc4d7003d041613688bc81e701bc07940fb8c36053c06280fb1726056c62540fb82c205545d040f982be05845c540f7866a0ccc5e640f19782058462c40ef9736058c60c40e582c62f4206fc2dd0b9103662178d42817b02f43054087810e30ca05ec37f06cd02e661c8bcb02ae31da04bc8b505720bcc219408588f60b2c23b406383da0212023c5a30bb5001e0238006809b018c0268432811704140e8408782c62f02041c08302c2057c5c24083972a058c6094081825a0a2a01ac4ef09e227a200bc56f09b2120c043865b0d0900463c18db11a0500160028011089a0bdc1e4836e802300d40088963013625a44b38485002d00d64488011889a0cfc61384db0559001623784ab002225a400287570eb60202008c005095615941e4808b089e00443618035136211042d6403580221b0c3368661000a022c22884ab031a113c01a82290aca0c0c06c836b07ba31bc05c8387063e02f417487ed0bae178c68c8097010618ba045c01109561a1c22b808a81b30f846a5408b936208a411f4011895617441e489b109b61104008408187ba0acc26e83030aca16b404586cb0d921a34331865f08ae0c8473380b9031a020417380bd1b0d001600280e480a70f7c00840058802168425580df06d6082c1ee80d90aca0c0c02980bd01f21a1c33b89550d1e19cc10780b90102195435286910c920eb419c80f101de1b9421a8d190bc2178c25780050a6e08dc07b400582ca0b9426a8565087a18442c7853b053a142410c85d30bae00140f540f7846a076a077c36b04160f7406c85650606014c05e834505ca03e4343867712aa1a3c33980b901020edc33a85e3012d037e06f80e5895615944d883df09b603944d785ad04da1b241fe866b0a6e1e0a072c4ab13620f7c26d80ef07020392077c0ef135d037e25580f904161a1c33b895507ba0dac06c83030aca014c20d82e5017a34642f5864d080a0d3205cc36b07ba0acc1078115070d02ce1f783f91249026e000809a8127024c4088001102a0fac40940018166208440e87f104da024c4088571103e16741b48001076229646e381470d6a1e9440d843f101207742c288028167024c20688108127207c049809b902a0fe44074093903a026c04985071035026e410880f00022074049881b0aaa371c3d2809b0c760f7c33f8812813720742b780931036135c36586950cde09ba049c093102a0174407840f1041024e04983ef1025024e049881d11ca38fc4064093903a1b3c3248d050fe102160d5819680fb103c4e1407b82d60a6405f8642803300640c9402d803200b2036c0190165009600c80248053006401440678032123a020c0190081019600c849e80c700640d840618032070a02fc01905fd015e00c832880a300641884037803200da026c0190125012e00c82a6807f00640944033803201ea00fce251325007627880de803705645d140198066006400e801f0096013402887ab00ae026c00d83df07d238bc01f40518096007c00c801d00a201341d1842d034d015e025804d0862069a027c56d109d)))) (q (q (ReplayFast.packedGroup 6 0x23418081170a860f52046c16b08ce07245d5816118a101e60308089026e01cc3ae85a500f21052044c01900e6035c14580818c46125c00980cf008901e66d3805b011a0462039c01900c20f541eb8e2f1a4a0dd41878e2b0eba391c05b848700e6305c0b18b9880e7057c0b08b888033050400c80730eba018420a88f300f20e4c1f285b2803301cc3ae806101ce02246f2807700de0dcc20a835d00320492039c06101ae1694311836d02ea09fc073808100e601bc3608101025a15a40a985728103035c311806102ea0db413f875d0b4a081c04886070101024618585fb0829018607c83bd1c76038417e8e6d024604ac03086291b46069a030c36d0b060eac09480d70c46169404883d3061a3694099806101b903861de80d70c46160c2d2813f021a0ef435d8e3b077a0db4187830d05460c240a881f700c2038406ec56901b904fe1de836d099e0f4a07cc0d70d8a0ef2030c061051503be07789bd01f104de2c28136823f369c0a3401b80362e140ad8c20815f095c05782bb0ad1010e1c980430959007e2768483003d013e52383ef1465010e1c28188801f08a42b0804e801304fc0aa887d001209b446e800f0086160c145811e82ab1a84207833080570554015404d809a00aa092c1250055055e1b8802a82a7054c015406d80da00aa0a8c5ab0055052e234802a829312fc01541478afa00aa08cc1190055019e033802a807b00f4015405d80ba00aa086c10d00550146028802a827b39a401541379aaa00aa099c491005504be291802a8253146c01540e38a2e00aa06bc5010055035627f802a81a7139401540c78a0a0d8a060c221005502c6293802a81470d4c015409986b200aa045c21f005501f643083f91081017e02f804080eb1fcc261402d8b1600b2018c5a300e900ae01583fb0b6a026401583e5082601f40a080d309f600c203ec02b02d602641f28c8c805700ac03e80d48057031c01586af128500ae06b82250eba00ac097809d018e038c4e184fd0146079406b806b0b4a01f404c828b117202c434586390c6e1b4430a83510d9e0844510817b0342140c7378233131e345c09b8e808057035c0b380d70eba1fcc04c8057098600ac01180ad0116025c09480c1049e04cc05188a6826702641f48bd90566102c4ea4129881625ca045c75d0fe6015c1d3869d0b4a372c2a8830b0056373c05083550822066c15d808b1095035e3ae80c70fe601f404c89ed126e015c04e802b025e371c34e8845140626e427b81e5014604a41f4819f0616372c2a880d70c72185410881a101420aec20840d781ae22c2094c07d0eba1fcc06389ed108a26e40518057004602b45f340c78132092c0ca407d8132031c03e81291c7e23444d6817b0d860d844b188d31bd904a603e80c7106d01f63ae8407027601f2029c13500a608a425384a5050e18f418240c78eba1fcc0d486c5098a005c03586bb051602f4136817e817b02f46ad8349049a31d40ad8bc8817b05b412680c68133026405e8a2a813304a453386af119e02644348a41019206a2094ca0907f604ec520411f80d616fa087c56d0aee016207cc40b1421005e00b806a81ab1ef406a40ef937a27a2076c417043903a62c4847480e31fcc03885b681cb1314267858b07560e941dc8da5035e116a06fc0e518790356505840b13c5034e623815f18c503465e8816118b902de07c80ee80ff04a41a4405980fe016204ac3df03bd01fe04a8939108e01fc12083cf140a010c115407f80fe24e4423812f050a1b4436780b70c3a23d205bca0d084e06a204ec7f301a101fe03f80958fe6060c1fc89ba80ff03d449c8a0d00fe23d413a8043016e12ca03fc939141a16146aa884700fe06a2049c3e503bd016602c8a0e80d71fcc1bd806b0a0216e404986891ab637cc2f3406b81a601ac3f9837b013a0252069c7f300d602f41ef8cdc817b10144f040b1928608a445c406b8fe639043f9837b0072051c03540938fe60dec035c06b0282024a04ec7f3023d02560a889ec81270274058406b816237d42044015802a248c049806b0276068a00ac015033e102c4894015802a024e48b840512250056049891d002a1aea049c583101201ae48c83f912250056282806b01be14141ad830b002a131436280390eba33cc2438cf480d713143f985bd0ca216da034c0ed0005019645f894900ca079442c4065929201940c582810c6e189c15b8a3080cb2524519856105021b441b086cf0c82079c51685a900ca137c26789951b8a0d4c09e4065946615842d484df132a028451881bf031d018e116899d07d2291a00dc1630035012e025806319a60dfc5ff406387020df4601404b8afe336201fc23100c5005e3f9828b002e37cc6e38583086607c412b82530b061fcc6e3843303e2035436284c5098e12e402e81490282052c04a803f05da0d7c1968d2b0742012c03582a4807f1fcc21982f3017900c6631816117cd005e3f9867f085a37cc02e8017007e00c40be403f92c2250c49583df05dd00c60b2805d0fe619fc00b81a900620fb445c403183ca017400b8405040a278200bc7f30cfe00c400b828a806305944028031107a101442a403180d21e0200bc05d0fe61b140a585f9077210b46f984eb1b8e160c33f81650126005c10b87810062191c32280d3007e074434a866f0cd6050403282610ab2) (ReplayFast.packedGroup 6 0x94400888f3005e048402881d9037209046558ca1192e2f440dd80b501d900460008007001e0034090827d03b200140a481570002008c003800f001a048413e81d9001209341288005048203140178cab19b6335c5e88ca1192e0b9c06181bb0c1e193419a834c800f0034696800f000e23cc00c8cab197e0a546b380d0800f000400c8005001e04f46558cbf19b6335c11c8c03052a0354173813103fa044c6b38ca116ce001c62e400f801a003c000801f02e2034c00c80ab002e000400f8b2301c6000c01480d0801f003c00f8001086a02c421b400f8002007c006800f02460ee4033400f801a048c6f2811d03f50036007800d018a37cc05680ab029e0084079400f9ab6003600c80de801300e4006800904ea003c00880f0801f003c000800d001209d400280c5029632fc65d801d16bd003e00686b3003e002413a8013008a020c0078cc08027002413a8011803e021c0248d0f0869003e0b880d901a2186c6a88bf6801b003c13a8009001a147c024825b0002007c00180a300160fa4021400d801e0034000801f0132344403f400d803e000400180a3001609d402180b105160032007c039003e002413a800f08623302007c00904ea03ec0094005803e00b409d8005001e00540198035012a00da007c01f000a00b409d8818800b00b4002801f0276010a002c47d000a15b41c4800f0d6a33f42f4809a800b007c000802d0276012c00880250266101400240258ade101401f4011803e0004016813b009611f4008878300161adc05185cd132637bc6cd8dc5014212841e5804d008e04bc012402d803e000c0204025807a0092015c3e10095005e00c8cdc802b00ac00a80170eb9005600a802b805604ec00f402b8056101401640238826007a002c031000a008a00dc407128d005e00b801a802b005c00a404b802e0192021c0170199001600b80048083005c047403f802e277201cc017052500de00b886c806b005c4b34033802e28c2018c017139100b600b89e88057005c5194027802e22b2012c01712ad008e00b89d8803f007c01181411a4a005c0934023802e1714011829101d5008e00b801f0b8a0004359811f00460f641b6812680471d7468880cb03fd007e00b836e8033005c1484001803e000400c83fb0006141c0c1401f800200642038507102d000600c8001081e0fec00f813b139d007e2d880cc8003006400f825f0db21b5436d86150c6a1924000888f08c61ffa000c25f0db6192413682970532085c0b583d10002254200fc0f512ca0d9402c401d8636002a00cc017003a006449884050006019200ec01d003e157c0b48800803f007426b8561045236e409a80650006006200ec96911ae29a4289886e8033007400c8a47003e38bc027401f82d6171c0a1814117e232341c2837f07b631fc645806505ea38ec0638dce803b0074005855f10ce1b0c1b0801f1192254c0298ded0b1a019200fc55f001611fc6e78e8305e6007c1528dca803f02842748dcf006e0ce426384eb0c5a084c100819b00ad007626b83e90b5e1b3c324875d02d61e0403e401b94220fc44f44019801600641a28413002e171c726806319e9006600b8035002e291c4b4800b09b2006409d8a33095e19e433e86d1029a21ba00cc01701dd005600180ba8017005400580171361005600a8017001626bc44f826d00f6267400c819f0276092c4ca4019802e002c4d7889f04da02fc2cc400b80160054203840d033e04ec41389910886225a005c3fb0c7d000e00180b90006015c0138e2b003a008c72381410522020a001c00301b60062001c01900161aec267806906e6015c001836d0ad2039407e801b086a0ee401f80330336019c04f81568037000c215806c8033002c21b86bb00ae000c034856906da039421c8da71a4a009c02f85a7015e03aa005c00b00ae008c00f805b0036006402b8023003e016c0058054803f10e43f980570046002c05682910035002e0058057004e3a5c00cc4370fe60a42005c11d00ae009c08181071d2e10d421b802300de02a403b83730b3600640058dcb0572012a00cc045067a06140a2815710962aa200bc017003200740128115080a042a00bc019004a1fcc00e802d09ae157c2d486cb0cde007c00b8dc7013635ac3d2401f8032009426b855f0b521b3c324801d005a00e401287f31b8e10dc219816506721e0414c801f04da1fe200ec02500ea0074034803880331d74015801900620fbc02083f9114101061f7807b04da024c42a403187de22f442b80c9145d00ae0188019803200ac052875c806302cc3ae401d8fe602740a08436802f00b400e813500821fcc0e78017086e140c1d685590062135c6de840502ba2292018c40513b622ac1b58030808300741f7875c803b00b400e80ff138e01041fc8a1880831fcc0358017020a02f200ec02d0ab200740b48834803b00b400e83f90eb900760e785030082214437a86f3003901062ac8168805b20140bb802d00a603d2016c55f02d22152015c5c501b60062012c7f3026e0a2c035401981ae00643f9807100ba00ac01284370b0202743638373012e10e4688811b0085009600c81410139006603080d70032009403980810112010403c81a704ae02141b68111027215a415d802c810b035c00c80730102022403c81a704ae161471780250eba01842d280850212)) (q (ReplayFast.packedGroup 3 0x10d41d6800d0006010c27c819900210026000801f000a002c0518dc502a2022c06080d3098a133405380030086001c050832702de006417580f700120f7c49240098002007c004800b01463714262800502a2030404580a1064e05bc17580e9001a000c02185610452101c01d884e801b007c00380030026010a005c01f0006001c005800d00560052006c01f0016000c0038017045200341f084df0506354c36188550ada089a006c01f00060034201800e802f007c001801b000e0fa4005401387be012a008c3df1289003642b800d128d003e41f892f08862792006c443145d001e00f800100120034003824d001e) (q (ReplayFast.packedGroup 1 0x9a002c40f0002101c4504001803e000400280030016028c6e280a102a2010c2b0800d001210d428580670776043c0f9801f0002002c05180070012) (ReplayFast.packedGroup 0 0x1f00060004002804b080a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19006 : (runProg 6 (evenMask 217) (s19006,get4 s19006 0) p19006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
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
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h47 h64 h78 h86 h87 h94 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u86 (R u78 Z1534 78) 86) 94)
  have u90 := (R u94 (R u86 (R u78 Z1543 78) 86) 94)
  have u126 := (R u94 (R u86 (R u78 Z1546 78) 86) 94)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19006 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5207 u87 87) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1125 86),(R Z5804 u124 124),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u47 (R u15 Z2414 15) 47),(R Z7140 u31 31),(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,Z3491⟩,⟨⟨(R u1 Z180 1),(R (R Z5328 u90 90) u93 93),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1469 u30 30) u31 31),Z6042,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2668,Z7468,Z2668,Z2668⟩,Z3756⟩,⟨⟨(R Z540 u79 79),Z5495,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u53 Z1874 53),(R Z6446 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2834 117),(R Z4240 u87 87)⟩,⟨⟨(R u65 Z840 65),Z5676,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u42 Z2151 42),Z6905,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z3036 121),Z4510⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5234 u87 87) u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1224 86),Z5828,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2465,(R Z7193 u31 31),Z2465,Z2465⟩,Z3560⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z5365 u90 90) u103 103),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u65 Z1689 65),Z6118,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2722 53),(R (R Z7601 u31 31) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3826⟩,⟨⟨(R u68 Z580 68),(R (R Z5530 u93 93) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1949,(R Z6570 u31 31),Z1949,Z1949⟩,Z2902,(R Z4298 u90 90)⟩,⟨⟨Z917,Z5694,Z917,Z917⟩,⟨(R Z2236 u111 111),Z6935,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u57 (R u53 Z3122 53) 57),Z4600⟩⟩,⟨⟨⟨Z88,(R (R Z5267 u87 87) u103 103),Z88,Z88⟩,⟨Z1341,(R Z5848 u126 126),Z1341,Z1341⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7277 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3614⟩,⟨⟨(R u4 Z352 4),(R Z5397 u90 90),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1771,Z6226,Z1771,Z1771⟩,⟨(R u117 Z2742 117),(R (R Z7704 u31 31) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3868⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z5561 u93 93),(R u94 (R u78 Z681 78) 94),(R u94 (R u78 Z681 78) 94)⟩,⟨Z2040,Z6666,Z2040,Z2040⟩,(R u121 Z2932 121),(R Z4390 u93 93)⟩,⟨⟨(R u4 Z980 4),(R Z5725 u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6983 u31 31),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3298,(R Z4668 u126 126)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5297 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1391,(R Z5868 u126 126),Z1391,Z1391⟩,⟨Z2607,(R Z7387 u64 64),Z2607,Z2607⟩,Z3671⟩,⟨⟨(R u1 Z404 1),(R Z5443 u103 103),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u4 Z1833 4),(R Z6346 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2780 117),Z7801,(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R (R Z4192 u87 87) u90 90)⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R Z5582 u93 93) u126 126),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R Z2080 u103 103),Z6831,(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u57 Z2953 57),(R Z4472 u103 103)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5748 u103 103) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2356,(R Z7023 u110 110),Z2356,Z2356⟩,Z3372,(R Z4714 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5217 u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1151 u31 31),(R Z5812 u126 126),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u47 Z2418 47),(R Z7162 u64 64),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3501⟩,⟨⟨(R u65 Z206 65),(R (R Z5333 u90 90) u93 93),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1473 u31 31),Z6058,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2681,(R Z7479 u110 110),Z2681,Z2681⟩,Z3776⟩,⟨⟨Z546,(R Z5504 u126 126),Z546,Z546⟩,⟨(R u117 Z1903 117),(R Z6478 u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2869,(R Z4250 u87 87)⟩,⟨⟨Z859,Z5680,Z859,Z859⟩,⟨(R u42 Z2159 42),Z6912,(R u42 Z2159 42),(R u42 Z2159 42)⟩,(R u121 Z3040 121),(R Z4526 u103 103)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5251 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),(R Z5832 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2480 u64 64),Z7200,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3574⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z5370 u90 90) u103 103) u124 124),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u65 Z1700 65),Z6142,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2726 53),(R Z7642 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3830⟩,⟨⟨(R u68 Z589 68),(R (R Z5537 u93 93) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1973,Z6606,Z1973,Z1973⟩,Z2906,(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z942,(R Z5699 u124 124),Z942,Z942⟩,⟨(R Z2240 u111 111),Z6940,(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R Z3180 u30 30) u64 64),(R Z4614 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5283 u87 87) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1368,(R Z5854 u124 124),Z1368,Z1368⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7292 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3619⟩,⟨⟨(R u68 Z366 68),(R Z5402 u90 90),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1789,Z6270,Z1789,Z1789⟩,⟨(R u117 Z2747 117),(R Z7717 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3876⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z5565 u93 93),(R u94 (R u78 Z690 78) 94),(R u94 (R u78 Z690 78) 94)⟩,⟨Z2052,Z6682,Z2052,Z2052⟩,(R u121 Z2937 121),(R Z4398 u93 93)⟩,⟨⟨(R u4 Z987 4),(R Z5731 u103 103),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2295,(R Z6991 u64 64),Z2295,Z2295⟩,(R (R (R Z3316 u96 96) u124 124) u126 126),(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5308 u87 87) u126 126),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1398,(R (R Z5872 u124 124) u126 126),Z1398,Z1398⟩,⟨Z2611,(R Z7410 u64 64),Z2611,Z2611⟩,Z3691⟩,⟨⟨(R u65 Z427 65),Z5453,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u4 Z1838 4),Z6378,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z7817 u64 64),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,(R Z4205 u87 87)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R (R Z5586 u93 93) u126 126),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z6862 u64 64),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R (R (R (R Z2998 u90 90) u106 106) u124 124) u126 126),Z4484⟩,⟨⟨(R u53 Z1041 53),(R (R Z5752 u103 103) u126 126),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u42 Z2365 42),(R Z7036 u64 64),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3378,(R Z4726 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5226 u87 87) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1155 u31 31),(R Z5816 u126 126),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u47 Z2422 47),Z7173,(R u47 Z2422 47),(R u47 Z2422 47)⟩,Z3517⟩,⟨⟨(R u65 Z218 65),(R (R Z5339 u90 90) u93 93),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u96 96),Z6082,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u96 96),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u96 96)⟩,⟨Z2693,(R Z7511 u64 64),Z2693,Z2693⟩,Z3783⟩,⟨⟨(R u4 Z557 4),(R Z5508 u126 126),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1924,(R Z6498 u31 31),Z1924,Z1924⟩,(R Z2883 u64 64),(R Z4266 u90 90)⟩,⟨⟨(R Z887 u22 22),(R Z5684 u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u47 Z2196 47),Z6917,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3072,(R Z4540 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5257 u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1276 121),(R Z5836 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2500,(R Z7237 u64 64),Z2500,Z2500⟩,Z3585⟩,⟨⟨(R u4 Z335 4),(R Z5386 u90 90),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u42 Z1726 42),Z6162,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u53 Z2732 53),(R Z7672 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3841⟩,⟨⟨(R u15 Z612 15),(R (R Z5541 u93 93) u103 103),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1978,(R Z6626 u64 64),Z1978,Z1978⟩,(R u57 Z2914 57),(R Z4360 u124 124)⟩,⟨⟨(R Z964 u87 87),(R Z5707 u126 126),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u42 Z2245 42),(R Z6945 u64 64),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3211,(R Z4638 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5287 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1375,Z5859,Z1375,Z1375⟩,⟨Z2576,Z7302,Z2576,Z2576⟩,Z3637⟩,⟨⟨(R u68 Z373 68),(R Z5414 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1816 u103 103),Z6302,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2752 117),(R Z7771 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3880⟩,⟨⟨(R u15 Z706 15),(R (R Z5570 u93 93) u126 126),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z2067,(R (R Z6698 u64 64) u110 110),Z2067,Z2067⟩,(R u121 Z2944 121),(R (R Z4412 u93 93) u124 124)⟩,⟨⟨(R u68 Z1002 68),(R Z5737 u103 103),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2320,(R (R Z7005 u31 31) u110 110),Z2320,Z2320⟩,Z3339,Z4692⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5313 u90 90) u93 93),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u32 Z1413 32),Z5966,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2649,Z7436,Z2649,Z2649⟩,Z3712⟩,⟨⟨(R Z461 u14 14),Z5474,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u68 Z1854 68),(R Z6398 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2809 53),(R Z7833 u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R Z4218 u87 87)⟩,⟨⟨(R u78 Z799 78),(R Z5658 u103 103),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u121 Z2125 121),(R (R Z6880 u64 64) u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3002 57),Z4492⟩,⟨⟨(R u94 (R u86 Z1104 86) 94),(R Z5794 u126 126),(R u94 (R u86 Z1104 86) 94),(R u94 (R u86 Z1104 86) 94)⟩,⟨(R u47 Z2406 47),(R Z7081 u64 64),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3415,(R (R (R Z5194 u87 87) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5230 u87 87) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1200 32),(R Z5821 u126 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u47 Z2458 47),(R Z7184 u110 110),(R u47 Z2458 47),(R u47 Z2458 47)⟩,Z3547⟩,⟨⟨(R Z250 u14 14),(R Z5356 u90 90),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R Z6100 u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2715,Z7540,Z2715,Z2715⟩,Z3801⟩,⟨⟨(R u4 Z564 4),(R Z5525 u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1937,(R Z6518 u110 110),Z1937,Z1937⟩,Z2895,(R Z4286 u90 90)⟩,⟨⟨Z894,(R Z5690 u124 124),Z894,Z894⟩,⟨Z2224,Z6927,Z2224,Z2224⟩,Z3076,(R Z4552 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5263 u87 87) u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1302,(R Z5840 u124 124),Z1302,Z1302⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7257 u31 31),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3594⟩,⟨⟨(R u4 Z345 4),(R Z5393 u90 90),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1760 u106 106),Z6202,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2737 117),(R Z7687 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3860⟩,⟨⟨(R u78 Z634 78),(R (R Z5556 u93 93) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z2030,Z6646,Z2030,Z2030⟩,(R u57 Z2927 57),(R (R Z4378 u93 93) u103 103)⟩,⟨⟨Z970,(R Z5721 u103 103),Z970,Z970⟩,⟨Z2273,Z6965,Z2273,Z2273⟩,Z3259,Z4656⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5291 u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1386,(R Z5864 u126 126),Z1386,Z1386⟩,⟨Z2600,(R Z7344 u31 31),Z2600,Z2600⟩,Z3645⟩,⟨⟨Z387,(R Z5424 u93 93),Z387,Z387⟩,⟨(R u4 Z1825 4),Z6326,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2756 53),(R (R Z7787 u31 31) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3884⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R Z5577 u93 93),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z2076,Z6740,Z2076,Z2076⟩,(R u57 (R u42 Z2949 42) 57),(R Z4418 u93 93)⟩,⟨⟨(R u68 Z1010 68),(R Z5742 u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2346 u110 110),(R Z7012 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3353,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5320 u90 90),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1444 u90 90) u124 124),Z6006,(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨Z2662,(R Z7455 u31 31),Z2662,Z2662⟩,Z3738⟩,⟨⟨(R u15 Z506 15),Z5481,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R u68 Z1862 68),Z6426,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2820 53),(R (R Z7851 u64 64) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4230 u87 87)⟩,⟨⟨(R u1 Z823 1),(R Z5662 u103 103),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u42 Z2140 42),Z6886,(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u57 Z3012 57),(R Z4502 u124 124)⟩,⟨⟨(R u86 Z1114 86),Z5798,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u47 (R u15 Z2410 15) 47),Z7120,(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,Z3424,(R (R Z5203 u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5208 u87 87) u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1130,Z5807,Z1130,Z1130⟩,⟨(R u47 Z2415 47),(R (R Z7141 u31 31) u110 110),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3493⟩,⟨⟨(R u1 Z181 1),(R (R (R Z5329 u90 90) u93 93) u103 103),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1470 u30 30) u31 31),Z6046,(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2671,Z7474,Z2671,Z2671⟩,Z3762⟩,⟨⟨(R Z541 u79 79),Z5498,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u53 Z1879 53),Z6462,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2843 117),(R (R Z4242 u87 87) u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5677 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u42 Z2153 42),Z6906,(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u121 Z3037 121),Z4512⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5247 u87 87) u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5829 u124 124),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2467,Z7194,Z2467,Z2467⟩,Z3563⟩,⟨⟨(R u15 Z301 15),(R (R Z5366 u90 90) u103 103),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u65 Z1692 65),Z6122,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2723 53),(R (R Z7629 u64 64) u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3827⟩,⟨⟨(R u68 Z581 68),(R Z5531 u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1963,(R (R Z6588 u31 31) u110 110),Z1963,Z1963⟩,Z2903,(R Z4300 u90 90)⟩,⟨⟨Z935,(R Z5695 u124 124),Z935,Z935⟩,⟨(R Z2237 u111 111),(R Z6937 u31 31),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u57 (R u53 Z3123 53) 57),Z4604⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5278 u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1349,(R (R Z5850 u124 124) u126 126),Z1349,Z1349⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7282 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3615⟩,⟨⟨(R u4 Z353 4),(R Z5399 u90 90),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1782,Z6234,Z1782,Z1782⟩,⟨(R u117 Z2743 117),Z7706,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3873⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z5562 u93 93),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z2042,(R Z6670 u64 64),Z2042,Z2042⟩,(R u121 Z2933 121),(R Z4392 u93 93)⟩,⟨⟨(R u4 Z982 4),(R Z5728 u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6984,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R (R (R Z3312 u96 96) u124 124) u126 126),Z4672⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5301 u87 87) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1393,(R (R Z5869 u124 124) u126 126),Z1393,Z1393⟩,⟨Z2608,(R (R Z7394 u64 64) u110 110),Z2608,Z2608⟩,Z3675⟩,⟨⟨(R u65 Z415 65),Z5445,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1834 4),Z6350,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2782 117),(R Z7807 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R (R Z4198 u87 87) u93 93)⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5583 u93 93),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R Z2081 u103 103),Z6837,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u57 (R u42 Z2954 42) 57),Z4477⟩,⟨⟨(R u53 Z1036 53),(R Z5749 u103 103),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u42 Z2359 42),(R Z7026 u64 64),(R u42 Z2359 42),(R u42 Z2359 42)⟩,Z3373,(R Z4716 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5220 u87 87) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1152,Z5813,Z1152,Z1152⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z7166 u64 64),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,Z3503⟩,⟨⟨(R u65 Z212 65),(R (R Z5335 u90 90) u93 93),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R (R (R Z1600 u79 79) u87 87) u93 93) u96 96),Z6070,(R (R (R (R Z1600 u79 79) u87 87) u93 93) u96 96),(R (R (R (R Z1600 u79 79) u87 87) u93 93) u96 96)⟩,⟨Z2683,(R Z7482 u64 64),Z2683,Z2683⟩,Z3778⟩,⟨⟨(R u4 Z548 4),Z5505,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u117 Z1905 117),Z6486,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2878,(R Z4252 u87 87)⟩,⟨⟨Z864,Z5681,Z864,Z864⟩,⟨(R u42 Z2161 42),(R Z6913 u110 110),(R u42 Z2161 42),(R u42 Z2161 42)⟩,(R u121 Z3041 121),(R Z4528 u103 103)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5253 u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),(R Z5833 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2497,(R Z7201 u64 64),Z2497,Z2497⟩,Z3575⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z5371 u90 90) u103 103) u126 126),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1712,Z6146,Z1712,Z1712⟩,⟨(R u53 Z2728 53),(R (R Z7656 u31 31) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3833⟩,⟨⟨(R u68 Z590 68),(R (R Z5538 u93 93) u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1974 u110 110),Z6610,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z2907,(R Z4310 u90 90)⟩,⟨⟨Z945,(R Z5702 u124 124),Z945,Z945⟩,⟨(R Z2241 u111 111),Z6941,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3181 u30 30) u64 64),(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5284 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1372,(R Z5855 u126 126),Z1372,Z1372⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7296,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩,⟨⟨(R u68 Z367 68),(R Z5407 u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1813 u103 103),(R Z6278 u110 110),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2748 117),(R Z7726 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3877⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z5567 u93 93),(R u94 (R u78 Z692 78) 94),(R u94 (R u78 Z692 78) 94)⟩,⟨Z2053,(R Z6686 u64 64),Z2053,Z2053⟩,(R u121 Z2939 121),(R Z4406 u93 93)⟩,⟨⟨(R u4 Z989 4),(R Z5734 u103 103),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u47 Z2296 47),(R Z7001 u31 31),(R u47 Z2296 47),(R u47 Z2296 47)⟩,Z3317,(R Z4683 u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5310 u87 87) u124 124) u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1401 32),Z5923,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2623,(R Z7422 u64 64),Z2623,Z2623⟩,Z3696⟩,⟨⟨(R u65 Z428 65),(R Z5460 u103 103),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u68 Z1848 68),Z6382,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2806,(R Z7819 u110 110),Z2806,Z2806⟩,(R Z4206 u87 87)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5655 u103 103),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6863,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,Z2999,Z4486⟩,⟨⟨(R Z1044 u22 22),Z5789,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u47 Z2402 47),Z7037,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3380,(R Z4730 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5227 u87 87) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z5818,Z1182,Z1182⟩,⟨Z2454,(R Z7179 u31 31),Z2454,Z2454⟩,Z3538⟩,⟨⟨(R u65 Z219 65),(R (R Z5352 u90 90) u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z6086 u110 110),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2699,Z7520,Z2699,Z2699⟩,Z3784⟩,⟨⟨(R u4 Z560 4),(R (R Z5521 u93 93) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1925,Z6502,Z1925,Z1925⟩,(R Z2885 u64 64),(R (R Z4270 u90 90) u103 103)⟩,⟨⟨Z888,(R Z5685 u126 126),Z888,Z888⟩,⟨Z2198,Z6921,Z2198,Z2198⟩,(R Z3073 u64 64),(R (R Z4544 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5259 u87 87) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1277 121),(R Z5837 u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z7239 u31 31),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3589⟩,⟨⟨(R u4 Z339 4),(R (R Z5387 u90 90) u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u42 Z1729 42),(R Z6166 u64 64),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u53 Z2734 53),(R Z7677 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3854⟩,⟨⟨(R u15 Z614 15),(R Z5552 u93 93),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u47 Z1982 47),Z6630,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u57 Z2918 57),(R Z4364 u126 126)⟩,⟨⟨(R Z966 u87 87),(R Z5717 u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u42 Z2254 42),Z6953,(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R (R Z3233 u31 31) u64 64),(R Z4644 u126 126)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5288 u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1379,(R (R Z5860 u124 124) u126 126),Z1379,Z1379⟩,⟨Z2581,(R Z7303 u110 110),Z2581,Z2581⟩,Z3639⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5415 u90 90) u124 124) u126 126),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1817 u103 103),Z6306,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2753,(R (R Z7772 u31 31) u110 110),Z2753,Z2753⟩,Z3881⟩,⟨⟨(R u15 Z707 15),(R Z5571 u93 93),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z2070,(R Z6710 u64 64),Z2070,Z2070⟩,(R u121 Z2945 121),(R (R Z4414 u93 93) u126 126)⟩,⟨⟨(R u68 Z1004 68),(R Z5738 u103 103),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7008 u31 31) u64 64),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3341,Z4696⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5316 u90 90) u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1418,Z5982,Z1418,Z1418⟩,⟨Z2659,Z7442,Z2659,Z2659⟩,Z3713⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z5477,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u68 Z1857 68),(R Z6414 u31 31),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2810 53),(R Z7836 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4221 u87 87)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5659 u103 103),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u121 Z2126 121),(R Z6883 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3003 57),Z4496⟩,⟨⟨(R u94 (R u86 Z1107 86) 94),Z5795,(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R u47 Z2407 47),Z7112,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3417,(R (R Z5200 u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5231 u87 87) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1202 32),Z5822,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u47 Z2459 47),(R Z7187 u64 64),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3550⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z5358 u90 90),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6102,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2716 u124 124),(R Z7560 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3806⟩,⟨⟨(R u4 Z566 4),(R Z5527 u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1939,Z6526,Z1939,Z1939⟩,Z2896,(R Z4288 u90 90)⟩,⟨⟨(R u86 Z897 86),(R Z5691 u126 126),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z2225,(R Z6928 u110 110),Z2225,Z2225⟩,(R Z3078 u64 64),Z4592⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5264 u87 87) u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1310 u30 30),Z5843,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2506 u110 110),(R Z7259 u31 31),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3595⟩,⟨⟨(R u4 Z346 4),(R (R Z5394 u90 90) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1762 u106 106),Z6206,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2738 117),(R Z7699 u31 31),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3861⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z5557 u93 93) u126 126),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z2032,(R Z6650 u64 64),Z2032,Z2032⟩,(R u57 Z2928 57),(R (R Z4380 u93 93) u103 103)⟩,⟨⟨(R u4 Z973 4),(R (R Z5722 u103 103) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2275,(R Z6970 u64 64),Z2275,Z2275⟩,(R Z3260 u111 111),(R Z4662 u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5294 u87 87),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1387,Z5865,Z1387,Z1387⟩,⟨Z2601,(R Z7352 u64 64),Z2601,Z2601⟩,Z3647⟩,⟨⟨(R u1 Z389 1),(R Z5427 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1827 4),Z6330,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2758 53),(R (R Z7792 u31 31) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3886⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R Z5579 u93 93) u126 126),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R Z2077 u103 103),(R Z6792 u64 64),(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u57 Z2950 57),(R Z4419 u93 93)⟩,⟨⟨(R u68 Z1012 68),(R (R Z5745 u103 103) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u42 Z2349 42),(R Z7015 u64 64),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3355,Z4706⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5323 u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6022,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2665,(R (R Z7457 u31 31) u110 110),Z2665,Z2665⟩,Z3739⟩,⟨⟨Z517,Z5484,Z517,Z517⟩,⟨(R u68 Z1863 68),Z6430,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2821 53),(R Z4234 u87 87)⟩,⟨⟨(R u1 Z825 1),Z5673,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u42 Z2143 42),(R Z6900 u64 64),(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R u57 Z3013 57),(R Z4504 u124 124)⟩,⟨⟨(R u94 (R u86 Z1116 86) 94),(R Z5800 u126 126),(R u94 (R u86 Z1116 86) 94),(R u94 (R u86 Z1116 86) 94)⟩,⟨(R u47 (R u15 Z2411 15) 47),Z7126,(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,Z3430,(R (R Z5204 u87 87) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5213 u87 87),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1135,(R Z5808 u124 124),Z1135,Z1135⟩,⟨(R u47 (R u15 Z2416 15) 47),Z7146,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,Z3495⟩,⟨⟨(R u1 Z187 1),(R (R Z5331 u90 90) u93 93),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R Z1471 u30 30) u31 31),Z6050,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2677,(R Z7475 u110 110),Z2677,Z2677⟩,Z3763⟩,⟨⟨(R Z544 u79 79),(R Z5500 u124 124),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u53 Z1885 53),Z6470,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2859,(R (R Z4246 u87 87) u126 126)⟩,⟨⟨(R u65 Z849 65),(R Z5678 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u42 Z2154 42),(R Z6908 u31 31),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R u121 Z3038 121),(R Z4520 u103 103)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5249 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,(R Z5830 u126 126),Z1235,Z1235⟩,⟨Z2469,Z7197,Z2469,Z2469⟩,Z3564⟩,⟨⟨Z304,(R (R Z5368 u90 90) u103 103),Z304,Z304⟩,⟨(R u65 Z1694 65),Z6126,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2724 53),(R Z7634 u31 31),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3828⟩,⟨⟨(R u68 Z583 68),(R (R Z5534 u93 93) u103 103),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1971 u110 110),(R (R Z6598 u31 31) u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2904,(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z938,Z5697,Z938,Z938⟩,⟨(R Z2238 u111 111),Z6938,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u121 (R u117 Z3142 117) 121),Z4606⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5281 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1363 u31 31),(R Z5851 u124 124),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7286 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3616⟩,⟨⟨(R u68 Z361 68),(R (R Z5400 u90 90) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1787,Z6246,Z1787,Z1787⟩,⟨(R u117 Z2744 117),Z7710,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3874⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z5563 u93 93) u124 124),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z2044,(R Z6673 u110 110),Z2044,Z2044⟩,(R u121 Z2934 121),(R Z4394 u93 93)⟩,⟨⟨(R u4 Z984 4),(R (R Z5729 u103 103) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2293 u124 124),(R Z6988 u110 110),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R (R (R Z3313 u96 96) u124 124) u126 126),Z4676⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5305 u87 87) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1394,(R Z5870 u124 124),Z1394,Z1394⟩,⟨Z2609,(R Z7397 u64 64),Z2609,Z2609⟩,Z3677⟩,⟨⟨(R u65 Z418 65),Z5450,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u4 Z1836 4),Z6370,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z7811 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,(R (R Z4199 u87 87) u93 93)⟩,⟨⟨Z758,(R (R (R Z5584 u93 93) u124 124) u126 126),Z758,Z758⟩,⟨Z2082,(R Z6838 u64 64),Z2082,Z2082⟩,(R u57 Z2955 57),Z4479⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z5750 u103 103) u124 124) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u42 Z2360 42),(R Z7030 u64 64),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3375,Z4718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5223 u87 87) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1153 u31 31),(R (R Z5814 u124 124) u126 126),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u47 (R u15 Z2420 15) 47),(R (R Z7169 u64 64) u110 110),(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,Z3505⟩,⟨⟨(R u65 Z213 65),(R (R Z5336 u90 90) u93 93),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u96 96),Z6074,(R (R (R Z1601 u87 87) u93 93) u96 96),(R (R (R Z1601 u87 87) u93 93) u96 96)⟩,⟨Z2689,(R (R Z7485 u64 64) u110 110),Z2689,Z2689⟩,Z3780⟩,⟨⟨(R u4 Z551 4),(R (R Z5506 u124 124) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u117 Z1914 117),(R Z6490 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z2880 u64 64),(R Z4254 u90 90)⟩,⟨⟨Z879,Z5682,Z879,Z879⟩,⟨Z2189,Z6915,Z2189,Z2189⟩,Z3061,(R Z4536 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5254 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1253 57),Z5834,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2498,Z7209,Z2498,Z2498⟩,Z3577⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z5372 u90 90) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨(R u42 Z1714 42),Z6150,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u53 Z2729 53),(R (R Z7659 u31 31) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3835⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5539 u93 93) u103 103) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1975 u110 110),(R Z6614 u110 110),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2908,Z4324⟩,⟨⟨Z952,Z5704,Z952,Z952⟩,⟨Z2242,(R Z6942 u110 110),Z2242,Z2242⟩,(R Z3183 u30 30),Z4624⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5285 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1373,Z5856,Z1373,Z1373⟩,⟨Z2560,(R Z7298 u31 31),Z2560,Z2560⟩,Z3633⟩,⟨⟨(R u68 Z371 68),(R Z5411 u90 90),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1814 u103 103),Z6294,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2749 117),(R (R Z7729 u64 64) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3878⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z5568 u93 93),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨Z2055,(R Z6694 u110 110),Z2055,Z2055⟩,(R u121 Z2942 121),(R Z4408 u93 93)⟩,⟨⟨(R u4 Z990 4),(R (R Z5735 u103 103) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u47 Z2299 47),(R Z7002 u31 31),(R u47 Z2299 47),(R u47 Z2299 47)⟩,Z3331,(R Z4688 u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5311 u87 87) u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u32 Z1407 32),Z5954,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2634,(R Z7433 u64 64),Z2634,Z2634⟩,Z3707⟩,⟨⟨(R u65 Z430 65),(R (R Z5461 u103 103) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u68 Z1851 68),(R Z6386 u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2807 53),(R Z7822 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4208 u87 87)⟩,⟨⟨(R u32 Z778 32),(R Z5656 u103 103),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u121 Z2121 121),(R Z6873 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3000 57),Z4488⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),Z5792,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u47 Z2403 47),Z7038,(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3382,(R Z4731 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5228 u87 87) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 Z1190 32),Z5819,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u47 Z2455 47),Z7180,(R u47 Z2455 47),(R u47 Z2455 47)⟩,Z3540⟩,⟨⟨Z225,(R Z5354 u90 90),Z225,Z225⟩,⟨(R u32 Z1623 32),Z6094,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2713 u124 124),(R Z7521 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3789⟩,⟨⟨(R u4 Z561 4),(R Z5523 u93 93),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1928,Z6510,Z1928,Z1928⟩,Z2893,(R Z4278 u90 90)⟩,⟨⟨(R Z890 u22 22),Z5686,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u47 Z2207 47),(R Z6923 u31 31),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R Z3074 u64 64),(R (R Z4546 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5260 u87 87) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1291,Z5838,Z1291,Z1291⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z7244 u110 110),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3591⟩,⟨⟨(R u4 Z340 4),(R (R Z5388 u90 90) u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1735,Z6174,Z1735,Z1735⟩,⟨(R u53 Z2735 53),(R Z7681 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3858⟩,⟨⟨(R u15 Z615 15),(R Z5554 u93 93),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u47 Z1986 47),Z6634,(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u57 Z2920 57),(R Z4374 u93 93)⟩,⟨⟨Z967,(R Z5718 u103 103),Z967,Z967⟩,⟨(R u42 Z2256 42),(R Z6958 u64 64),(R u42 Z2256 42),(R u42 Z2256 42)⟩,Z3246,Z4650⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5289 u87 87) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1381,(R Z5861 u124 124),Z1381,Z1381⟩,⟨Z2582,(R Z7306 u64 64),Z2582,Z2582⟩,Z3641⟩,⟨⟨(R u68 Z378 68),(R (R Z5416 u90 90) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1818,Z6318,Z1818,Z1818⟩,⟨(R u53 Z2754 53),(R Z7776 u31 31),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3882⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z5575 u93 93) u126 126),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z2071,Z6719,Z2071,Z2071⟩,(R u57 Z2947 57),(R (R Z4416 u93 93) u126 126)⟩,⟨⟨(R u68 Z1006 68),(R Z5739 u103 103),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7009,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3351,(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5318 u90 90),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z5986,(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨Z2660,(R Z7443 u64 64),Z2660,Z2660⟩,Z3726⟩,⟨⟨Z493,(R Z5478 u124 124),Z493,Z493⟩,⟨(R u68 Z1859 68),Z6418,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2817 53),(R (R Z7839 u64 64) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4223 u87 87)⟩,⟨⟨(R u1 Z814 1),(R (R Z5660 u103 103) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2128 121),Z6884,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3010 57),Z4498⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),Z5796,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z7117 u64 64),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,Z3418,(R (R Z5201 u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5232 u87 87) u93 93) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1205 u22 22),Z5823,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u47 Z2461 47),Z7190,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3553⟩,⟨⟨(R u78 Z263 78),(R Z5359 u90 90),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z6110,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R Z2717 u124 124),(R Z7577 u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3809⟩,⟨⟨(R u68 Z574 68),(R Z5528 u93 93),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1942,(R Z6529 u64 64),Z1942,Z1942⟩,Z2899,(R Z4290 u90 90)⟩,⟨⟨(R u86 Z903 86),Z5692,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2230,(R Z6931 u64 64),Z2230,Z2230⟩,(R u57 (R u53 Z3110 53) 57),Z4596⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5265 u87 87) u103 103) u124 124),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1311 u30 30),(R Z5845 u126 126),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7261 u31 31) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3596⟩,⟨⟨(R u4 Z347 4),(R (R Z5395 u90 90) u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1763 u106 106),Z6214,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2740 117),(R Z7700 u31 31),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3864⟩,⟨⟨(R u78 Z679 78),(R Z5558 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z2033,Z6654,Z2033,Z2033⟩,(R u57 Z2929 57),(R Z4386 u93 93)⟩,⟨⟨(R u4 Z976 4),(R (R Z5723 u103 103) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6976,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R Z3261 u111 111),(R Z4664 u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5295 u87 87) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1389,(R (R Z5866 u124 124) u126 126),Z1389,Z1389⟩,⟨Z2602,(R (R Z7366 u31 31) u110 110),Z2602,Z2602⟩,Z3649⟩,⟨⟨(R u1 Z392 1),(R (R Z5428 u93 93) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u4 Z1828 4),(R Z6334 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2759 53),(R (R (R Z7793 u31 31) u64 64) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3906 u87 87)⟩,⟨⟨(R u15 Z716 15),(R Z5580 u93 93),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z2078 u103 103),(R Z6828 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u57 Z2951 57),(R Z4420 u93 93)⟩,⟨⟨(R u68 Z1013 68),(R Z5746 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u42 Z2353 42),(R Z7018 u110 110),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3357,(R Z4710 u124 124)⟩⟩,⟨⟨⟨Z175,(R (R Z5325 u90 90) u126 126),Z175,Z175⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),Z6030,(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨Z2666,(R (R Z7460 u31 31) u64 64),Z2666,Z2666⟩,Z3741⟩,⟨⟨Z529,(R Z5486 u126 126),Z529,Z529⟩,⟨(R u68 Z1864 68),(R Z6434 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2822 53),(R Z4236 u87 87)⟩,⟨⟨(R u1 Z828 1),Z5674,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u42 Z2147 42),Z6901,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u57 Z3014 57),(R Z4506 u126 126)⟩,⟨⟨(R u94 (R u86 Z1119 86) 94),Z5801,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R u47 Z2412 47),(R Z7127 u64 64),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3483,(R (R (R Z5205 u87 87) u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5214 u87 87),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1136,(R Z5811 u124 124),Z1136,Z1136⟩,⟨(R u47 (R u15 Z2417 15) 47),(R Z7151 u64 64),(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,Z3498⟩,⟨⟨(R u65 Z202 65),(R (R Z5332 u90 90) u93 93),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1472 u30 30),Z6054,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2680,(R Z7478 u64 64),Z2680,Z2680⟩,Z3775⟩,⟨⟨(R Z545 u79 79),Z5502,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u53 Z1888 53),Z6474,(R u53 Z1888 53),(R u53 Z1888 53)⟩,Z2866,(R (R Z4248 u87 87) u126 126)⟩,⟨⟨(R u65 Z851 65),Z5679,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u42 Z2157 42),Z6909,(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R u121 Z3039 121),(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5250 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),Z5831,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2472,(R Z7198 u110 110),Z2472,Z2472⟩,Z3566⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z5369 u90 90) u103 103),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u65 Z1698 65),Z6138,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2725 53),Z7637,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3829⟩,⟨⟨(R u68 Z587 68),(R (R Z5535 u93 93) u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1972 u110 110),Z6602,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2905,(R (R Z4303 u90 90) u124 124)⟩,⟨⟨Z941,Z5698,Z941,Z941⟩,⟨Z2239,Z6939,Z2239,Z2239⟩,(R u121 (R u117 Z3148 117) 121),Z4608⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5282 u87 87) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1364 u31 31),(R Z5852 u126 126),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7289 u64 64) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3617⟩,⟨⟨(R u68 Z365 68),(R (R Z5401 u90 90) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1788,Z6262,Z1788,Z1788⟩,⟨(R u117 Z2745 117),(R Z7711 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3875⟩,⟨⟨(R u78 Z689 78),(R (R Z5564 u93 93) u126 126),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z2050,(R Z6674 u110 110),Z2050,Z2050⟩,(R u121 Z2936 121),(R Z4396 u93 93)⟩,⟨⟨(R u4 Z986 4),(R (R Z5730 u103 103) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6990,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R (R Z3315 u96 96) u124 124),Z4680⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5307 u87 87) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1395 32),(R Z5871 u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2610,Z7400,Z2610,Z2610⟩,Z3690⟩,⟨⟨(R u65 Z424 65),(R Z5451 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u4 Z1837 4),Z6374,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R (R Z7814 u64 64) u110 110),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,(R (R Z4200 u87 87) u93 93)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z5585 u93 93) u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2083,(R (R Z6852 u31 31) u110 110),Z2083,Z2083⟩,(R u57 (R u42 Z2956 42) 57),Z4480⟩,⟨⟨(R u53 Z1039 53),(R (R Z5751 u103 103) u124 124),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2362,(R (R Z7033 u64 64) u110 110),Z2362,Z2362⟩,Z3376,(R (R Z4722 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5224 u87 87) u93 93) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1154 u31 31),(R Z5815 u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u47 (R u15 Z2421 15) 47),(R Z7172 u64 64),(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,Z3506⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5338 u90 90) u93 93) u126 126),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u96 96),Z6078,(R (R (R Z1602 u79 79) u93 93) u96 96),(R (R (R Z1602 u79 79) u93 93) u96 96)⟩,⟨Z2690,(R Z7488 u64 64),Z2690,Z2690⟩,Z3782⟩,⟨⟨(R u4 Z554 4),(R Z5507 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u117 Z1917 117),(R Z6497 u31 31),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2881 u64 64),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R Z885 u22 22),Z5683,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u47 Z2194 47),(R Z6916 u64 64),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3062,(R Z4538 u103 103)⟩⟩,⟨⟨⟨Z35,(R (R Z5256 u87 87) u126 126),Z35,Z35⟩,⟨Z1256,(R (R Z5835 u124 124) u126 126),Z1256,Z1256⟩,⟨Z2499,(R Z7226 u64 64),Z2499,Z2499⟩,Z3579⟩,⟨⟨Z334,(R Z5383 u90 90),Z334,Z334⟩,⟨(R u42 Z1717 42),(R Z6154 u110 110),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R u53 Z2731 53),(R Z7666 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3837⟩,⟨⟨Z599,(R (R (R Z5540 u93 93) u103 103) u126 126),Z599,Z599⟩,⟨(R Z1976 u110 110),Z6622,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z2909,(R Z4358 u124 124)⟩,⟨⟨Z958,(R Z5706 u124 124),Z958,Z958⟩,⟨(R u42 Z2243 42),Z6944,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R (R Z3184 u30 30) u64 64),Z4634⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5286 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1374,(R Z5858 u126 126),Z1374,Z1374⟩,⟨Z2573,Z7299,Z2573,Z2573⟩,Z3635⟩,⟨⟨(R u68 Z372 68),(R (R Z5413 u90 90) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1815,Z6298,Z1815,Z1815⟩,⟨(R u117 Z2751 117),(R Z7732 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3879⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5569 u93 93) u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z2056,(R (R Z6697 u64 64) u110 110),Z2056,Z2056⟩,(R u121 Z2943 121),(R (R Z4410 u93 93) u124 124)⟩,⟨⟨(R u68 Z999 68),(R (R Z5736 u103 103) u126 126),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u47 Z2310 47),(R Z7003 u31 31),(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3337,Z4690⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5312 u87 87) u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1412 32),Z5962,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2635,(R Z7435 u31 31),Z2635,Z2635⟩,Z3710⟩,⟨⟨Z436,(R (R Z5462 u103 103) u126 126),Z436,Z436⟩,⟨(R u68 Z1853 68),Z6394,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2808 53),(R Z7826 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4210 u87 87) u103 103)⟩,⟨⟨(R u78 Z797 78),(R Z5657 u103 103),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u121 Z2123 121),(R Z6877 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3001 57),Z4490⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R Z5793 u124 124),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z7053,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,Z3412,(R Z4732 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5229 u87 87) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1191 32),(R Z5820 u124 124),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u47 Z2456 47),Z7183,(R u47 Z2456 47),(R u47 Z2456 47)⟩,Z3543⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z5355 u90 90),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R Z6098 u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R Z2714 u124 124),(R (R Z7535 u31 31) u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3799⟩,⟨⟨(R u4 Z563 4),(R Z5524 u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1935,Z6514,Z1935,Z1935⟩,Z2894,(R Z4282 u90 90)⟩,⟨⟨(R u86 Z891 86),Z5688,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z2219,Z6924,Z2219,Z2219⟩,(R Z3075 u64 64),(R (R Z4548 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5261 u87 87) u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1296,Z5839,Z1296,Z1296⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7247 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3593⟩,⟨⟨(R u4 Z341 4),(R Z5390 u90 90),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1744,Z6190,Z1744,Z1744⟩,⟨(R u53 Z2736 53),(R (R Z7684 u64 64) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3859⟩,⟨⟨(R u78 Z632 78),(R Z5555 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u47 Z1995 47),(R Z6638 u110 110),(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z2922 57),(R Z4376 u93 93)⟩,⟨⟨(R Z969 u87 87),(R Z5719 u103 103),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2267,Z6964,Z2267,Z2267⟩,(R Z3258 u111 111),Z4652⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5290 u87 87) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1384,(R Z5862 u126 126),Z1384,Z1384⟩,⟨Z2585,(R Z7342 u64 64),Z2585,Z2585⟩,Z3642⟩,⟨⟨(R u68 Z379 68),(R (R Z5417 u90 90) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1822 4),Z6322,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2755 53),(R (R Z7783 u31 31) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3883⟩,⟨⟨(R u15 Z710 15),(R Z5576 u93 93),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z2073,Z6725,Z2073,Z2073⟩,(R u57 Z2948 57),(R Z4417 u93 93)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5740 u103 103) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7010,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3352,(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5319 u90 90),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z5998,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2661,(R Z7453 u31 31),Z2661,Z2661⟩,Z3733⟩,⟨⟨(R u15 Z500 15),(R Z5479 u126 126),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R u68 Z1860 68),Z6422,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),(R (R Z7845 u64 64) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4228 u87 87)⟩,⟨⟨(R u1 Z819 1),(R (R Z5661 u103 103) u126 126),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u42 Z2137 42),Z6885,(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R u57 Z3011 57),Z4500⟩,⟨⟨(R u94 (R u86 Z1113 86) 94),Z5797,(R u94 (R u86 Z1113 86) 94),(R u94 (R u86 Z1113 86) 94)⟩,⟨(R u47 Z2409 47),(R Z7119 u31 31),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3422,(R (R Z5202 u87 87) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5233 u87 87) u93 93) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 Z1221 86),(R Z5826 u126 126),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u47 Z2463 47),Z7191,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3559⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z5362 u90 90),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u1 Z1663 1),Z6114,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2721 53),(R Z7587 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3823⟩,⟨⟨(R u68 Z577 68),(R (R Z5529 u93 93) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1945,(R Z6530 u64 64),Z1945,Z1945⟩,Z2901,(R Z4294 u90 90)⟩,⟨⟨(R Z914 u90 90),Z5693,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2235,Z6934,Z2235,Z2235⟩,(R u57 (R u53 Z3116 53) 57),Z4599⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5266 u87 87) u103 103) u126 126),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1313 u30 30),(R Z5847 u124 124),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7264 u31 31) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3613⟩,⟨⟨(R u4 Z351 4),(R Z5396 u90 90),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1765,(R Z6218 u110 110),Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R (R Z7701 u31 31) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3866⟩,⟨⟨(R u78 Z680 78),(R Z5559 u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z2038,(R Z6658 u110 110),Z2038,Z2038⟩,(R u121 Z2930 121),(R Z4388 u93 93)⟩,⟨⟨(R u4 Z978 4),(R Z5724 u103 103),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2290 u106 106),(R Z6981 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R Z3263 u111 111),(R Z4666 u126 126)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5296 u87 87) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1390,(R Z5867 u124 124),Z1390,Z1390⟩,⟨Z2606,(R (R Z7369 u31 31) u64 64),Z2606,Z2606⟩,Z3651⟩,⟨⟨(R u1 Z395 1),(R (R Z5429 u93 93) u126 126),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u4 Z1831 4),Z6342,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2761 53),Z7797,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z4190 u87 87) u90 90)⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z5581 u93 93) u124 124),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R Z2079 u103 103),(R Z6830 u31 31),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u57 (R u42 Z2952 42) 57),(R Z4470 u103 103)⟩,⟨⟨(R u68 Z1015 68),(R (R Z5747 u103 103) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u42 Z2354 42),(R Z7021 u64 64),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3359,(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5326 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1464,Z6034,Z1464,Z1464⟩,⟨Z2667,(R Z7467 u64 64),Z2667,Z2667⟩,Z3754⟩,⟨⟨Z535,Z5494,Z535,Z535⟩,⟨Z1871,Z6442,Z1871,Z1871⟩,(R u117 Z2833 117),(R Z4238 u87 87)⟩,⟨⟨Z833,Z5675,Z833,Z833⟩,⟨(R u42 Z2149 42),Z6902,(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R u57 Z3015 57),(R Z4508 u126 126)⟩,⟨⟨(R u94 (R u86 Z1122 86) 94),Z5802,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u47 Z2413 47),(R Z7137 u31 31),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3489,(R (R (R Z5206 u87 87) u90 90) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19006 ok19006)
