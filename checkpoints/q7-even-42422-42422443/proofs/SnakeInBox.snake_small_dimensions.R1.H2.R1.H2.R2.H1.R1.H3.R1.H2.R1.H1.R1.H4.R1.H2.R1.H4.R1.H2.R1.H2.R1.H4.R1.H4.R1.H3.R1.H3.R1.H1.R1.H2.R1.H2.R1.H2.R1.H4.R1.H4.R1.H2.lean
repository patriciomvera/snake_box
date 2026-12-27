import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s16508 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1022401787740766228) (lf 286739) (lf 286739)) (lf 97318524477583) (lf 1117015867454570696) (lf 3293511)) (node (node (lf 13758505101) (lf 1022435875957178438) (lf 13758505101) (lf 13758505101)) (lf 31339772813353) (lf 132506789404873) (lf 927840488210939956)) (node (node (lf 12416393367) (lf 103363622961166) (lf 12416393367) (lf 12416393367)) (lf 104466222612640) (lf 9372026984762097385646) (lf 9150395804158429397038)) (node (node (lf 88858040197222780681601030) (lf 8560145018799807512602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1062963875027697804) (lf 1121531563521933528) (lf 15436709990))) (node (node (node (lf 7158066364012550996100) (lf 1044959918186889238) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879702697) (lf 2089167) (lf 3424613)) (node (node (lf 3288604689) (lf 84671790792716) (lf 3288604689) (lf 3288604689)) (lf 11584834534455804051482) (lf 893027) (lf 136348368306230)) (node (node (lf 270363) (lf 6051252713483388846100) (lf 270363) (lf 270363)) (lf 1026930679425286276) (lf 958515) (lf 927840484519755828)) (node (node (lf 7046832169) (lf 7674737335355692335136) (lf 7046832169) (lf 7046832169)) (lf 131405666967695) (lf 3416479) (lf 136353267253326))) (node (node (node (lf 1630343) (lf 1022435873407041568) (lf 1630343) (lf 1630343)) (lf 12148170915) (lf 107598678076773038304280612) (lf 3449251)) (node (node (lf 14161191059) (lf 81373390077966) (lf 14161191059) (lf 14161191059)) (lf 499771) (lf 1071986468854513834) (lf 139651668025470)) (node (node (lf 2214813719) (lf 114359142055956) (lf 2214813719) (lf 2214813719)) (lf 5973286981) (lf 8121131061) (lf 123157785034806)) (node (node (lf 1532075) (lf 127554489745446) (lf 1532075) (lf 1532075)) (lf 132505178579089) (lf 3293463) (lf 131956831289446))) (node (node (node (lf 1253521) (lf 1022425978875985968) (lf 1253521) (lf 1253521)) (lf 103915996881045) (lf 135805324288167) (lf 810743599364210734)) (node (node (lf 83573018345606) (lf 7674566188674247294990) (lf 83573018345606) (lf 83573018345606)) (lf 8523341871) (lf 8523735143) (lf 1035953267547095140)) (node (node (lf 15100813457) (lf 101165136543766) (lf 15100813457) (lf 15100813457)) (lf 5302214723) (lf 17114800375) (lf 1117019159478976566)) (node (node (lf 846773498378748044) (lf 118759872987196) (lf 846773498378748044) (lf 846773498378748044)) (lf 14564384967) (lf 3408183) (lf 1022407284762116108)))) (node (node (node (node (lf 1335429) (lf 1022420479438716948) (lf 1335429) (lf 1335429)) (lf 7010555477762724118670) (lf 1117015867454455960) (lf 3244369)) (node (node (lf 927820697673220230) (lf 1044959922079203408) (lf 927820697673220230) (lf 927820697673220230)) (lf 11511308765289750265880) (lf 136905372803301) (lf 1026919677798285319)) (node (node (lf 14563877013) (lf 108861181181966) (lf 14563877013) (lf 14563877013)) (lf 1597507) (lf 13577312605488510992432) (lf 1144009971319881774)) (node (node (lf 1035920284480454790) (lf 6493992592248802672672) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 44535523106831) (lf 1121531562716496056) (lf 1035945575730430038))) (node (node (node (lf 565253) (lf 1022420479841370138) (lf 565253) (lf 565253)) (lf 1450129) (lf 15101206689) (lf 3424615)) (node (node (lf 10805715087) (lf 96766418878476) (lf 10805715087) (lf 10805715087)) (lf 105016045559963) (lf 614443) (lf 1026922978548154426)) (node (node (lf 221197) (lf 7674566191972782178324) (lf 221197) (lf 221197)) (lf 98531217821732469624815622) (lf 2007251) (lf 8855274923874838855732)) (node (node (lf 12416524455) (lf 114359947362336) (lf 12416524455) (lf 12416524455)) (lf 13893165199) (lf 3211529) (lf 126458199326806))) (node (node (node (lf 598041) (lf 1022413883442593828) (lf 598041) (lf 598041)) (lf 837768498751226002) (lf 128108474179749) (lf 3391869)) (node (node (lf 12013756563) (lf 6936651389728249266190) (lf 12013756563) (lf 12013756563)) (lf 12685107381) (lf 893029) (lf 1835015)) (node (node (lf 4228128791) (lf 7010456384819777716246) (lf 4228128791) (lf 4228128791)) (lf 7047159881) (lf 16712114357) (lf 14362001462)) (node (node (lf 12550758563) (lf 107763951239216) (lf 12550758563) (lf 12550758563)) (lf 8265082710607389065360) (lf 3440927) (lf 139654083887216))) (node (node (node (lf 1646745) (lf 1022421581366280248) (lf 1646745) (lf 1646745)) (lf 9002839869819446395028) (lf 9076870068535266394310) (lf 112161864065070)) (node (node (lf 1253401) (lf 6936723447322287325198) (lf 1253401) (lf 1253401)) (lf 139650796044462) (lf 8523735087) (lf 1117018060839911524)) (node (node (lf 12013838499) (lf 104463671476246) (lf 12013838499) (lf 12013838499)) (lf 1679563) (lf 17114783959) (lf 15033909306)) (node (node (lf 1062952877562298508) (lf 118760007204926) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 14430134423) (lf 3277113) (lf 1022425976460066828)))) (node (node (node (node (lf 1335431) (lf 1044959918052671508) (lf 1335431) (lf 1335431)) (lf 8781505959783715618958) (lf 1843415) (lf 3227993)) (node (node (lf 1187857) (lf 15571116136) (lf 1187857) (lf 1187857)) (lf 16711622837) (lf 136905372803241) (lf 13691297846)) (node (node (lf 1269787) (lf 5903633724897170210836) (lf 1269787) (lf 1269787)) (lf 13624729795) (lf 132506789224625) (lf 117659421818926)) (node (node (lf 2751782949) (lf 7674638256163890004000) (lf 2751782949) (lf 2751782949)) (lf 12322920480632667160590) (lf 210015244697710) (lf 1080990368097239142))) (node (node (node (lf 1613957) (lf 1022407286104293408) (lf 1613957) (lf 1613957)) (lf 16174686353) (lf 843875) (lf 3285391)) (node (node (lf 11879456909) (lf 114358605185036) (lf 11879456909) (lf 11879456909)) (lf 855787295844221098) (lf 1941707) (lf 113263388975182)) (node (node (lf 270357) (lf 6789149498030877360148) (lf 270357) (lf 270357)) (lf 8486466157489772093574) (lf 2023603) (lf 131953475846196)) (node (node (lf 15637749925) (lf 7010591500505180471332) (lf 15637749925) (lf 15637749925)) (lf 1513271052884049936) (lf 3326217) (lf 15436873830))) (node (node (node (lf 1187975) (lf 15235055652) (lf 1187975) (lf 1187975)) (lf 31339638464533) (lf 9003056068993060733092) (lf 3359103)) (node (node (lf 810731505810817156) (lf 82472901722126) (lf 810731505810817156) (lf 810731505810817156)) (lf 4228341815) (lf 15906676941) (lf 15436128358)) (node (node (lf 4228079631) (lf 7010483406417541988374) (lf 4228079631) (lf 4228079631)) (lf 15638012103) (lf 8121147495) (lf 16643981366)) (node (node (lf 12684976269) (lf 127555160834096) (lf 12684976269) (lf 12684976269)) (lf 14430134467) (lf 3195173) (lf 1080989269927788644))) (node (node (node (lf 10403029131) (lf 1022431477239513148) (lf 10403029131) (lf 10403029131)) (lf 34638441930775) (lf 1908841) (lf 963865986695086126)) (node (node (lf 5972893719) (lf 7674638246268285353998) (lf 5972893719) (lf 5972893719)) (lf 12819308721) (lf 16175194319) (lf 1080990363332509798)) (node (node (lf 10773132748219717271556) (lf 118757322850326) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 114912724082829) (lf 66527500640313) (lf 139650460008506)) (node (node (lf 26941189316623) (lf 118761215164496) (lf 26941189316623) (lf 26941189316623)) (lf 66526426882073) (lf 3440955) (lf 1022399588314824718)))) (node (node (node (node (lf 1597579) (lf 1022413882503069718) (lf 1597579) (lf 1597579)) (lf 1369155862660448272) (lf 17114603735) (lf 3318163)) (node (node (lf 5435957263) (lf 81373255860236) (lf 5435957263) (lf 5435957263)) (lf 1116994424494424216) (lf 9150634525732254580904) (lf 15033491510)) (node (node (lf 102264984453258) (lf 7010438369321756573716) (lf 102264984453258) (lf 102264984453258)) (lf 125907840311491) (lf 1085498367919390896) (lf 136351119769646)) (node (node (lf 3288670245) (lf 103364830920736) (lf 3288670245) (lf 3288670245)) (lf 131405666967751) (lf 1720444884563640382) (lf 117661569302606))) (node (node (node (lf 581639) (lf 1022420480244023328) (lf 581639) (lf 581639)) (lf 3959873587) (lf 1859747) (lf 3252619)) (node (node (lf 1543675923) (lf 7010429358823966933006) (lf 1543675923) (lf 1543675923)) (lf 855786745484361882) (lf 1958059) (lf 125358016880740)) (node (node (lf 4093812749) (lf 101165002326036) (lf 4093812749) (lf 4093812749)) (lf 5436416071) (lf 1108019663920054450) (lf 8855473082258443518004)) (node (node (lf 1400875) (lf 96768163708966) (lf 1400875) (lf 1400875)) (lf 123709085556937) (lf 3326229) (lf 126459138850916))) (node (node (node (lf 1187973) (lf 1022431475763118118) (lf 1187973) (lf 1187973)) (lf 101716973740181) (lf 108203214782563847118798918) (lf 3473791)) (node (node (lf 98966248267908) (lf 7969687072256372719630) (lf 98966248267908) (lf 98966248267908)) (lf 8523341883) (lf 7584211047) (lf 16644104312)) (node (node (lf 1288063580033433614) (lf 91269531746326) (lf 1288063580033433614) (lf 1288063580033433614)) (lf 14564335817) (lf 8523800631) (lf 1144031961552699446)) (node (node (lf 15906250893) (lf 104466221613116) (lf 15906250893) (lf 15906250893)) (lf 1761367) (lf 3457327) (lf 1022398488668962828))) (node (node (node (lf 11476787339) (lf 1022431477776384068) (lf 11476787339) (lf 11476787339)) (lf 93696104730989123407855654) (lf 66528037642341) (lf 1116988374025961518)) (node (node (lf 5972959257) (lf 101164599672846) (lf 5972959257) (lf 5972959257)) (lf 12685090977) (lf 16040911023) (lf 1144046255673950320)) (node (node (lf 15369412773) (lf 7010555466210603302938) (lf 15369412773) (lf 15369412773)) (lf 130306155323533) (lf 136905641238745) (lf 13826097230)) (node (lf 91277957943850287122169870) (lf 136903762043081) (lf 3195205) (lf 1022431474152505358))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1022405086275698708) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 105015240155279) (lf 1008925627905540248) (lf 3342663)) (node (node (lf 918813498284261508) (lf 1044959921408114758) (lf 918813498284261508) (lf 918813498284261508)) (lf 66524279136309) (lf 132506789404841) (lf 12080685108)) (node (node (lf 14563877015) (lf 8560145012202737745934) (lf 14563877015) (lf 14563877015)) (lf 104466222547104) (lf 1974385) (lf 9371756733043346669614)) (node (node (lf 88859811120682653817520134) (lf 104463939911706) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1062962225558880396) (lf 1121531563521933496) (lf 16107798640))) (node (node (node (lf 106501) (lf 15234940950) (lf 106501) (lf 106501)) (lf 11879702673) (lf 139653010866382) (lf 3457381)) (node (node (lf 5436088337) (lf 6936696424625011425292) (lf 5436088337) (lf 5436088337)) (lf 11584834534455803985946) (lf 893003) (lf 139646903238710)) (node (node (lf 1812111373) (lf 6789122476433113088020) (lf 1812111373) (lf 1812111373)) (lf 1026932878448541828) (lf 974899) (lf 963869282075590708)) (node (node (lf 7046897705) (lf 7969885240535582031904) (lf 7046897705) (lf 7046897705)) (lf 13893198023) (lf 3482023) (lf 139651802185806))) (node (node (node (lf 204817) (lf 1044959918857977888) (lf 204817) (lf 204817)) (lf 12148170899) (lf 107598678076771388835266596) (lf 3187075)) (node (node (lf 10403111059) (lf 5682272792713718054926) (lf 10403111059) (lf 10403111059)) (lf 499765) (lf 1941613) (lf 13825531982)) (node (node (lf 2214813711) (lf 127553281785876) (lf 2214813711) (lf 2214813711)) (lf 7047028805) (lf 958565) (lf 1144016568389681206)) (node (node (lf 1400971) (lf 101166881374256) (lf 1400971) (lf 1400971)) (lf 132506252353737) (lf 3326231) (lf 136354877866086))) (node (node (node (lf 1384593) (lf 1022435874480783408) (lf 1384593) (lf 1384593)) (lf 6936804533563976614036) (lf 128108608413863) (lf 95666437537838)) (node (node (lf 963853893275631750) (lf 87970459942926) (lf 963853893275631750) (lf 963853893275631750)) (lf 12819325103) (lf 7449927759) (lf 1035953267681312868)) (node (node (lf 123156108083344) (lf 7305757412386998288406) (lf 123156108083344) (lf 123156108083344)) (lf 5302214667) (lf 16712130791) (lf 1144040757645852726)) (node (node (lf 1062952877965000868) (lf 127555966140476) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 16577667287) (lf 3424567) (lf 1022408384273760268)))) (node (node (node (node (lf 1597573) (lf 1022425976996937748) (lf 1597573) (lf 1597573)) (lf 8781505959783715651750) (lf 1728667) (lf 3260753)) (node (node (lf 7600842263877932630150) (lf 15235416144) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11511308765289616048152) (lf 136904835899593) (lf 1035926879268028468)) (node (node (lf 12416458905) (lf 114358739402766) (lf 12416458905) (lf 12416458905)) (lf 4765294659) (lf 132507192074449) (lf 102266258800686)) (node (node (lf 1035923583082487942) (lf 6789140497428692369440) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 43435743043599) (lf 1121530463204868280) (lf 1035953272311824484))) (node (node (node (lf 1155205) (lf 1022431474957811738) (lf 1155205) (lf 1155205)) (lf 1974449) (lf 123709622460577) (lf 3457383)) (node (node (lf 11879456911) (lf 7010609501709550452748) (lf 11879456911) (lf 11879456911)) (lf 103916399648923) (lf 13355938164704931299370) (lf 1080966174076698682)) (node (node (lf 499739) (lf 7969714097152671875092) (lf 499739) (lf 499739)) (lf 7896134315035445444742) (lf 2007219) (lf 9371783757939645825076)) (node (node (lf 15637749927) (lf 118757993938976) (lf 15637749927) (lf 15637749927)) (lf 8781587041621250719886) (lf 3227913) (lf 131955757547606))) (node (node (node (lf 598057) (lf 1022425978070679588) (lf 598057) (lf 598057)) (lf 1482805) (lf 9003074085041039229124) (lf 3416479)) (node (node (lf 14161240211) (lf 7010438366023221690382) (lf 14161240211) (lf 14161240211)) (lf 1548469) (lf 16175177957) (lf 1835143)) (node (node (lf 4228128783) (lf 8559982887014198624278) (lf 4228128783) (lf 4228128783)) (lf 13490512069) (lf 16443547829) (lf 1835062)) (node (node (lf 12550758539) (lf 108863462883376) (lf 12550758539) (lf 12550758539)) (lf 8855446076609906966672) (lf 3490079) (lf 139654620758136))) (node (node (node (lf 1646761) (lf 1022431476971077688) (lf 1646761) (lf 1646761)) (lf 9002857884217955877012) (lf 9076870068535266394278) (lf 927837189676056622)) (node (node (lf 1677910037) (lf 7010510423617259749390) (lf 1677910037) (lf 1677910037)) (lf 12819341497) (lf 7449731119) (lf 1117018060974129252)) (node (node (lf 11476983971) (lf 8560181045397803286550) (lf 11476983971) (lf 11476983971)) (lf 1695947) (lf 16577781975) (lf 125356808634426)) (node (node (lf 1062952877964951692) (lf 127556100358206) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 14430036119) (lf 3309881) (lf 1022431474018287628)))) (node (node (node (node (lf 1597575) (lf 15234924564) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 1843407) (lf 3277145)) (node (node (lf 1140973581) (lf 5903597691702104670220) (lf 1140973581) (lf 1140973581)) (lf 136901614280873) (lf 9150666052579048063176) (lf 1089590)) (node (node (lf 483355) (lf 6124994653782087483412) (lf 483355) (lf 483355)) (lf 14161600707) (lf 1085498367919587536) (lf 15033810990)) (node (node (lf 3288670247) (lf 96767761055776) (lf 3288670247) (lf 3288670247)) (lf 114912858300615) (lf 1720444884563640382) (lf 1117019165116268646))) (node (node (node (lf 122887) (lf 1022408385615937568) (lf 122887) (lf 122887)) (lf 1466419) (lf 1876195) (lf 3441009)) (node (node (lf 14026940557) (lf 127552744914956) (lf 14026940557) (lf 14026940557)) (lf 855787295844221082) (lf 1941675) (lf 1671301)) (node (node (lf 4093911053) (lf 7010510426915794632724) (lf 4093911053) (lf 4093911053)) (lf 8486466157489704943750) (lf 1859795) (lf 8486529193584326639668)) (node (node (lf 12416589993) (lf 7010609514903689986084) (lf 12416589993) (lf 12416589993)) (lf 132505178595533) (lf 3195157) (lf 16107962480))) (node (node (node (lf 1253511) (lf 1022413883576811558) (lf 1253511) (lf 1253511)) (lf 33538661720085) (lf 9003074083391570215076) (lf 3383707)) (node (node (lf 83572884127876) (lf 5903651735997144842254) (lf 83572884127876) (lf 83572884127876)) (lf 69823216705591) (lf 1941733) (lf 16107217008)) (node (node (lf 4228046863) (lf 7969714098252183502870) (lf 4228046863) (lf 4228046863)) (lf 14027399365) (lf 8121147447) (lf 17046683702)) (node (node (lf 12685025445) (lf 7010609525898806263864) (lf 12685025445) (lf 12685025445)) (lf 14430134419) (lf 3162407) (lf 1080990369439416422))) (node (node (node (lf 11476770955) (lf 15235252284) (lf 11476770955) (lf 11476770955)) (lf 65425170178103) (lf 62129454243941) (lf 123156980342830)) (node (node (lf 2214797333) (lf 8560081961807954444302) (lf 2214797333) (lf 2214797333)) (lf 12819308705) (lf 16175194287) (lf 1080990363466727526)) (node (node (lf 12148056227) (lf 127553416003606) (lf 12148056227) (lf 12148056227)) (lf 112713566560397) (lf 13872496543863466164280) (lf 1080987068354396218)) (node (node (lf 34637904994319) (lf 127557845188696) (lf 34637904994319) (lf 34637904994319)) (lf 1549287205854838808) (lf 3473723) (lf 1022401787338113038)))) (node (node (node (node (lf 1335443) (lf 1022418280549646358) (lf 1335443) (lf 1335443)) (lf 1450159) (lf 17114603727) (lf 3514795)) (node (node (lf 2214731789) (lf 6936651388628737638412) (lf 2214731789) (lf 2214731789)) (lf 1531963) (lf 9150666052579047833768) (lf 125353251864630)) (node (node (lf 2214813717) (lf 82473304375316) (lf 2214813717) (lf 2214813717)) (lf 125907840344261) (lf 1085498367650955440) (lf 139649654702126)) (node (node (lf 3825541157) (lf 104464342564896) (lf 3825541157) (lf 3825541157)) (lf 114912858267791) (lf 17114718399) (lf 15034073166))) (node (node (node (lf 1171591) (lf 1022421579755667488) (lf 1171591) (lf 1171591)) (lf 3959840803) (lf 1876069) (lf 3375481)) (node (node (lf 10134659219) (lf 7305577264003856629774) (lf 10134659219) (lf 10134659219)) (lf 1548349) (lf 1859787) (lf 126457528492134)) (node (node (lf 172045) (lf 7010609506107596963860) (lf 172045) (lf 172045)) (lf 5973286983) (lf 2007157) (lf 9150620987438333214772)) (node (node (lf 3959808043) (lf 101166210285606) (lf 3959808043) (lf 3959808043)) (lf 132505178579145) (lf 3162391) (lf 131956697071716))) (node (node (node (lf 1253509) (lf 1044959919260631078) (lf 1253509) (lf 1253509)) (lf 103916265447573) (lf 108203214782563847118798886) (lf 3506559)) (node (node (lf 1237015) (lf 84671925010446) (lf 1237015) (lf 1237015)) (lf 4228309039) (lf 8523751535) (lf 17046741118)) (node (node (lf 1318945) (lf 7010555464011580047382) (lf 1318945) (lf 1318945)) (lf 15638077641) (lf 7986798679) (lf 136354475212854)) (node (node (lf 12684927117) (lf 107764756545596) (lf 12684927117) (lf 12684927117)) (lf 48934106488855) (lf 3244337) (lf 1022399588180606988))) (node (node (node (lf 13624270987) (lf 1044959921273897028) (lf 13624270987) (lf 13624270987)) (lf 93696104730989123407855638) (lf 132506789404901) (lf 1144009971790233646)) (node (node (lf 5973155865) (lf 7010609502809062080526) (lf 5973155865) (lf 5973155865)) (lf 12685025441) (lf 17114718415) (lf 810743594062610478)) (node (node (lf 8412526037914533249156) (lf 96767358402586) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1062963875027697860) (lf 136905641238713) (lf 14362968150)) (node (lf 91277957943849737030778894) (lf 136903762043033) (lf 3260741) (lf 1044959917650018318))))) (node (node (node (node (node (lf 1138821) (lf 1022407285298987028) (lf 1138821) (lf 1138821)) (lf 131403519221903) (lf 1117015867454570648) (lf 3457359)) (node (node (lf 5301985295) (lf 15235334214) (lf 5301985295) (lf 5301985295)) (lf 11511025036863824265240) (lf 136904835915977) (lf 123157382996020)) (node (node (lf 10805780629) (lf 104463134605326) (lf 10805780629) (lf 10805780629)) (lf 104465954111648) (lf 62129454063665) (lf 837765192095285294)) (node (node (lf 783718705347707014) (lf 114359544709146) (lf 783718705347707014) (lf 783718705347707014)) (lf 1062963875027648652) (lf 1121531563521802424) (lf 16644669560))) (node (node (node (lf 172037) (lf 1022405086678351898) (lf 172037) (lf 172037)) (lf 16174686383) (lf 15101272273) (lf 3359079)) (node (node (lf 5436219409) (lf 87970325725196) (lf 5436219409) (lf 5436219409)) (lf 11584825526706189451290) (lf 892971) (lf 12483338298)) (node (node (lf 4093861909) (lf 6936696429023057936404) (lf 4093861909) (lf 4093861909)) (lf 56630687948871) (lf 2023669) (lf 1144013269854765108)) (node (node (lf 11342766245) (lf 108862389141536) (lf 11342766245) (lf 11342766245)) (lf 13893197967) (lf 3514795) (lf 15034138710))) (node (node (node (lf 335889) (lf 15235022880) (lf 335889) (lf 335889)) (lf 12550824099) (lf 130307766132933) (lf 3219847)) (node (node (lf 12013723795) (lf 5903633721598635327502) (lf 12013723795) (lf 12013723795)) (lf 12685107381) (lf 7584194661) (lf 14362402902)) (node (node (lf 4228128795) (lf 5903651740395191353366) (lf 4228128795) (lf 4228128795)) (lf 5973352521) (lf 958517) (lf 1671222)) (node (node (lf 11745452195) (lf 103365904662576) (lf 11745452195) (lf 11745452195)) (lf 132506252353681) (lf 3359007) (lf 139653412798566))) (node (node (node (lf 1646737) (lf 1044959919931719728) (lf 1646737) (lf 1646737)) (lf 9002857885867424759972) (lf 131407143297191) (lf 95666571755566)) (node (node (lf 117657945956486) (lf 8560027918612425900046) (lf 117657945956486) (lf 117657945956486)) (lf 17114325179) (lf 7449927727) (lf 1080989263820882020)) (node (node (lf 2617548835) (lf 103364159832086) (lf 2617548835) (lf 2617548835)) (lf 13893214411) (lf 16712130775) (lf 13691732026)) (node (node (lf 1062946280492531852) (lf 108864402407486) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 14564384919) (lf 3473719) (lf 1022420478901846028)))) (node (node (node (node (lf 1138823) (lf 1022431474555158548) (lf 1138823) (lf 1138823)) (lf 8781442908838841073806) (lf 1663131) (lf 3178841)) (node (node (lf 927837190414786694) (lf 1044959922616074328) (lf 927837190414786694) (lf 927837190414786694)) (lf 12416622761) (lf 136904835899561) (lf 1144013270325116980)) (node (node (lf 14563942553) (lf 118756785979406) (lf 14563942553) (lf 14563942553)) (lf 13356277955) (lf 132507191877809) (lf 9371783754641110941742)) (node (node (lf 1035923583015338118) (lf 91270202834976) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 12322920481182758551566) (lf 208914994790460) (lf 1080989268585611364))) (node (node (node (lf 1220741) (lf 1044959918455324698) (lf 1220741) (lf 1220741)) (lf 16174686353) (lf 123709555343520) (lf 3539303)) (node (node (lf 14026940559) (lf 103363488743436) (lf 14026940559) (lf 14026940559)) (lf 105015911276699) (lf 1958125) (lf 1116994971095728186)) (node (node (lf 2214764557) (lf 87970862596116) (lf 2214764557) (lf 2214764557)) (lf 8486430125394151096454) (lf 2023651) (lf 13691682868)) (node (node (lf 11879653541) (lf 127554087092256) (lf 11879653541) (lf 11879653541)) (lf 1712209) (lf 3260681) (lf 136353804124246))) (node (node (node (lf 79791760605869320014184452) (lf 1022431475628900388) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 33538930286629) (lf 9003074085041039229092) (lf 3441021)) (node (node (lf 7748434236364146507923) (lf 7305586271203111387150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564735) (lf 16175177933) (lf 15301910628)) (node (node (lf 1812127759) (lf 84672461881366) (lf 1812127759) (lf 1812127759)) (lf 14027399367) (lf 2023543) (lf 15301640246)) (node (node (lf 11879669901) (lf 114361021104176) (lf 11879669901) (lf 11879669901)) (lf 8855446076609906933904) (lf 3522847) (lf 8486529212276024311894))) (node (node (node (lf 7379454317793767374980) (lf 1022435875017654328) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 9002857885867424645268) (lf 9076843046387410583718) (lf 11678031918)) (node (node (lf 2214797335) (lf 8560036925811680657422) (lf 2214797335) (lf 2214797335)) (lf 12819341489) (lf 16175194343) (lf 1144039658604183652)) (node (node (lf 8338730055520019054755) (lf 108861718052886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1663171) (lf 1144050661371723990) (lf 131953878499386)) (node (node (lf 1433647) (lf 114362497499206) (lf 1433647) (lf 1433647)) (lf 9076770979996205891734) (lf 3359035) (lf 1044959917515800588)))) (node (node (node (node (lf 1204363) (lf 1022401787874983958) (lf 1204363) (lf 1204363)) (lf 62125695688745) (lf 2089185) (lf 3293529)) (node (node (lf 2214731791) (lf 78074720927756) (lf 2214731791) (lf 2214731791)) (lf 16711622825) (lf 9150666052579048063144) (lf 1105974)) (node (node (lf 12550627475) (lf 6789077440436839301140) (lf 12550627475) (lf 12550627475)) (lf 1613893) (lf 1085498367919587504) (lf 125356003328046)) (node (node (lf 3825541159) (lf 7969822190140798730272) (lf 3825541159) (lf 3825541159)) (lf 114912858300559) (lf 210015244697662) (lf 1144040762880540774))) (node (node (node (lf 188423) (lf 1022413883174158368) (lf 188423) (lf 188423)) (lf 3691421747) (lf 1892579) (lf 3457393)) (node (node (lf 11879587985) (lf 5534689832924518449166) (lf 11879587985) (lf 11879587985)) (lf 855787295844155546) (lf 1958115) (lf 117661435486294)) (node (node (lf 270349) (lf 96766955749396) (lf 270349) (lf 270349)) (lf 1646665) (lf 1859763) (lf 8855464075059188760628)) (node (node (lf 15637815465) (lf 103365099356196) (lf 15637815465) (lf 15637815465)) (lf 132506252353743) (lf 3277077) (lf 16644833400))) (node (node (node (lf 1384583) (lf 1022418281623388198) (lf 1384583) (lf 1384583)) (lf 93091568025198314593337380) (lf 1892455) (lf 3408255)) (node (node (lf 810731505810817156) (lf 7010456380421731205134) (lf 810731505810817156) (lf 810731505810817156)) (lf 4228341807) (lf 1941709) (lf 16644087928)) (node (node (lf 1288063580436119574) (lf 87970996813846) (lf 1288063580436119574) (lf 1288063580436119574)) (lf 14564270277) (lf 8523800679) (lf 1035945568885194806)) (node (node (lf 11879620749) (lf 103366441533496) (lf 11879620749) (lf 11879620749)) (lf 1728707) (lf 3309863) (lf 1144046261780856944))) (node (node (node (lf 13624254603) (lf 1022431477373730878) (lf 13624254603) (lf 13624254603)) (lf 31339772698647) (lf 66527500755045) (lf 1026916381478387758)) (node (node (lf 3825410069) (lf 96766553096206) (lf 3825410069) (lf 3825410069)) (lf 12819243169) (lf 17114718439) (lf 1117019160351539302)) (node (node (lf 15369281699) (lf 7010483408616565243930) (lf 15369281699) (lf 15369281699)) (lf 130306155323589) (lf 136905775456473) (lf 1144037463137697850)) (node (lf 34637770711055) (lf 1549304248486395928) (lf 3350935) (lf 1022405085873045518)))) (node (node (node (node (lf 1597587) (lf 1022425977131155478) (lf 1597587) (lf 1597587)) (lf 11879702673) (lf 1761487) (lf 3375461)) (node (node (lf 3288473613) (lf 82472767504396) (lf 3288473613) (lf 3288473613)) (lf 34638710399003) (lf 9150666052578913616040) (lf 126452763508790)) (node (node (lf 2214813709) (lf 6936669407425293664276) (lf 2214813709) (lf 2214813709)) (lf 918844288368394372) (lf 1085497268139327664) (lf 1117015864568119342)) (node (node (lf 7046766629) (lf 7305793446681575456800) (lf 7046766629) (lf 7046766629)) (lf 16040730831) (lf 140204243271870) (lf 125358150811726))) (node (node (node (lf 1237127) (lf 1022424878290599968) (lf 1237127) (lf 1237127)) (lf 3959840787) (lf 57731139018789) (lf 3408249)) (node (node (lf 10403094675) (lf 7969660050658608447502) (lf 10403094675) (lf 10403094675)) (lf 4094124085) (lf 1859755) (lf 126457528508518)) (node (node (lf 499733) (lf 103364025614356) (lf 499733) (lf 499733)) (lf 7047028807) (lf 991349) (lf 9150666023434607001652)) (node (node (lf 1433771) (lf 103365233573926) (lf 1433771) (lf 1433771)) (lf 132506252353741) (lf 3211543) (lf 136354743648356))) (node (node (node (lf 1384581) (lf 15235072038) (lf 1384581) (lf 1384581)) (lf 101716973625493) (lf 108203214782563297027211302) (lf 3539327)) (node (node (lf 5838921751) (lf 6493974567954688507918) (lf 5838921751) (lf 5838921751)) (lf 69823216672815) (lf 7584211023) (lf 17046757502)) (node (node (lf 270361) (lf 96767089967126) (lf 270361) (lf 270361)) (lf 15638143177) (lf 7986798647) (lf 139653010145334)) (node (node (lf 15906152589) (lf 108864268189756) (lf 15906152589) (lf 15906152589)) (lf 14564384979) (lf 3309873) (lf 1022401787203895308))) (node (node (node (lf 13624369291) (lf 15235317828) (lf 13624369291) (lf 13624369291)) (lf 93696104730988573316399126) (lf 136904835916005) (lf 98964972421172)) (node (node (lf 10268893333) (lf 7305757407988951777294) (lf 10268893333) (lf 10268893333)) (lf 12416589985) (lf 17114718383) (lf 6862999539014284247086)) (node (node (lf 1368103) (lf 101165404979226) (lf 1368103) (lf 1368103)) (lf 936861435992506508) (lf 136905641107641) (lf 1835212)) (node (lf 97318524510375) (lf 136904298930377) (lf 3342661) (lf 15234875406))))) (node (node (node (node (node (lf 1204357) (lf 1022413882368851988) (lf 1204357) (lf 1204357)) (lf 131404458746023) (lf 1117012018962432152) (lf 3490127)) (node (node (lf 783705509597364358) (lf 1022435876628267088) (lf 783705509597364358) (lf 783705509597364358)) (lf 94300641405253634983526424) (lf 136904835915945) (lf 1026919680013271092)) (node (node (lf 12416393365) (lf 107761669537806) (lf 12416393365) (lf 12416393365)) (lf 103366442483872) (lf 13577312605488510992464) (lf 11677384750)) (node (node (lf 8486285992611741450374) (lf 127553684439066) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1695823) (lf 9187586568371679461560) (lf 17047322750))) (node (node (node (lf 303109) (lf 1022413882771505178) (lf 303109) (lf 303109)) (lf 16174686377) (lf 15101272225) (lf 3408231)) (node (node (lf 9731956877) (lf 6936723446222775697420) (lf 9731956877) (lf 9731956877)) (lf 11584834533905444192282) (lf 909355) (lf 123157785649210)) (node (node (lf 221205) (lf 7305631310497920057364) (lf 221205) (lf 221205)) (lf 98530627489893313900199942) (lf 2007267) (lf 1008908583192444980)) (node (node (lf 11879653543) (lf 7969930276531855818784) (lf 11879653543) (lf 11879653543)) (lf 16040714439) (lf 3383707) (lf 125358687682646))) (node (node (node (lf 598033) (lf 1022408385884373028) (lf 598033) (lf 598033)) (lf 12550824083) (lf 134705812644037) (lf 3375485)) (node (node (lf 14161207443) (lf 6124994650483552600078) (lf 14161207443) (lf 14161207443)) (lf 1548475) (lf 925805) (lf 1835141)) (node (node (lf 2214780943) (lf 6493947550754970746902) (lf 2214780943) (lf 2214780943)) (lf 7047094345) (lf 16712114405) (lf 13825065014)) (node (node (lf 12550791339) (lf 104465416306736) (lf 12550791339) (lf 12550791339)) (lf 8855446076609906966728) (lf 3408159) (lf 136355548954736))) (node (node (node (lf 1384601) (lf 15235153968) (lf 1384601) (lf 1384601)) (lf 9002857885867424759956) (lf 135805189808295) (lf 837765197128482862)) (node (node (lf 117657878806662) (lf 90169483231246) (lf 117657878806662) (lf 117657878806662)) (lf 17114325167) (lf 8523735119) (lf 1080989263955099748)) (node (node (lf 11208532131) (lf 8560145016600784257046) (lf 11208532131) (lf 11208532131)) (lf 13758980291) (lf 17114783975) (lf 113262180548666)) (node (node (lf 1062952877965000844) (lf 114361960628286) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 135804250415303) (lf 3522871) (lf 1022421578413490188)))) (node (node (node (node (lf 1204359) (lf 1022435872601735188) (lf 1204359) (lf 1204359)) (lf 8781505959783715651726) (lf 14094516378) (lf 3211609)) (node (node (lf 927837190347636870) (lf 15235481688) (lf 927837190347636870) (lf 927837190347636870)) (lf 12416622745) (lf 136905372803273) (lf 102263507337270)) (node (node (lf 14564139161) (lf 127552879132686) (lf 14564139161) (lf 14564139161)) (lf 14161584323) (lf 132507057856721) (lf 13691633710)) (node (node (lf 1384489) (lf 6789194540624220913696) (lf 1384489) (lf 1384489)) (lf 12322920481182758518798) (lf 2089087) (lf 1117018065604640868))) (node (node (node (lf 1351813) (lf 15234973722) (lf 1351813) (lf 1351813)) (lf 16174686377) (lf 827491) (lf 3457387)) (node (node (lf 10805715085) (lf 104463000387596) (lf 10805715085) (lf 10805715085)) (lf 105015911211163) (lf 1941731) (lf 1144016568860000314)) (node (node (lf 4093911061) (lf 7010501419716539875348) (lf 4093911061) (lf 4093911061)) (lf 8486466154191170060422) (lf 2023635) (lf 15033860148)) (node (node (lf 12416524453) (lf 96768029491236) (lf 12416524453) (lf 12416524453)) (lf 1513254010252492816) (lf 3293449) (lf 15302656100))) (node (node (node (lf 1106053) (lf 1044959919126413348) (lf 1106053) (lf 1106053)) (lf 33538930286613) (lf 8707908163813707907236) (lf 3473789)) (node (node (lf 10182836929063844724740) (lf 7969669057857863204878) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 34638576148527) (lf 1974509) (lf 15301640199)) (node (node (lf 4228079639) (lf 6789122477532624715798) (lf 4228079639) (lf 4228079639)) (lf 14564270279) (lf 8523817079) (lf 16107044918)) (node (node (lf 11476967565) (lf 118759067680816) (lf 11476967565) (lf 11476967565)) (lf 1761491) (lf 3178789) (lf 1035953273654001764))) (node (node (node (lf 9597722763) (lf 15235219512) (lf 9597722763) (lf 9597722763)) (lf 34638441930791) (lf 9076870067985174806694) (lf 11678048302)) (node (node (lf 3825410071) (lf 91268994875406) (lf 3825410071) (lf 3825410071)) (lf 12819341473) (lf 17114734831) (lf 1144039658738401380)) (node (node (lf 1351717) (lf 114359276273686) (lf 1351717) (lf 1351717)) (lf 1663115) (lf 2039929) (lf 136351925076026)) (node (node (lf 34637904994343) (lf 127556637229126) (lf 34637904994343) (lf 34637904994343)) (lf 66526426882121) (lf 3391803) (lf 15234859020)))) (node (node (node (node (lf 1335435) (lf 1022405086409916438) (lf 1335435) (lf 1335435)) (lf 1369121227842846736) (lf 15101255887) (lf 3342681)) (node (node (lf 3288473615) (lf 5903624713299868942348) (lf 3288473615) (lf 3288473615)) (lf 16711622809) (lf 8855486620552901755048) (lf 15033475126)) (node (node (lf 12550627467) (lf 6936651393026784149524) (lf 12550627467) (lf 12550627467)) (lf 1459205866317692932) (lf 8892402629997261095088) (lf 131953073193006)) (node (node (lf 7046766631) (lf 101165807632416) (lf 7046766631) (lf 7046766631)) (lf 14027448519) (lf 210015244632126) (lf 1144046260438679664))) (node (node (node (lf 319495) (lf 1022418281220735008) (lf 319495) (lf 319495)) (lf 3959857203) (lf 1859779) (lf 3482023)) (node (node (lf 14027071633) (lf 5903624714399380570126) (lf 14027071633) (lf 14027071633)) (lf 846779546229620890) (lf 1958091) (lf 125358016864356)) (node (node (lf 499745) (lf 7010591491709087449108) (lf 499745) (lf 499745)) (lf 4899528773) (lf 1728691) (lf 9150611980239078457396)) (node (node (lf 15637881001) (lf 127554355527716) (lf 15637881001) (lf 15637881001)) (lf 132505178595473) (lf 3293461) (lf 17047486590))) (node (node (node (lf 1646727) (lf 1022424878693253158) (lf 1646727) (lf 1646727)) (lf 101716973740197) (lf 57731273252903) (lf 3441023)) (node (node (lf 98966046916740) (lf 7305604285601620901902) (lf 98966046916740) (lf 98966046916740)) (lf 69823216705583) (lf 1957999) (lf 16643981319)) (node (node (lf 1288063580436119566) (lf 90170020102166) (lf 1288063580436119566) (lf 1288063580436119566)) (lf 15638012101) (lf 8523800663) (lf 1117010363385823286)) (node (node (lf 12685025421) (lf 104465953177656) (lf 12685025421) (lf 12685025421)) (lf 1728659) (lf 3408175) (lf 1022395190134030348))) (node (node (node (lf 10403045515) (lf 1022425980218163268) (lf 10403045515) (lf 10403045515)) (lf 34638307581975) (lf 66528037642343) (lf 1035923580733145134)) (node (node (lf 3825475609) (lf 8560117990604973473806) (lf 3825475609) (lf 3825475609)) (lf 12685090993) (lf 16040911055) (lf 1144040758115811430)) (node (node (lf 12148088997) (lf 87971265249306) (lf 12148088997) (lf 12148088997)) (lf 114912724033677) (lf 136905775456441) (lf 9372026955618059157562)) (node (lf 91277957943850287122169894) (lf 136904298930391) (lf 3547567) (lf 1022413881966198798)))) (node (node (node (node (lf 1597603) (lf 1022431474689376278) (lf 1597603) (lf 1597603)) (lf 16174686383) (lf 2089175) (lf 3391845)) (node (node (lf 5435957261) (lf 6936669403027247153164) (lf 5435957261) (lf 5435957261)) (lf 11584834534455804051498) (lf 909421) (lf 131950321729590)) (node (node (lf 4093911067) (lf 84672327663636) (lf 4093911067) (lf 4093911067)) (lf 8412634141899923931268) (lf 974965) (lf 837768490630168628)) (node (node (lf 3825606697) (lf 7674728328156437577760) (lf 3825606697) (lf 3825606697)) (lf 14027448463) (lf 3162371) (lf 131955220676686))) (node (node (node (lf 1368199) (lf 1022425977802244128) (lf 1368199) (lf 1368199)) (lf 12550840499) (lf 107598678076773038304280644) (lf 3424633)) (node (node (lf 12013707411) (lf 8559955861018387841038) (lf 12013707411) (lf 12013707411)) (lf 4094124085) (lf 1663147) (lf 136353133158520)) (node (node (lf 499725) (lf 104463537258516) (lf 499725) (lf 499725)) (lf 5436416069) (lf 8121131109) (lf 12482723894)) (node (node (lf 1400995) (lf 104464745218086) (lf 1400995) (lf 1400995)) (lf 123709085556881) (lf 3277079) (lf 139653278580836))) (node (node (node (lf 1646725) (lf 1022418282294476848) (lf 1646725) (lf 1646725)) (lf 134702591025317) (lf 131407277777095) (lf 9060139013)) (node (node (lf 84023517546404981246148614) (lf 7010483402019495477262) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 8523341879) (lf 7584210991) (lf 1080981567373705302)) (node (node (lf 15100813465) (lf 7969822184643240591382) (lf 15100813465) (lf 15100813465)) (lf 1663051) (lf 7986667575) (lf 1117018059967332406)) (node (node (lf 15906349197) (lf 114361826410556) (lf 15906349197) (lf 15906349197)) (lf 119311441748167) (lf 3424565) (lf 1022405085738827788))) (node (node (node (lf 13758472331) (lf 1022431477910601798) (lf 13758472331) (lf 13758472331)) (lf 1515577) (lf 136905372803303) (lf 837768495663366196)) (node (node (lf 10805780631) (lf 8560136005003482988558) (lf 10805780631) (lf 10805780631)) (lf 104466222612656) (lf 16040714415) (lf 98967723868206)) (node (node (lf 56628540203047) (lf 103364428267546) (lf 56628540203047) (lf 56628540203047)) (lf 8707800064226900869260) (lf 136904835801273) (lf 15302492260)) (node (lf 97318524510351) (lf 136904298930329) (lf 3211591) (lf 1022399588717477908))))))
set_option maxRecDepth 524288 in
private def p16508 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14e41e8c3d107a600822ccc4e108b50e36273838d0b3227dc3034697815a0e5403d4691837a02b4059820d0d0f28940f243938726284a33fc5270a5a160203dc07b011118ae01d803f041917662748085143228ac0fd458b89ca15542cc435f845a0d7a0f8c90503e226fa2c4c5890a4a162a225c3fd15190ede1fd83ec871713c41d9851886bf13c41db8518809f2a7c016802f153a013a0dcc43109ca1574560404f957600c42258abd07162ad402786610d0e19fc34684c90a8606ec0dc404f87162af402741b985ae1a5a027cab5157600c4225804f0cea1aa4376822b152a0b5c2748a3d08e2280437085f30862155431b862b08b605fc34d404f8a8a2ad455d802b009e0024017805d09920d7c0c28aab0bb2199c33d86770456079416984e10372148a2eccabb0bb20b3c16e86ae8bb32aec015802f0d4d0d7e3318ab515760d7c34782d70d450d7e2648545156a2aec015802f06be13a411581e50372148c55d868e87172aec55e80310896013c004805d059a1a440c28aab15521984343867f0d1610bc26481bb04720a7c0bf855d09ca17cc1c586370bb21a02554cabd15521a422ecc5d90c5613c40fb8ab308b52aa6027805d0012061455582cd157600c42258aa90cea1aa43708a01045610c40bf855d09ca17cc54a863708e218ac22d4aa9805600bc0188abf0456079425f8aa8957f0b3455d802b005e2afc353c35f045607940dc84b90a321a9c1de86b28d4f13a426485450a461a9a560c17f08b52afe20a84ef00b200ac017803100be08ac0f28519097e0e0c21083c8957b00ac01782bb0def08ac0f5469789d2148a348c6910d2d0d7e018844b0dda08ac51e835f0ded2aee017802b156d1a4655786909573150c264858c955710d45554ab7845607040f24ab58ac22a5a559c47104261452558c9b5127a09444ea4aaf805600c41de8384955b048c4124a0183762802555c47f0ac62a42554c3830cd12a9e49688a5154b048c4bb4aa389e20ed428c4a3d88fe181627685148a47163451e8522895718dc302435f899210bc015803109560d7c1c186c087bf0f7c29c44ab8d5e19ec0dd8237053e13942554aa183760b3c14f4a9f805600bc10f81bd03c92a761488a9b8596098a54cc19110b52a5e277859c952b00ac017851509720792549c22b0a292a46276846a951f13cc1128514889710cc2a384890895188e31b86228b5301342d4817095072a1454185848b77190c2dd4a8d87fe01b2541c10b150516ce32285b295170ffc544c3c500d9178e32085e28c2318e43084a87948617ca542c10d150702d403645d186b216022d4c5d10b512a061fa85ad809a16b43094a7f8c2218e430446ef8dda1bbc0364a7d821e01b253dc231045e01b253cc21f09e6083a53bc3cf06260caa53aca69081e13041eb83d5038606fc0104a738ace13d42ce45a58abe1692531ca630b3929c610d820a948b1794521c6370c5512ae2558a450be519461698a428bdb08e4168829e8a4719442f685930a460a7a537c3cb0c8d29b652684c0948f10c45234a6b81560222534c4bb0a66103a2d2c0dd04f9116619284588b2f172c2d2865b0b2d299e1ab806c86db125415b89f5048a0db2532c5ad0099125625f81c90396125230ac6150bd718642f54a638a620ac2530c4db0b21295627985188c5f18bc2554649899e0dac52a45a18b42192252fc06514bb01a40b14a5b83820ac252cc4e70b2d101606180e688031004034840494af13a42ac82dd0b25295627884c094a71554270859294a306ac0d2844c86df10d421c818686db091c1b7836c80fb01f408a836d86da0082527c6290cad293621b84390041292e2ab85909493135451c45ef89b6164a22ec1c108b9175e21984d31471168e51e865088bb0b1c158438b886217bc2f985a10b46175c313862f03f611741c584aa8c5319043144a47864a1172522c6370c5d290e11c829e948306ec11c82a6947f040c0704a3d8ca6191a51dc6370bb128ae2ec86370cb1269e01f818509f228922d6c6310b5909b601781a502ce05ea131c2630a5609b205fc0c1017e14e24d1c23f056126864d089a30672269a4d0c33b068a26824cfc46306a228aa4cec03f037a06fc0c343a3834e06940f1433186620ce419b899e8663268419f899c86230c441d18331065e0e5c186837a87470d2c1a6837a86230e8c1884a398382130251bc4f7146b0d942604a2b807e28aa068c0bd01a128ce20684c0946302f408380d0945f06f426a8a2d86d21302515c189003e0cba4d6c9ad0a0a26a2514c08309aa078a513c2a90231174632285d0944b069401f81670311062e01f81a70315288e2b08a1e87730ee40364159854e0564510c5ef0c96171a50fc4fd05ce167250ec2d5010a055a50dc295052e01b250cc55905be166250bc0bb01ad2856030840294270db419643cb8ca617b21e3c3c700ca0f2a508c1c1058e0ad2507c23f04d52836219844a94170da42074a038522099a4ffc0dd02a9169e50185a70c8e27fc2f785a10caa16542cb851f093e16324ffc2a10a4227fa504c2a1140f1954502c64b0bdd280e2f686510542148c2ca4a01846e0a7a4ffc2a3094a16324fec30d0696151c19049fb8ca619424fcc55905be16524fbc5a50cb527d62078537056d125620783d507ae0082188c3110665124e249806b0929) (q (ReplayFast.packedGroup 6 0x3924fbc40b06d91c4621a8a368e0f0b942ce46ff93ee059c0c2448d83c607a411480828103020455c82bb05860b0409b848c8bcf0b7c4ff448d8a86131c26d86ff0e1619bc33687130e1e070426a823f06da2af408a82cd0e0e15642c986590c461864246871908f2142422082130bcd1236383854905222bac1338711080a28d406e89548103131c5a087150e261c2c38782c10c5a163437f853b0a7a1c641608b4309a20da4336866f05222d141ff8b390b06123453383bf01020e025a1c36916852d161b48ae516871c1c29782d31686103a59bcb370cb12d0e08885a69683131c5a082bb0b1a151416286fe9683131c5a0858d0a76151437f87150cde19b41b6811502f22cf611f8b3c96830b0c37f8715047e152c337866d02f20db459fc115167b283c132810701a52cee0bc84d303c510fe23c843e8e0314f42a2870095ff188c57f4b3989a20dec1c18a0d01661234245806c966f18642844ae393f61642316c545057e16322f3c16f03c516de1e785388aeb134c571427d837205fc31685e704f90a1e51f80c5018e012e2bc85750a710126024804b050e16dc0674b35818e031429c4af180de029c0418b17010e0d9427f8af0966702e40674385870a12c41be4b31848a072415b45b78bd616da51ac10501a516c608081a905311116190831d09a228d20c0c5b1030207b40434375888a0dd418f45f9896612fc1c0450f8a1e142c26045c38bf2170a597c0b307992cb625684b707012bc626a8af09657030c51f4b29896212fc0f14b2786e20de42604b258336009c01a80ef14c92c8e22483209643032429c41a5834a061258fc44909392c7605e80d2963701c40414b19888e0c8258bc06f014e022258ac593140f281c14f4b1380e602cc04141ad835a05ea533c03114cd264604b809513212376051809911b918fe1a5863e962305940b84a21806200ac1bf4a1d85aa06ec50e8a2105452c3e16f874e961b042406c42b583820ad2585c10d080601940b14b0981fe0392583c4e90b25237e0a688de960b0acc15a853109721672581c0c301c52c0611a827a95ff05bc2204afd85c21652500c2bf14012bee238844095f302d40b14af785822ae257ac1bd03cd2bce0de820e95e306f426043d3847e0f4c4d14aef810a238a575c3f715d52bb62b5853889d70b8c2754aeb8aca2b92574c4e714312b9e2b08ae58a920a442c24ae382f21132570ca4f037129160bf81b9148a09e23bbc2d10eed072e0e582b483f3084c0fc44eb838e2af20fcc08509d607e256fc0e7080a03141594add8472169256dc06b00ce1022501c54914052b6625f81e6854308e41504ad782060392394c2c305821ca256ac0dd12cd2b4e031806702c52b46292852b0b3a12e41584acf8216058c031829894db045c08a82af14d92b3608982a0959708fc1334ac981fe0382563c179158b134c2294ac389a20c82560c23f0a712afe0e08abd858a268a55dc2910b052ace234846d095a13e44fb8ab303092ade2d1858c9567059c2264aaf861a0caa555c58d14de0a82554c4f50ace11bc23481ab09392a7e0a089688beb06ac0c24259817e096406a404d862e17d40264a91935626941ed8954951b01dc043463d8b4218f2545c0c314f304040704a77836e125a535c53f08ea15ca0e2c20f042207140c445dd8bba16ba528c10701a9292e12480170231023e03b808e948302fc06a4a2992d20f6c4f44a2780ee0222111c223044201b237bc569143d1a46056808c8ca702dc0b1464b91c605244684645836a125a321c0c301c11906055808c8c7f0c34197421d843a1a4231bc3c3151518d60158a288bb30b6c2ec44598ab61162188c0410621166621885988c63133c37b462f899e2ada1dbc565076d18961678a408c3f01c4513443f885e10fa0b8c02702e10c5e014831681bf00d406f40cf804a033a0c1c0370305060601b8180865300e4194432780720c9a22dc43108b5186e325861e8c17194c31245c58ca617122fdc6310bf517de318860a8bcf17dc2f345cd8bee17322e5c61b0b95188631b862e8c3318dc31a46178c8218fa2efc6410bbd17f632086208beb17d42fe46038bea185a2fcc5f50c05177630c85dc8bab18642ea45d38c8a17e2001c643000516c632185d2809b16c402645af8b5e0132220c42f0881110e2178442872701041c9407b807601ea1afc4cf06bd28fe01e8a3e946300ec5354a2b886a2a421c5c4cd0715285e2668aae9427010453b49fd837a29e24d3c1a5134d27de2198a50880b00f4202499f89ce292a376c02d14611a5e0d5899e81a300b40684185807e06120c3c03f030d062601f8188831b00fc0c6432f80820cba199c04106650cb6020832c8657010419540838056020a0b6c43902d9035e01680d681a700b4069408b8076022a047c03b011d11be21a846e8c7300b450b40e3807a038a073c03d01cd039601e80e4811b00ec04640878076021a044c03b0111035601680d481c300f407040d9805a0362226c43308991146219845088db10d4236446b886a11aa234c43508d105ee017817a863f00c418f431d80620c72191c03106450c860188320889f10cc22744538866114a2edc03b0d2d0dbe01f836e8b5700c44fe459f86d61302001c59f0005086602685ab0c72176c10c46a785960c1a303c41505d10f4e25e81cb0392) (ReplayFast.packedGroup 6 0x37417d896288d313f417381c7041e0bec531437d88421e6c1b4841f17161e945c481ed010a023c234837d116911a61b4841f0f4a2c2c5c584210f3607b4047846902221b1c365815b027a28743b48117022a29342f384cd09de28e22f3c2e50f3602143d286c70d96297416388c903920f6c0108ac3061a23f2234c085119e0df606e874a80e71df4210879b06d2107c58587a517121b1c36583d508160df403085e7064a11a43d880730e26023404288bd024e23622f3c77d06d21b2c1ea837d00c2297c2108a13081614bc3cd8b890bce287c38945e783da021404688d7024e22ea234c3690d960f541be8061081610843cd841f17161e945c486c707b60c943d880730e260234042846880e7297c509852f06d20b9c5118a9714ba01ca234c8b5024e230a18cc2e1010a22e2039c4f50ace10d42378aa908d213441bd838109820c64223807302d629d459080208b5716ac2f34b91847e0b1450145ab8b9a197450c437986f201c453480748a17042c07f8a5f079e10742b283b7081e142c1968b9314ba16ac08a811717222b0a5c9c47f0b11142e0858437170a0c345618a5d0b12142c5244ac389aa0dea1beca5f15a6058c1d080b706f905d60ba816c86fb0df456183808b5716ac03280af172516ae0b18069065a10d45c980710232135459085ab06f52e4e1be838109a20faa5c8ca4d0b560c3429c82450041172e2e581568c8703fc3214b8f886e10cc0348320971b02a45134b8b81fe031c581840e8cb727e42f385cb8b96196a5c4c10501a62c74060840e970f0f3c2114b85803200741ea8119081d2e0e26a838094bb02dc52e83cc970313340da851114ce0dea5bfc7b50a7a1ecc26384db0a12163410982bb05fd2df6263862c96f714f44ff4b2181962c825bcc1cf09812dde593808296eb0ea458b4b7386ee020a0f5c10d081107860f084b303d5170e06f85c306512dc608683a096df112424c446588ca0fca5b6c46303112dae1a6839706552da61ab832096cf043c2bf835d080d2d960578082863b0c341a5831c8bd706dc03645c18bd617025b1c34f06552d8603780a701052d7e038863484bf02f45ac40bf817e034a12bc25f04ae14e2591c06100ca102258fc0390616013230ac25702f517fe12d8a508bab096c376407580e601d4260428b87ea185414545d388920c7a2d7c357164508b6267822c874300ac057806c872b0e541d084c0864f0cdc1858327062e174c2ff42058a7a16320ffc1ff040a13021f4c06700d2118c24d43a586ae2c7a0c1c5af0bd60a12071c5d50305031e1f480c701c501ee1d2807a96b304240694a1580ca285254cc3a9144d1f961e683c9099a0e0a08fc7e50266047c3ee462787b6208230dc4410c36189a43dc0771499213e04a87f88f2711dc3dc4735886a1cd45ac473788e61e4a39ac47908ea1e42399c433086a1ccc39b84770e690d1e1a3887b067e22220cbc1971532213a588c25316210e8e25e843508720e8a414c0a700de021a3f2c829023a1f9239ec4bd0a6a10cc21c852703ce078c34b873c835b10cc21c81ac90f30424204473d84ce05ea39dc0fd0176034a0cec73d0e75065e0ce8197108d0d1e1a3834310f116a60b285a890132024097811f10012026404811b10511fae04d80a30fd51f663ec87e5025a20223ecc12f0fb12d76006805101051b5e12e86d690cb01bc04543a3874606223ecc1330fb1216e5ae88650326216a5aec1a1032e214a5a4c34f16911ffe40583db0ffd2d6e08280d896b310cc21a87c716af1ef423987c296ab1e143c084750efd1f4e05e80d68e7b11cc39e46d7886610e436b47d18fa21f3c23c87d28fa311d423b87d0907b0054041481d887a20f23d4c039006a20723d3c433086a1ea423a87a696a714b42998435086e0fb41cb832c96a32244447857110dd2d3e2198439169b06c40bd422d845a14625a5c433086e0c825a4c435086e0f841974a25844e06dc28a482d84ea205a34bc02d0d2d1b3e08380d88bbb048436742178bba085a408c26d04151746296852706b6174236bc1af02f51b3e4168131026a20443f68697817a01c45264689886610d40348067092d18fe26d854f0b2515d62a58574856300d415888d08b5b16b41f94613895a12cc10745fb84a2119e06a88c087d70c3419042b1807224241f582b088cb17ec30942b1856201a407242b18c7e243401c8909006e23bc34b890f01ce119c01c8909003a006c19782b108ca152c19089070dae1b3c2b8843d11f2097c4734465806e23bc2d888f90ae21b5a158c039121200dc47784650a4a15242d585470562241c5a488e68c7f00e4484803711de1a5c487846702060d3c0718407017615242d5857d0a8e230448388f904da239c128843d0d11119e233803907d62422233c03711de00e4484863f08ce1ff459a80e68c7f00dc4778039121218fc4838a250d2e239c228890f169310f436748a78352062244dc8a704ee226a158c17b04da06c423541c9848a07241584b4788de17d42344b4589aa07a221fc53f087d1c1e2b08706878313341e080af07012d0e0548a8c9683146c17e85889673286c03684910b112b8e2ac85928c772b8c31d4afb8a3605bc57d4a3789de1c1a4ffcab70b21147653d851b8a3a12b428d4537899a0ef428944318862116224ac5370816125415c41018202))) (q (q (ReplayFast.packedGroup 6 0x78c31581b114252ea61de851a96030a0c5804ba78dfe2872328c647094e0f2c3284aed886a2bb25d2c085059a282c08882a9011e172c09b8900967f2c7c0bc854b167d2e860078ba081cf03140734ba3899e14525cbc4ed172d128626d84a08fcb1334018802b162a1f925d0c05301a92cfe11f8b3e973f042c0b14b9d806200ac1c14ab384362e7218eca0d063a2aca576c3cf15d923ee0d7839911f5006e00d8118843b08745cf4b9789962e5a5cfc35b079123ae0bf808511d52e760de8b3a88b705fc22d4b9b8a9e29825ccc435092622425b2c07116c928262738a0894ab089452a4a0982260b645048592972f11ec28a4b9584560c0a5c9c4d304d912e625c81e69717133c0f24b8789ce16425c2c4750b312dfe26781e68f9f11e43e74b7b85aa18b211ec0a9011108ee4f089e30ae227520b8c02f005a09aa001c23d0476000c2e7817096e7136c2638a1c96df13cc5174a6389e6298a5b6c117022a2932510c4fd145d26ae4d5890d028e25c23f2c05f006200ac02c87e514412c561d9836506fd25ae2cb835d1629167e1b4838089b311cc4b5446f807e0104237445b89b211dc2a8845a89ff13fc2cf4b1580ce1272235c46b162a11ba0b6c24102d92cde27a856708d505b60df816c83d312c425f81e8803b00bc01581e08033006400e8118945b13345164b27820e2c7258fc1c1047e0b2415b4b1980ea020a246c48d00e207a257fc4ad096e0dea53ac355064118fe2b1846a8adb13e4208856c898b11e429f84c514ea18fc109865915fe078a58ac35109392c461158ae3899e14620fbc1bb047205fc13c81f70bcb28ec2f240fd8202039407e8266958f0da42668a6c956f153c2ac8750955f13242a18440877f0da4524416d82e605b21dcc3bf07712aa62678a898382078a53ec1b7093929d626d84c50c7e11e459b4a6f8ac21672535c4750371116632384a708b1298e0de84cf098129761a8832a8b4716342d189f88b9713a404285cb0b2528e626f84e90f91289625685250b39269e26287828c371314239861b134d287655b859294270f0c544462d8c5a29bc50049a788e606e215ec237057a2b324cec21b04561c5a3c9c4790f25128626384a084230d041084991866e2c7a39ec4af0e790e8e25783a284fb157413e45df89ea177a4b1c4db15c523f60c88b1091f7133c51248dd81e22cca46cc55114d512560d884948d230e7c3484465836211921bac35b06e90df61a8837c8c2b06bc30a43a583620e922e9c3570ba5235e0d58b6c887f131421f443189c610c2467c3571631232604c8990917b029446e45998aaa1662432c10516390ac601982b087d70d2c1f540a7814e219245dc35516951a1e2a58ac68bf30d2c5574393869a0e4a2f6c167134d177e2b38b468633090c18c44a1956e2b8a24fc8bb0f6d11661e5829e84ab131c3d982550f6e13bc22c876903820b1c1728a6288b311642f984a5058217b43a54459898e1ecc26487af098608ac12a87b709de145423d87b10efa0e2c3cd84710942127c5218459083e1e9212ac4c70f6608ac2fc82550ed20b042ef86870dfe22ee2ac874a8d0f0b3416b871309e606f410545df84721d2a12ac4c70f6608ac26487af093e130c0e082c703c61d2c0b781790e5e0b0c11a85450ab2164432b85df04aa09fc02483068bf3130c26384c90f661ebc3be8433045617e43db84ef0a2a14640d5847b133a2c9c34345f98bf21d2a37fc49f094a2c522fcc4c90f5e131c3d984c305be17e43da84890a8e113454786fe8bf31d2c2ac849f0b2605f43a586590cae290c2f185f90e5e08d414182788bf305f424f84c709921ecc3d7857508e211ec22d87b08b2f0d74204450b86d214bc20744f1836629f224ac35716dd11362a3844c88d302b41cf8a2688cb11240bd444581562a321eac01306410e6625684b903c50df622f839906590cfe0598b728633090401041a582ce069218bc4f106ca0a8626684c085170cfc108c465062d0826294852f0b0907161a6832c80e7084425c82088093056c3be8369171201cc3db82a10e260b84024828b0f360714047808502220c6409e8a1d11f60b1c3b4428b85421c4c02480730f6e0b843be83691712056c20e87a517161d2c32d80dd024e2462024c0730f6e13a43be83691712056c17782f505e60df41c587b3098e10743d28b0b1716155c1ea89ff138a275449e8b7b13c225942a2819f01f602e414580dd00910f56095844486fb1edc27482e10f36071404281110b2e055a150c0730f6e1df41b483d50f36139c0e2811106fa0b34171874b0ed228641608655140a0a821bec0730f6e1df41b486cb0d8e0df424a810d07aa1e6c27384230a162e243a582df1432196432a86190b4211a417d89d90bcf04f449f44698f6a1b2c2348af313fa13e43d98b7f08ee1ec224aca5f15a6058c1d08223016e184c1c0446994be2b4c17e810b0c26058c1d080b7070111162d5874a87ab0da436386cb088a103c1ea81130ed20b8c24a444582220f560ad844486fb01cc3db877d06d2297c0ad80a906fa13fc1ea8111088b10743d2865b0e950f561b48a69081e2bc41cf83d5158617e4222437d944e07165c3840e80e71df41b4842100e6103c1be8713171a13f417384210f360da420f8b8b0f4a297c56984690ed22e14160832b14e61ec43a581c5064a) (ReplayFast.packedGroup 6 0x12cc5ce41fb8b4a17940fd443f89d210fa271c1130582169a26ec2d115b9072e0438a8d0395128e1a6832e842b0b9c10a446f8aae164a12bc55b04ad0a8e0dd82a288b310d42198498887f148c21f8521140d10fe2c9851f0a4510be1698962871b131c2c64215837a08521b1c1b705310d860018b3c854b25940a3890084af138c523421589fa29c20fec2c9167d0646038802080fb0b2403e41598dfe2e9c22c858c80fb000c11f817100f9055e01b81908007141c001825702ae14943d9879b02b22f04389415982ae095c00187b303fa1da429281bb152e107c166874b010a1e9411c80dd02260562001c2150006055c2938a20842b095c3be400388de0e3423c8257099210bc12584a30a2e1374294864f0c8e188c30c83cb087e2abc28480290d921c4c10a81bb0c420d841b182c100060a92294caf70719145e12b879b0a0f10840ab44a384ae07f43b44257882a055a03ec07d163d07f65df815784ae1d4c12b878702ae07f438d8bab0f6d07f6237838d04ae14a40fe878702ae141c55c864f0c462abc0b786470796290c2938aa114d61dc43e282c509da128a283c6dd0db60aec160877109d62afc115871b0ea62aa40b78aaf0c3a182c53587c509da2b1a0abc2570f0e07f4237838d0f92141c15d82c10ee213ac26a81c1157e2c7c38d875302ae18cc2fe8629155e116c0b787c5026e078c38882f5088a2bbc3d1415784ae141c1608771157e1d4c275871b14722c7c08882cd03821e1c26a82bb0f920e3426481fd0a76142410981e302de186c55787c50c3a1c442e287a3010a04dc0ab4507871a07f412b8ab90c9e188c557816f0992191c1e586190f0e149c1b487530a0e1c6c2758acd0ee1141e3e48a39154214243b882cb1492084c1cc42a582260a92262c36906f507f6237838d08f2095c26281fd0f2d13160fe838d08de11d412b84c50f2901f603e8abe898b13b423884a5899e2a4a251c22b165229220fec46f071a11d412b87c508de0e3423c82570f9211c40fe8257077a1eda102c63d04090c5e3b486510e9507f626685270a4a13b45158a2d03fa145a12bc38d08de153c12b82c10945095e237838d062e129415d84c504ae1db2262c4c91736136c23c86590c46186421f8aaf0a0e142418a816f075a084c3b28b291585095e18b8769094a0aec237838d0992153c29d84cf0456095c5518767170e196431184290ed512961c684c90a76168c39f44a39572191c4fd82d90b290c5e237838d0992153c29d84eb058a2afc0e082cd0b2a196431183170e2619bc2518717133a133c55481e704ae1dac0bb815f07860e82251c4c509aa1c3a18bc38d08de153c55f82cd0b2a19542d08ab90cb2290c58f8111058a0c5c3be8413026e172c3bc4317963e044455f82cd038211bc18b81370a9e128c2e58746894713a42a785cb0b561e6c2088798862f11bc1c684d5098a149c18b84a30e9e05fc5c244a388de0e3429384d5098a1c4418b87c08903136c274871685470b54151446f8a9212943e5846f0902128c1de854904560b2c588851b0e9a12dc2768495158512062a484a308de17642938b6f090111be2a4846f0f69120638e8a570eb511be2ec82cb0946152436a86d9099e08ac12b816102be2c4c315871502ee1c642c58a1300da1f0c240851a84af152c2a485290a4e1494267822b003a0c1c12b828d051e1d341cc8a130786145423784988ed708ac57d874c8bb315243da86550b420e3455c85490a52104c3d082c10ede17643c28719157e2adc5d24537899e08ac16585368ea3126428d474d899e0e6428c44a3894615243e384db0e9a1d4455b85490ede0e3426486d50db214ec50e82bb06da044409b87b50bb2104c38c85cb0f411d463a684a30a921f1c29d8bbd0ea11d3625185490e2b0b6417087190bb313ac3b744a3894612962a484150f69128e2a487ca871b0e342a585490f790e362a58bc50f7e1d3453687150ca21dac16e84e90aa614ec5e3879d071a287458f8111026e172a1c6c08505ba129425184c70bb20e343dd817f075a2ee43dc4bc9876a2c425e3c54b08261eba5e2c54b082a1eba5e1c4f3145929b62a5874d14da149450f4a6d94da1efa5e0c2e7152d29b632884eb0ed511ae0d2817708d501f61578a6d091a05cc03e4ac7958e282a5dfc2e5058a2b425abc7bb0f8e11d43e047938f262d5a1a7c34f065d2dfe1158b7e94c30e244b745eb86b617aa2d4c55714c107f60d3816b03fa06120c8c1910b512cd607280e10aca2cd25dac10501a12ebe12382b8973316d406743b386ca0ecc1bd48fb899a2efa113c22711f52c562198b9895670b2c5594a178aae2eba3f2ca170fc918562668b1482d305a430a4bb184362ec229bc3070a320a345da4367877a0e041c28b2d06ce2da429b4bbf877a14625c0c4cd0a262e0428c4b3b82d6063219fc2c115990a9e16882a6838708ac165868702f22cec1cc863103860cfc588447b88f6113a566c23905a22b32550c23915410af650282bc977b0b042504bbb810a03744654bb989da2c425dbc22b099e2a8a328c2c10ca12ed61478a129767133c589c22b03c20e645894bb1837a078a589c1e316262c425d5c3bd175519462a9853d0ca12ebe27385928ca308e416986ff0b1a19445d34bad80c6018414c4bab899a2952315c1bd003a133c2798a55151e)) (q (ReplayFast.packedGroup 6 0xc40b286cc808f047408d8898808b011c02282bb1571011e32389fb008e27e434941ad8daa011c0d686a50ca21a4a102c4db098e27fa100c4770dc1071629e825304a208120d6c2c7008906264ba88df12a105962a38ac481c700b40178a9c808f1b6c20a86c6808b086c00e4043961a000c05f4001873600042148049073500060008091063e0c5425d8533095e0dec58d840e80031fbc04e81c507520dfc1a6836f0002218440c809d10c60f6c05d88350122060404e80930fee024418f88070246209c1938387144d00061bf83a9069a0dbc3f780930176024418f8315086610d42e281650002062417e88170fea210442188330e2e20fc13b83db10761f34101861b151a1b5c327400182ca1fbc04980bb0002080417e87f4800305941bf85c507520d341b780bb0086011c022831f035a0bf442088330e2e20fc18583db0652170c300800101c506b60b280bb05fa205a0b2c37f0b8a0ea41a6836f017602440c4832302ca14b42938587035a20da0b2c1890a5a17142938587069a0dbc0b28b51086610d43af87610eae187419741ad886a210442187170ae21d820b2c16503590c8e0c487190646208c13a885c8647062417a8322869b14b4299834d07d90dfe1bf87ee875307140488335073702ec42241c58fde0714212837f813e222a0e2c7ef013e14b4299837f07da105c0e2888a86ff1fbc05d839b06fe10f422b83a90852205a22bc429108110f618f831507d712ec25783828753027404980bb086a10a43fa8835107e171410083db0e2e1e221bfc39b0fde027c18f8315097612bc1bf881f10fe221c1ed877a87371fbc049809f086a10dc1b7833307521fe21a6c34d16a50606082816282cb041421481628177026c04a80bb0fd61f5c0b287db08d205043ee4165813602ec1f587eb0b8a1fb404a87d704021f8c1cd87e908ae060401d85a502c9060618f8433086a00bc370843d0fc1059604d80bb07d602543eb87eb0fba05143f382030d2102ee1f580a301221bfc31381d7007601bc100887110b202ec0b2882b0c8a051443a416583aa213434b88fd101902ee05186ff07d607544268627040221640b2806f03ae011404885cf0176207c0c0875304ea21d4178886a817700ac0c880bb10111d4e022809104ee060237fc0950dfe1ff21cdc39b03891bfe2348a688c3b0c7c18a86ff08ae18720e2c435086e0712322c203010d17161ad864487d70284433434b826204844038697104d0ce619c8a64867b0cf4532431f90fa22ec18f419790b607540cb431f90fa0d2c18f41b7836e299a18fc87d086610dc257831f0976171218fc87d0ede2d2c02b843307d61d4c18f80310bba1dc4090813110011dc6299852d03220fb43b8879502621ffa3cac131101d1dc629685270f4e16043d6476f8ede2c7453446e3886610d423c84770dc502ee01e80ba8edf2e3c43e47538ea621f23a3c345075e29fc1f9473987b616b2399c0f710d9189e051884e8bb30094013880487471ec423a87ae865f22343138882864721543a38868833b10d4399819d0e9a11e439c431f865e211443e876f11761ff45c784b5097600ec054832316c21d4c0378b81010e086c33f84b5097a0c7c2ec87c716a20bcc17c83a3041517662ec8890864712bc25d8322833b10d40ce87328947128c3da476f869621f23b5c8890712220a38ac4290e29191621984350a221912191c38106451b6641281290fbd0cbe1978a688c232d443e3860991221764445431f863e222a1a9c4b5086612bc21a84930db21462191c433086e0c8a18fc433086e0d4c18f45cb81fe2c0a0c8c03d01860642197c87d065e0d2e1a98b4a866b04340b1432f90fa0cd41a5832e866b0cd45a580570b9606440618822866b2d2c45d8335110a222c04c8389075e1824308888f01e21d9e1ed83f28eb702bc0b14753886610dc5b44715820a194a332c52d0a6600f402083ec8c5309dc33244a3886610d43e840bb8176293221cc01514690dbe21a84370945064621c843700560642100c1a704020dba305c1b70afe0f4a0d6c5350a4e074c13381ac8a2b12d425786290e2a182c28a47158e2a12bc5478a550e5706ac1e947158a5a149c38a872a8e9b11d423987c68e7f1cfc0a081430fe11cae39585828e8f09dc40d4189886a10e40d381888e331c6441b473f902e05343fa472b886a10e438ec1ab03111c6e16182c10e551c6641688328e2f20fc419845710851c5621a8439114d0cbe21a8437065e107419646ff90ee10f442546c9836e14b421984350a4e29dc54186c88c9f193c096811d10011b760db83d28db306d422c41e3897a12bc11581e28d9312d42578518840b08142b9466f902a1fcc0a388248c9f2ab4401463d86ba1162319c19b033e2122314c435087208bc11281868c4314b42938584863f0ddc18f461d908e10f442b461b903a20c230cc85110de0944409460b83560dba2f2c433086a019403184968bb3141443345cb897610cc257843706a617161c083228b4b030c43d458b86ba125a2a5cb230a930d641e643d386b611620b8c00302e20f4a294c52912ee04a44524529824204d445045258a4a24b409a88988a4b04c409d88a48a471fbc409812d108914864cc81351159147e247849100d9145e029805708050e36161838c8a130b842e545078106133c03a44bf897e) (ReplayFast.packedGroup 6 0x6ac1204249802e092228fc5590aaa155c3aa43f5868a0fd2055c0ab00d902a605480ab0609147627b83aa849300541244511807e06ac03644f185b213c227ec97b130a14144c344f18eba0b443ba44d985be0b8437d44cb85b60b54170874289931c3416f870484f3156413c44bf8ac22ad4175858480cf01ac033840289330b8437e44978aae1652241c9b313a6094449d441985b2169a1cdc16102be0e6c20d83fd085610621cdc16102be0e6c20d83c3168111ee1e283c300b216242888304888314fc2fe8617088215cc0b7827f04c90d5e0c281a90356160a0dfc47102fa16620bac1bf02e90c3e1ab830f0641115e20780c101a906ce0d981af03c109061328241030901d603a8b7688a7008c04e8a6488a302a454c444f81e20cec3b34171858a05c20c1c0fb0305112e1728ab48877132421d44438ac2161221fc0710231095e16e8256887b19542d0838c80bf0b0402f443b8a86110a002c0050d91106e002851e8833001428e43d1800a14da1dcc00507710f2e0028a128633001418c43c9800a13c21cdc00516710e2600285dc870700144fb437f800a0f42111c00504450dbe002844a86db001431b4367800a29ea19cc00506d90ca60028a4c80430014010406d800a01b2193c0f10e71095e0bf8257149e285a191c64b02a6052c4aa42cf81e20f6c1c4874681c702f4071408b8072022a0b8c23f02e1055e0138156854703fc0b1401d847e0072150c003159509ae0018ac084cb000c1324269800609aa133c00304cd080608381090b1107de11582c7155107162668366836b087c315418789fa15b207ec00301f905960148990823b00141ae81b51509038e08280d109d60462045c0a3067102260028b6d14d101e62d5874e80bf044c151405d800609a202dc4830c0901660028a1a809f176c0468089079a0f2403c84f30541011600285ea8087020c0ec807480630194031849a805f0424021402d84362bcc03985ed073100ae49e812d1159007600182c904c9002e001824304d50026002806d09e206d42c14007899612242264005803a0b0400e800504fe002c0278ab90c9a191c30b83cb0d8e001c46c802b001210fc3514009803a002c55c86470796001c3268617000a09fc02e8045001206142a18aa10aa6114c2b9402b808a19dc550869c800f001c022867915421a8200ec36f0d490016002802f005a2a6a005c36f000a00c400586870d51002e002804f008a016c02c802d00560024017803100ba017c00e86870dde0b2c00581850d36098c3188213059e09fc1488a7d0dca2cdc26f81f70dc10076002804500621a1c33a400b800a0b2c00e400781c6001621d837f008a00b4017843d000e29cc08e8165001600143348677098e022c33c8551128607144db4165805e00c42288a25089d001608e800900ba011421d800714e6061c0b28004823b10ec0038a730646017402f811d092d05964f581f51381002e21d800714e610f419182010016022c37a84730dd1022e00383830875002e35d84730d6d0016003800500b20114193808b1206002402e80450876001c5398187000a0164193808b06fe00b401788ed11ca22fc0f7825304a223cc47f82f711ed001e0b2805d00b610ec005829906fe106c11a800701c20b94166843d000a01640228327011619e43808667098e0a0c15f8aab11f205344b0400b808a002c33981658876106c172839b0879002e20d843b00b6001c07082e5087a0c9c194841907360c9c02f800b065a0c8c022805d0cd619a433b867102ca0c9406e8675092e13621cdc37f07361a9220dc43b05ca10f41bf80450cc6106c3474383805600c453784ad096e0e0a21ec3230da50476017803100ba017c08e84d30936113a21dc04f0db50e362a2838c864f0dfc191804f08421be419386af16fa013c02284210cf60c9c357837f0c8e0f2c16a8a00864f013c21083270d81106e2638b7a8737131c167862c83ef15740fb437f8d0a0114330804f0d1a0164002800900ba106c04586810652061c34580850cfa05fc4774329808a0024005805f08790c8e191839b058e10ec341839b05761a4c11a83290506154c1bf4329808a19e435686e915422a1c194437f808a00bc01886cd0d4a19b4265837f089e0b3c3688471148910ee21d802b005e133c11581e5009e12fc3604453809e011433d847108ea2cdc33b443b89de10ec02280090016017402f84cf162208ac54a84990ace2d1c1cb841f06550806100847908ea1bc221fc0450012002c02f841b087b13d42b3841906562d1a1d4c2bf0359013e022866d009e0dbe3598327805600bc0e082c71689013e352804f098e07a616081ad85ae0ea2027c1ad0da61acc0278045005600bc33682d70c5e1a92027c4cf008a00bc018804f099219b4366844f064e11c43688a530cb2290c0dc8692809f1a0c015802f0a8a013c1b786550b42163415d81e90fc9013e2a784cf009e1b520d6c1ad05960e6a1d4c1bb087d0e6e015802f0c6106b6016802f05961a7c131829103590dfe265832686df01140158031160e164c33484e70c2a19aa194c02f0062132c227832708e206e437a4327805e00c423d4323899e013a0d6c003005a00ac01781ad0ca20b2c50786310d5506b6015802f0f8e0b2c31841658a8e00bc01884d108a50476017803102c9011602281ad005e)))) (q (q (ReplayFast.packedGroup 6 0x7ce24781f2868719443e4422389da088c3a840ad896a12bc1a98512809f02b402742f789de2b8a111c35d06b2146a110c31f06860cdc44140ab85ee0fec1fc82fb05da0f1c1108223015600f419143c785ee0bec17683e5083a1904191438b8a8a1cba194c47d0b490bde20f82c70efa0bdc3db82cb099a28f41c582bb0e5e1da43d8879b046e1554504401b802e006a17bc0a90f6507ce24483d5083507ae1388938815310740f582ed05f60bdc0f980a907ca289c5188b17002a2d6431783cf154a15220f9c3e503d60bb417d832283e30b4416e84c883df07c40f781f311dd048e49f88af0246260a143c2ef029f0a1c194814f02a22342194c8db02a62532143c90512d205344c141eb8a0607ac14386090bca0c7c18a864d14d22c6c12f80490a490a1e0f583c70a06128c58a41eb850e0ca41ee835d03d50f861f085de87bb0f8c1ee857906520d7414385030afa165c3478b2312d62c6c223840d1585165e19482870b2e0424066457d883a2cba2bcc329050e165c08485248a9702bc19a4549914222740a788ae879f24fc48f814f12350ca61438b23066a0f9419485c306520a1c59183350cce04d43314329850e140c20e854a85570f3c5054287850e0aac2bf804906090aae1e382870aca01241828663079e15f4148868d0a720ca41558688850f0bbc2b283cf005e15242bc82870d161a3c292468b82822bc4292454985de0f1c2a446899642292a1aac52d06a91a060758b328cf702bc33d45cf81921a02235c0eb0b9d05de165817682f305e423541fb85b607ea1e3c3f90a061a2420e83c7165e1a2a344c41d0d111a5e15483048d130fe42818b2f0d12159401785248d270b8416c84c88ae315c44f3468d8afa1a32347c53916421a02346c3fb16691a2e45d83ea8d130d641e6c0b707991a1e591854b0bf90c5e3da83170f6d19f64e3895d04e2270a2e9c3651585066e2e989890336263a2c6c58d0cf9082e25684b304151a161c488428d07005c0b586348cfb1cdc3c7467b907a28d233bc667025213f2300c291060d170e57885c28a93198c098860487930f242a4892c879304c41e440a58132029447a412d8cce04ec302402b80562662023caa7008e04b448f42a5854a266218cc31904d11346268859e80b31054200841500b1170e33185c30c3a14143004549826e24f21e4c13d1331016602c8503142a10842a443558a4e1a242c142458d060c02010c245004101661aa836900b20b9450a867b0ac219dc327843f0d0a151c5904355942a19ec58d867680b3285428b867b1616158433b859d0cfa2bfc1aa805907921a0e0eb83048cf7158433b877d0cf6167c1c282e509a21a0a342c0710bfa1a0e00c8a748d0301c415581188c0318044d4467d942a2c6a33dcb2d0b390f0e4cb895504ea2632066c3c3019a048448f4677882a19da33cc829028103d607580f512c119de585840115ae288c50a8421011a0502337c73f0cdd0d2e1a588348ceb2114090882e8bb702842ed46618cc203321e1c131019b0f0c4bb406f80762bc403780cc8ce7048c09288ac825b04b4450467192e62574282896e8ae314144f540378ae200da336c27704ea275a335c29104c90f26181830101620f22318c63108f62662004c0b10011199e45488b30a0a22c2317c62f130605244a6462f828a2a7a302c935128614144a0414382862412194c4fd065218bc0a2850513cd050630281410ccd19a628184350866162c304466791b6051c4a64141828605044684487890e01b2331c9ad13251986098813702422472317c62f130205044b3464f91761932318c1370c61193625784bb06f5033629a85330199192e18c8266807300d401c464580ca01842034637821e0a62318c1350242227a08fc11f107204ac412462f828a05244a5461796920eaa0ecc1cd03b213020f3c4af097a079a2fecac3010517ae2588ad8897312b425c45dd8bd6177409e813f112d17ae09b802a8bbb228c09d89248b1b11e423b878a81e703cc2c641dd83ba2de201cc0390bb9163630b891101de248a194c329028a05044ad432992f205244a341898b1a0622066c0cd065100ce01a80328ae302842f54189831215c44698153128900de01b85ea81e703cc2fe45d38332067c4c54037814a174a019c0370066231a30dc0350c3518ae04c80a3116d189e47a897b029a257230ec99311ea051c4ae4323864624144cd814712d1186e01988c48b8317043da461781ea03cc075894e815700ec055458d8ae216340a5814911851856168870882ef05dc14682628c0b25dc471814d12a91806485814712dd17f607b80ed122917ae46488bd11e1170623b87ce8b4f17042d388b48ba7025c470437786ee174a2eec0331199176e04b809d1125173e05c80de864f00d419345c392e6051c48745c1828e052c48c433d80720cf22d3c14911710ece26683b28b4b134c2a38a0c809b00a402645999376064c4e14253849e094c4d84595834e0612142c5c105090a0e2b583ec84f30a0c0bf82788b1b25244ba814711a915c62b88151028a053c46245718312050c0a088ca8adb066c0cf89ae88f704fc45243c3824e24b21b6c47b07860f141b68059045e0c12022c10b016e01122aec1bd0a8710cc26984c08a7f2b8452b40cf81de02e412780ce875712ec25a83aa8a6f043420141ab834a) (q (ReplayFast.packedGroup 6 0x14090831f062a12d425e8433095e10d4033858b0a32193453481e3091901460cc815c800b188400282910d9d001629685270b0a064415c806500a202dc002867e857304842968527173e1612116c05d03b6099a0c8c22d0a4629a40c8834d07ba17441e4831f062a10cc29685270b0210d42c28a77076612fc0908422845b148c534831f062a01c425d85fd0a5a12d42938581045a179207dc2eb0b3903e607d80f9106d0576319885e82430cac090815d063e0c5415c84250c9a2d7404442b9868e12f40ae8535056e149c296858505d60ae21a3c32b06b506862588809104a049440141998332064c423415d82ba0cac33a415d86ca064421b84350822104c19987a9087e003c18f83150b2210540008071065600a429684b50976149c1ad83ff07fa109400485fd15c60d2c03185e50cd2160c1a3868503420f24175821907aa057441d435b8a5a12d421984350a4e1604216858506b617141ee88fb14ed0d96195812186ca048436c43658656148c19ac52d0a4e097c593858486570c7c18a84bb0a6610a4326832b16ca103a195c4270a4e14b42c282f905fa079a061c0c3087d0aae1d187b4833b003c0ce41e383ae148a02ac05700aa1162090c121026a1f720cec05301a5062639d832282a30b2c023c0470312052c4398b15058606720a5c4b503c608ac5a78ba2828b0fa42cc40d782a2052c0a288da808f0624122805b01ae011c0c4824500b60aac1b281c113e9011e02382450312016c5ae833885570aac2114305827a1812122c049008e2bc4182824515160c8a182c05b05521f4c1e442839236051c4604047808e2d6c14140d785ca2c12023c04701ae016c0c48a1115a60bd402d80d716620bde25c81e10bd6175c0bd428381ae18c40c4c2c700b5011e06b804681cb1f643ef88390272200a06bc04908bd01ae4df866d12d1016e035863900b6086c114818101ca19e403580d700b608a40c080e50c61035e02d806b05da0bec072821b045218e406b8015010e0622072c7d300d7016c072806b016a0a8c141806f05ea053a141c06b00b602d419a82fb05fa0bd45698a5f04560a0c539849b0a090a0e02d80e5043601ac05a8071010e08ac0e681d505f61034205833505460bf45698a5f0ae207641e682830a09039602d806b05f604fa035c3c900b6075c292405b80b603942bc86cf05ee0332034c06900d60a6217bc0e5087e030c02d82f708422c5c2b9832285ef016c1e482bb05d60e1c259418f8e36118428840e580b62b3c02d86cf008e016c37680e505f204fa072c05b0dda149202dc04900b5018631c814080b7016c53483170842107c18383050b3614a458b818f083601840728140831f29a41f3405b80920c1c206831700b6117c2c883050b36076c2b883e680b7006c2068019062e108420f850309de0c1420282e7011e0bdc26784a508be016c1ad8591087e0f9c2ad8033065603cc007831f069600041e985d90802063c10c83370682220222fc7d30a490a0e24d849d0506117c2a142838506147421143cd873a0f3224ccb230669118616b82c309310f1e266859e81ef118424940ed81ee03b41e389948b2302f421f457d815201622bcc0af173d15ce17583c887db0fb44f8427784ee26ea09fc579027e04f444c412b8ae604ac09e891e8af322b409d893c8ae725fc093893c892b125428d4571962a18640ce45058f6a111c11d43ed8a0a27ca0f2c61303c9082649a8131132506360f789c7137207d447a41858aca08241f6405b830a016c0c640b3827624ea03ac0b300e9157648a893104ee24da2adcb4f03b90fee25d841a87cf07440ef84c083cb06f41fc81e487bf0f9c1ef4351826e04c448b4027804a009c490403186a2118c01843f995e617b403940f781f203da036c3fb07f201b2243c485090d05a60b4845c84a7094c497824d126d15360b3868282d305a45444549868a16b229cc105148114de08784028a5f1d94290c6510e8913de0e082c709ee0ad45b28b7e8a230b0c16086fc89f3156c2af876289ef0b1c5ca431386262d8a1c0c3bd099a0e02278c89b1155083e27c820e835b153c58340818582131c2f781ad0caa168404044d789ee18fa264c5310b09088e11185188967266c4ec8121026204d44c1893f115e175412244b1901220e2251c4f3043e2b8a247c4b1096e144a23dc50513dd113e1ac8536887715c44e3441b896212dc1b48b1887d306540cf89b886a30d441f48510883315740de881087af1a5406e86c4874f15ec2bb853882a325dc471815113350a5e14b8a6901121df4088831f062a0fac1d3844708310d860e08b7e852f0d843be8a0b07ae0ce418b86610a5e0824572829701a90d861b083e387c614821d7c53d0b450e1e278877505be1d021b0c387081610341d7811504d607f4211854d08361edc3be8361077e2b0c0b784d7062a164432c862308761eba1d7c387074f10fc06480bd14060c5a1c3caf1081a11ec2118405070e106c3db87d30efa0efc1d383af04aa1cbc3a585450b450ebe09b813d122224ac49489a1124e18ac1d78a7f089d11ee223811108331da420c87b6888f1da415f872e81ef03c407d894e81db03dc076895e88370e7452483dc87c704dc23d43d5961e0f521eec0b316350f563bb874e879f185426443c781de254a106c4b304190d4e2a7863b0ae5) (ReplayFast.packedGroup 6 0xbe02d872f005e1ecc3a580550f6e10bc32a85a100be2acc57b87ae80bf01543db802f0f661d2c16980598ab2020202ac0550e961ed401787b300b61cbc165805f0e2601b43d884f50ace05e420f87a500b201bc06e897112ae0fc41f784210e96037401787b30e26137c0dd823900b61e6c04281fb11a2055c048808c80db01543da874b05a208e401787b308ee09f420f80dd0f49017e02a805b0e5e0b2c3a582d1005e1ecc37b8a1f05ce2acc10a87a500de159c2e080f715a901562b0874b05a208e401787b300b61cbc0018ae714460a4402c857d0e26160c0dd847103560b0414f85f3148606e43d8816d07c100be01787b7083e1e943a580dd0abe0b4411c805b0e5e044c19f80550be2056c2f1827b04fe0912017c58f05360c5c02d872f000600bc3d8847f0ac62aea017c45509c200bc3d282d908de19540aa8a0500be1c4a017c2c102b2155402d872f00061b2c2b285830b0a1244032802f00da099c1af823314121e6a0acc05b05221cba02dc16500b61edc16c823704960e2c15f815882cb016c24f415589e6133c25284a302ca065c1b5821c80b7095402d8a230e2618b402d8a2305aa1c4a02dc24b0536016a02ac2d10abe03740aa85c90b8e17342f18a050cba137402a862502fa129c3898593042a1eda153ca590f36107424b87a482e30b94365856902e2011a132c53d0a9e2dca0b9c17304c909060d28240851f07bc4e3428d8a362d9c18340b7816e09e626583ce84d7151c23e84d3063909a62a98b0084cb15941bf814a817702ec3e342598552169a122c22b0d4d08d634b830680030004287422d8002091203ac00100e9088600083de843300041f34211800214e20ffc001074d079e0008bc283b300040ec41e3800219220eec00103b906c60008a3280870004021404f8002013a017c001005d06860008506833300042db419780022dba0c9c001145d064600084fe82cb0004531415d80020efa0a5c00104d504860008394823f00040ff410f80022c8205fc001017d04260008af080970004025410780021302081c28d051e0f2a080cb11045607dc276849481fb0b1415040fb85be258a07cc40506450396000810704b20e9a06bc2a9064502ee3a783430ed902de2c78692815b14ac26440ab859a035a004c235001102261cd836c80df039c07e406788520f3202ac239054d01462ab84f880530b1c1b0400985ba09e2002c099059d0006002804900010016002831f062a19341de80aa800b000425a84af001210ac002851301f1002600084bb14d22e245b2842900ce04fa002c005086a10cc249800108560d740564001801200043654009908a0c7c18a80290c9a00241ac8001000a21e418f83150052193400483590002001429a8409021e0144133808900b501460048029000201440028401063e0c54326847107d612d425d8379083a075c5d1868680a30004004800515b60e24002863c80130004002843508660aac3428001000a0c7c18a8433086a10dc24980290c9a0eec1d985c50dba1cac196800900a21ec43cd88850616059419280bb04222102014c77d00030394080842500020ef407d4001800a0154020803f007a0c7c18a80b707d6065c037822100020c7c014888d10420c9c441410181ca0c7c18a864d0202001421984350d7e1af423a86b881f7010401e800500aa199435a80fb065d040601d804107560c7c18a864d000a01543fd876b0d6103e6002810116290396072842501f104060028435086616343c6874d0f21039607c831f062a19340028a690822191412f80e481f70014219843516a903e605580f9096a29a41e887d281f310b41de83c514d2039658d8522816f00f4020800500aa199435a832f086602dc37187350dd502de332800500aa010401e8433086a1b7c37386f30e9a0cba028c05110a6067c42a40ab800a2c54037c005086610d43c9806e80cf0be417d806680df0014219843516ad019e00284b5086612bc21a851909261842032c3f7015501460ca819310bd002607c8733108100160028009021a048457c8121000a0024028854b03cd01460028009024202ac22784b5001212bc17d851900120014090852d086610d42938ad305f2162c2c14009800a0144004806504be047a032c0090a6a019403381d50cd5019e004860080cb0014586805080130014028810900120d6409080ab08050146002806500a203940048359024212d429a841d165e019c134826703aa182c5d1406780a2052a032c051001206840028359024214b4293851700ce14dc39e85c50b050146002812100120d6405585370a46076c28b81e306960c7c21a8437069e019419b840302061ea400080e9063e00a41aa85030a2a014410c4065907e04c4405400980ca14b429380090b060a4405b4065800a048403280ab07910196291852d0a4e00242c1800502420c7c18a84bb00ca01c450a85fc80cb0684037861700c901be080806e80cb14b425a80fb084500260328005024200240ae80ab066a047a0aec00500ca04241ae812108050026002810906ba15fc090852d096a14d421984af086a149c05b819d08060024055851904ca06c42c540b7961a0012032c523000a15fc29a822d000a2d24299806507ca0edc327800506ba14b425a84af0a4e2d745b080090a32179458d8083002a28fc3374065969e))) (q (q (ReplayFast.packedGroup 6 0xea4396806f08e211cc06b406f8f02004629f8744801301bc3c080110f0a1544044870f00be1e1c0428afd05c2195c2f187450ca205fc0048765137e1cb459d8abc810b00443c2805f0f0e0b340378781019e1de4044870f035a196452184ab14761e0c017808508221dea042c08509ca0c94218838f072211c41d684a903f2146a067c02f176e1e0a044c02f01d21d1400887850f0619443b282e309ed00463c1802f00de1e04071876508961e1c3a284e11432196452180110e1e0b8c04480ce80231e0c208877b00de1e040dc825708e21de41da801081c700bc07180e9882a1e1a071c74500de1e0416c8a5301c31954502833e81af15d43bf406f8f0601bc06b80db882200ba06bc0db0f0e159c3bd872d01ae1e143a28a97146e0b343b280dd04d20af42f040db8ef600bc39684ed01b62f243bc40db81ae1e142a084ed09ce267c32c86550c46168411584a5172e11c43bf8aaf06a6093455c406f8f06035c3c280db0eca01bc290878680df107c03740db80de15ac001823f033101be02f87870ef6035c3c284ed0e8a19443b282c501b6130c03740db8ca21d941d7800f022204dc32d40118116146c2168231045e004206bc4ed08fe1292067c22514aa146c0df820a805b0b8c010c4eb043600b40848012801b003401040c9801a040a022c00d008902c60068486813b0034325408d801a0c62044c00d0111022e006839a810300340db407d801a2dc203bc00d023901be006807c80db00341dc4041801a0f2a01ec00d074100ee0068a66802300341b7400f86720036365806f001e003401d803d002204640a04011802201bc01d803d0082050412f83c8808301bc01d803d01ae01b2008c07700de0104007800d007600f40a08a9100220c8c08c8147055204dc4b2406d80de01b203bc4110d8901be214841108261b0c1eb803b0022010401e8a6112d901b601d806e80af07fc1b140218192008408c40539336050c4c1403f858a08fc335403181fe1cec070824304cd004601889010022238c097819d1181004600888f9007e23bc01e88d105fa0bcc002890500e607bc3144031802223e417c88e30062004447c803d11a2003c2ff88c10292046c482861f11b500c6018801111f200f402982eb0645014e01888e3112a04cc4804031912a004447c800f00622304528825d04b60bf40f04031802223e417c813912010046008819d118200f44688057007e01b423580ef11de0654142401180a6003c125803111ce00440ed8901049e119a008c24b002200c44738057007e00f403688ef032a2344077804112120ac444a802301022304235824f0b7e24040e98005013a114c19e8337121e11944834031849600c202bc057007a2344020890907b62434212803f00da1a6202bc03d11a2010448483db121a0f6401f806d11de0654077805300ae01dc2f484070ade0a22040c24b174101de0208909121600fc01e806d0cbe23441ed890d11de0654077808b11c6109c34c403180a6003c2fd40058102264c00280488027078425c85eb08310016002895d0062049c4bd80b1000a190c4ae4005816210a40028427139e004c49a807701b627244bd808d0ef6033c1b98b8881b72734078897b01b60a2c185862713962dd4067407792f601dc067c129115101de1ed89cb01b62dd43134013800a049c4bd4005800a219449a40058852273400980db0009004e0848b4300ee22a4071813b1269001609d88a9000a004a058c0811325023604680811326219406d8627082e10e411e40a5872e17e2046c73b12b902060ad80810c3a042409a88a88103056c39d820880631cec49a4005800a10a44e6400581fe257408689cf020a042c07488f5006200144e54031939e24d41a280a5004a270c4ae82b100fe26bc01880cf03b62712018c345138616d42dc85f714ca180c1d8814503460fd428189d10ade00c203fc0b9164a09445cc401390ca24d401280af014a0ac40b18427139e0d14009813d138627140ed82ef135e15b433e82510305004e09e82f91389001e26683bd00fe1314009842d015e001c0af81f280ff004c0038489077a13341fb83ff06d2131418781f30782103c02580b10b9e0a32037c03d0281004e00384890389001e003839b17520ef42478381099a0dec02b801303aa1134190400797520ef42478381099a0dec216806f002629d40ea800680df2ea41de842d07fe0ff41b3406d91de09d4468405f882a00ba02dc73b028101560d38240805f00bc3b4805f08ba14c4295874b058e0724508805b0f6e015438982db00da1c1c539835709f61ec43cd808f11d501b602a8713005e1da43a582db00be2844163805b0f6e10840b8879b011e1e9456f8bba80bf016c3db802f05ca1da202dc02f0ed2016c3d980550e260b8415386550b420e34397874b058a08fc001865914861b2c1c1814b00be159457687b508b61ec202fc02f0ed2016c3d980550e260b8415386550b420e3439782c50d960ce4088874b09d2163c3d2806f0b5603740ad835104be0a5a02dc77d00aa1c4c274802f0ed21b2c0e0815d03c60b1c01481f709da1e6c3a5882900fe06943d880851432095c0bf86590f4a23a452182c303721cbc0fe8173055501563be805500b61edc397802f0ed2071c0f387b3071a191c4fd80fb0e95016e02a8a23008d015601784eb0ed1) (ReplayFast.packedGroup 6 0x18c00a8bb505f20bcc018801300ae005c02240578852194a022c019081604b403780568027005432182f900c6004c5da82f3006201143a781e10972069453784f1002e0f5405940458e52005e0e482f6802b0214084808500c600f417c82f30062005c00a839900d1005601882f3002a01cc5088045010d005604280af002a018c01e82f90062153414c8485114d005e04280af002a0204179801704da059c035814e802f0be41798a110062005c0158073008b063c1478510802f0bcc04280af002a02040228063007a0104537848b096e05ec00b85fc8083018c14c4015810a010403182f90af200c400a82f905e6284401586cf010501a6537806881071ca4302812509f90056057806d0106005406a812a808302142bc82f90062024428d8ba9008206bc5d94091810a15e40458362810b018c14c82f900260bcc01886cf010e12e415a8a6f031e048a031c08505f200ac0d481af00c60be417981b300622d7c08481c1037a024a042c29503520be417980310122284404288290056024e0c6851081230a6417c81b281130be425c8ba3008a2c42043c2f90055021617c82f3006206bc0d4820b176101fe2098b8c802700c4179801280ef2d9409f4007800e0022037c249001901ae2d883290e390156214804680a309cc028851f0eb1013e17f8031060101361638168806b13341bd4031809e01fc17d82fd05ea00c403b804d008d00c605a807f03020bec17e806f05f600d401882c305821c7a027c2fb006a01fc05a82f50302013c10d80b70bcd013e05a807f03020bec17e82f50542296c50880890459013617a8abe806301fc05a818105f60bf417a804d00620724027806b04361652027c643012500c610d804d05fa0bd44eb82fb00560134042807f05f60bf417a82c10062093c393403180aa00c4027404d85f602d417e82f5009a086c048802b012a190c5648015018a021c15989bb12fa23e414e81f50e15025617a82fd05f6013410d8091012901de568856100ee110a04ac27712c102462ca818b039229cc0f88278811302b4295853100ef01dc2c1404d84360214044824f00990226137827105f60bf417a808901fa072426c859505b61c0c582864312b1022616882db0e150216042807f016a0a8a042c2f5127e246c17e81ea80ff0bec17e82f502b6057c10d807f01b202140e48595001e0444321802b027a02242ae8091126609d448c409184e209bc4894089882a104420982c3012d021603f821b009a021420a818e810b1054026807f010a057c06c821b05ea0222042c64300361054042821b0b2a0252042c4130822105410d8111009a057c03f80d905f60bf417a815b012e02440ea8084812f1c8c39286fb0e42155c284409584360bf417a80b700d5013e027896881270acc1238ac88113063c044409184a6120a044c983024a24fa042c8af027224fa03fc2f500fe0bec17e80310436057c05a808501a60054043814e810b01fc17d812a80ff0bec17e815f163a01be13181d5027d013e13a89be809b0bec015404383262d92015c02b006a02244cc40358056024401a89010132024c04b89df115a2714214804f0086297c0334043809a010a027c50d034201361b881d8806b042401588ad013e277c1cf842914be013a015c09b13c2029c04a896500de0f6c4ee804d006a00ac053893d16ea1144050404d8136278404a896507b627741ec83450682028a01ac06f07b2026c04a80a5120227844b283db13ba029c49e80eb004a00d404289d500fe26d40a6897f027e2d940ea84d5039e00141888711033e17e454089db047601341848a5c814b02541524085812a02944b2406f812a2594037808512020a94052c153014902160538109027d01be037809b13c202544b280a7127a03ac01280350b5a275404d89e1012a2594053893d01d60fcc306860f0b7616cc235828111b901be04d89e1012a2594053893d017203ac1a2834106920cec04289df13b6278c4ee83c9008a275403780df0b7a16cc0608ab10d0103061bb813e80df02544b2827500de26f2052c2f313b1028e05289de8137028c213809a80570424015409b812a012404d40a7818222b4053812912fd030605380a30cf628d40608a0a814f219405140a5814a276a051c09501370f8c08482a48113026c04488ac814319cc4bf40958142190c04a40a18e7604aa04ac73b0791022605180a1012a277c4e2890116c213541b881cd0242047c053408586760d044ee830d13b501be186837d06ea235c231816b0726041a02cc89d112a051c4524011843e06f45c54009805e03a4008870f00121e1402c84eb0a5d00263be80110e1e002402c84eb15d61d943bd85a90caa16845598af70efd0166396854500121d1416f805880230024008806e80b30b0c2504011802202143c28009098e016423881ed011207a43b240898006158c1488587047e00fc0a581a509ae11b41108312810b002402c847108f21dfc2ba80090e5a0b84161826480b31d14042876505ae07b402c8008810b021400880090a060b1411f87450ab2295c32b81fd0efe269c2208785007e05bc2b18a570cb2188c557826b0efd0216004806f8e5a1d1421e8a5680231e04008806f0e5a0b0c037872d0a8a1e0400484c70aaa136c50e82dd0e8901be3c0800908e61dfc03781fd0ec901be00484c70f02)) (q (ReplayFast.packedGroup 6 0xc4328003001e2d9426a80af00e2005c017801d0002057c0188013000a006404e808d02ee105426282f307f200ec05b843a801f000c00e800100620064096800f0011005e017807f000700bc208801b1612000c09580170576042405a4003805e006c00080050006057c0358008803b00bc214802f0046006a007c38509a22da2000c01500420bbc007802105e60b8c02f82af0002057c2138161011616240588413012606c426a800880030084000803f176a0abc177801d022e04fc05786348003297c569800100420abc17782f3003a0b8c02f886500b605ec2a384d305ee2d9403e85890b0a11242b2842303620e742e9400190ca008415782ef003a00040268b5f027d00060b3801f00420abc15682f315a6297c0128b6500fa02bc1fd817503ba16245b48aff00ce0002012c02105de04fa010c02f0042284420880250062111407c4025957e004c03a402180260082011c42900520094011852500e200360ed82a90032001400682eb00b9008e2088029004a0aa400c8b6b000a11a421284290e7617542c8826100de01642ed821301da00e40118135033626ac54889a5067616b2012c42508520094013802b04021624068829300da0f741f1402b88520094013840b00f20212012c429079210a401240298852004c1e4842908d20622013c013079100961f180150b21006e01e80410a51005600a801b0382004c016801d0452072c012401b802a011c00980150382009c01480950142103400d805516ca02ac1bd401b802607040508015046a2eb404d863700362c6a014c027002600540e080290dda2ed411a402980560f2409f8055015e2d945af84d5098a025c1824027804e1044009801503820adc295853101ce0504108812a804f005401680130382042434880290bd600cc59880270ced00ce0168413011d009603a804f006201a4191401b812210b200ac2c9002a0f241648015010a2c9c58f4015963e04540e082c913460bcc51a82a080270b2c16380048023025405682cb013e021404d80b3014a10b2002c011000a0bbc01584470026181c0024013802200140308bb5003601fc01882ef02be058401581bd0132004c5b28b5f09aa10a426284650609004e57a81e117260052002c0110092018400d801100262ed401b807f009610442e584130852105403282bb0062006401281e50146010c0de8073041e10fc0c383330e3a043c00280630876021c338853b07da01441ed8271040a1d62012c415006202dc01985f5004900ce21d8088804b00cc20a80b700ca00c40098a5d127e27a4040814513ce014c01280f50a91012e2098429081a10540b0815f00ca00c4045858901621c74039809304322e0c0044037817200460088061006e17743768084806f01842c880110791009e25c81e10a862d32008c0110a4a1f4c030401183ae001403081d103be01ec0d8859b00220644174401180c20064008802f08222dac5b1842c8023004403080c303a2077c03d82eb0362166c0138151084602a40c240278022018400c80c3021207440eb81df087e032c2c8807b05d603cc04181db0336009c0d8859b0c36173c17481ed040e02ec01b842d135a085c0258331030e233c08740bb88220184061842507862a443a4401180c207440ef807b03b606c42cd801105d1020e030859101860424098808280f7018408480c30645018605d810900f6018406640bb80f614a205ac287005501ee02480b505de057c0b084130176053c03d8b1708ae005a05dc04902be031c50580088173004c02740b5805602d415d8b5b025502d615d863105760424030866080d702fc58e850a802300440354035806a01aa003c00700d502ce064806a815b08ac03540ab820201aa033c50300cd0006000806a814f0f1c03540a5844601aa051c9fd00d500a6014806a81432dfc035408b811601aa04fc1c300d5026e113806a813306d403540978a060e9204ac4cf00d5024e281850081230ef403540898a3601aa043c47b13d901e62bd857701c901ae035802f00f2105405d4079805e036c3d5806b0f8e1d3c20a87c901ba0b7c4fc86570caa178c2d082690e6213ac0fe8b1f09021eec0888ab9026e01e2035c02f012201ac048874f01b61eac043805f0f92037408884050fa60224292810908261e7c273807906a204c412c408980be1f240ad842702c2057c00980790b1202c4044409180be0244209874f0eda1f243cf80e115d102463b987d507aa138a044c4e10f81021e5c882c50522003c4328085810a0c1a016c2c70059021600e804e80b703f4174401d85da00c400e8631010a016c330401d85da00c41e4803105da0f8c17881d500e202f408c801d0fa50216101882881070a0c496408194522792022c32316560112032c081084e019424c4081884e2c2a03ac04f00260c0a037c2ed000901ae163800e80d32a2c5d78a7880c7275c47c815312c1004627984cf037a128c03a801080a7241404c89e6802f005c48f813b11410136057813e808b02ac02940418212050201ec73b0199004e0858012802f04a40938898802b12b410640138062005400980af16ca1d6c00b8041007a02045d4403d85e60be400a801316ca02bc00b804109aa2ed40188063007a00ec18d804d00560c14394404189aa131200bc01500261d6c5b2806300d9004e01880890082) (ReplayFast.packedGroup 2 0xe0004003801300060014038800d027e1c540538008800b000c00c840d001a02b40028119017a002c04e810b00ae02242d7803500ed001e017800d000e00540088004801b00bc00e8003001e10b400b83c90a4a01c4084800d0089005e017801d001e10b412f8002801f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16508 : (runProg 6 (evenMask 217) (s16508,get4 s16508 0) p16508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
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
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h62 h64 h78 h86 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s16508 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z6106,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1161,(R Z2289 u106 106),Z3649⟩,⟨⟨(R u86 Z270 86),Z6634,(R u86 Z270 86),(R u86 Z270 86)⟩,Z1396,Z2698,Z4270⟩,⟨⟨(R u68 Z580 68),(R (R Z7000 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,(R (R u96 Z1655 96) u128 128),Z2857,Z5205⟩,⟨⟨Z938,Z7368,Z938,Z938⟩,(R Z1974 u110 110),(R Z3099 u128 128),(R (R (R Z5667 u38 38) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6226,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u96 Z1213 96),(R u111 (R u109 Z2441 109) 111),Z3778⟩,⟨⟨(R u4 Z351 4),(R (R Z6778 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,(R Z1470 u61 61),(R u53 Z2722 53),(R Z4358 u91 91)⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z7068,(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,(R Z1762 u106 106),(R u57 Z2918 57),(R Z5316 u91 91)⟩,⟨⟨(R u4 Z989 4),Z7468,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2013,Z3331,(R (R Z5714 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z6330,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u121 Z1270 121),Z2582,Z3861⟩,⟨⟨(R u65 Z422 65),(R (R Z6900 u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u62 (R u14 Z1510 14) 62),(R (R u117 Z2752 117) u125 125),(R Z4510 u38 38)⟩,⟨⟨(R u15 Z706 15),(R (R Z7162 u64 64) u128 128),(R u15 Z706 15),(R u15 Z706 15)⟩,(R u4 Z1833 4),(R u57 Z2950 57),(R (R Z5424 u48 48) u91 91)⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R (R Z7632 u64 64) u128 128),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,Z2072,Z3428,(R (R Z5779 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6466,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1331,Z2648,Z4190⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6940,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R u15 Z1573 15),(R u53 Z2817 53),Z4674⟩,⟨⟨(R u96 Z804 96),(R (R Z7247 u64 64) u128 128),(R u96 Z804 96),(R u96 Z804 96)⟩,(R u53 Z1883 53),(R u121 Z3026 121),(R Z5500 u91 91)⟩,⟨⟨(R u86 Z1123 86),(R (R Z7762 u64 64) u128 128),(R u86 Z1123 86),(R u86 Z1123 86)⟩,(R u111 Z2220 111),Z3574,Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6130,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1176,(R Z2294 u106 106),Z3691⟩,⟨⟨(R Z329 u79 79),Z6666,(R Z329 u79 79),(R Z329 u79 79)⟩,(R Z1419 u32 32),Z2703,Z4291⟩,⟨⟨(R u68 Z587 68),(R (R Z7021 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1659,(R Z2881 u64 64),(R Z5221 u91 91)⟩,⟨⟨(R Z967 u91 91),Z7399,(R Z967 u91 91),(R Z967 u91 91)⟩,Z1984,(R Z3103 u128 128),(R Z5675 u38 38)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z6254,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u96 (R u86 Z1222 86) 96),(R u111 Z2489 111),Z3787⟩,⟨⟨(R u68 Z365 68),(R (R Z6828 u64 64) u128 128),(R u68 Z365 68),(R u68 Z365 68)⟩,Z1476,(R u53 Z2735 53),Z4398⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z7076,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,Z1789,(R u121 Z2933 121),Z5336⟩,⟨⟨(R u68 Z1004 68),(R (R Z7478 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u111 Z2021 111),Z3352,(R (R Z5756 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z6354,(R u4 Z156 4),(R u4 Z156 4)⟩,(R Z1282 u91 91),Z2602,Z3874⟩,⟨⟨(R u65 Z430 65),Z6907,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u86 Z1531 86),(R u62 (R u53 Z2758 53) 62),(R (R (R Z4563 u42 42) u48 48) u106 106)⟩,⟨⟨(R u15 Z711 15),Z7179,(R u15 Z711 15),(R u15 Z711 15)⟩,(R u4 Z1838 4),(R u121 Z2976 121),(R (R (R Z5464 u42 42) u91 91) u106 106)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7666 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2078,Z3463,(R (R Z5785 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z6498,(R u68 Z172 68),(R u68 Z172 68)⟩,Z1338,Z2660,(R Z4206 u38 38)⟩,⟨⟨Z546,Z6961,Z546,Z546⟩,(R (R Z1605 u79 79) u91 91),(R u53 Z2821 53),Z4682⟩,⟨⟨(R u65 Z845 65),(R (R Z7264 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u117 (R u109 Z1905 109) 117),(R u121 Z3037 121),(R (R (R Z5544 u42 42) u48 48) u106 106)⟩,⟨⟨(R u86 Z1127 86),(R (R Z7790 u64 64) u128 128),(R u86 Z1127 86),(R u86 Z1127 86)⟩,(R u111 Z2228 111),Z3585,Z6002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6162,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1180,(R u111 (R u109 Z2428 109) 111),Z3727⟩,⟨⟨Z334,(R (R Z6710 u64 64) u128 128),Z334,Z334⟩,(R u96 Z1433 96),Z2710,(R (R Z4322 u38 38) u91 91)⟩,⟨⟨Z599,Z7038,Z599,Z599⟩,(R u65 Z1698 65),Z2904,(R (R Z5268 u42 42) u106 106)⟩,⟨⟨(R u4 Z973 4),Z7428,(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2003 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z5698 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6294,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u96 Z1228 96),(R u57 (R u53 Z2518 53) 57),Z3823⟩,⟨⟨(R u68 Z372 68),(R (R Z6873 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1495 u125 125),(R u117 Z2740 117),(R Z4472 u38 38)⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z7096,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,Z1816,(R u121 Z2938 121),(R (R Z5378 u42 42) u106 106)⟩,⟨⟨(R u68 Z1012 68),Z7513,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R (R Z2056 u38 38) u48 48),Z3359,(R (R (R Z5769 u42 42) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z6398 u64 64) u128 128),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1302,Z2610,Z3880⟩,⟨⟨(R Z487 u78 78),(R (R Z6916 u64 64) u128 128),(R Z487 u78 78),(R Z487 u78 78)⟩,(R u15 Z1565 15),(R u117 Z2785 117),(R (R Z4570 u42 42) u106 106)⟩,⟨⟨(R u15 Z719 15),Z7193,(R u15 Z719 15),(R u15 Z719 15)⟩,(R u68 Z1854 68),(R u57 Z3001 57),(R (R (R Z5470 u42 42) u91 91) u106 106)⟩,⟨⟨(R u86 Z1110 86),(R (R Z7687 u64 64) u128 128),(R u86 Z1110 86),(R u86 Z1110 86)⟩,(R u121 Z2123 121),Z3489,(R Z5839 u48 48)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6546,(R u65 Z206 65),(R u65 Z206 65)⟩,Z1347,Z2666,Z4218⟩,⟨⟨(R u4 Z555 4),Z6976,(R u4 Z555 4),(R u4 Z555 4)⟩,(R u96 Z1637 96),(R u117 Z2835 117),Z4694⟩,⟨⟨(R Z885 u22 22),(R (R Z7286 u64 64) u128 128),(R Z885 u22 22),(R Z885 u22 22)⟩,Z1954,Z3072,(R (R Z5550 u42 42) u106 106)⟩,⟨⟨Z1135,(R (R Z7836 u64 64) u128 128),Z1135,Z1135⟩,Z2252,Z3593,Z6034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6186,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1208 u22 22) u32 32),(R u111 Z2433 111),Z3756⟩,⟨⟨(R u4 Z341 4),(R (R Z6747 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R Z1444 u91 91),Z2716,(R (R Z4344 u48 48) u91 91)⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z7044,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1744,(R Z2909 u128 128),(R (R Z5274 u42 42) u106 106)⟩,⟨⟨(R u4 Z982 4),(R (R Z7452 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2009,(R (R Z3237 u47 47) u61 61),(R (R Z5708 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z6310,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u57 Z1248 57),(R u121 (R u117 Z2551 117) 121),Z3854⟩,⟨⟨(R u1 Z389 1),Z6892,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1499 u125 125),(R u117 Z2745 117),(R Z4492 u38 38)⟩,⟨⟨(R u14 Z669 14),(R (R Z7127 u64 64) u128 128),(R u14 Z669 14),(R u14 Z669 14)⟩,(R u4 Z1825 4),(R (R u121 Z2945 121) u125 125),Z5408⟩,⟨⟨Z1023,(R (R Z7577 u64 64) u128 128),Z1023,Z1023⟩,Z2067,Z3420,(R (R Z5774 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6426,(R u68 Z164 68),(R u68 Z164 68)⟩,Z1317,Z2634,Z3884⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z6927,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u15 Z1569 15),(R u53 Z2807 53),(R (R Z4580 u42 42) u106 106)⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R Z7226 u64 64) u128 128),(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,(R u68 Z1862 68),(R u57 Z3012 57),(R Z5480 u91 91)⟩,⟨⟨(R u86 Z1118 86),(R (R Z7740 u64 64) u128 128),(R u86 Z1118 86),(R u86 Z1118 86)⟩,Z2189,Z3540,Z5958⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6606,(R u65 Z213 65),(R u65 Z213 65)⟩,Z1363,Z2677,Z4242⟩,⟨⟨(R u4 Z564 4),(R (R Z6991 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,(R u96 Z1644 96),(R u117 Z2845 117),Z4718⟩,⟨⟨(R u86 Z908 86),Z7334,(R u86 Z908 86),(R u86 Z908 86)⟩,Z1966,Z3092,(R (R (R Z5653 u38 38) u42 42) u106 106)⟩,⟨Z1153,Z2276,Z3633,Z6078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6110,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1163,(R Z2290 u106 106),Z3651⟩,⟨⟨(R Z276 u78 78),Z6646,(R Z276 u78 78),(R Z276 u78 78)⟩,Z1398,Z2699,(R (R Z4274 u42 42) u106 106)⟩,⟨⟨(R u68 Z581 68),Z7007,(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R u96 Z1656 96) u128 128),Z2859,Z5207⟩,⟨⟨Z941,(R (R Z7369 u64 64) u128 128),Z941,Z941⟩,(R Z1975 u110 110),(R Z3100 u128 128),(R (R (R Z5668 u38 38) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z6230 u64 64) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u96 Z1216 96),(R u111 (R Z2452 u79 79) 111),Z3780⟩,⟨⟨(R u4 Z352 4),Z6783,(R u4 Z352 4),(R u4 Z352 4)⟩,(R Z1471 u61 61),(R u53 Z2724 53),(R Z4366 u91 91)⟩,⟨⟨(R u14 Z657 14),Z7071,(R u14 Z657 14),(R u14 Z657 14)⟩,(R Z1763 u106 106),(R u57 Z2922 57),(R Z5318 u91 91)⟩,⟨⟨(R u4 Z990 4),Z7469,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u111 Z2014 111),Z3335,(R (R Z5716 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z6342,(R u4 Z152 4),(R u4 Z152 4)⟩,(R u121 Z1271 121),Z2585,Z3866⟩,⟨⟨(R u65 Z424 65),Z6901,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u62 (R u14 Z1519 14) 62),Z2753,(R (R Z4516 u42 42) u106 106)⟩,⟨⟨(R u15 Z707 15),(R (R Z7172 u64 64) u128 128),(R u15 Z707 15),(R u15 Z707 15)⟩,(R u4 Z1834 4),(R u62 (R u57 Z2951 57) 62),(R Z5430 u91 91)⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),(R (R Z7642 u64 64) u128 128),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,Z2073,Z3430,(R (R Z5780 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6474,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1335,Z2649,(R Z4194 u91 91)⟩,⟨⟨(R Z543 u91 91),(R (R Z6945 u64 64) u128 128),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u96 Z1581 96),(R u53 Z2818 53),Z4676⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z7250,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,(R u53 Z1887 53),(R u121 Z3027 121),(R Z5502 u91 91)⟩,⟨⟨(R u86 Z1124 86),(R (R Z7768 u64 64) u128 128),(R u86 Z1124 86),(R u86 Z1124 86)⟩,(R u111 Z2221 111),Z3575,Z5978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6142,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1177,(R u111 (R u109 Z2334 109) 111),Z3692⟩,⟨⟨Z330,(R (R Z6670 u64 64) u128 128),Z330,Z330⟩,(R Z1420 u32 32),Z2706,Z4294⟩,⟨⟨(R u68 Z589 68),(R (R Z7026 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u1 Z1663 1),Z2891,(R (R Z5225 u42 42) u106 106)⟩,⟨⟨(R Z968 u91 91),Z7400,(R Z968 u91 91),(R Z968 u91 91)⟩,Z1990,(R Z3104 u128 128),(R Z5693 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6270,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u96 (R u86 Z1223 86) 96),Z2498,Z3789⟩,⟨⟨(R u68 Z366 68),Z6839,(R u68 Z366 68),(R u68 Z366 68)⟩,Z1479,(R (R u53 Z2736 53) u61 61),Z4406⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z7077,(R u46 (R u14 Z662 14) 46),(R u46 (R u14 Z662 14) 46)⟩,Z1813,(R u121 Z2934 121),Z5339⟩,⟨⟨(R u68 Z1006 68),(R (R Z7482 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2026,Z3353,(R (R Z5757 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6374,(R u4 Z157 4),(R u4 Z157 4)⟩,Z1288,Z2607,Z3875⟩,⟨⟨(R u65 Z431 65),Z6908,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u96 (R u86 Z1537 86) 96),(R u117 Z2780 117),(R (R (R Z4564 u42 42) u48 48) u106 106)⟩,⟨⟨(R u15 Z713 15),Z7186,(R u15 Z713 15),(R u15 Z713 15)⟩,(R u68 Z1848 68),(R u121 Z2981 121),(R (R (R (R Z5466 u42 42) u48 48) u91 91) u106 106)⟩,⟨⟨(R u117 Z1069 117),(R (R Z7672 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2080,Z3465,(R (R Z5787 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6510,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1339,Z2661,Z4210⟩,⟨⟨(R u4 Z548 4),Z6962,(R u4 Z548 4),(R u4 Z548 4)⟩,(R u96 Z1633 96),(R u53 Z2822 53),Z4684⟩,⟨⟨(R u65 Z849 65),Z7276,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u117 (R u109 Z1911 109) 117),(R u121 Z3039 121),(R (R Z5545 u42 42) u106 106)⟩,⟨⟨(R u86 Z1128 86),(R (R Z7796 u64 64) u128 128),(R u86 Z1128 86),(R u86 Z1128 86)⟩,(R u111 Z2233 111),Z3586,Z6006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6166 u64 64) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,(R u111 (R u109 Z2429 109) 111),Z3729⟩,⟨⟨(R u4 Z335 4),Z6716,(R u4 Z335 4),(R u4 Z335 4)⟩,Z1435,Z2713,(R (R (R Z4330 u42 42) u91 91) u106 106)⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z7040,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,(R u65 Z1700 65),(R Z2906 u128 128),(R (R (R Z5270 u42 42) u48 48) u106 106)⟩,⟨⟨(R u4 Z976 4),(R (R Z7433 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2004,(R (R Z3233 u61 61) u64 64),(R Z5699 u38 38)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z6298,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1235,(R u121 (R u117 Z2538 117) 121),Z3828⟩,⟨⟨(R u68 Z373 68),(R (R Z6883 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R Z1496 u125 125),(R u117 Z2741 117),(R (R (R Z4474 u38 38) u42 42) u106 106)⟩,⟨⟨(R u14 Z666 14),Z7098,(R u14 Z666 14),(R u14 Z666 14)⟩,Z1817,(R u121 Z2942 121),Z5403⟩,⟨⟨(R u68 Z1013 68),Z7522,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2059,Z3413,(R (R (R Z5770 u42 42) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6402,(R u68 Z161 68),(R u68 Z161 68)⟩,Z1305,Z2611,Z3881⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z6917,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1566,(R u117 (R u86 Z2786 86) 117),(R (R Z4574 u42 42) u106 106)⟩,⟨⟨(R u15 Z722 15),Z7197,(R u15 Z722 15),(R u15 Z722 15)⟩,(R u68 Z1857 68),(R u57 Z3003 57),(R (R (R Z5472 u42 42) u91 91) u106 106)⟩,⟨⟨(R u86 Z1113 86),Z7688,(R u86 Z1113 86),(R u86 Z1113 86)⟩,(R u121 Z2125 121),Z3498,(R Z5843 u48 48)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z6566 u64 64) u128 128),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1348,Z2667,(R Z4226 u48 48)⟩,⟨⟨(R u4 Z557 4),Z6980,(R u4 Z557 4),(R u4 Z557 4)⟩,(R u96 Z1638 96),(R u117 Z2836 117),Z4696⟩,⟨⟨(R u86 Z895 86),(R (R Z7292 u64 64) u128 128),(R u86 Z895 86),(R u86 Z895 86)⟩,Z1957,(R Z3074 u64 64),(R Z5568 u48 48)⟩,⟨⟨Z1137,(R (R Z7848 u64 64) u128 128),Z1137,Z1137⟩,(R (R Z2264 u42 42) u48 48),Z3594,Z6038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6190,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 (R u86 Z1210 86) 96),(R u111 Z2435 111),Z3763⟩,⟨⟨(R u4 Z345 4),Z6754,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1447,Z2717,(R Z4346 u91 91)⟩,⟨⟨(R u14 Z653 14),(R (R Z7052 u64 64) u128 128),(R u14 Z653 14),(R u14 Z653 14)⟩,Z1750,(R Z2910 u128 128),(R (R Z5276 u42 42) u106 106)⟩,⟨⟨(R u4 Z984 4),(R (R Z7460 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2010,(R u111 Z3257 111),(R (R (R Z5710 u42 42) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z6314,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u57 Z1253 57),Z2560,Z3858⟩,⟨⟨(R u65 Z415 65),Z6894,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1500,(R u117 Z2747 117),(R Z4494 u38 38)⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z7128,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,(R u4 Z1827 4),Z2946,Z5409⟩,⟨⟨(R u53 Z1038 53),(R (R Z7587 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2068,Z3422,(R (R Z5775 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6442,(R u68 Z165 68),(R u68 Z165 68)⟩,Z1326,Z2635,Z3885⟩,⟨⟨Z493,(R (R Z6931 u64 64) u128 128),Z493,Z493⟩,(R u15 Z1570 15),(R u53 Z2808 53),(R (R Z4586 u42 42) u106 106)⟩,⟨⟨Z758,Z7229,Z758,Z758⟩,(R u68 Z1863 68),(R u57 Z3013 57),(R (R Z5491 u48 48) u91 91)⟩,⟨⟨(R u86 Z1119 86),(R (R Z7747 u64 64) u128 128),(R u86 Z1119 86),(R u86 Z1119 86)⟩,Z2198,Z3547,Z5962⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6622,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1364,Z2693,Z4250⟩,⟨⟨(R u4 Z566 4),Z6992,(R u4 Z566 4),(R u4 Z566 4)⟩,(R u96 Z1646 96),(R u117 Z2846 117),(R Z5193 u91 91)⟩,⟨⟨Z914,(R (R Z7342 u64 64) u128 128),Z914,Z914⟩,(R Z1971 u110 110),Z3093,(R (R (R Z5663 u38 38) u42 42) u106 106)⟩,⟨Z1155,Z2278,Z3637,Z6094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6114,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1165,(R Z2291 u106 106),Z3684⟩,⟨⟨(R u15 Z301 15),(R (R Z6650 u64 64) u128 128),(R u15 Z301 15),(R u15 Z301 15)⟩,(R Z1415 u32 32),Z2700,(R Z4286 u48 48)⟩,⟨⟨(R u68 Z583 68),(R (R Z7008 u64 64) u128 128),(R u68 Z583 68),(R u68 Z583 68)⟩,(R (R u96 Z1657 96) u128 128),Z2878,(R Z5208 u91 91)⟩,⟨⟨(R Z964 u91 91),(R (R Z7387 u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,(R Z1976 u110 110),(R Z3101 u128 128),(R (R (R Z5669 u38 38) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z6234,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u96 Z1217 96),(R u111 Z2485 111),Z3784⟩,⟨⟨(R u4 Z353 4),(R (R Z6792 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,(R Z1472 u61 61),(R u53 Z2725 53),(R (R Z4382 u42 42) u106 106)⟩,⟨⟨(R u14 Z658 14),Z7072,(R u14 Z658 14),(R u14 Z658 14)⟩,Z1782,(R u121 Z2930 121),(R Z5326 u91 91)⟩,⟨⟨(R u68 Z999 68),(R (R Z7473 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u111 Z2018 111),Z3337,(R (R (R Z5754 u42 42) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z6346 u64 64) u128 128),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u121 Z1279 121),Z2598,Z3868⟩,⟨⟨(R u65 Z427 65),Z6902,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u96 Z1527 96),(R u53 Z2754 53),(R (R Z4556 u42 42) u106 106)⟩,⟨⟨(R u15 Z708 15),Z7173,(R u15 Z708 15),(R u15 Z708 15)⟩,(R u4 Z1836 4),(R u62 (R u57 Z2953 57) 62),(R (R (R (R Z5444 u38 38) u42 42) u91 91) u106 106)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7651 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2076,Z3460,(R (R Z5782 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6486,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1336,Z2658,(R Z4196 u91 91)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z6957,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,(R u96 Z1583 96),(R u53 Z2819 53),Z4678⟩,⟨⟨(R u1 Z814 1),(R (R Z7256 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u117 Z1900 117),(R u121 Z3028 121),(R (R (R Z5522 u38 38) u42 42) u106 106)⟩,⟨⟨(R u86 Z1125 86),(R (R Z7781 u64 64) u128 128),(R u86 Z1125 86),(R u86 Z1125 86)⟩,(R u111 Z2222 111),Z3577,Z5990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6146,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1178,(R u111 (R u109 Z2336 109) 111),Z3725⟩,⟨⟨(R Z332 u79 79),Z6682,(R Z332 u79 79),(R Z332 u79 79)⟩,(R u96 Z1431 96),Z2707,Z4310⟩,⟨⟨(R u68 Z590 68),(R (R Z7030 u64 64) u128 128),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u65 Z1689 65),Z2895,Z5234⟩,⟨⟨(R Z969 u91 91),(R (R Z7422 u64 64) u128 128),(R Z969 u91 91),(R Z969 u91 91)⟩,(R Z2001 u47 47),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z5694 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6286,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u86 Z1224 86),(R (R Z2506 u110 110) u128 128),Z3792⟩,⟨⟨(R u68 Z367 68),(R (R Z6847 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1485,(R u117 Z2737 117),Z4410⟩,⟨⟨(R u14 Z663 14),(R (R Z7081 u64 64) u128 128),(R u14 Z663 14),(R u14 Z663 14)⟩,Z1814,(R u121 Z2936 121),(R (R (R Z5353 u38 38) u42 42) u106 106)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7488 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2030,Z3355,(R (R Z5758 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z6378,(R u4 Z158 4),(R u4 Z158 4)⟩,Z1299,Z2608,Z3876⟩,⟨⟨Z436,Z6910,Z436,Z436⟩,Z1553,(R u117 Z2782 117),(R (R Z4566 u42 42) u106 106)⟩,⟨⟨(R u15 Z716 15),(R (R Z7187 u64 64) u128 128),(R u15 Z716 15),(R u15 Z716 15)⟩,(R u68 Z1851 68),Z2999,(R (R (R Z5467 u42 42) u91 91) u106 106)⟩,⟨⟨(R u86 Z1105 86),(R (R Z7677 u64 64) u128 128),(R u86 Z1105 86),(R u86 Z1105 86)⟩,Z2081,Z3467,Z5802⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6514,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1340,Z2663,(R (R Z4214 u42 42) u106 106)⟩,⟨⟨(R u4 Z551 4),Z6969,(R u4 Z551 4),(R u4 Z551 4)⟩,(R u96 Z1634 96),(R u117 Z2833 117),Z4690⟩,⟨⟨Z859,(R (R Z7277 u64 64) u128 128),Z859,Z859⟩,(R u117 (R u109 Z1914 109) 117),(R Z3050 u91 91),(R (R Z5547 u42 42) u106 106)⟩,⟨⟨Z1129,(R (R Z7822 u64 64) u128 128),Z1129,Z1129⟩,Z2239,Z3589,Z6022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6170,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1189,(R u111 (R u109 Z2430 109) 111),Z3730⟩,⟨⟨(R u4 Z339 4),(R (R Z6730 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u96 Z1438 96),Z2714,(R (R (R Z4332 u42 42) u91 91) u106 106)⟩,⟨⟨(R u109 Z644 109),Z7042,(R u109 Z644 109),(R u109 Z644 109)⟩,Z1712,(R Z2907 u128 128),(R (R Z5271 u42 42) u106 106)⟩,⟨⟨(R u4 Z978 4),Z7439,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2007,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5701 u38 38)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z6302,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u57 Z1239 57),(R u121 (R u117 Z2544 117) 121),Z3829⟩,⟨⟨(R u68 Z377 68),Z6884,(R u68 Z377 68),(R u68 Z377 68)⟩,(R Z1497 u125 125),(R u117 Z2742 117),(R Z4480 u38 38)⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R (R Z7117 u64 64) u128 128),(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,Z1818,(R u121 Z2943 121),Z5404⟩,⟨⟨(R u68 Z1015 68),(R (R Z7530 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2064,Z3417,(R (R (R Z5771 u42 42) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6406,(R u68 Z162 68),(R u68 Z162 68)⟩,Z1310,Z2613,Z3882⟩,⟨⟨(R Z490 u106 106),Z6923,(R Z490 u106 106),(R Z490 u106 106)⟩,(R u15 Z1567 15),(R u117 (R u86 Z2789 86) 117),(R (R Z4578 u42 42) u106 106)⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z7201 u64 64) u128 128),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,(R u68 Z1859 68),(R u57 Z3010 57),(R Z5476 u91 91)⟩,⟨⟨(R u86 Z1114 86),(R (R Z7696 u64 64) u128 128),(R u86 Z1114 86),(R u86 Z1114 86)⟩,(R u121 (R u109 Z2126 109) 121),Z3505,(R Z5849 u48 48)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6578,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1349,Z2668,Z4230⟩,⟨⟨(R u4 Z560 4),(R (R Z6981 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u96 Z1640 96),(R u117 Z2843 117),Z4698⟩,⟨⟨(R u86 Z897 86),Z7298,(R u86 Z897 86),(R u86 Z897 86)⟩,Z1962,Z3086,(R Z5571 u48 48)⟩,⟨Z1146,(R (R Z2268 u42 42) u48 48),Z3613,Z6042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6206,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u86 Z1211 86),(R u111 (R u109 Z2438 109) 111),Z3775⟩,⟨⟨(R u4 Z346 4),(R (R Z6763 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,Z1450,Z2718,(R Z4350 u91 91)⟩,⟨⟨(R u14 Z654 14),Z7058,(R u14 Z654 14),(R u14 Z654 14)⟩,(R Z1760 u106 106),(R Z2911 u128 128),(R Z5295 u48 48)⟩,⟨⟨(R u4 Z986 4),Z7461,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u111 Z2011 111),(R (R Z3259 u125 125) u128 128),(R (R Z5711 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z6318,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u57 Z1254 57),Z2576,Z3859⟩,⟨⟨(R u65 Z418 65),Z6896,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u14 Z1506 14),(R u117 Z2748 117),(R Z4496 u38 38)⟩,⟨⟨(R u46 (R u14 Z671 14) 46),(R (R Z7136 u64 64) u128 128),(R u46 (R u14 Z671 14) 46),(R u46 (R u14 Z671 14) 46)⟩,(R u4 Z1828 4),(R u62 (R u57 Z2947 57) 62),Z5412⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),(R (R Z7596 u64 64) u128 128),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,Z2070,Z3424,(R (R Z5776 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z6446 u64 64) u128 128),(R u68 Z166 68),(R u68 Z166 68)⟩,Z1328,Z2639,Z3886⟩,⟨⟨(R u15 Z512 15),Z6934,(R u15 Z512 15),(R u15 Z512 15)⟩,Z1571,(R u53 Z2809 53),(R (R Z4588 u42 42) u106 106)⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R Z7237 u64 64) u128 128),(R u15 (R u14 Z759 14) 15),(R u15 (R u14 Z759 14) 15)⟩,(R u68 Z1864 68),(R u57 Z3014 57),(R (R Z5493 u48 48) u91 91)⟩,⟨⟨(R u86 Z1121 86),(R (R Z7753 u64 64) u128 128),(R u86 Z1121 86),(R u86 Z1121 86)⟩,(R u111 Z2216 111),Z3550,Z5966⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z6626 u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,Z1367,Z2694,(R Z4254 u91 91)⟩,⟨⟨(R u68 Z574 68),Z6994,(R u68 Z574 68),(R u68 Z574 68)⟩,(R u96 Z1649 96),(R u117 Z2847 117),Z5194⟩,⟨⟨Z917,(R (R Z7352 u64 64) u128 128),Z917,Z917⟩,(R Z1972 u110 110),Z3094,(R (R (R (R Z5665 u38 38) u42 42) u48 48) u106 106)⟩,⟨Z1156,Z2285,Z3641,(R (R Z6098 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6122,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1173,(R Z2292 u106 106),Z3686⟩,⟨⟨(R Z328 u79 79),Z6654,(R Z328 u79 79),(R Z328 u79 79)⟩,Z1418,Z2701,Z4290⟩,⟨⟨(R u68 Z586 68),(R (R Z7015 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,(R (R u96 Z1658 96) u128 128),(R Z2880 u64 64),(R (R (R Z5212 u42 42) u91 91) u106 106)⟩,⟨⟨Z966,(R (R Z7397 u64 64) u128 128),Z966,Z966⟩,Z1977,Z3102,(R (R (R Z5671 u38 38) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z6246,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u86 Z1221 86),(R u111 Z2487 111),Z3786⟩,⟨⟨(R u68 Z361 68),Z6808,(R u68 Z361 68),(R u68 Z361 68)⟩,(R Z1473 u61 61),(R u53 Z2729 53),(R Z4394 u48 48)⟩,⟨⟨(R u46 (R u14 Z659 14) 46),Z7075,(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,Z1787,(R u121 Z2932 121),(R Z5333 u48 48)⟩,⟨⟨(R u68 Z1002 68),Z7474,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u111 Z2020 111),Z3341,(R (R Z5755 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z6350,(R u4 Z154 4),(R u4 Z154 4)⟩,(R u121 Z1280 121),Z2600,Z3873⟩,⟨⟨(R u65 Z428 65),Z6904,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u96 (R u86 Z1528 86) 96),(R u62 (R u53 Z2755 53) 62),(R (R (R Z4562 u42 42) u48 48) u106 106)⟩,⟨⟨(R u15 Z710 15),Z7176,(R u15 Z710 15),(R u15 Z710 15)⟩,(R u4 Z1837 4),(R u121 Z2974 121),(R (R (R Z5454 u42 42) u91 91) u106 106)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7659 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2077,Z3462,(R (R Z5783 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z6490 u64 64) u128 128),(R u68 Z171 68),(R u68 Z171 68)⟩,Z1337,Z2659,Z4198⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z6958 u64 64) u128 128),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u96 Z1588 96),(R u53 Z2820 53),Z4680⟩,⟨⟨(R u65 Z840 65),Z7263,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u117 Z1903 117),(R u121 Z3036 121),(R (R Z5532 u42 42) u106 106)⟩,⟨⟨(R u86 Z1126 86),(R (R Z7786 u64 64) u128 128),(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z2223,Z3579,Z5994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6150,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1179,(R (R (R u109 Z2346 109) u110 110) u125 125),Z3726⟩,⟨⟨(R Z333 u79 79),(R (R Z6686 u64 64) u128 128),(R Z333 u79 79),(R Z333 u79 79)⟩,(R u96 Z1432 96),Z2709,(R Z4314 u91 91)⟩,⟨⟨(R u68 Z592 68),(R (R Z7036 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u65 Z1694 65),Z2897,(R (R (R Z5248 u38 38) u42 42) u106 106)⟩,⟨⟨Z970,Z7423,Z970,Z970⟩,(R Z2002 u47 47),Z3211,(R Z5695 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z6290 u64 64) u128 128),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u96 Z1226 96),(R u57 (R u53 Z2512 53) 57),Z3806⟩,⟨⟨(R u68 Z371 68),(R (R Z6855 u64 64) u128 128),(R u68 Z371 68),(R u68 Z371 68)⟩,Z1487,(R u117 Z2738 117),Z4418⟩,⟨⟨(R u14 Z664 14),Z7086,(R u14 Z664 14),(R u14 Z664 14)⟩,Z1815,(R u121 Z2937 121),(R (R (R Z5375 u42 42) u48 48) u106 106)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7511 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R Z2052 u38 38) u48 48),Z3357,(R (R (R Z5768 u42 42) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z6394,(R u68 Z159 68),(R u68 Z159 68)⟩,Z1300,Z2609,Z3877⟩,⟨⟨(R Z464 u42 42),Z6912,(R Z464 u42 42),(R Z464 u42 42)⟩,Z1564,(R u117 (R u86 Z2783 86) 117),(R (R Z4567 u42 42) u106 106)⟩,⟨⟨(R u15 Z717 15),Z7191,(R u15 Z717 15),(R u15 Z717 15)⟩,(R u68 Z1853 68),(R u57 Z3000 57),(R (R (R Z5469 u42 42) u91 91) u106 106)⟩,⟨⟨(R u86 Z1108 86),(R (R Z7681 u64 64) u128 128),(R u86 Z1108 86),(R u86 Z1108 86)⟩,(R u121 (R u109 Z2121 109) 121),Z3488,(R Z5838 u48 48)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z6530 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1346,Z2665,(R (R Z4216 u42 42) u106 106)⟩,⟨⟨(R u4 Z554 4),(R (R Z6970 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u96 Z1635 96),(R u117 Z2834 117),Z4692⟩,⟨⟨Z864,(R (R Z7282 u64 64) u128 128),Z864,Z864⟩,(R u117 (R u109 Z1917 109) 117),Z3052,(R (R Z5548 u42 42) u106 106)⟩,⟨⟨Z1134,(R (R Z7832 u64 64) u128 128),Z1134,Z1134⟩,Z2250,Z3591,(R (R Z6026 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6174,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1203 u22 22) u32 32),(R u111 Z2432 111),Z3732⟩,⟨⟨(R u4 Z340 4),Z6733,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u96 Z1439 96),Z2715,(R (R Z4342 u48 48) u91 91)⟩,⟨⟨(R u109 Z645 109),Z7043,(R u109 Z645 109),(R u109 Z645 109)⟩,(R (R Z1734 u38 38) u42 42),Z2908,(R (R Z5273 u42 42) u106 106)⟩,⟨⟨(R u4 Z980 4),(R (R Z7443 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u111 Z2008 111),(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z5704 u38 38)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z6306,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u57 Z1242 57),(R u121 (R u117 Z2550 117) 121),Z3830⟩,⟨⟨(R u68 Z378 68),Z6886,(R u68 Z378 68),(R u68 Z378 68)⟩,(R Z1498 u125 125),(R u117 Z2744 117),(R Z4490 u38 38)⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z7119,(R u46 (R u14 Z668 14) 46),(R u46 (R u14 Z668 14) 46)⟩,(R u4 Z1822 4),(R u121 Z2944 121),Z5405⟩,⟨⟨(R u68 Z1016 68),(R (R Z7566 u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2066,Z3418,(R (R (R Z5773 u42 42) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6418,(R u68 Z163 68),(R u68 Z163 68)⟩,Z1316,Z2623,Z3883⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z6925,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,Z1568,Z2806,(R (R Z4579 u42 42) u106 106)⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R (R Z7214 u64 64) u128 128),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,(R u68 Z1860 68),(R u57 Z3011 57),(R Z5478 u91 91)⟩,⟨⟨(R u86 Z1116 86),(R (R Z7704 u64 64) u128 128),(R u86 Z1116 86),(R u86 Z1116 86)⟩,(R u121 (R u109 Z2128 109) 121),Z3538,Z5954⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6602,(R u65 Z212 65),(R u65 Z212 65)⟩,Z1358,Z2671,Z4234⟩,⟨⟨(R u4 Z563 4),Z6990,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u96 Z1643 96),(R u117 Z2844 117),Z4706⟩,⟨⟨(R u86 Z901 86),(R (R Z7306 u64 64) u128 128),(R u86 Z901 86),(R u86 Z901 86)⟩,Z1963,Z3087,Z5583⟩,⟨Z1151,Z2274,Z3620,Z6054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6210,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u86 Z1212 86),(R u111 (R u109 Z2439 109) 111),Z3776⟩,⟨⟨(R u4 Z347 4),Z6769,(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1469 u61 61),(R u53 Z2721 53),(R Z4354 u91 91)⟩,⟨⟨(R u14 Z655 14),(R (R Z7067 u64 64) u128 128),(R u14 Z655 14),(R u14 Z655 14)⟩,Z1761,(R u57 Z2914 57),(R Z5313 u91 91)⟩,⟨⟨(R u4 Z987 4),Z7462,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u111 Z2012 111),Z3317,(R (R Z5713 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z6322,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u121 Z1268 121),Z2581,Z3860⟩,⟨⟨(R u65 Z421 65),Z6899,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u62 Z1507 62),(R u117 Z2751 117),(R Z4504 u38 38)⟩,⟨⟨(R u46 (R u14 Z672 14) 46),(R (R Z7144 u64 64) u128 128),(R u46 (R u14 Z672 14) 46),(R u46 (R u14 Z672 14) 46)⟩,(R u4 Z1831 4),(R u57 Z2948 57),(R (R (R Z5421 u42 42) u91 91) u106 106)⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R (R Z7604 u64 64) u128 128),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,Z2071,Z3427,(R (R Z5778 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6450,(R u68 Z167 68),(R u68 Z167 68)⟩,Z1329,Z2645,(R Z3914 u91 91)⟩,⟨⟨Z517,Z6937,Z517,Z517⟩,(R u15 Z1572 15),(R u53 Z2810 53),Z4608⟩,⟨⟨(R u96 Z803 96),Z7243,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1871,(R u57 Z3015 57),(R Z5496 u91 91)⟩,⟨⟨(R u86 Z1122 86),(R (R Z7758 u64 64) u128 128),(R u86 Z1122 86),(R u86 Z1122 86)⟩,Z2217,Z3566,Z5970⟩⟩,⟨⟨⟨(R u86 Z264 86),Z6630,(R u86 Z264 86),(R u86 Z264 86)⟩,Z1394,Z2697,Z4258⟩,⟨⟨(R u68 Z577 68),Z6999,(R u68 Z577 68),(R u68 Z577 68)⟩,(R (R u96 Z1654 96) u128 128),(R u117 Z2848 117),(R (R Z5198 u42 42) u106 106)⟩,⟨⟨Z935,(R (R Z7361 u64 64) u128 128),Z935,Z935⟩,Z1973,Z3098,(R (R (R Z5666 u38 38) u42 42) u106 106)⟩,⟨Z1158,Z2287,Z3644,Z6102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16508 ok16508)
