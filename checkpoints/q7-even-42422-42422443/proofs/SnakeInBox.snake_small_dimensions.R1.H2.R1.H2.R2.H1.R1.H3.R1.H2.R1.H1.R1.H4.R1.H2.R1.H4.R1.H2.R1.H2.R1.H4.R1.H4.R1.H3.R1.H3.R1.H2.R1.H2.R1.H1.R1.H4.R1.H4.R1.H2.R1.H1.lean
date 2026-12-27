import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s29766 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 10846928731713944436742) (lf 125354929586260) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15638143177) (lf 1044959918857977888) (lf 15638143177) (lf 15638143177)) (node (lf 925805) (lf 1153029267484344352) (lf 925805) (lf 925805))) (node (node (lf 7379454317793767374980) (lf 117658348462166) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466419) (lf 8486340043499488362550) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 855765297221763084) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007269) (lf 122058139369528) (lf 2007269) (lf 2007269))) (node (node (lf 12147957909) (lf 1008908580172857402) (lf 12147957909) (lf 12147957909)) (node (lf 9076653869361651925158) (lf 9372026955618059157562) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 720654011073822734) (lf 6510321755) (lf 6510321755)) (lf 9445881521099734106302)) (node (node (lf 12684894357) (lf 1080983766262743130) (lf 12684894357) (lf 12684894357)) (node (lf 4228325425) (lf 9371981942711529554020) (lf 4228325425) (lf 4228325425)) (node (lf 57731139018789) (lf 1153009475603660822) (lf 57731139018789) (lf 57731139018789)) (lf 3326247))) (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 1080987066475348064) (lf 3288670245) (lf 3288670245)) (node (lf 1654980) (lf 140754334040102) (lf 1654980) (lf 1654980)) (node (lf 17114718415) (lf 8560081973902582349860) (lf 17114718415) (lf 17114718415))) (node (node (lf 9961593089371192508422) (lf 139648581034110) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286629) (lf 8043744286519220420662) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441748167) (lf 828750296124751884) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783927) (lf 8117540273311982485564) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026205551489900678) (lf 1008919575289135182) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416622761) (lf 8486511193479468286030) (lf 12416622761) (lf 12416622761)) (node (lf 140202833862815) (lf 891790796914212878) (lf 140202833862815) (lf 140202833862815)) (lf 3383707)) (node (node (lf 105014166282383) (lf 1144039658604183652) (lf 105014166282383) (lf 105014166282383)) (node (lf 13624729795) (lf 17181925388) (lf 13624729795) (lf 13624729795)) (node (lf 135805324288167) (lf 999907978994302998) (lf 135805324288167) (lf 135805324288167)) (lf 3473723))) (node (node (node (lf 122887) (lf 3441021) (lf 122887) (lf 122887)) (node (lf 8560118009301034123428) (lf 8486340042399976734772) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071978770998051014) (lf 122058407960636) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 958547) (lf 999907980068044838) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 1080962874132037637) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 927843783457488954) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 122058139172876) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248887001) (lf 8560280146579838173246) (lf 17248887001) (lf 17248887001))) (node (node (lf 14563877015) (lf 125351037140997) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 1144034160575987796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 6789077440436839301140) (lf 1843297) (lf 1843297)) (lf 3260687)) (node (node (lf 8191210140627843072142) (lf 1035926880945750068) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 1022425976996937748) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 990876586591518746) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227975))) (node (node (node (lf 598057) (lf 131950455947269) (lf 598057) (lf 598057)) (node (lf 16040386703) (lf 8412697181293080428596) (lf 16040386703) (lf 16040386703)) (node (lf 6107603027) (lf 1044959922616074328) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 1153029268558086192) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 1035927978779656246) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 8265105217603160948794) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 122060286918668) (lf 1794139) (lf 1794139)) (node (lf 208914994659388) (lf 140751984590928) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 14698143899) (lf 981902375571374166) (lf 14698143899) (lf 14698143899)) (node (lf 8523341879) (lf 9371954913417183887446) (lf 8523341879) (lf 8523341879)) (node (lf 141302345474209) (lf 7969840197942238478356) (lf 141302345474209) (lf 141302345474209)) (lf 3244315)) (node (node (lf 12013854883) (lf 981886983952089146) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1022413882771505178) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 8560081971703559094304) (lf 893003) (lf 893003)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 12282306727) (lf 981902377114878038) (lf 12282306727) (lf 12282306727)) (node (lf 6107521035) (lf 1022413883442593828) (lf 6107521035) (lf 6107521035)) (node (lf 8523751535) (lf 972865486348484640) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812062219) (lf 119857371734106) (lf 1812062219) (lf 1812062219)) (node (lf 12282405043) (lf 7896134305132256542774) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 693636807732150284) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800679) (lf 1153042463234687032) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256777027746147745798) (lf 1080966172666970117) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9076653868811560468630) (lf 1035941170838667342) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 747675608838094862) (lf 15101305051) (lf 15101305051)) (lf 17249067249)) (node (node (lf 103364831690900) (lf 1144034160575987719) (lf 103364831690900) (lf 103364831690900)) (node (lf 4094107681) (lf 124804502028300) (lf 4094107681) (lf 4094107681)) (node (lf 134705812644005) (lf 7010555464011580047382) (lf 134705812644005) (lf 134705812644005)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 1080990365010231398) (lf 7046832169) (lf 7046832169)) (node (lf 1695823) (lf 140752723509296) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 846766895268331556) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113810124972175) (lf 98964972666932) (lf 113810124972175) (lf 113810124972175)) (node (lf 64325524299797) (lf 8265123229802647207990) (lf 64325524299797) (lf 64325524299797)) (node (lf 122610110881943) (lf 828752495148040204) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249001705) (lf 1153042463503122492) (lf 17249001705) (lf 17249001705))) (node (node (lf 2214797335) (lf 1080977169192976462) (lf 2214797335) (lf 2214797335)) (node (lf 34638710399003) (lf 9371972923417646891086) (lf 34638710399003) (lf 34638710399003)) (node (lf 140202699612367) (lf 122055320797198) (lf 140202699612367) (lf 140202699612367)) (lf 3260681)) (node (node (lf 105014032031895) (lf 1080990363466727526) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 1022407284896333838) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 140747555340310) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375425))) (node (node (node (lf 1171591) (lf 3359103) (lf 1171591) (lf 1171591)) (node (lf 12617908388) (lf 8043708256622689763380) (lf 12617908388) (lf 12617908388)) (node (lf 1071978770998018190) (lf 124807321092158) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 974899) (lf 140748629082150) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 927841587722567734) (lf 5436088337) (lf 5436088337)) (node (lf 103915996881045) (lf 8412643141396086767674) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348809) (lf 882808885621522444) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153056760913527000) (lf 8560181070686570725444) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12416458905) (lf 126450682986501) (lf 12416458905) (lf 12416458905)) (node (lf 1548349) (lf 1144037459110920276) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 6789122476433113088020) (lf 53332287299617) (lf 53332287299617)) (lf 3227925)) (node (node (lf 6509830161) (lf 927841589400289334) (lf 6509830161) (lf 6509830161)) (node (lf 98531217785703672605851654) (lf 1044959918052671508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175145191) (lf 1153042461221421082) (lf 16175145191) (lf 16175145191)) (lf 3359055))) (node (node (node (lf 1384583) (lf 100066162417718) (lf 1384583) (lf 1384583)) (node (lf 130854635831438) (lf 8486511179185817124916) (lf 130854635831438) (lf 130854635831438)) (node (lf 5839151171) (lf 140754334482524) (lf 5839151171) (lf 5839151171)) (node (lf 2056371) (lf 140749300170800) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 1144014369836744758) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 8412697184591615311930) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765561280206010400794) (lf 140752253059084) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 210015244697710) (lf 17181687888) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 102815008776339) (lf 1035945571099918422) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866551) (lf 8855446081551400173658) (lf 140200551866551) (lf 140200551866551)) (node (lf 9445746397716005191840) (lf 990873288056635412) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244321)) (node (node (lf 10773348921001831055364) (lf 1080966175754420282) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047028807) (lf 1022435873004388378) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 1153022670414479392) (lf 909355) (lf 909355)) (lf 3277145)))) (node (node (node (node (lf 548899) (lf 3178857) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1144031963700510806) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663115) (lf 1022435873675477028) (lf 1663115) (lf 1663115)) (node (lf 8523735119) (lf 1153040262600785952) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624369291) (lf 123155906617440) (lf 13624369291) (lf 13624369291)) (node (lf 12550856883) (lf 8855364996966898057270) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 140747554865164) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 882808886426894396) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171548823) (lf 1144016568994218042) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655849) (lf 8265105228598277226574) (lf 3825655849) (lf 3825655849)) (node (lf 123710025195727) (lf 1153018271159943182) (lf 123710025195727) (lf 123710025195727)) (lf 3162371)) (node (node (lf 120958896832660) (lf 1080987064797626464) (lf 120958896832660) (lf 120958896832660)) (node (lf 1441185969646010400) (lf 124806381305868) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1099004218327990436) (lf 1153018271696814102) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3178809))) (node (node (node (lf 106501) (lf 3539315) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 7600878312461798129716) (lf 12416524455) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 140752723574840) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419363561) (lf 6789194543922755797030) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 13892706443) (lf 963869285364187188) (lf 13892706443) (lf 13892706443)) (node (lf 93091568025198314593222676) (lf 9371927874227233570870) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 118211661586583) (lf 91264834125836) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798329) (lf 891817185193279550) (lf 16577798329) (lf 16577798329))) (node (node (lf 3825410069) (lf 117656670355540) (lf 3825410069) (lf 3825410069)) (node (lf 11584834534455804051498) (lf 981902372551442516) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 122609976598687) (lf 1153040261392826382) (lf 122609976598687) (lf 122609976598687)) (lf 3195149)) (node (node (lf 122608365592731) (lf 1144046255808168048) (lf 122608365592731) (lf 122608365592731)) (node (lf 11953940559313576148996) (lf 140752723230734) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 140752387751958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3178821))) (node (node (node (lf 204807) (lf 3473791) (lf 204807) (lf 204807)) (node (lf 1540260) (lf 963869282075836468) (lf 1540260) (lf 1540260)) (node (lf 53331750412305) (lf 124809469542470) (lf 53331750412305) (lf 53331750412305)) (node (lf 13651122103079349665842) (lf 140752387883046) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879587985) (lf 963870384875814966) (lf 11879587985) (lf 11879587985)) (node (lf 9002857884217955877012) (lf 963872580610719802) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438467608) (lf 140750105313292) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1153056760108089528) (lf 140750776565830) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 1269787) (lf 131950321729620) (lf 1269787) (lf 1269787)) (node (lf 499765) (lf 1144040757645852756) (lf 499765) (lf 499765)) (node (lf 123710025212121) (lf 6789194534027151147028) (lf 123710025212121) (lf 123710025212121)) (lf 3162391)) (node (node (lf 15100813471) (lf 1008906382693105718) (lf 15100813471) (lf 15100813471)) (node (lf 118211393151171) (lf 846759199962005526) (lf 118211393151171) (lf 118211393151171)) (node (lf 132506789388489) (lf 1153011675298037792) (lf 132506789388489) (lf 132506789388489)) (lf 3211601))) (node (node (node (lf 1384581) (lf 102265185058823) (lf 1384581) (lf 1384581)) (node (lf 7583703057) (lf 8855473082258443518004) (lf 7583703057) (lf 7583703057)) (node (lf 14698569923) (lf 720654007852449804) (lf 14698569923) (lf 14698569923)) (node (lf 9224480056518695862450) (lf 1153049059767681072) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 102263507550266) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 8486511182484352008250) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 1153002877996924942) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358953183) (lf 140752388292696) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 120409073901723) (lf 1144031962157006934) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 8855473103149164445786) (lf 12819292319) (lf 12819292319)) (node (lf 843875) (lf 1153042460818767892) (lf 843875) (lf 843875)) (lf 3195173)) (node (node (lf 125906229436579) (lf 981897979068366926) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973352521) (lf 1022408385615937568) (lf 5973352521) (lf 5973352521)) (node (lf 13355938164704931299370) (lf 999902482107170848) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 1080983767940464730) (lf 2751782949) (lf 2751782949)) (node (lf 14698504387) (lf 124805710479398) (lf 14698504387) (lf 14698504387)) (node (lf 1974511) (lf 140752387833888) (lf 1974511) (lf 1974511))) (node (node (lf 147335430619140) (lf 131951999623280) (lf 147335430619140) (lf 147335430619140)) (node (lf 12550824083) (lf 1008906378532257846) (lf 12550824083) (lf 12550824083)) (node (lf 12617969311018801217558) (lf 84667764260876) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2023639) (lf 990895278289190972) (lf 2023639) (lf 2023639))) (node (node (lf 118209782210711) (lf 963883579015348302) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974297) (lf 8265123242996786741326) (lf 101717107974297) (lf 101717107974297)) (node (lf 140202833862871) (lf 7010609502809062080526) (lf 140202833862871) (lf 140202833862871)) (lf 3293443)) (node (node (lf 122606352326811) (lf 1035953267547095140) (lf 122606352326811) (lf 122606352326811)) (node (lf 4765294659) (lf 15234367500) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 1153024868766679062) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3326265))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 15637749925) (lf 7600896326860307644468) (lf 15637749925) (lf 15637749925)) (node (lf 131406606491847) (lf 891816086956720188) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507124957360) (lf 8560118003799113007142) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1140973581) (lf 1026919680013271092) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995749) (lf 8855464076158700388406) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571270) (lf 846777889042399244) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248985273) (lf 1044939574134571070) (lf 17248985273) (lf 17248985273))) (node (node (lf 5973155865) (lf 119852807913479) (lf 5973155865) (lf 5973155865)) (node (lf 105016045559987) (lf 1008926169741606996) (lf 105016045559987) (lf 105016045559987)) (node (lf 8265145767599913156766) (lf 1044957168870948878) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326221)) (node (node (lf 7010483411371519295630) (lf 98966650388532) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 13490495683) (lf 1022407285298987028) (lf 13490495683) (lf 13490495683)) (node (lf 62129454243881) (lf 1153018271965249562) (lf 62129454243881) (lf 62129454243881)) (lf 3293509))) (node (node (node (lf 335889) (lf 100064618266629) (lf 335889) (lf 335889)) (node (lf 12819243151) (lf 1080962874132299828) (lf 12819243151) (lf 12819243151)) (node (lf 12396716465226540187664) (lf 15235530832) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007251) (lf 1153024870511509552) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 1008906381015384118) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 1035930175722389562) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384921) (lf 140750776483852) (lf 14564384921) (lf 14564384921)) (node (lf 2056379) (lf 1044957172629045318) (lf 2056379) (lf 2056379))) (node (node (lf 1270064574753816586) (lf 139646433132551) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1548469) (lf 8855419057754612645974) (lf 1548469) (lf 1548469)) (node (lf 123710025179297) (lf 999895884231999508) (lf 123710025179297) (lf 123710025179297)) (lf 3293463)) (node (node (lf 1335331) (lf 1144014371514466358) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 140754333909014) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145129) (lf 1153012774809681952) (lf 16175145129) (lf 16175145129)) (lf 3375445))) (node (node (node (lf 1646737) (lf 10603888645) (lf 1646737) (lf 1646737)) (node (lf 1974449) (lf 7896044233139708969014) (lf 1974449) (lf 1974449)) (node (lf 51133264076869) (lf 140747017928716) (lf 51133264076869) (lf 51133264076869)) (node (lf 958517) (lf 8560145035292481929272) (lf 958517) (lf 958517))) (node (node (lf 83418980840614172431630340) (lf 981886979388424197) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 8855464078357723643962) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 1153003977508569102) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304358756543)) (node (node (lf 14832378011) (lf 1026940570734198874) (lf 14832378011) (lf 14832378011)) (node (lf 1144019321196298398) (lf 8855473106447699329120) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1892579) (lf 6493974572352735019030) (lf 1892579) (lf 1892579)) (lf 3162407)) (node (node (lf 8412526037914533249156) (lf 1080977170870698062) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 1022421579755667488) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 8560145022098342395936) (lf 1859787) (lf 1859787)) (lf 3539291))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 90119) (lf 90119)) (node (lf 10847144904496058220550) (lf 126454441230420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 140752723378208) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 891800692518862880) (lf 893029) (lf 893029))) (node (node (lf 1138699) (lf 117658348478550) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 8855274924974350483510) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 882786895388639244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007221) (lf 1044936275599687736) (lf 2007221) (lf 2007221))) (node (node (lf 810731505810817156) (lf 1026922978682372154) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925142) (lf 963883575726997582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869909) (lf 1153009475066789902) (lf 6241869909) (lf 6241869909)) (lf 9445881521099733975230)) (node (node (lf 14832378005) (lf 1080983766396960858) (lf 14832378005) (lf 14832378005)) (node (lf 4228325409) (lf 9372026979807314968678) (lf 4228325409) (lf 4228325409)) (node (lf 107598678076773038304280644) (lf 7305658333195195957270) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244337))) (node (node (node (lf 1204363) (lf 3408241) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 1144037461258649696) (lf 3825541157) (lf 3825541157)) (node (lf 1802442) (lf 846773493613166640) (lf 1802442) (lf 1802442)) (node (lf 2089199) (lf 1153018272636338212) (lf 2089199) (lf 2089199))) (node (node (lf 1216014781417381894) (lf 837768495797583924) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 33538930286613) (lf 8265105215404137693238) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748119) (lf 855771894291628044) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 999917877149237308) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551422750854) (lf 1026933973798649934) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 8855446074954330406990) (lf 12416622745) (lf 12416622745)) (node (lf 122610245099727) (lf 999907978457432078) (lf 122610245099727) (lf 122610245099727)) (lf 3178761)) (node (node (lf 122606352326799) (lf 1144039658738401380) (lf 122606352326799) (lf 122606352326799)) (node (lf 14161600707) (lf 1022398488803180558) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 1153030366324899862) (lf 128108608413863) (lf 128108608413863)) (lf 3506491))) (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (node (lf 3959775267) (lf 8855274923874838855732) (lf 3959775267) (lf 3959775267)) (node (lf 999912930287337614) (lf 1044938474623098940) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 958515) (lf 1153030367398641702) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 1080962875676033076) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 7896134307331279798330) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1044936275599491084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248886969) (lf 1153042463637340222) (lf 17248886969) (lf 17248886969))) (node (node (lf 10805780629) (lf 125353251864660) (lf 10805780629) (lf 10805780629)) (node (lf 1126004373065261210) (lf 1026943867054456916) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 53332555800657) (lf 1153003977911222292) (lf 53332555800657) (lf 53332555800657)) (lf 3326223)) (node (node (lf 8191210140077751713934) (lf 1080962877219536948) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 56630151012419) (lf 124804502519828) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282160193960214593576) (lf 122056126103578) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3260743))) (node (node (node (lf 79791760605869320014184452) (lf 98966650126341) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 104465417158798) (lf 8486484157588052852788) (lf 104465417158798) (lf 104465417158798)) (node (lf 5704933443) (lf 140751984681048) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 891809488611885104) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 1035927978913873974) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 8486466146488078221370) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558296054712647754) (lf 140751984590860) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 208914457788476) (lf 122060555386960) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 12550627475) (lf 1008923973201428566) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 8855473100950141190230) (lf 69823216705591) (lf 69823216705591)) (node (lf 141302345441441) (lf 1153024868632461332) (lf 141302345441441) (lf 141302345441441)) (lf 3277083)) (node (node (lf 1017911383462019235) (lf 1008908581716361274) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 4899528773) (lf 846761398985261082) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 1153018272367902752) (lf 892971) (lf 892971)) (lf 3178841)))) (node (node (node (node (lf 548875) (lf 3506533) (lf 548875) (lf 548875)) (node (lf 15503532199) (lf 1008923974879150166) (lf 15503532199) (lf 15503532199)) (node (lf 1695947) (lf 846766896543399972) (lf 1695947) (lf 1695947)) (node (lf 7584211023) (lf 122056528756768) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033385995) (lf 123155906297861) (lf 5033385995) (lf 5033385995)) (node (lf 12550840499) (lf 8043708257722201391158) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726248130400518164) (lf 720658405899026444) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800663) (lf 1044957171689521208) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546404981246148614) (lf 1080966174076698682) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 1080977167783460942) (lf 1515577) (lf 1515577)) (node (lf 1810651) (lf 999890386271125518) (lf 1810651) (lf 1810651)) (lf 17249067233)) (node (node (lf 120957017735316) (lf 1144034161180262490) (lf 120957017735316) (lf 120957017735316)) (node (lf 4094042145) (lf 124805307432972) (lf 4094042145) (lf 4094042145)) (node (lf 128108474179749) (lf 792716003158392854) (lf 128108474179749) (lf 128108474179749)) (lf 3522869))) (node (node (node (lf 1597587) (lf 3359091) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 1144040759793533030) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 140754334122032) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992464) (lf 1153024869706203172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892722831) (lf 98961684070407) (lf 13892722831) (lf 13892722831)) (node (lf 93091568025198314593337380) (lf 8412697182392592056374) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 855774093314916364) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249001689) (lf 140752388063292) (lf 17249001689) (lf 17249001689))) (node (node (lf 3825410071) (lf 1080977169327194190) (lf 3825410071) (lf 3825410071)) (node (lf 34638576115755) (lf 8855473096552094679118) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245034143) (lf 1044913185855504398) (lf 122610245034143) (lf 122610245034143)) (lf 3293449)) (node (node (lf 122606218076311) (lf 1144040758115811430) (lf 122606218076311) (lf 122606218076311)) (node (lf 55531042021443) (lf 846754801915494414) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394278) (lf 1153040261929697302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408193))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 12617908388) (lf 8265069185507607035956) (lf 12617908388) (lf 12617908388)) (node (lf 8781650092016033906830) (lf 140754334236734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811091) (lf 999917875672842278) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 927841587856785462) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424759972) (lf 8486430117691059191866) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 103359462211596) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153056760913526968) (lf 990899676335702084) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14563942553) (lf 126452763508820) (lf 14563942553) (lf 14563942553)) (node (lf 4094124085) (lf 1080989262411497556) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401323098192) (lf 720657309608706068) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3277077)) (node (node (lf 1297089471455625232) (lf 100066162016310) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217821732469624815622) (lf 140754333892628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 140752387784730) (lf 15638257865) (lf 15638257865)) (lf 3408207))) (node (node (node (lf 1646727) (lf 100066162434102) (lf 1646727) (lf 1646727)) (node (lf 130854635749518) (lf 8855446060660679245876) (lf 130854635749518) (lf 130854635749518)) (node (lf 14698602707) (lf 17181687907) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 1153040263674527792) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 927843786745823290) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 8486484160886587736122) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 17181687820) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563640382) (lf 140753058463824) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 120407194820755) (lf 1080981567239487574) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325087) (lf 9371954915616207143002) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 122055723450388) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277089)) (node (node (lf 88255274414891845003001860) (lf 1144016570537721914) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5436416069) (lf 1044959918455324698) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 846764696245076000) (lf 811083) (lf 811083)) (lf 3293529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 1008926173902405722) (lf 15503646887) (lf 15503646887)) (node (lf 13893198019) (lf 1044959919126413348) (lf 13893198019) (lf 13893198019)) (node (lf 16175194343) (lf 999920074293477408) (lf 16175194343) (lf 16175194343))) (node (node (lf 111061010333835) (lf 126454441484390) (lf 111061010333835) (lf 111061010333835)) (node (lf 12282388643) (lf 9371873831031705026614) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 738675003700232204) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 1153029269363392572) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782161559) (lf 113255335444485) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639465) (lf 8486466157483194499150) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 6936804512115580141582) (lf 140202833862875) (lf 140202833862875)) (lf 3187075)) (node (node (lf 88521357615255) (lf 1080987064931844192) (lf 88521357615255) (lf 88521357615255)) (node (lf 1441185969645944864) (lf 124806918242316) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1892455) (lf 828744800177422358) (lf 1892455) (lf 1892455)) (lf 3211577))) (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 8264961099116549947444) (lf 15637749927) (lf 15637749927)) (node (lf 122609439695047) (lf 140754334187576) (lf 122609439695047) (lf 122609439695047)) (node (lf 141303419314353) (lf 8560081975002093977638) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13892837519) (lf 981883680853491717) (lf 13892837519) (lf 13892837519)) (node (lf 103916265447603) (lf 8412724203990356328502) (lf 103916265447603) (lf 103916265447603)) (node (lf 122609976533143) (lf 96762392346636) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577667257) (lf 1153030369009254462) (lf 16577667257) (lf 16577667257))) (node (node (lf 5972893717) (lf 117656804573268) (lf 5972893717) (lf 5972893717)) (node (lf 11584834534455804051482) (lf 1008923970718318676) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 140202699579551) (lf 999920073085517838) (lf 140202699579551) (lf 140202699579551)) (lf 3244301)) (node (node (lf 122606218043535) (lf 819754098831573044) (lf 122606218043535) (lf 122606218043535)) (node (lf 97926681115941660810297348) (lf 140754333843470) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 1153049058022850582) (lf 1908841) (lf 1908841)) (lf 3195205))) (node (node (node (lf 335879) (lf 3506559) (lf 335879) (lf 335879)) (node (lf 12819243175) (lf 981883680853753908) (lf 12819243175) (lf 12819243175)) (node (lf 62128917192777) (lf 1044959921408114758) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023669) (lf 828759093828583472) (lf 2023669) (lf 2023669))) (node (node (lf 96767761850510) (lf 981884780365135877) (lf 96767761850510) (lf 96767761850510)) (node (lf 1499191) (lf 981886979388637242) (lf 1499191) (lf 1499191)) (node (lf 12691792317210304249880) (lf 140750239547404) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1153055660596461752) (lf 999917877820325958) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 50031738707987) (lf 131950455947348) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107381) (lf 1144046255204073556) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490653) (lf 7010555462912068419604) (lf 141302345490653) (lf 141302345490653)) (lf 3211543)) (node (node (lf 15100813465) (lf 1026920781202620470) (lf 15100813465) (lf 15100813465)) (node (lf 127008023044291) (lf 1022425977131155478) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638241481) (lf 6789149504627947126816) (lf 15638241481) (lf 15638241481)) (lf 3244369))) (node (node (node (lf 1646725) (lf 102265185689658) (lf 1646725) (lf 1646725)) (node (lf 1369155862660448272) (lf 9372026952319524274228) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14698569875) (lf 747675606019325964) (lf 14698569875) (lf 14698569875)) (node (lf 2007157) (lf 1153024871048380472) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 102263641767994) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669463) (lf 8855446063959214129210) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 6124994650483552600078) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304358953151) (lf 140752388325468) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8043618172539877081226) (lf 1008926172224684122) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325175) (lf 9371981937213971415130) (lf 17114325175) (lf 17114325175)) (node (lf 811075) (lf 1044957169273602068) (lf 811075) (lf 811075)) (lf 3227941)) (node (node (lf 15369314469) (lf 1008919576832639054) (lf 15369314469) (lf 15369314469)) (node (lf 7047094345) (lf 1022413883174158368) (lf 7047094345) (lf 7047094345)) (node (lf 1958115) (lf 1153024869437767712) (lf 1958115) (lf 1958115)) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3359083) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 1144034162723766362) (lf 3288670247) (lf 3288670247)) (node (lf 14698504331) (lf 1022435873809694758) (lf 14698504331) (lf 14698504331)) (node (lf 17114718439) (lf 1153049058693939232) (lf 17114718439) (lf 17114718439))) (node (node (lf 147335631970308) (lf 131951999451143) (lf 147335631970308) (lf 147335631970308)) (node (lf 6863008549520194945170) (lf 1026920777310175286) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713788950) (lf 738678302235164684) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023607) (lf 122058407804988) (lf 2023607) (lf 2023607))) (node (node (lf 6715326495144419672198) (lf 981897977390645326) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 8486484171881704013902) (lf 12416639157) (lf 12416639157)) (node (lf 123710025162911) (lf 1153024868229808142) (lf 123710025162911) (lf 123710025162911)) (lf 3416479)) (node (node (lf 88521357582479) (lf 1080989262411497477) (lf 88521357582479) (lf 88521357582479)) (node (lf 13356277955) (lf 124809065988108) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 855766397941694486) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (node (lf 12416589993) (lf 837768492375031860) (lf 12416589993) (lf 12416589993)) (node (lf 122609439662223) (lf 103360737443900) (lf 122609439662223) (lf 122609439662223)) (node (lf 140753663541424) (lf 8560136018197622521894) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 2214731791) (lf 1026919677798285319) (lf 2214731791) (lf 2214731791)) (node (lf 103915996995733) (lf 9371972910223507357750) (lf 103915996995733) (lf 103915996995733)) (node (lf 8191327264458147414166) (lf 882806686598234124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443580633) (lf 140750239694910) (lf 16443580633) (lf 16443580633))) (node (node (lf 10268893333) (lf 119855827861588) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559963) (lf 1026940568519524436) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371954918371161194654) (lf 140752387686414) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3162383)) (node (node (lf 8191075032088930599054) (lf 963869286907691060) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15369543875) (lf 1022408384810631188) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227529) (lf 1153022670011826202) (lf 62129454227529) (lf 62129454227529)) (lf 3342661))) (node (node (node (lf 598033) (lf 9060384773) (lf 598033) (lf 598033)) (node (lf 16040583345) (lf 1144013269855010868) (lf 16040583345) (lf 16040583345)) (node (lf 12396716473473078722576) (lf 127558583386192) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2007219) (lf 855780691592855600) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 1008906381149601846) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 1080966172667183162) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272265) (lf 120952453726220) (lf 15101272265) (lf 15101272265)) (node (lf 7852630109) (lf 140752388145222) (lf 7852630109) (lf 7852630109))) (node (node (lf 10671579283) (lf 139647037456468) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 9371927891819419615318) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 1153018271562596372) (lf 141302345490593) (lf 141302345490593)) (lf 3326231)) (node (node (lf 2617548835) (lf 927843788423544890) (lf 2617548835) (lf 2617548835)) (node (lf 8486466154191170060422) (lf 1022405086678351898) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8855486620552901755048) (lf 6789194540624220913696) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3424597))) (node (node (node (lf 1384601) (lf 10604290132) (lf 1384601) (lf 1384601)) (node (lf 16174686353) (lf 8043618185729653817398) (lf 16174686353) (lf 16174686353)) (node (lf 51133264076821) (lf 720657306387382284) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852564565) (lf 1153025970560024632) (lf 7852564565) (lf 7852564565))) (node (node (lf 10182981059645284720644) (lf 981886982274367546) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 135802505322647) (lf 9371972912422530613306) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956382669815962) (lf 5903651735997144842254) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 140204310257855)) (node (node (lf 12684845205) (lf 1026940570868416602) (lf 12684845205) (lf 12684845205)) (node (lf 4228358201) (lf 9371981940512506298464) (lf 4228358201) (lf 4228358201)) (node (lf 1859779) (lf 6789122477532624715798) (lf 1859779) (lf 1859779)) (lf 3211559)) (node (node (lf 1368103) (lf 1144027565653999694) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 1022425977802244128) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 1153025968949411872) (lf 2056395) (lf 2056395)) (lf 3318163))))) (node (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 131951999451220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107553867) (lf 140754333990944) (lf 6107553867) (lf 6107553867)) (node (lf 1957999) (lf 7969885240535582031904) (lf 1957999) (lf 1957999))) (node (node (lf 1006739467) (lf 119857371365381) (lf 1006739467) (lf 1006739467)) (node (lf 3959857203) (lf 9371783759039157452854) (lf 3959857203) (lf 3959857203)) (node (lf 102762089264516544363790356) (lf 122055722958860) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 140749837041720) (lf 16443547829) (lf 16443547829))) (node (node (lf 1237015) (lf 1035930177802911802) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 981897974504915022) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 1153011674090078222) (lf 6510321749) (lf 6510321749)) (lf 9445881521099197104318)) (node (node (lf 14832607393) (lf 1144034160575987717) (lf 14832607393) (lf 14832607393)) (node (lf 4228259873) (lf 138001326563388) (lf 4228259873) (lf 4228259873)) (node (lf 107598678076773038304280612) (lf 747680006884605974) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260721))) (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 1035953269224816740) (lf 7046766629) (lf 7046766629)) (node (lf 14765605060) (lf 124806381568048) (lf 14765605060) (lf 14765605060)) (node (lf 1958095) (lf 7010591500505180471332) (lf 1958095) (lf 1958095))) (node (node (lf 9731956875) (lf 927840488345157684) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 8412679167994082541622) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 87966299193356) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 1153040264479834172) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 1035941173053407310) (lf 1253401) (lf 1253401)) (node (lf 833265998702641304) (lf 9371954909019137376334) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 140202699612375) (lf 1153030365788028942) (lf 140202699612375) (lf 140202699612375)) (lf 3211529)) (node (node (lf 122608365609119) (lf 1080990361923141637) (lf 122608365609119) (lf 122608365609119)) (node (lf 14161633475) (lf 1022401787338113038) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 122055857668118) (lf 131407143297191) (lf 131407143297191)) (lf 3522875))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (node (lf 3959775243) (lf 9371783757939645825076) (lf 3959775243) (lf 3959775243)) (node (lf 1071970524325265550) (lf 140750105632828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974947) (lf 122056931409958) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1144013270325116980) (lf 5435957261) (lf 5435957261)) (node (lf 134702591025317) (lf 8043708259921224646714) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 140749836845068) (lf 1777753) (lf 1777753)) (node (lf 17248755897) (lf 140752388079678) (lf 17248755897) (lf 17248755897))) (node (node (lf 12416393365) (lf 125351037140999) (lf 12416393365) (lf 12416393365)) (node (lf 1126003273486450842) (lf 1035951066443415636) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555800609) (lf 1153006176934510612) (lf 53332555800609) (lf 53332555800609)) (lf 3178773)) (node (node (lf 1318945) (lf 1144013272002838580) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 1022435872601735188) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404901) (lf 140747823775770) (lf 132506789404901) (lf 132506789404901)) (lf 3293511))) (node (node (node (lf 1187975) (lf 98966650126343) (lf 1187975) (lf 1187975)) (node (lf 130854635831462) (lf 8855419039062914973748) (lf 130854635831462) (lf 130854635831462)) (node (lf 5704933395) (lf 140754334449752) (lf 5704933395) (lf 5704933395)) (node (lf 2056419) (lf 1153030368069730352) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 1080963975053443126) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 8855401027962940342330) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558296054712647706) (lf 122060555386892) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 1711431637323710524) (lf 140752253059152) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12550627467) (lf 1008923973335646294) (lf 12550627467) (lf 12550627467)) (node (lf 12819325111) (lf 9372026971011221946454) (lf 12819325111) (lf 12819325111)) (node (lf 1153045214564942040) (lf 1153025968144105492) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178785)) (node (node (lf 1351717) (lf 1026922980225876026) (lf 1351717) (lf 1351717)) (node (lf 5436416071) (lf 1022425977399590938) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 828750297735561248) (lf 909411) (lf 909411)) (lf 3211609)))) (node (node (node (node (lf 286739) (lf 3408231) (lf 286739) (lf 286739)) (node (lf 12282290339) (lf 1035945572643422294) (lf 12282290339) (lf 12282290339)) (node (lf 1663171) (lf 1022425978070679588) (lf 1663171) (lf 1663171)) (node (lf 8523735143) (lf 1044923081460154400) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 123155906601056) (lf 10403045515) (lf 10403045515)) (node (lf 12148170915) (lf 8265069186607118663734) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 82468740972556) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 140752388030520) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044238889312262) (lf 1080966174210916410) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825655861) (lf 1144027563506171982) (lf 3825655861) (lf 3825655861)) (node (lf 1843421) (lf 1153012773601722382) (lf 1843421) (lf 1843421)) (lf 17248952545)) (node (node (lf 120958896832666) (lf 1035951066443415557) (lf 120958896832666) (lf 120958896832666)) (node (lf 3825606689) (lf 124805575901196) (lf 3825606689) (lf 3825606689)) (node (lf 1099005867797004484) (lf 8117360108436166410262) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3408183))) (node (node (node (lf 1597603) (lf 3391859) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 1144046257351671920) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551622) (lf 846777891659677752) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 13577312605488510992432) (lf 855774094523088932) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10671480971) (lf 98965106884660) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 8486484158687564480566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 90165322481676) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001657) (lf 1153049060572987452) (lf 17249001657) (lf 17249001657))) (node (node (lf 5972893719) (lf 1144027564110495822) (lf 5972893719) (lf 5972893719)) (node (lf 34638576050203) (lf 9371981930616901648462) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202699612319) (lf 140747018469390) (lf 140202699612319) (lf 140202699612319)) (lf 3326217)) (node (node (lf 105014032031887) (lf 1144040758250029158) (lf 105014032031887) (lf 105014032031887)) (node (lf 55531042054213) (lf 124804099866638) (lf 55531042054213) (lf 55531042054213)) (node (lf 8781695141208057757862) (lf 999920073622388758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3522881))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 1441956) (lf 8486430114392524308532) (lf 1441956) (lf 1441956)) (node (lf 62127843434569) (lf 124807857963078) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 999920074696130598) (lf 811059) (lf 811059))) (node (node (lf 10805715087) (lf 100061195714565) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759956) (lf 8855364999165921312826) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103971162662587912732344344) (lf 990895278289027084) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153056760913395896) (lf 1153042464039993412) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14564139161) (lf 126452897726548) (lf 14564139161) (lf 14564139161)) (node (lf 499771) (lf 1144039658134208596) (lf 499771) (lf 499771)) (node (lf 1585320401323098144) (lf 8560009907512451268628) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3293461)) (node (node (lf 10805829785) (lf 963870386419318838) (lf 10805829785) (lf 10805829785)) (node (lf 118211393167559) (lf 1022405086409916438) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257833) (lf 1153049058291286042) (lf 15638257833) (lf 15638257833)) (lf 3457359))) (node (node (node (lf 1187973) (lf 102265185058821) (lf 1187973) (lf 1187973)) (node (lf 1450033) (lf 9371954894725486215220) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 17181925598) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 1153042462697816112) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 927843786880041018) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 8855419042361449857082) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610379350171) (lf 140753058463756) (lf 122610379350171) (lf 122610379350171)) (node (lf 210015244697662) (lf 1153042465382170712) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 102815008776331) (lf 1080981567373705302) (lf 102815008776331) (lf 102815008776331)) (node (lf 17114325179) (lf 8855464095949909688410) (lf 17114325179) (lf 17114325179)) (node (lf 1153045214430691488) (lf 140747421122580) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3326241)) (node (node (lf 12148056227) (lf 113260301549646) (lf 12148056227) (lf 12148056227)) (node (lf 5973286981) (lf 140754333941786) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 7969840204539308245024) (lf 811051) (lf 811051)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3260777) (lf 1138821) (lf 1138821)) (node (lf 8486322021408760414342) (lf 1026940572411920474) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698537163) (lf 846767996055027750) (lf 14698537163) (lf 14698537163)) (node (lf 17114734831) (lf 8560280130087163756576) (lf 17114734831) (lf 17114734831))) (node (node (lf 1206973497100812292) (lf 126454441500774) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388627) (lf 963870381587464246) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 747682203089190924) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089207) (lf 1153030368875036732) (lf 2089207) (lf 2089207))) (node (node (lf 118208171532435) (lf 113258623828046) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825639449) (lf 8855401038958056620110) (lf 3825639449) (lf 3825639449)) (node (lf 123710025195679) (lf 828740402130911246) (lf 123710025195679) (lf 123710025195679)) (lf 3195139)) (node (node (lf 88521357615247) (lf 1144037459715145824) (lf 88521357615247) (lf 88521357615247)) (node (lf 1441184869865881632) (lf 103360737280012) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 65427989127239) (lf 999900282412793878) (lf 65427989127239) (lf 65427989127239)) (lf 3227961))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 8412535051706494795828) (lf 11879653541) (lf 11879653541)) (node (lf 113813078204559) (lf 855787289937690684) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541480) (lf 1153018272770555942) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7600770206283894702214) (lf 981883683873701940) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 101716973740197) (lf 8855446061760190873654) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068439) (lf 990888681219162124) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248985321) (lf 972881979022901310) (lf 17248985321) (lf 17248985321))) (node (node (lf 3825475609) (lf 119852807913477) (lf 3825475609) (lf 3825475609)) (node (lf 11584834534455803985946) (lf 1080981565829988436) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 140202699514015) (lf 8560280120191559106574) (lf 140202699514015) (lf 140202699514015)) (lf 3260685)) (node (node (lf 122608365592727) (lf 837768497341087796) (lf 122608365592727) (lf 122608365592727)) (node (lf 11953940565910645915652) (lf 1022401787740766228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243941) (lf 720660608143589402) (lf 62129454243941) (lf 62129454243941)) (lf 3227973))) (node (node (node (lf 204805) (lf 10604306437) (lf 204805) (lf 204805)) (node (lf 11879637135) (lf 1008905279020630068) (lf 11879637135) (lf 11879637135)) (node (lf 62128917192721) (lf 124809065988176) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056437) (lf 8560118009296671146032) (lf 2056437) (lf 2056437))) (node (node (lf 1204243) (lf 981884783251111990) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 1008908577555513402) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272279) (lf 107757508788236) (lf 15101272279) (lf 15101272279)) (node (lf 2089211) (lf 999920076843614278) (lf 2089211) (lf 2089211))) (node (node (lf 50031738707979) (lf 139646433132549) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 8265123247394833252438) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212065) (lf 792714903646765076) (lf 123710025212065) (lf 123710025212065)) (lf 3227927)) (node (node (lf 15100813457) (lf 1035927980457377846) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 124804636737558) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241449) (lf 747685504442744864) (lf 15638241449) (lf 15638241449)) (lf 3260753))) (node (node (node (lf 1253521) (lf 113260301951054) (lf 1253521) (lf 1253521)) (node (lf 1450153) (lf 7600896327959819272246) (lf 1450153) (lf 1450153)) (node (lf 981902380672499858) (lf 78070694395916) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 958565) (lf 855785089639366712) (lf 958565) (lf 958565))) (node (node (lf 10182836929063844724740) (lf 963872580610506757) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015642841239) (lf 9371954898024021098554) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675162) (lf 675618014800035854) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304358887647) (lf 1153049062720471132) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10805797013) (lf 1008926172358901850) (lf 10805797013) (lf 10805797013)) (node (lf 140200551833759) (lf 9372026973210245202010) (lf 140200551833759) (lf 140200551833759)) (node (lf 811043) (lf 140752387735572) (lf 811043) (lf 811043)) (lf 3260709)) (node (node (lf 125906229469349) (lf 1026933975342153806) (lf 125906229469349) (lf 125906229469349)) (node (lf 7047159881) (lf 1022418281220735008) (lf 7047159881) (lf 7047159881)) (node (lf 2056431) (lf 855771895499833376) (lf 2056431) (lf 2056431)) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3457387) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 1026943870946803808) (lf 3825541159) (lf 3825541159)) (node (lf 14832722117) (lf 1130524463889874982) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 747687703466000420) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 131951999639664) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1080963973643927606) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 747685501624123404) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783975) (lf 1044938474622943292) (lf 17114783975) (lf 17114783975))) (node (node (lf 7895918115861830975622) (lf 981897977524863054) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416639145) (lf 8855419053356566134862) (lf 12416639145) (lf 12416639145)) (node (lf 140202833862863) (lf 1153025967741452302) (lf 140202833862863) (lf 140202833862863)) (lf 3514795)) (node (node (lf 105014166282391) (lf 1080989263820882020) (lf 105014166282391) (lf 105014166282391)) (node (lf 13624713411) (lf 15235530764) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 1153025968278323222) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (node (lf 15637815465) (lf 8043618184630142189620) (lf 15637815465) (lf 15637815465)) (node (lf 131405532684431) (lf 972880880249536572) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663492272) (lf 1153024869840420902) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 3288473615) (lf 1035926877187244037) (lf 3288473615) (lf 3288473615)) (node (lf 99517816152213) (lf 8855473083357955145782) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 891813885987192844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443580601) (lf 1153040264614051902) (lf 16443580601) (lf 16443580601))) (node (node (lf 10805780631) (lf 123154228576340) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648923) (lf 1035947767908483156) (lf 103916399648923) (lf 103916399648923)) (node (lf 9371954918371161129118) (lf 1153049057485979662) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211535)) (node (node (lf 8191210140627843104918) (lf 981883685417205812) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369576645) (lf 1022413882368851988) (lf 15369576645) (lf 15369576645)) (node (lf 62129454227497) (lf 1153024869035114522) (lf 62129454227497) (lf 62129454227497)) (lf 3162439))) (node (node (node (lf 335897) (lf 119855827861509) (lf 335897) (lf 335897)) (node (lf 16040468623) (lf 8043744285419708792884) (lf 16040468623) (lf 16040468623)) (node (lf 1728595) (lf 17181728848) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 8560145030894435418160) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 1026920779524898870) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1144016568389894202) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272217) (lf 127550328799244) (lf 15101272217) (lf 15101272217)) (node (lf 208914994790492) (lf 990910671452045392) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10671579275) (lf 981902372551442437) (lf 10671579275) (lf 10671579275)) (node (lf 4228341815) (lf 8486511197877514797142) (lf 4228341815) (lf 4228341815)) (node (lf 141302345474265) (lf 7010591491709087449108) (lf 141302345474265) (lf 141302345474265)) (lf 3162395)) (node (node (lf 11208532131) (lf 102265185271866) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093574) (lf 1022407285701640218) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 7305703374689027883040) (lf 909421) (lf 909421)) (lf 3490133))) (node (node (node (lf 1646745) (lf 10603888647) (lf 1646745) (lf 1646745)) (node (lf 16174686377) (lf 8264979114614571089974) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 738671705165299724) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 1153029269094957112) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268876947) (lf 981886982408585274) (lf 10268876947) (lf 10268876947)) (node (lf 135801968320663) (lf 8855473085556978401338) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 1153006176531857422) (lf 1810525) (lf 1810525)) (lf 140203773386943)) (node (node (lf 14832328853) (lf 1035947767908483077) (lf 14832328853) (lf 14832328853)) (node (lf 4228358193) (lf 9372026976508780085344) (lf 4228358193) (lf 4228358193)) (node (lf 1859747) (lf 720658409120333846) (lf 1859747) (lf 1859747)) (lf 3227943)) (node (node (lf 56628540153895) (lf 119857371365460) (lf 56628540153895) (lf 56628540153895)) (node (lf 14564270277) (lf 124805307826208) (lf 14564270277) (lf 14564270277)) (node (lf 137454927233226) (lf 882793493264105504) (lf 137454927233226) (lf 137454927233226)) (lf 3375457))))) (node (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 10847144912192639614982) (lf 139648580960340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6107521091) (lf 1022408385884373028) (lf 6107521091) (lf 6107521091)) (node (lf 7584211047) (lf 1153030366995988512) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812045835) (lf 119857371717722) (lf 1812045835) (lf 1812045835)) (node (lf 3959873587) (lf 927841584434233398) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 140747420631052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 1153040264211398712) (lf 2023543) (lf 2023543))) (node (node (lf 10256632912558071889926) (lf 1035930177937129530) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9076653869361651826838) (lf 1008919572671791182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 7305658328797149446158) (lf 15101305051) (lf 15101305051)) (lf 9408965512754617893054)) (node (node (lf 14832607381) (lf 1144034161046044762) (lf 14832607381) (lf 14832607381)) (node (lf 4094107697) (lf 124804099325964) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076771388835266596) (lf 6789194535126662774806) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375413))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 1144039660281905252) (lf 3825606697) (lf 3825606697)) (node (lf 1802436) (lf 140749300326448) (lf 1802436) (lf 1802436)) (node (lf 1974385) (lf 8560118002699601379364) (lf 1974385) (lf 1974385))) (node (node (lf 10671497359) (lf 98961684070405) (lf 10671497359) (lf 10671497359)) (node (lf 33538661720085) (lf 8855401025763917086774) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 140748226035724) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577650871) (lf 999920076172525628) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677910037) (lf 1080977167783411717) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 8855464089352839921742) (lf 1531963) (lf 1531963)) (node (lf 122610245099679) (lf 990869989521752078) (lf 122610245099679) (lf 122610245099679)) (lf 3227913)) (node (node (lf 87421577519247) (lf 1080990363332509798) (lf 87421577519247) (lf 87421577519247)) (node (lf 8338874188302428700867) (lf 1022405085873045518) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 1044917583902015510) (lf 135805189808295) (lf 135805189808295)) (lf 3350935))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (node (lf 12685025445) (lf 927840484922605620) (lf 12685025445) (lf 12685025445)) (node (lf 1071978770998050958) (lf 140754334220348) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 974931) (lf 1044926379995037734) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1144013270459334708) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025301) (lf 8265069188806141919290) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 855787287454646284) (lf 53332287348821) (lf 53332287348821)) (node (lf 15638143161) (lf 891820483728162884) (lf 15638143161) (lf 15638143161))) (node (node (lf 14563877013) (lf 125353386082388) (lf 14563877013) (lf 14563877013)) (node (lf 1126004372998078618) (lf 1080987063388209236) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 6493974571253223391252) (lf 53332555735073) (lf 53332555735073)) (lf 3195157)) (node (node (lf 6509830169) (lf 837769596852715574) (lf 6509830169) (lf 6509830169)) (node (lf 98530627489893313900199942) (lf 124809469132820) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257893) (lf 1153040262198132762) (lf 15638257893) (lf 15638257893)) (lf 3342663))) (node (node (node (lf 1253511) (lf 100066161770501) (lf 1253511) (lf 1253511)) (node (lf 130853696225422) (lf 9371927873127721943092) (lf 130853696225422) (lf 130853696225422)) (node (lf 6107619411) (lf 140752253116508) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 1044931877553176624) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 1080963975187660854) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 8265123232001670463546) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558296054712582170) (lf 1044956066809085964) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 2089087) (lf 127558247841872) (lf 2089087) (lf 2089087))) (node (node (lf 14698373275) (lf 1035945570965700694) (lf 14698373275) (lf 14698373275)) (node (lf 105015911309471) (lf 8486511200076538052698) (lf 105015911309471) (lf 105015911309471)) (node (lf 1013431976714764448) (lf 999907978860085268) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211553)) (node (node (lf 10773132748219717271556) (lf 1035930179480633402) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5973286983) (lf 124804905173018) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 8560118000500578123808) (lf 909387) (lf 909387)) (lf 3227993)))) (node (node (node (node (lf 548883) (lf 3457383) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 1080981568917209174) (lf 15503515811) (lf 15503515811)) (node (lf 1794251) (lf 124805576261668) (lf 1794251) (lf 1794251)) (node (lf 7449927759) (lf 140748226428960) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624270987) (lf 123155906297863) (lf 13624270987) (lf 13624270987)) (node (lf 12148170899) (lf 8412643139197063512118) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587159) (lf 122055857192972) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798679) (lf 1153025970828460092) (lf 7986798679) (lf 7986798679))) (node (node (lf 100615985504407) (lf 1144016568860000314) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813353) (lf 8043744299713359953998) (lf 31339772813353) (lf 31339772813353)) (node (lf 123710025195735) (lf 8117360104038119899150) (lf 123710025195735) (lf 123710025195735)) (lf 141304291786976)) (node (node (lf 120958896783508) (lf 1035951068658057312) (lf 120958896783508) (lf 120958896783508)) (node (lf 1441185969646010416) (lf 124805710135308) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 1099005867797004452) (lf 999895884366217238) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3424567))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 6863008549512073887796) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758551566) (lf 124806918438968) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510795824) (lf 1153042461892509732) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124955787) (lf 963869282075574277) (lf 113810124955787) (lf 113810124955787)) (node (lf 93091568025196665124454420) (lf 8855419040162426601526) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 846767993437601804) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577798361) (lf 882809985938522174) (lf 16577798361) (lf 16577798361))) (node (node (lf 2214797333) (lf 117653516222469) (lf 2214797333) (lf 2214797333)) (node (lf 32439015923739) (lf 9372026966613175435342) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202699579599) (lf 999917874062229518) (lf 140202699579599) (lf 140202699579599)) (lf 3178765)) (node (node (lf 122606218076303) (lf 1144046255673950320) (lf 122606218076303) (lf 122606218076303)) (node (lf 11953868501719538221060) (lf 124809469083662) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076843046387410583718) (lf 1153042460952985622) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3547567))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 1540272) (lf 9371873829932193398836) (lf 1540272) (lf 1540272)) (node (lf 62128917192783) (lf 1022435875957178438) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 1153042462026727462) (lf 679987) (lf 679987))) (node (node (lf 11879456911) (lf 100064484294710) (lf 11879456911) (lf 11879456911)) (node (lf 9002839869819446395028) (lf 9371873833230728282170) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691760790363645214744) (lf 122058407641100) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1108019664322756792) (lf 122059078893638) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 7969822190145161576596) (lf 131948912214021) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094124085) (lf 1080990361923141716) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401323032608) (lf 1153009475469443092) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3326229)) (node (node (lf 10805829777) (lf 981884784928833590) (lf 10805829777) (lf 10805829777)) (node (lf 127007486189767) (lf 1022407285433204758) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175145189) (lf 738678305187987488) (lf 16175145189) (lf 16175145189)) (lf 3178833))) (node (node (node (lf 1253509) (lf 102265185673274) (lf 1253509) (lf 1253509)) (node (lf 7583703081) (lf 9371972909123995729972) (lf 7583703081) (lf 7583703081)) (node (lf 14430134419) (lf 140753059471464) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 140752387964976) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 102260219002885) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 9371927876426256826426) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 999880490666328078) (lf 122610245066907) (lf 122610245066907)) (node (lf 210015244632126) (lf 1044957173837004888) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 120407194820747) (lf 1144031961552699397) (lf 120407194820747) (lf 120407194820747)) (node (lf 140200551866527) (lf 9371972930014716657754) (lf 140200551866527) (lf 140200551866527)) (node (lf 827491) (lf 1153040261795479572) (lf 827491) (lf 827491)) (lf 3178789)) (node (node (lf 15369281699) (lf 963883580558852174) (lf 15369281699) (lf 15369281699)) (node (lf 7047028805) (lf 1022407286104293408) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 8117414157129253093408) (lf 614443) (lf 614443)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 1035947771666677850) (lf 1384489) (lf 1384489)) (node (lf 13893197963) (lf 1022425978204897318) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 1153042461624074272) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206973497100812292) (lf 131951999451141) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12550824099) (lf 981884780365381686) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788998) (lf 828746997589819404) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023655) (lf 972880879511273532) (lf 2023655) (lf 2023655))) (node (node (lf 118209782145171) (lf 113258758045774) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511025036863824265240) (lf 9371909873022863589454) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025162959) (lf 1153022669206519822) (lf 123710025162959) (lf 123710025162959)) (lf 3260675)) (node (node (lf 105014166282395) (lf 1035953265466703877) (lf 105014166282395) (lf 105014166282395)) (node (lf 1597507) (lf 124807857881100) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1153022669743390742) (lf 57731273252903) (lf 57731273252903)) (lf 3277113))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 9371765743541136310324) (lf 12416524453) (lf 12416524453)) (node (lf 122609439694991) (lf 882808887701962812) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011731804336) (lf 828753596270444582) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1187857) (lf 1008905281637974068) (lf 1187857) (lf 1187857)) (node (lf 101716973740181) (lf 9371954895824997842998) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 140749299908620) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248985305) (lf 990896377800818750) (lf 17248985305) (lf 17248985305))) (node (node (lf 5972959257) (lf 119855693643860) (lf 5972959257) (lf 5972959257)) (node (lf 11584825526706189451290) (lf 1144031961552699476) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9371954918371161194702) (lf 1153042460416114702) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3293453)) (node (node (lf 122608365592719) (lf 927840489888661556) (lf 122608365592719) (lf 122608365592719)) (node (lf 11953940565910847266820) (lf 1022405086275698708) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 62129454243913) (lf 1153009475872096282) (lf 62129454243913) (lf 62129454243913)) (lf 3260741))) (node (node (node (lf 204817) (lf 98965106622469) (lf 204817) (lf 204817)) (node (lf 16040468647) (lf 1026919677798547508) (lf 16040468647) (lf 16040468647)) (node (lf 12396644407632502259728) (lf 124809334456400) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007267) (lf 1153022671488221232) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 981884783385329718) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 1026922976333430842) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 122059078811660) (lf 14564384969) (lf 14564384969)) (node (lf 2056411) (lf 1153042464174211142) (lf 2056411) (lf 2056411))) (node (node (lf 1270046982567772170) (lf 139646903238740) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1548475) (lf 8486484176279750525014) (lf 1548475) (lf 1548475)) (node (lf 141302345490649) (lf 8117360107336654782484) (lf 141302345490649) (lf 141302345490649)) (lf 3277079)) (node (node (lf 1008894837821472912) (lf 1080963976731164726) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7896134315035445444742) (lf 1044959918186889238) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145161) (lf 8560036935707285307424) (lf 16175145161) (lf 16175145161)) (lf 3342673))) (node (node (node (lf 1384593) (lf 113260301967438) (lf 1384593) (lf 1384593)) (node (lf 1450129) (lf 837769591886659638) (lf 1450129) (lf 1450129)) (node (lf 46734814781461) (lf 122055320256524) (lf 46734814781461) (lf 46734814781461)) (node (lf 958549) (lf 8117423177522647384120) (lf 958549) (lf 958549))) (node (node (lf 10182981044251920580612) (lf 963872583899070522) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 8486529196882861523002) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 999881590177972238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304358887615) (lf 140753059430504) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12684894363) (lf 1026940568519524357) (lf 12684894363) (lf 12684894363)) (node (lf 17114325151) (lf 9371972933313251541088) (lf 17114325151) (lf 17114325151)) (node (lf 1876195) (lf 1153006177068728342) (lf 1876195) (lf 1876195)) (lf 3309861)) (node (node (lf 15369412773) (lf 1035941174596911182) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 846764697520144416) (lf 13490512069) (lf 13490512069)) (node (lf 1958091) (lf 7969849211738563002400) (lf 1958091) (lf 1958091)) (lf 3490139)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 1035951070201561184) (lf 7046766631) (lf 7046766631)) (node (lf 14765605060) (lf 1044959919260631078) (lf 14765605060) (lf 14765605060)) (node (lf 1958119) (lf 6789194542823244169252) (lf 1958119) (lf 1958119))) (node (node (lf 1215980696489771014) (lf 139648581017726) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 33538661834773) (lf 1144014369366638646) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610110882003) (lf 792721498568917004) (lf 122610110882003) (lf 122610110882003)) (node (lf 17114783959) (lf 140750105477180) (lf 17114783959) (lf 17114783959))) (node (node (lf 7896026202252887867526) (lf 1008919575154917454) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 9371927887421373104206) (lf 12416639129) (lf 12416639129)) (node (lf 123710025097375) (lf 1153029266276384782) (lf 123710025097375) (lf 123710025097375)) (lf 3547567)) (node (node (lf 122606352326807) (lf 1080989263955099748) (lf 122606352326807) (lf 122606352326807)) (node (lf 14161584323) (lf 127558583386124) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 891795194960723990) (lf 131407277777095) (lf 131407277777095)) (lf 3440955))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 15637881001) (lf 8264979113515059462196) (lf 15637881001) (lf 15637881001)) (node (lf 131406606491791) (lf 990895278759051324) (lf 131406606491791) (lf 131406606491791)) (node (lf 974965) (lf 855775194034716710) (lf 974965) (lf 974965))) (node (node (lf 5435957263) (lf 1035926879402246196) (lf 5435957263) (lf 5435957263)) (node (lf 103916265447589) (lf 9372026953419035902006) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076770979996205891734) (lf 101160438923276) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443449529) (lf 999920076306743358) (lf 16443449529) (lf 16443449529))) (node (node (lf 12416393367) (lf 123154362794068) (lf 12416393367) (lf 12416393367)) (node (lf 1126004373065261234) (lf 1080983764853276756) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9371954918370892693662) (lf 5903633724897170210836) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3244303)) (node (node (lf 8191210140627843104910) (lf 1008905283181477940) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1026930679425286276) (lf 846758100450377748) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807456308923179341512744) (lf 1153030366593335322) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211591))) (node (node (node (lf 598041) (lf 126452897726469) (lf 598041) (lf 598041)) (node (lf 12819161231) (lf 8265123228703135580212) (lf 12819161231) (lf 12819161231)) (node (lf 5839167571) (lf 124809469689944) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 1153025970023153712) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 1035927976698888197) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 8043744288718243676218) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008925627905540248) (lf 17180524556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 208914994790460) (lf 122060286918736) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 12550660251) (lf 981902375437156438) (lf 12550660251) (lf 12550660251)) (node (lf 8523341883) (lf 8855446079352376918102) (lf 8523341883) (lf 8523341883)) (node (lf 123709890961569) (lf 828743700665794580) (lf 123709890961569) (lf 123709890961569)) (lf 3195163)) (node (node (lf 12013838499) (lf 963872585442574394) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489704943750) (lf 1022408385213284378) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 792721500716531744) (lf 893027) (lf 893027)) (lf 3539285))) (node (node (node (lf 1646761) (lf 10604306516) (lf 1646761) (lf 1646761)) (node (lf 16174686353) (lf 8412553067204515938358) (lf 16174686353) (lf 16174686353)) (node (lf 51132995510293) (lf 828743699054886924) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 999907981276004408) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147925139) (lf 1008908580038639674) (lf 12147925139) (lf 12147925139)) (node (lf 7010591510958326464662) (lf 9371981919621785370682) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 6125039686479826386958) (lf 53332555817045) (lf 53332555817045)) (lf 9445881521099734106334)) (node (node (lf 14832607387) (lf 1035947770123173978) (lf 14832607387) (lf 14832607387)) (node (lf 4228358177) (lf 8855473108646722584676) (lf 4228358177) (lf 4228358177)) (node (lf 1876069) (lf 8560009908611962896406) (lf 1876069) (lf 1876069)) (lf 3309863)) (node (node (lf 56628540137507) (lf 123155906297940) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012101) (lf 1022435873407041568) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 8560172043696106668064) (lf 7584194661) (lf 7584194661)) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p29766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124448c47298e52018a826c1cb207f40fc3aa504ba09203dc3f2874790721d1a824c3ed09a502560318095208f40f4392504581ae04227b9c14102351cc67b987308f1f20d43c7482f906a20bc32847e790661f9a821c7650e7720dc39d50418fce40fe41987688fa31f4481ec8390e6140ee0a5903981a2020281bc0b30a75228e1a8834d03ee228a81ac5fb084525ee39888390ea525e64bd8979010140ce03181e90ee21c92394c72901ee207c3a54f7d89a6018c7be87e8a0631f9c41987d2a05f17ec210502d84f218da815c04904d51dce4198772934326844d180809e0b3c141c75029829a0202813c279204b186413450239e1219dc810c5e10db9407e23583a307ad4076184830101ca04fc08e4ffb9ff617f280dc15f06870d5c1a1501985320a5c7d34fbb8daa188c7dd47a58f4a1ebc3fc50178daa1a7430d8700a02b03440eb47e1906a1f82809c7af0f49203e414880ea0230f542d4484990921e6c807c6eb201b1924198500b8ffe1532804cf3b1075401e316826d04c940161ae8f8ea007119c2715001907e1ffa3e4c83b10961f222cec5710b393ffe344860d0dd13ff606780b49ff717e433584f89ff30f142cc4ff787fe02027fac6d9068a3bfc14b82991f551d7641b875c9fe73df4031479590661e527f8c6090dd1207630c863a8be320742f84fef8c2a1bfa7f6c61904c93fae34f86fe9fd31a2c3764fa98db219bc14b82991f5213ea7f2c6d91fc93f9e36c850902ce3f9627a866f068d1c6e38d883c8e431c8441d86de9fc73e9c2fe4fe18db20db4311833f0cc61c1a7efc357049d3f7642587ee9fb70f5477e4fd98c221bba7ebc6d906853f5641e883f0f55200634686ec8e3b1c744004fd38c821b727e8c0e502453e4636c82911f21126e263849a9f9f1b641b583469f9b1a9c08c83089f971fbc39088210c5d130635383088977130433084ba9f93105c209802e9f8f1b747e2cf931f813f0e1ea86a30b62097c2254fc18d1218343754fbf8af218741ea86a30b613ef62058f629f770db43804fb986e61c027dbc233045a163a40dc721103617c27dac5f11076212c40d47f78e3a1fda7d9cfaf0dba3ec641d87210fde212479b4faf880a184431f86410dd23eb679984e28fe320fc3f84fab88363ea620c802e9f4f1044206802e9e673ccc3f84fa581220e94076802e9f4715ec2be802e9f431a2c3744f9f8c5a3e7641e883f10451c4e389873b0141389611582251c493e6e78188209f3318243754f898db20dac7c44f9781660dac1344f958d4e04641814f939f0a21222cec3c50b393e461b3833e9f1f0a1c1984f8d88be125a7c5c46b0d4e149c08c84c29f13057c1a34f878fde3e16425883a9f07187c10a4f8181ba040a7bfc61f1e9d3df640f87289ef70a5433880e906053de61cd83d89eef00ec11681dd03f13dd63a38f7390721d9a071c46b09e9038607180e10ce13dc6145833e9edf046c353811c9ed30a241814efd8d4a3bf2704c49f094e19c2702cf691c0a0f947044f6d9eda376c1158de09edb089c1148de69ed703b427784749ed30f9c1f88e029eaf168c1fd8f569ecf1a0c1664f65809e0e8420583d69bff3d8c2fe86d702e537f66fe8dff07d63832219c43307420f5a6fec3f307de37f277dc4331df53d8e36c85fc9ec305342008f5c9ebf102c2fe40018016000423e83ae9eaf01347ab4f5d809a08c40404f5b8c460de27acc40f0bf93d5e10a802d07b53d5602783fb0101386e70d86291c1d3d4e15f83248ee320e43b84f4f845a3d3a7a8c14903ad3d3e02681dd04293d3600580030002018c1e387230f7b20dc3de4f4b83a214842b44f499e8a1b947a3c83b0e421e6c41583310bda19427a2c5df0bc61944198882f106a1e7a03ac07509bd3d0e22f84c7092d05be312844a82d705ac0b7802e9e1711ac36b8f0b09f610641ec4f3b90961e6a799c71b10993c9e08c81c28f3b212442687210e3620ec3ce86e10c863c9a5c1c0b304d12d3e186839094e3046425e460594522e0c538883b0e421fbc4248b4f0a0a3ccc5b884611e6e3cec3028b2a9e671b5c2858f3294e329c45a74b7f85160b42538c6770a0a1b8436e83490c062dfc1a88a711e8307dc1284f35898e152a799c1611e6a13dc27a841508d63cca79fc5770b193ce63aa88330e7d3cbe35386709e031b5c20784f88c0b3ce47978b630d161ba4780860516e2105479ec0b3088d3cbe79c8f3d1e5e2dc279ecf390a023c04323868d09c62af42f381190dde0d6c05981c29e7705440b08b710a021392780c6e90bce14047804f399e6a2dc42808f37165614c45b1868b08ce3caa79bc611080a1ba432384e29e6b149c2958f3396c62cac798c68b1e593cbe36b8f0a9e5b18443744f2b8dd21eb62f384e28e3f1c7c3d64f2987fa1b22793c6e31e4b178c1984f23877600ba790c6d708d6148c20a84f29e3f1b5c2358523082a13ea78bcf170e4220ec78a879d0e36213478ec6ed0dde18fc2ee86de9e2b0ccc3218f149e37213478cc83f0f393c5e3cd8849066619243764f15866a3c4e2f186de9e231fbc3f887210e3620ec4268f0f8dba3c362ee86e89e17105423584fa9e13118428184e29e0f0e6c1fb8681077d3c163d48f0390962122780c4e308c22d3a77fc4f90cde0d1277ec5790c3e084c2d84efb87420f7a77cc6a10e0d) (ReplayFast.packedGroup 6 0x43fe1ab8344a1fb04f408d50fb83ee164287cc1671fe943de2078422a1eb059c87850f38c4a17f2878c40f0a1613e2877c28b0ce143b6426871b0db943ae30186750db9438623090e0a1d305240405001881e4002873c3d50881438e33b868b098e438c2a64f119e22138c2f085e70dba3e4c37450e58cfe20ba870c6770a06408c78884e3109a4382871c7ff0ffa1c6c7818f0e9e573c0c79550e18bce1ba286fcf930dbd437630f85a8a1b71f7442250d987360f5a81cd0391089435e36f90d5a0120cca869c61b0d3a0fe420085a8a1a3383c867ce070856340a866c6830649432e1d787a700c543267088e0709223602863c5d30b190ef61de8f3ea18b20b442650c381ca04fc08d500b8a02131c811900aa18308ec19250bf8efe080285ec4970fc21fca369c6d31cdd42ee0fb82caa1733e1c37250b78a1a15b2811c7f10e36408a85ac7150e7942ce08590b18ea21c5a857c08d016942b62058440a157188c854c6950dfd429e3118feaa12f188c382505d9f0e1b82822c6211fd540e638e854a9e6b141479a501d8c42147437f50018a1213ca7fcc23d0bb53f0e2308fb9880a138a7b5c4830fb61fca7a9c83b1e173f747844eff81ca046a425c6030dc9110e2fb8442907f0e6c1ed48398c3a3f0a41bc03120cd20d6800901c8b1b15dc2c648338d1e3fe2418c04f1e1520ae36c8efe905315c484b431f8d4e0c7a413c6d51f71207e0219044903315c482e4817847640e2000c3ed0001205624f8f6a900b08dc7a945838ade160a07ac03301e916662b8859883d300d40f441eb806a07aa0f3c03503cd0ed601b83b4876300dc1d843af806e0eba1d9c037076502660188098812f00c404b409b8062026a085c043021504260218108821b010c08641078086041a07cc03301f1027e020809e814301040504203808a080a102c045040908060228200840f011410340fb806603ea1dbc037076d03de01980f68793011c1e443cb808e0f2a1e3c047078d166e2b8859a900720fc402472b90961caa009c81f00251ede40f87b68eeb207c3ba4735903e1cd23eac81f10291e1640f87848e83207c3a047c3903e1f523e0c81f0f851ed641987b48efb20cc3be475590661d523a4c8330e911ebe41987c08f171ebc3c547dd90061f722f8c8290be1201e41488268f1320d43c447db906a1f6a3ddc835100d1e9e3d387ba8ff71e9c40c47ed8f4e1fb23ebc7a70fad1f1e3d387c68f671fec40b477f8ff61dfa3bbc7fb0eed1c5641c87148ef320e43d9475f90721d7a388c8370e211cb641b87788ca320c4328472b90561942031c72d00c51c9639580628e471c9403147178e46018a009c71700251c6638c80128e2b1c5400945858ade16122c3c56f0b0d42560279094811f01240474f7380963dca840c6d52101418e36a90629ffb01247fe501f809e407a1a1c6d90685406e36c901a9fdf1b547f74feb8daa3faa7b7c04b1edd3e0e0268f829f6f15dc7db4f8180723e027bcc04f1ef13e5e3128f969fa3012c7e840e38dae038a7b8c6d91ee13bee0278efa8867013c2194f5784663d5a10ac04d04290f6e02783da87bf013c1ef43d9809e0f621ebc04f07ad0f7602783dc8e071b5438147018daa1c02382c6d50e091bfe36a86fe8e0f1b543834ef98daa3be227bc6d709ed13d636b84f4868f1b641a344fb8dae13ea279c6d709e513e636b84f883c715f40f143a78af60e9a2d8c5790b610476025811c823f012c08f41238096048a090c04b024102d602480b4820700e4081411b8096046a2c7c5770b1d16be2bc85ae8b5b15e42d645ab8af216aa2d4c5790b5107e601d81f8877f00f41df433f8db20cfa1a0c6d906810d1636c83448b2315dc2c8508980764222783c03d1e0d1c463888012a14b156426f50a387b615ec1d18670a14319c4077909aa13f11b4237802ea13b37cc74f85491d49412e09980372095426e2fc80931f4542666f98e73071a396284bc60d0b3542561d083d8a127195c32f86c8811f023c05a50618af2084c83050918d0215dc2c786cb046e4232808c6810b9e1b22794c6990c2e15e42e4901094e3013c25d46d39d1a0e3470c431f8a3629c218ec31f063916363408f290b191b4636886530da5137626d84dca11f050409f86cca11b1b24365814d0649422e30b840b088d0c7618e8080a11301a400f81f8a10f35ac677842b1acd4006025804d061120f6800883ca10b19d430186dea10715e483050818d2a418a83fc6951f7541f61af8e8ea0f738ac6b182a51ce541e62028f0896ff00e401d868316fd41de3ae8156a0c3172434b90609f0b119c27248499f0a21223e6c8290f9941d601c8017002a06440c4879b89da05ca390c7210f3541ce423871f071d41c67e286dea09711f4825429b853619c2834c68320d141be01d906d84f20932835c283061a0b82834c03900760a2418d82ce983f086460f5047a08e018a833c063208e026a832c6190c6d418e30a8700a0c3184c2d547ef8fde212c3fe854aa0bf15dc34085cf0b19202641488088e27010438940a38082028a82ec60d0b311c9e419872700c51db63eb81cb0f4e1db282dc2790c75416640388351081415e09f8080a0ab129425581c0a083410426847e38fc61d4641b875089bb13740405053901e1fd281cc149207120b641f882d0ca141462808fb2a09f)) (q (ReplayFast.packedGroup 6 0x33c468f8d171eee169e68282a50b0222ea223c0451a1a011c6928bb31762111c0a084ab07f249cc08f802b2412169c1ed527380960bf417b82ef0d96168c8514447a4e6340c0228d0d008e3494223926f008a34340238d2517662ec493d802b0052039c10a84b700fe0f6a93dc13d008a34340238d2517662ec408f811b096e06740f08d1d042a08bc1188d110702345a223d2731a0604f40228d0d008e34945d98bb105f20bf417b82ef1a3a3dec33884b71a2e0e8c23a811d0702067c688927b07be105412b8446a4f701141098d0ca4e7011c6928bb3176249ec25b9273008e3494022926f1a1912de25884b70ce149ee0228d0d24f6011c69282f703c249bc10a527b845e08c493ccd11071a345a93ac7670e8e03d2939c0451a1a011c69292751eae49cc93bc13f0da149d617e82ef0d9949ce08f8f5700521b44938c231042949be2d185a70d9146be7b791af02353e0609d8f80a4db07e47bb82390b5549ae14b833ea4d31ab435c86709feb059c2858ff4a4cf012c02481c2a4cb3ea491e4507881e141c27b4fa98cde3ea2931c15124c3119c275525f8d1a1baa92ec40f09e5496e01481f8a4b306c429e52578d360c0a929c68b08ce494a92ad0df0dd1493e233924ea4a7140478848338ae220ca928c13d023913be33784ef068d493e280924d8dba492e7c38fb88fdf1fbc7dc524985061a4c39552478a4a1c1a922cddf1bea0e046f25243827e0482920c843100e18aa7d4c4fb08363ea291fc3d50d4612e291ec171068d44ee36c913a8a1f143c07150018a1e400291dc531023212ea91cc6eb0bd20cc291bc6a30b5148d6148833ea21346341419108a467144c37f52318a023ee43fb88450dc548be36a86a1245b0a24338522b8b6609b431652298cc60b2a913c1f70495489678186eaa4470a3c07f82cca44316d42c1521f8d360c6c7b4521d8cf20d3c36f521b828e137a90cc167242f11ac87852158a0a484e33b86dc96f318145bc5211823a0dd408f520f8bb241bc040520d81ce03a4357c6bb0d5e19c20f3c2a503cd482e09f86c70d7e1acc2d582ef023e482607480e70ce143ce20590f2a40f003c003842b01420f1c3a1c7c70e85481630f8264a40700a40cd813d041a046a900d1f10e2d47fe0a084ab023903e606b80f8a3fb17dc210476d81921db422b51fb852e0d128fcc2610bf947de06491f58ed2072a8f9c7c70f0147c63a88106a3df00c40628716a3db0304018804301ae1ca28f5c2c3020547a63e3875a889311f41cc83ae8887110c22451e78c361c1a8f2c5491de116de10f8045006a076c2db82030e5a1dbc38b85bb03d1478e8de876ea3c30ebc8efc7a70e71477674283891d3d476e03f807b09bd0036083800d040147668e780f6a3af142c87b43dd87f60f728eac62306ee1c128e9c5f7084547461bb81d6a39f1e9c3a750338c523bda2dbc0350b6e16d4819471381121c4a8c7c601231d47361f487269fab2d3c7ea91cb8c0219e41a886dea3930a248c543078d4a187c10985aa85ff0c1c33182fea38f04cc06b84910215471625284dea387189422351bd8e5a080a6fbcdf7237903ae0758670a383035c07b47838e921e0a8dfc1df03f146f66fc83f31be946ee8d480f4a3731a042c751b785e60b9c33851af85ee19c239bc7770e6d466639980969bef46bc8cc8df6a36b455407b51b38b160efa8d8c0d901ed46be1f88df4a35b1d4c8d5c74701ed46a60038096a34f035c07b87450ea2207a8d2c20523471cb43b7474d8eee1d328d0c39b107e171c1df519d810a46728cfc0f522be04228cec0a12337465439e51998d8237ea8cbc0db02b204243aa8760a32b40f404b5193810e025c0ac875d0e5d403e7818f3b201d1916322864d1e371bac78d8330a32308d40fc518f9f3e1b728c6c283061a0aaa8c5c69b0601462633b85050dc13fde01e8ff6a30f102c8c2c50d0845460e8c18b450a022cf28c1c5050a062d9a8c0c5dd0dd545fe82c8582a2fb036c083517b811202828bcc3f118b545de23d80f68b871c943d985c2a2eb119c22f8b40a2e714342b3483f87ee20fa8b8c1db03cd45be33c8a60a2db3cfc1de883ea2d709e431c51698cea3f1a24ec3c10939459e7c986e2a2a30a448a8448788be121a8b2c13d0241458e30e82110b61458607a915f8e8e1d4a8aec7890559456e1419112a2b308947f9515785220da41a351558e6a1d2a8a9c28506960cca8a8c365068d45367f9914ca29f1f8c267514d8fd2133a898c69b2261452e1098308a293039408e47ad8c8e1eb28a3c30d05060b8a8a2c31b226d450e1ab833ea283214c422913f8dde1bb42ee863f0db944f61a68f14a2770a4433851318d0644c289cc61d0d460f542d4513785123d9a89ac6770dc144ce3408590904f1a843118826a2630c6c366512f85120c6c165512d8182026a895c46109c944a6311836d0e0d449e0fb82d0a24b0d541458344a2470d547b8434186aa0d025a7c351169d44861ab8f630cda0d1285dc6852175447e36e8f930dd9439e30e90e6a23b17ac271511b8d2e16c288cc2830cf2444a88bc13b023544560fb858ea22715c4348882e86830a2c1a051118cf21b82887c72b1075126e22f849aa21b0a1c199510b82820482884c78b0ca1441e2058538a20b17943744dad9b5a124476a510385160b32880c69f0e0d) (ReplayFast.packedGroup 6 0x2fc96a529d84324a729bfc12f01ed4df605c919c88930f9c22441e78446079a9bdc3551e8146861ff91a0a047140c811535d82824d729a6c23926994de62088092a60308cc9805171843245c295bc1af256d47ae0a291eaa3930c6c8e448338c1e20ca8b1c6a522c520a63448828903f049c40f48198d12206240ac39f1029111e020844691770fdc45d511586ea44529bbc3fd24e5479e34e91e6a1f71a1487d50d987ee43627bcc3f71ef14dd631280b304d54dce075809102e54dc61b49234a1db43b492f5341851e4d029b4cfa72032058c1a24f91a1be497a2c6c58d0c022d1a2c6d36915aa0d5c2ee893f127a180c9b88b4314aa16347ef8351169209b47828a991f2227fa9b4c93f127a4dc452a834b050a180c5a193690b1b1c242c652e984f2093a2c6c6150d2a173c34092e90b1a1b2c848827f06394dc61ac86031e822d0a9b4d36916913fbe34a8feea6df073c0e68080a6db3cec19845d18ba20ef29b5c40f0a1613da9b4c35f1e361a34344936795324d968308b44a6c71e9419b4f1b8bba178c78d53618d4a16c29afc61b23ce12cc2d85029847640a29aec4ad023d4d6e2c783bea6b31a8c2d75357808604b439341e9843e16040ed81e8a6ab1a5c2d451df80c2016404d91df07614d4e1e3800b014142be0d790aea6a3135425d534f8c4a11129a6c58b03f145de06c813322ed4d2e115934982721c9a002c0370f6a1c9c00283aea68f40f497b534580420efa9a1c69909854d06146802e9ebf185c7af4fef8e123fba877c6d921dd4cfe31183770e013d8e87f8f63267b05940b18fa29f3b3e74317533b8cb2198436653398ae2181c40d53378b8e0c1a99ad33313e614cc58853338a42146428e89eea663213478c910ca65f210c4048586a44317fc910532d819a42ba995c46b0a4a13ca994c65b06054c9e337923c9da7180490e4d2f9a5e3b7c2158ed2983f035c60f51c1824e4702992cf6f257e19c2991c4b302394c8609f82eb02354c7e81e9290a5bf1cfc95940ed87ae4b7c1ed40eb81da03aa97bc08525ed42fe85f8758802300440f4531d83b6080298dc03707d63fca8bdc42922f54c661fc8080a62f022496c5315810e00c4064812900860252989c6b30d7e0382988c76703954c3e3e38062a61b3fcc3b581caa6171adc3559208a613151c0e550a587f2052c25290a4a60f47348cc5305810e4c0e062904725e547a68f483caa357133c8d587e4a603168c10a5275a4ea072a97fc3ff077d4bf679f81f88b131a0c2c452fb810a027a97cc14b019a068c0eb52f78172025a97ac3fd09bd4bce0628096a5e3031494852ef8d3e14bc967504d8252413408451ad829603340eb4c1f824e46b460f514983264522976c19903ad4bae04280b901414ba62e78636a5cf482408e50818e124202969c3f907ad0bb60d392d285cb0bb41728670a5cb08e47aa52e1a07a1de497052e38d421c0a44fc8a1113e0202382c6210e094b861d7800b012d473602391cc858b0b1415a8670a5b706ac96d51bba07a46ea163c103056e0b1c33852df8c3a16aa96ec12f23614b6e25492d2a3670ffc8d952d988560282394c0330e514b5e019813307e21ca296ac085012d4b4e0a09148a5a31de43df52cf8c421c1a966c40b0c4a1102822c52f20893c163468361061a3c14375443d886a10f42fe425d84ba17f2965c1ab22914b2624881088e6f026439b9170a58f036415280f48b1316247bb52c5828212a408e52c3805a00a41df807d02054b0603c8077077e00b40fc52bf895e03a408e52bd886e023a7b9c0e51ee54aee21d83d680eb01e403a52b98432076c0f552b7887642ba8d3c127234d3dd60e58f7501ed4ad61fb843b21b14ace044809ea56312445eb52af811a3e8a956cbe90a922f9a955c31b18611fbe23087eea5534aa44f5835d13b14aa61af8361138d4a9e4da835f13894a9678186eca547031404d52a1854604c407a529f824e307e06b810698271ccc0e38726980f301c60f8c12a53b0a9c8b8529b826e04bc5e2529985de085294bc74b01ed4a5601d8250a5270304948c087012d4a3e2bb857d23214a3606580bd17594a2e0d1826a980f089410f8c06a51303040648b98a3771d1c8dd5287858630c2942cc5b0a92318262fcc590a92317a941c75702111f8e08487e309994a0605c8ff2a4ff0304043809724fb1cc40e54c318aee15f4618527b9e761e1a93bc12902112f4e023804317a549ce2bb857b077d49b64268f19066530c611b81f89807300c618838d1851453e2bb857900fa01ec2ed51158c4214d477c4bb18d0a44524a2c32505a6453c08544478086111c67c45a79e7e3dda2d2c1410956047a223c4470d06011468685a505de345c22380471a4a3e0467889451a623c1c34086bb1a3e3ddc2d38d3c928b3e0467880451a1a16941778d17088e2ec423e89451a3d2ec60228d0d11560a9468286811eed251622380471e0e349245dc39b077d16960238d250b4a12cc69d45a5888e011468680471a4a3d5c69e88bb1a62251403e807f023e00a406e85a50429251645d8d31008e34940228d0d1eae34f44a29277023d251622380471a4a00ac01480dd07b6169667880471a4a011468685a50ca61a0c783868124da347c682847d0b02251245dc0471a4a01146868f571a7a111c0a0811f01ba1a0c78386bf0d02))) (q (q (ReplayFast.packedGroup 6 0x3cec1938379282a3f9c75f94538cee140c533944b28a34634a27c38f2893079494ac26d04993f9e0a89294812302449fa8fe70e1627aa048cfe70e162bbc33b86010a061b747f3870b01220d6c4f581d110763f74a24815120f23c8c56754498a0651227f3cfe70121510e34d868306361b3a9d8c58107613f9e1ad94431fce059c284855b0a2a1444a2383471fae0a5c14c93b10bee106c20c8ffd009a00baa23c0390315510e3859442a88b140c895544386b6406c1ad86010cee286c28184610dba20ec7ee84e502a20d0a9dac3f32619141e28193b481231c2c28380910aa61804a2286770a061b7441d8fdd1e12100c21145078122154c28383571057059c207882a8a0f02442ad85530cee180438585070dba211c38f8357288e48d4a2154478cee180436e883b1fba461478445078a06262c4c3842306ae4da412893d1084e07b40f792c281231c2c0488507288b508c577450789ea141c3858091288d141e27a80910cee180428386dd108e1c7c38594439562510ca22544b95620c3453353a982e24ea2048c70b012219dc30085070dba20ec7ee91871f862b3aa24d3e7230e2b3a890c3f308ad02469fe8090950b0dac7eb48c785163f3a048c6770c02141c36e88470e3e1c2ca2488c7121e24445428091071e0c347d28a4481232444487834906a2024452248c7a89219dc30085070dba211c38f9121071e0e4c09a91210cee180436e883b1fba1c2c2a08357118e0c3428691871526333493f93e6a2431c2c1a888c78cee180436e883b1fba3f7c46381512895231e1a1912521fe096c46288c720324482a25c4612895512633b86010a0e1b7442087890e1609b4a248fdf150a4fe41ac824d148a07948c6544d83ca0932a25c4e9230b100c8c2544986924fe2389c0bf08ae1c4c3e745078e1619dc28185072846511e57793fd85220d948a14507a88e13d49fe8506a88f18045778ab128861b7c423871f28893dc653383551ee2286aa22c98713160d5c7ef809104da299c186838ea887261c4c5834906a2024453354419fba180428193e7080a0cb499c543f8d263d22a1ec30d055950ee026804f0b614f9e23093e689eb0d5c27a543982ce44923e8c7d108ad4e161ab9384a86f0d549c254358c461c1a287c50902ce143a27ac50902ce13d2a19c0a12087410c0e554318eca072aa17c1c5072950b68b08106a857036407a4a4195ee2ec4520527581b204bc93a5429806600dc24454278fa61ed41d8542583a25032a11c40f2309159e26a851b0acd4fa6305862c9f4b0d64048d3e90d06143494a824f04a2024413a827703da02042118427077217ec2fc8fa51f4e4d0433886ad24454fbe2b893ee8e331dfc38c542185264e6a14dc02b005a0a6aa0fc4151e7944be341912ea83b0dc48a5541b8846109c126840d236550661b88f948d0b1a142e85417814e034aa0ac35d2219504e0098756a8230dc4a06540f88d619c240dc60f1035503628d81190379502e14a802ea76f189420a8511276d16be35285aea81313a42f78334a80f17bc19b5405877e109aa01c21306015006352821306094ffe064904ca7fb05844f553fb8752107a9fcc26d049d4fde1b88f22a7eb14540b08506a7e714549b553f186f23ff29f7c68f105d4fb628691d2a7270a349c953eb8c361a742d551f78e4e47da94ac3590a1a094494a818f03ee07b407f9185084e10347d3806b077d4fa61ac81d302024f429f3c40509d14f960fb824ca7c74dcc2fe53e18c460dcc77c53df8a26141a9eec40b08454f6e0158172a24f1a1489353d983da09429ebc2c304914f560729320a7a70a448a153d18a1a06429e7c36d1fad13d627a866f068907c634281f0a79b102c79e53cb8d2e187c2d853c987fa0efa9e3c5c7278b1a5c2d541f19e7e07c42c7523586ca48d27b8c36b1ee14f0e03187d708ad4f0634085c70b1d4efe0a38102a77b013c1e9802ea77717dc27d53b9842648128a5c6a522954ede9c884f28123024421153b588c213a29d9c04b009207021d2c3a508e94ec6337833d09f13ff61328ffd04d54ebe026902aa75b109c211803d1f4d3ea60b885151f520d1a791c51f016606fa0f8c1f11e454eae0af9150a7530a441b383469e7b189479e53a786c2497a7d6cfa108ce3eb2914c6532451047609f811ca74b4e941af835d153d4e9656e836114ed4e8e0548442a743037408e539f8a32429a31bc1d10319092e30c82790c6e092c2d981e527314e763468f031e761bac2f49004a73708340f1501f860e3bf41fd901f086613e29ccc6030cea16127d5c66f051e3eac27d539789ea13dc239841b005d11c6238841909e54e562078424a72707b40f153918cd617f29c7c15f22494e3638586950e01401e30f8307042616cc803538b869a1b7c41d8f3b06be1a3480285e921bd4db641d85e926d94e2677e8307270f0fec1eb53858a1243e2800c46b200146461289191049d437e86f86eaa707004c3b18158a41f175c90748398af220e29b9c5fb26e543b630090ec9f2318047c851ab826646aa39bc2190e6d0b1e0a282c69eeb04bc7ba520b8af2482a851c04f21453d061ac8f40a6970fd49a5504d81b64132970c0c125c1481e05f9206a3db04a48f646458bca191292fc60924bd4d7e34f935ea58f04c49635317817e4c5a96cc0bf25b14b2609692c8a703) (ReplayFast.packedGroup 6 0x18ae305844f0c5553b6303862aa9d702248cb54e99fba518a8cfc127233d539e0b081baa33f035c8cf51d58a42475286ac34d21aa1b82a6bc6a329ad19463c78650a9cb0d2c155528b834a4a2a816c619205902a605480d2a9c7113c31754138dae15e430f8f5883ff07fca0947e3825a1f8a915cbb12456489aa70c1dd2699537e2fb8424a9bb3ce495954db87ea1c9aa6cc61904f209928f1c1db23c607aaa6bc3d50985524e143836329255356351861f0b55534e1618190a9a3184c2d654cf8a125282a66c15d015a06faa65c15b022a06f2a64c15d0319531e2088422a98b04ec08f54c388d64972a60cf1b21bd179623085e4a97f187c91b45c58c261a8c2e285a887a300741e8482d8662402437245e58a0620b42ef85e5244a1b727c8c6091f2152f630086dc87a3019c08143a787a20e9aa5dc04b009206e28aed15d10814476420883b105e3f7488e54b9827e047aa5bc60921d949960b086a307aa48fc7b984c2a30305c42939264905b20b4417884d10824602799cf331f4152d63048fa0a9670a1415754b18fe6138aa57c09d04d53fee30c86d71ff552b638087030c4214e292ec50b24b946068c086dca9570eec1d352399e063cec91c54a9841a3ff2810c7f10e364084283532b881e4caa9cac50b2729443e142910f243951167c39444a94f033405a54a58d4e11ac08c85270979502e149940aa9470de4a50c16101c5527e05d81ca9e2f0d7c78b549da65617dca3d44fb8d3e19c227bc4150a5613da071c52701c50ae615c867089e713cc0bf84faa93714949f0549988d6149427d52cf8a524b3a923c69f248d4e8609d93a0a92f05dc0e04f2786e23c9aa4ac34d06a228faa49cf1b27155246304860121bd4896912883aa91f0dc47b4548d8dae18647ac548ba916278a328c79f291919163228651105e404ca46c84f247119162f68644a9170d7c51154899d4a3a4c23e8d62a90f0ffc93954858c3217f2a41c3fb09754e4625e84bb08da0f6240dc571080a206a333c6672721520636a86230bf93be62968ef8a8ff1b543118f58a8fb14cc381547b8a4a3faa831c6a106ea418a91ec36f247951e60f28250a8ef0d5c974547588be29caa39c35925d151c6296946f82c24daa7fdc40f0a163fea99ad33513e614bc50553358a6a4cd219fc28b06aa0cfaa36c40b08413d8e1ac828b1ec609440f693689df30dd477c546b83721be40dd542d81ae049ca1650b1a1620422a34c37728cf14d49674f9586ea3e52a32c14b03ad0cfe1b6833ea8c713fc7e15461889e4df2a2fc28902020c64166545b8c3616a2a2cd1851441515e3cf9004a203188c1bb9100a89700f401d859086830dbc1a0540d838a06229e6c36f20354e6e57091858d3e14cc7f3c62306ee1c1a048c70d01213eae0f7939a8be315c430784050be13d1e08b846f01dd3d161b88a1a9e470dc49dc4f0b8b8a0c1a73bc78b108d159e3a487d28683057c1a040918e1602442b393f5145929ce1a6835d050e1a4c7a28f470dbd0cae19585f90ce128de14386771ced19361b38fa88acf0244385867716ea140c2b38a7306a21932450c30d231a0d74a27456781221c2c5ba85030cee159c580834d0c9b1b8441d8fdd145a41e47d28b2e8acf159c1aa92348acf02443858b750a0619dc55f856716020d34370883b1e763f9ca0a45678e1602441458f8914590cd61b8900686570a347d5409191424fd48c28091066a0d6c51b88a103a219dc300834d0dbe20ec7ee8843100e2104385864d0bd20cb41958507200e14345b9856728ad1936048833506b628dc45081d10cee18041a686df10763cec7ee88430e164ce4785864d02a23c8c7848b73163e4cdc3058b6f0ade17c2326c3370c9e0a143264f0ba3923c2475fc21316e50cd68c28a371142074433b860101220d3436f883b1fba210442188070e160cd42f48ebf1e1605441978371281a401c7848b5b28822dca785c677069a1b7c41d8f3b1fba435c8a9864f0c9b19345334ebf8cee180436f883b1fba516c75f464d8a0613a219ac34d0c021b7c41d8f3b0c9a07444218331066a4ce42f8828502a2182c78593f7149d3c2e0e883711e4647241098b2c8c6f14341ac8636946f228433b860101220d3436f883b0e1628dc1ae8ab11e1610145498fa58a3e4f32785c35d1e162ac251bd18501220d3433b86010dbe20ec79d88a103a23f7442087890e1651647d28a3702a20cbca308a672896517aa30c67701220d343008f530dbd517e28682ad28bb03c40c54fa58e1651744c589871f49517604886770c020d3436f883b1fba516e28184611fce13a2a2cc34d200a3c245585457a8822d6aa2ac3592175514e9a08670a88319dca1f48a1a8462282a1fc45f27dd407e9c4901f08e119362f6864d066128dea0a9153146d39de22f943e91431c2c73b8091114219dc300834d0dbe20ec50d835b1086201c8c389fb0c1651048038a2a91431c2c50d86770c0202441a686df10763f7479d870b1142271414283310bde3c22760c7110e5d22864508e769d7f262c75f48a18e16228475fd0691f4939de38580910cee18041a686df10763cec4ec90050bde50541ae832706f2211c38f8fdd10821e247f394531d7e154c7848eb7289639dc1c786c30c523b0275fc50d0e1602441a686770c021b7c4208789108e1c7c41d89d906ba)) (q (ReplayFast.packedGroup 6 0x1ac03384de8c6b185c02780490b1f102c2224407880e23b4483806700d6137c2988872880f101c33b88f2880f241c20389010a0a23ca203c4c5120e240431a857f00ce013c026806b0b1e20ec4228f030e3a15342a580c9089e24342e794d109be23cc48284071ffe23f429289108b1f1a0436e86e10c0224342e788a30b1d18d64818eeb009a420c48292150e1219d448389010c6a16cc401880d106623dc29288fd294a23ca401c6030cea200c38d858321d60ea427e8501083e103c47e52158c06241c48089111ffe213438d921511e53bae48189071202013c026890d1dd624449cb93cb12094e5e3018fff0b6a53c44284eeb920e2404486844f1206180c034806b2aae24142ed85b50c563bac41186f90d8a1c6c75c95391d05241e48388fd0a2a21ca483d397120d555e30d869d28754e5e28188f2920f241c9cb88ec920f21cc290851b0a2a244447b890711f94e5e28f887282d711c40b59396aaab17249aa4e779cee0aba972c03b25c913de28484f6aaa7012c02784c2aaa324ac494802e814342d405053bb8d4e0a4c338523d82e248f4331866f277550ce0429432aa930e2c1c28e8ea22f037488b5319809e4c62a57c167068549962359264a93307eca575053880a400c829859ca8a704fc965541d8c3e084c8a581a704d550460a89410a6c30d44aa4444b8c42112a8e1c40b23851676347859ca1cb1a0c36b85f90836514a195c6830dae11ac292869f06565262322c45f0d161912108c21126c13ed623090e4815f105c057844a90370464a0e432f88ce4fbc197881a8e4315bc3018fb521090cde3908336a71719d49c5525f86c6497aaa7c6010dbd55363fb88530ff2404ca9943a18b6216ac1d09386852f0a5c1a3554b877610922cec60f0b3955261868e72a2d3180c8b4540f8dae503a323c64f0c8e19041a694c186be4db678d94c126da1b7a41cc40b1071551e4e79463139118d630a8634a7774eec38355458c9e13aa709ce170df2384aaa1c3a908415506301917f2a7d52963019518a65b06549964f8b8a32024437f4831a94a3e2c1fc8830aa7f140c875553d869a0d7c86f553b86924ba2a9cc37b210954de30b84409e573f74795553582a24492400c361100154ce1af900caa633e4c377552f9012092aa96c6032429121e2638486aa570d847e08904a2c7535c1ea90e722c6045c7e451418a063c243fb9140a01b1bbc37685e9201954a62968fe6aa4f41e428190b8aa4b22eca36552188be5482a91c16121e1458606b812722c154862638482aa3f1a2c870551d8c121bbaa8cc4610a064932a8bc44f242a20f479a5515850e444aa7dd445242953b62da94eca84f118427f924ca83f1a34a494ef99df214b40b093baa807180490a50918cb6194ca0150218a06408222cd3ed1ec5101e230884110761f6c7ee84831f723c241f58459080e509a83bd0770e89418e28694fa95ff0d7c1a686eb1f264622483c405120d29062908a4095c718545714af78a163c824f3c6210881241648289e695e30fe41ed4aeb8d321b3a571c5cf0c692b668aa91c0959710ac6d449078c223eb2482c90515c6241c5788af715fe1a2c8318ad908be19dc87084c715d62b2c3ec848321170ea49ca5063920e2bc42828ad895972bdc57f890515c61a2c7ee8f031e621ba456585e72006507c5754afd889e18042a5883d0db92bde34a951515fa1c248318fef2116180c57b85cf17624242a8ac60121164b8e1bb86952869422e4838af1120a2b8c29a852d15962bac28084672a424932483c9072a3a241c8ea8afe94830dd49714907920a2b8c3458ad927ea43845754905920a2bdc5208af10d321354483870d2021241656c8a4115e2547c301918515fe24147d99522948324148c28aff2116290441d8fdd1e063cdc575925d88d6149c92e4a4194822b62845d5190a025452520c50523124854875860115ee2bf42e7835114812a0628090ea920b2b2c482952515d5241656c89052116545c540836121d954960b08f1e920b241456550ed8dde408c4264907a1da2bf2482c907120a0f3608c86a70a621894059837103825494a9382092a5248ec25e83cd0cde09a440b8302aa53052c04083f90885549e1b89374aa4b02cc31280d104d143b630090ed2a3e2b62876c4d521da548633b8ad8a1db461457f8afd2a422a04845836121d9548ea678aeaaa4352945758fb31f4a2b2aa8fc50320022baaa8ec09115b1546e2079498aa3313f428080e315d5422e8458afd0c12545e8c28afeaa2b0584575508ba30a2bfc3088acb016614c48455037888240dc22255138d2a1c1a006c7550efa0032a88c12102361a64904503f839640fc94f550f87fa00f402480cf2051543635f84a30ce1542e1ab8a849cf70e1473d4a8582be2a1280ccfcf0cda4064a4255098c16463aa83c4671f71541606b87289e270d34789550384f24f92a80c46714e53c4e78c871b1e2640128f1c21923c5521636c9484a66b0fbc9d85333a6664cd27acc6d71eb1481e1f29206a8fb1a7ca3e541f8a56507aa7fc045240125160968944a9fb04bc3944feb8a323faa2efc4610a06447437285df0bc220bc3f98f08a8b71a74a2d54fb8846109c8e9840d25fe18d2a7cc5190d3e53caa7bc51324b953d62ef921ca9e71bfc7ad870282df02cc0b754f1900e18aaa77c7ff0a95) (ReplayFast.packedGroup 6 0x2f0c5da845b085618a45d18bc7177a2f4e06790ae970f199401c813706162e2403187d70fda1fec5c34b97a2f2564c5d78665007204dc019872717231da45e94b87807204dc27e8b99172e116c2158629170e2e4412a84d1171e0f142db88f70b812f4e0e580389727199401c81370616556401e927300d64a245c4872300c640f43eb8457189a2e649488be7012e4bdc7a68bad092248cc5ea4b89806600d40188b9317111996332959117a52f6eaac8577117600e462d80c9250a04dc8bc8c53008e2e7c018930c979b03643944bb7978605f45f34bafab1a5562526c0392ab203049568a4d010e00c49834ba7847e3fda5cec5790afa4a1c6038c0d042a12441778bce97272e349438b92971708ac1128c2f250e303a336c3f108ae40c42664665808e011460b45f3a0864aca0cbcbeb18b62f5c9ff8c612562314a01cd2af007217cc2b09559032e060c939807d019a012401e857d0af619940eb80ad005d065e01c85f3032e5564957856124e601e403e94d103ae067c5d7409581b61f8a01cc1972ab215dc2bd8ba725fe30043368bef044a00d42bc857d17fa0fcc5db937717fe02545f98b9d019600e43b99357179a2e2c118929897172fc48b8829d1f0100e601c8bdb0e6656045c5409597fa02540628b8a812b19b412a8bb700722e2c5f8804517b630045fe83f317de089401a8087012a2f6c0438bf126ee2ffc0968bcd1f020a7439b4bb798022ff41f98bb7171603145fd8bf9026204cc5fa950f17fd2fe63368bef04aa2fc40228c01044a00d401e8723207a2fe49488bda97f309545f880490afa15ec0469233005e2f3406a94ff05ba09645fc4bfb8cda09325cec65f0cae1314367466dab2a30045fe8c31250e0a7415f8bb726ee2ffc099803307e62e2c12780c5237655cc12a8bf08be755649bb85f28ccb0124335866d03ae2fec0cd80ee8be75564a439092832f55642bb85790af6065c2148f79173a4bfc9bb8c510be6156c84945f3aab249cc2bc84291ef231442bd857725fe01f403c806b26ee0274aac85f3007a197c32b86cf0cbe19ac33686650cae3d445fd819f214130962ac946497f72c240eb4b9d8af210a47bc8bfb08562ff20cbd5590aee065c5ce88bb17f52c260ad8fa2949b15dc45d8c4c832f55648ce8bfd032e17ce0c192ae832f521c62d83e9078217cc04e8bc3032e29340a48b0901a209ac01e8f5d20560ff416982ef18aa2f548e38753207a565a584c09d0be609a2526cc490bf20f042f9809d088a30bc5268381184929366178bc3007a197c33685790cae0b3460782cf054a2934452932f045e1b3c1fe903a832f2f0c2fc85f3013a111433685790cae4a34129955f032e30bc1668c0f059e0a9452641978af224940688bc3007a205c1fe8c55161211ec62b850d032e3d42946c03318b6010404e8c25251a08a49bb8c5502661c9c3999597a5ee2e62acad3772b27197c32b86ceaa0b049ca82534987ce4d22ac8c2ef02d946765ce80bf233a2e2a5cecb9d2ab1563e22f8488973b027495781850a1a49cc03e94d1049e40540cf937d173931be37c853c98bb180c33a9070985331bc6148c5cab1b15dc45d4c599e72207a628cc59085631428a4c13d2291562e084875b0fda134293ec0bb24fa4bdaac4c0db021100e60248038ab0f02ec959558588520f1aac1c229239956060619290aaff40f4949557181b255c2abec2d3253d55ee246881eaaf302e497d55778336075aabac0c9039555ce022821f0e454a3e0cf8120859b19b432b8247059a4a3a3c8c1db054a08043968791062d55c609780f4aadf087416d82009f4705747d1556d81222a7a7fcc65f0aee15e432b8ff90d9540ae2bc857d045e08520b4c169009a17cc1b5902b02d155ae9bb9558aad30c3483941698cda05a201cc0390afa15ec04680df005d559e1198214aacb143438755638a36445aab0c07d00fe0c92aafd32f189945e68bc83f507e631528bcd17918c14cbe62d8597183123de3018675265e43aa0a2c14511ed05b62bc857d24e105a67e7816902da3e8a99ec66d2679243e1ae890eaabb40f4896555b86a20d3452255598bf21082a9cc2bf049d0676068819c883f13f420f5073a0e6421299ed33d068953c62fc8424a9cb0a14a7254d180e601ac32f866b0cda199432b818302f242829e5d2950c5906760ce81d6832f197c335866d0cca195c0ce819721414e5e0488b4c985318a4614479fa7de1e7a9a1c09116a54abe2fc84229ff31b342008ff8a467039495752158802176a832c0910e1d09ee13d90648e0714643814fb38c023eca797ce171dda15247724eeb8d7e3822771c5470a8a3b8276ad15d0dc934ce1a686e291ef0b0419248f3a8163cba2e2c6950e1648ca203c5c512021354024804f080e110c47688f71dd623f4479890292233b8c699842b1da923ce2e289010e1623cca8f89109dd7171448093f510e5241e1e28ed692073ba476d842b1a75200e027804b12051716203804f0096171447e8803120711ac9a148038a82200a406c69f08d6554a225c41508951716203804f0092171422188ec8b8b1404203804f098a1014483854b089e24347f789110c223eb47d988f70c06240c2e2880c920f1014027804b0ffe1ff43f88f031f72400c79b845d11ee244434f84c291473ffc482480d920a1a2487088f29007)))) (q (q (q (ReplayFast.packedGroup 6 0x33491a80b51e4205ca245c12d021102c60588092890b122c320848489d31e8c80987f7108e13a446ac5e10dc5233e386863c919300540409029047a1b2a462c5cf237122e600a804b20ad028e05f842b01450f6e25585a500560f6a454c6770a0642e4283489f806e0fac86548998cf252f2449c6950e164072446d041039521a61528d5a8c271a2c92a43538c265552038c6772a4d00f67f8803b9f2652f200ac03b176a005200cc68d069a524a00ac88d09fa0d4c038867b002a180c875883b1e0641bc00c8869274e00f47ff88e0807b0d4c33d803d28262354a52946d119121a600a88e50d1a0d8488f401990763c0c42188070c06005400c8fff1126269c7ed941310d1224e00a8fff0c1254741ad835f200e224c9d58904911b00f4213486986a619ec4c094a510d121d6304862c80e301c45d288b880e32e9403880150c12472c30088431076201c78193a711ba3ffc37788751331006600a88431076201c7818fff111a00643048898803300649c49061002a25ac34586ed06b60d7c41a890a911b00544b3906f296a269a1a9c353111a41a44548679002a41bc4a886090c021b7c92a884310761a244038f031296226643a86ee911b41a44548349069e48d4478488783f6420a440c0432a090d4e1a9803b007a44cc4a14353919e22041a9888711e10d4e1a988a906a24212443c01520de25442ff938a9103005441d8f031002233a43dc6090c02495243ac35b200d21be02190b2906b45441488fdb04261a949ba883490d341bc4944071a0de2672037c467246101b61a48a84802f1804371401580e2227c43d889f002a005c036907f10dd01b634a806d225221ba036c6f9295e21ba00bc06f00da227c31180150b8a075c19380170e1221a444088870a4a21d2443c5052a260d6ca6188fa91030c9c037806d03ae4f84a4d88758a5241d41a49189108a1c744408f3510ea113c44c48698c4617144464017864e01bc036889f0c4600542e281d70d2a209c855947b0e0241d41ad8349002e236447f8962802f21a44408505146d005600b8015113e231483f817300de01b4474854103ae511c27e90ab20ea0d2441386770dc220ec7ee8f3b110e118427185ef11d621ba474c8c5113e23a448a906f1301245644686950c461c041ad907f104e4e7c437850311f70d344348a37110123a6462907f104e23a44b988d511f64e7c4af88ff88be19dc53948e9918a227c83f88270d2a118433b85030c0252f4a8c883b1fba3cec27185ef11d20d34475d00510d123a647f901d11d5231644f870b111a227c3848899113e221c27f8461007a23a244fc695230a0ddca348fe70a4254a4840889f118a25cc48f8991121f19dc3009518918b00f4462891b1252118427f88e9a80620ec7ee84e308061082462c03b007a23144c08677294a44cc4ce48c58cee1804a8c951712bd227e4988915127a24dc4a884670c0248c41a4834d150a23c2039c6012a2d01c64ab8bb7118a01bc036803b007a01c4039889f2266268244fd06f135e472c41d8fdd1086201c01d889f11d24a544c3489f86a200ec186889f252a41ca44fc06f00da01c4039890f2a16227a4c3c9af0c0200f44d5862d0bce4e547848986935716cc18389aa976f00ec5dac35904a12ebe33b950096ff0f147c6435386a62dfa5d6c08501722ea68cd92fa935726bc2da89aa974b1a04a254ba38d4e1a0c144940e973f18047e34b9b86be2e6a5cec35f1f812e6e281834d0dd63e4c89a4b998172316497d4b97809a012c337866106112e4602680490bee09aa3e8d2f708561f42008c58100224cd25c7c38d1b292e3601880412501079e0f3874d8e9a4b1a5c5c0bf26352e267ff8f932a59293601c83a92ab1016e8f4881e80b3016c02c87b30b810f1e1cc83c68cd742fc083466581824b7432fd1552521065e1f28ff282db0fa47f94039aab24ddcaac94872b26197c01c8c610cca087c60d92ab02d900e632f866b043e065cac98039171230642a48a4c9713065c32f866b044a564c1148b8b00b256445c44b8b981254e46184b8982da0b4c12a92ab17722e345e78ba925f62e1e79c929e949b017402c8bbb171e301c618829d149919ae0cb865f00ba0164ac98039250a2f243358c31053a2e7c526d1bb262119ae02e80590072301c0b682d305de40fc5eb41978cbe564caac92af007215dc94388bb180e05f40b682ef0cca19ac94281968cd74a1c603816d05de016410b822517162e745e78bdd0a924132332cc61044a304232fd593255e197c943818704a1197e32f8baf189e199401c8c550192318494d8bc5006647345c84665aab215dc45d959306162e2432f8b9b0072315406491790cca19ac5f48c13252119ae95791790cbe2e6cac9830b1712199401c8c55019205f494d90668cbf00e45c381c900722e1cac99179175e19945ed8137172e00cc3918063207a1d1c3e39559255e2ebc01c8549189a317c2a08137007a197c3358b99149a025c97b84ed000e002c5d6937f009248cc0d784c7097e561429c4b9780722e1c2a49593255e45e45d78665026e0c2c5db8b8917322e4e98f8722970f00e494492af22f2564c5ed8baf1726199401c813706162e5c5c48b870e46018c81e87d725222e8c5e0817d17c92e8e5d19287176e05f422d842b17ba2e943148be104aa16dc5ef4ba38852) (ReplayFast.packedGroup 6 0x161c40587dd1292253a242c48506a219247a088c0890b1a04286848510b61e2c2e885cf10b91e2e018894f0cee140c45e87df1e821e2c4608ccd11ee0d5c484485d8e1a42dc46788170da1216e034806710c21c342e790110da21a6c5d88324890b131424286498b9e3022242c0370066253c28184850fb2461c7ee9079124d0ac6158885e8b371a5436642b190ba181c01a803310b619e41a891cb11be210c420883b1282203c3c48f030d020ac415788f7231a0c2c140864911de233445785b30b3607ec1b2918a915f1a6c47d86cb09aa1c2c4978fa112a9216e42e88a710b60d347a088df1281217633b8503117a436ca5e485b90b6229c22c88ee8f3b08dc192450f869a0d7c3ce86ea88e3217c469850f126a216c284847112aa1a24306885d0e1a253c30088af0cf2229c76488ef1a660d7c91248af8c021834344885b173e54f41ad88ef18aa21e242ec509006233a2238c85f0e16224c289949d122611c449783df120d143e46988f90a1e0d34a118f628a1f19dc01b80330a1e44d442087db2852563c22e88f50c8e02444b7895d273e2612287c677006e00cc287958f0fb625da287c677226a21043ed942908ba143c42e895d11661a641aa8c068a1f143ca1c88ae91f319dc1a88977006a00cc4be48f591f2400447a4977908244d2469cf8b09fa217c8eb893511be25dc47c89ab0c1a3d841ab8fdf04da3c1491a88d293572614048907e92ef19dc46f89771e8222cc7d3835f130a02444d588849f4f23dc93d88f7050a1e2419888411f47178c90e4f8d8a2642aa7c5c4fd069a0d4487b8f6390ba22cc22c88f892df4004a7b896e9ec325dc459937b11f13d7634a933e9eab1c2c8ea49a581c24efa4cbc58b1ba1263618586d09293140c45e48f7806a00cc1a794b2917b1184a14485f806a00dc019885f131a252433b850511ee265c7a088bd06a24624420897d8fb61e24a14864f055d217e01a803310be24141a689a5117a19e41428e7712f9269642f8905069a237c7a0899691bf180c84290590b0d217e46f88bd10be116246fc0350cf20d444be88410f1246349fe88de92fb0d4433c803700721b84aa789a5291a25f22c3c035006e19d42c3497d92fa140c4a44b0981b6055a153d29d054e1dd43a58004802b00545844169802a05a2195c01506553d4600a90e49e9b00549b74f47802a4c62479c01511e505ae00a816a9e6b005487c4f25802a458a1e6c01507993b2600a943688b3005422c4e7b802a40626cac0152815318600a918098bf00549c24c5b802a3d8a326c0150c99315e00a93bc83e300540f84c55802a3ea2629c01526d1314600a9340989f00548144c4d802a3fd2624c015213d30c600a909a863b005418e44dd802a1372617c0152075205e00a8816983700547e44c19802a3e9a60bc0151eb9304e00a8f60982300547aa402f802a00ba040c0150101303e7a78266981b05dc9744c098e1a40b2603c015267a2f3a425c675109513ee36a84fa9803057c1b78fd68dbb178c2f495310db92ffea98954e97fb04ac0834bfb8d3254320cbc047032d0046112801097f3011c9a44bf58cea55025f9c67b29492fc63738f8a97df19dca8c4beb8cee509a49ec047127924569bb8914815f14c40574b8b80822e2a5f4c60327152f9e33c94e4874317dc1d04be58afa4eea5f0c52324c920c6293883092a319dc8104005824e001220bc62312a10f1e1f183c68163105c05843db87f20f6a41ac36510692f7e10c931c8e071a7c3814bdd86de48f21d3c46d074d112e294844a97b70a547a34bd78d06517a5eac68322052f3e34190ee97931a0c9114bc78d0648ba165c68305952036292880c978b195432b86590ca60b1a2f2c6770bc92f0e1b0939c913f17e49b940f58a0a438a005c015080208f481d400581ae03d2001c0050e66025c001800b113d2f061cf92fe977b168c8514bbba57e46ba0cbc0c9032d2ee63e09282976f37cc1c18e72976b1c6c78c82851e4a48725d2c373135f188c13449ab83a214842b549a78d1653024a8c29306ea08344a8826a86030c2418080e9023926862f785ed08c23ed4a58499d809e01244c849998a02141449d49638092013c4b1899188164d3a4c3d05f136126063298659097d258e87b896292e7124469749638a7a258c448496b9b4210ac6d2496780ce01940eb4963911221dc4b184ff10fd258e02780491221257ea018f9329690bd617a867083cf076c0f342cf8d060b3a4abc4a922151ab635c86ad241112d609f92bf236e046c09084b5241125469f086a103660c224a5c0151ef63f8a4a1c0cf016a102c12e493d87d20b4249bc031172517ce05d85f28f831d043e0935292630e641f183b28e4b00c40628724925308dc161925b23d5247e1cc847f075d246e0a381030d0647ac1fe86c70d664d6c1cf82c6922b051c1fe84df0d7e1acc3639313058e47ac236935a9217052c2ac84df0d664c4c24f82c691f71a6c36744b98d4e12e425f81190a7923c600a86610d924cec11f90e8822b02cc312836b04d502be00a86250d460f542d8816f015e083c7e4909f022a130a475c6ad0d7203aa474c3eb07e63b22472c033006231ea470c8e11bf60e046f448e1871a39ea46ec13f219a544246cc1a927a90b4601a9158851f1a0c14782d08f4705e40bb813d01ca064c08d9149011a)) (q (ReplayFast.packedGroup 6 0x10ca15cc2b90af9375681b88bd1ba9114e226845313e5375636a85fd083a062a6e7c22f0429366e8a291bf1eee0c126a0c235237e3ddc8c54ca19a8232826c9c14120ad0a4e149894a9b1307843384a319462113c5194d8591b6113c4654d5d9c523a742c08e909aa30fbc1f48ec691d30e044744d4ba48a396c1c683851ce935266ae8d509a7f18049208d0683cf079c6a54bcd825e2f32683c6792a9d337602380450082341a641c033006e00c4641457da5fa46fc2be4ca582b607bc0174c7598ea3292650cca11a7e04ac6a44cd59b120e141c68e78995b14cc2928172991b353466a41e9991a32b40f48cdc98eb031c63a4ca598ea032c0618ca4804f009c9ed48e99bf218a46fa457b87ca23a216bc2d71cea366c16d8e3e85af15ec6c982d71b0915ee16c82dd1c6d0a6e2bd829a9aff35e43148d7e9b6b087498d4cf3808633ca0f3cdd51bca36d40f38dce9b07010c6c14cb19962352a6aec38d070a35726f3d2ef0d3e479c6f34d41825e35026f3cf7909851bce36a86f3067219c26a6c2290442089c2d38e2699ab169c66a457d8afa19c22d3c5a71ba53356111822b1c4132c66a386291a9932666ed86291bcd07a609a8cd5193232c40f480db05b647c43b7509f87d240fa84dc727010a46626c1c047008a360a679c045008233ca84cc77103d5424e026822f01013876066813d2aed16f69658db880074bcc00187330b7a1ed41db4d7b844a087c70e41ad818a02e4696408d811a06b40b94cff9bfa33fc64e87228f5b0fac3d64ca1826204bc0938d7a993b328464e4f2599be4b546964e5d80923c9265ec0b718e201240404c979b7232569498cb69927518493e4c89992a322464b8c9303b655ba219c43328b53206661816d197931fe63f83831901394e6f18e590712395a6efc70f0d2a519a6a9cf5b0bf9340616d83169967399c1158e52993f34449be8cb698eb31d406080c9196531d664f80c51bbd31c663a8d01018a02fc6384d01994a02e46804c758182032405d8c749aa3354c6a84e5b9ca60e0c72d4d779aee36a467c93171b45252634d89489b1339541c18e5c9b0f361c1c18d889aa70e0c6a94d41826a04a46a0507583a6075404050739cae378c1c18e5ea0df140441e5069a10a19d48bf40ab8156034a1c5c26d0715419e30f943a871742641c583871bd1418e742838d1c1d35f66c9838d1af9416602783f70101415e36a92110de64822825c13f05de047a689c0d702152b660428ad8997332e45d68d1282db011c0b6504381ca047a820c4b302453cfe3408f3ea07f010c01987170ea255ec26f503b8c4e1c3a81bc14b25e940c67a7826aa0571b542fa870f0d8218e2814c753207a4bc2810caef06ba2ac280ec3eb260938ce1f583990f5938c621593170e860f1a17acf810d060bd26ebc683057b0af43384cff808a010467f4dd39ba6375c114821b1c71375e6e98e31043e39526e9c21d0456089c7194ca1843e08ac6e94c9d9bae08746f34c9b85d652e2278c5fd09e24f8a498d1cf1261322e0a08f4698f73d1c20090dc85eb128c17a4791993a31ec6458ca11936049c16d821d0f2133ee043808519f5003e825847d000e003c3d64ad995b2025a80ccd1108563992808cc79085633627fec3eb00053fd611e8c109f97113c30586010a0248c47dc837d1f951f26227860b080a140421687c929793fc623390bd2a0d2b8e3848ae29fc71a0c2bc86a524590ae634182b89faf0d448c44fc981b60fc44674fc7845600cc09891cc9f6b11d41d2839f08413ea621593170e860f227d3c1dd04ae01347c5cc190bf90476072811c9ec748249284f618922035c8d54f5f8296137a4d3c285069619e44d34f518c4a40da10ac1e104293abe6d882dd1ca138b675c8e2d0b023aba79ec1b9037a02cc29b4f398a92371263ec28518f93c9606780809d0f37a474385491d093b26205861d08893736025804d05fd333693381c3037a03340404c7d850629f262ac04d0466020233dc67b0cfe29ba603d1e51dd12f8633d8584976b095471e4b839b7237143148dcc92fb1a644be49ab9a5a55e466f499b834e06224bed4830d9125de34682e092df08ac98a495d8b020fbc2e146db8bc2190436d84e292ab19e41a7941e929f11ac27d49498d060c6c36549418c4a2e0a49ac28506960cc2497c4191ea120f62a7883d0dc5249e998925e92270d84346834d050e20d65e18f1b107634ca322c67f050a19121b2c61f06ca084c8a888351ffa02341354909837e070c0e6811e920f3cf41b88c1b041a4dd201dc03b2969143e306850e90bb084c42e48f9810e055a47bc23b046e092247ac0d7254123be01880c31fe5237e06692b691a704b41f3849109a1233e096958a919b0d3c5da47dd88d63c7c29187dd17c11eb68f092f28ddb214c37686ef0fee1eb2460c289059519ae019812f018e1c5a004c21b001a1cfc04f8007001219aa45ec14725e922ce25488af833e4e8242fc1a52029217630e80b306e209aa42dc6810d95214e42988450a0244fa327c64f066500e67af840b2a8600e2405c503080a22a49f385e326c51f7e79c92ea8fbb1a9430e943b1e491c66022871917bd16862d08f4e8f17173c31c45878d562692242c031006a00cc63e44718c02459ca5a42b188e20ac424285870c931c348314587856212144cd86030cea) (ReplayFast.packedGroup 6 0x109c00a84a1002216a41b891d3181d0056aa984c301020e6c00a41e183c2129c25681c083c307840d58fe72075078665a81c0802b01a40ad815d002a00bc33881e103be0902687cca11eda37846bc8d47213e3772651cca31bee20da65ac53320752e6665a8d8d1a1e2e646ab4cd584c609a47c18f7f29be00b49ad4c81903e00cc3a98757207a09bc1c6912d1901155e2ab8cd49aa349e41c6937d19893536681937d194d350e2a395748cbf031432f4d419dd240cc7374d359a764df46754d2b8c524df469a4d158c4a09a2684cc8525ee33ba649c12f19252e3e5c78d8e99cf3e647cd887499b7336c3148ce6993332646f24cff9d363a041c48e0a84eb09dc13a808099eb35646b986291ad507ce0f991b897a72f4c68493bf00560efa655c1ef0b212ebe5d78918994b02fc0658d10913322646554c0398061034aa54c0382ba3294126485b8186031473448158c023e74aa74577a79246cc42d408d825e04a46a1400d811a0034855408d8aee02340be80df028e040c40a889f917a109a40ac6950a26148421394c7059e20545e78172913336a472482db1d09023604685510a42144c34a85770daa227c35f8c03059e2262601c00d20fd227e311808d0ab215440c88577011a144c290938d0676009c2a8889f0d024f24213489f811a15442ac8191001a02342ac8627113e3fe4601489f811a14842bb8513271a0cec2a886950daa226607594c702e51e460a684de8caf02ec0608c78811b15dc04684ed21ed023634a808d0d7615dc36a86270802137c8a78791001a14e4310907f27c500266f18d031a4236040048dd889e31a5467f408d8f2213c434a8577001a1b546618cf50dfa476c03a889f032213b429c907f011a195c44c84451e0e108244fc17f08450236365889f029a3d1c2228259011a30a40754cff8c461c0267ad4ad0e0213b48e944f18aee01d427845778aee144c2ac855119ea33fc37d8d14831b0b3c0c64d158daa0b3c68a86d5059e136c006818d9a120632690cde91b020b6c6ec418d884e06341df8bd300564efa68ac6bb134a0384213818d057619c41cf84749a131a048dc80e123d61b2a67fcc730aed33ee6dc85f31a2133d62bb85510ab2062a661c40f220d15de3c8807528ca1b54661850b0a7215dc0a684df07fa556487945778f2201d4a328cc30a1614e400691db0daa189c67a857721e533d636a8ff921e651fc29c4ced861a1d24ab84cbb997639c22efc6770bbd1c1e383826f071a331473e901d1b751c1e3838e349987109c45e818a997f36cc6c886291b5132ee71a85971cc91c660ed8718995739a47248e851b5234b405e812b001132a667a8d1505b6342264ec21d1c75322636580e1058d31fe3af815898fb47747074c779a6e4df4674438b8716394a34eccb719da18a466f45b1a02e1a7412f85b098e7188c9c64bd38d060b043654a319dca39b43148ef491331b5421b88271aa515e633886cb056642322bbc6270af215dc90a8c288f231a54006933e8e0f01146418cb71cc2395c6dc821d20391aae8318e688b9b173404045f99c36378a2bdc43b04aa16c22abc6291a9510ce15d8670882f4ddc2fe42cfa6ee53c2166cc5504be034a105d45b27d6082c12f80d31e8d08567a78215059d0af66288f6685730374a6241e7869a28ea006c70b001a1b5435586b703ce051c45e84df00d610842fc8251082210342c380e103da00ba0f3c2bd001a188ca8986b70d561b140f38189082e3f841288fe7059a0ae220bc00d049d0af6ab586b70de2003436a84170b0e03848eb8fb5057a094220bc5570d8a1b048ed80750dea1bc437c800d0af6105c0c492db0e0e3cfc210824f04a210cc2058d9b17a640c2383c6d50b7310742fe441780ea40dc7af814b1e7e434c0eb824f04a2068c20b90308af706440c784f182964bb220bd1451a810c4e0cf9014801b55ac385800c80230ff41cf935a801b003435b86ab002244a47f382b98c461b54a3f93e283d3050482140118daa003435b86ab01d601d437c86f5002242bc135947f0bfa4ebc60c83a51b11004636a853506ae13c2006c6230d6e1aac00687071b261b046ea8f3f23b61b1403a86d5084e1084207840b081a4b4c1ac8357030a061c15c8ca106ee320c126808f18e24f841298313002207a45d6809b1a5634843998d7b2399004620b857b0eca1d9c39d872d207a1dc43bc809b19120044ac3821d18e515ee0e5844f13e227d44e489db136e27bc33e9500882f15ec6c187270e2e20dc39f872d1912561c63b431398e23284641879119fe33ec8ca41e780ea052c8e8400d9baa109c9ca818706ae06141ac84fd0df21b0479f91db0d6e1aac36283490daa108420584330a723beca5d82b9049a00340a0930b023e105c60c400d994251ac12a8d8305fe079c00688990b720c4c5188c7d050a113c53a48999af63ae41c18e82862716e45188313113219e44208789055608641128e388b730c442dc8e390432389a2dcce250b720d74482400d98fe0b5c0f480c11b0620dc04d8d510e66369c0068e4683d307a465f4c7f9b06320c064857b1fe61c8c38b88370e961dc43bc872d18fe3224a15801107060a946554011997632a40088cc283cf32846fe81e70f223274062883685730ae497e8029074932366468d4d1c3e089472a457d99b62eb46934433a1a6))) (q (q (ReplayFast.packedGroup 6 0xb34226844f26190aee00a86c1002208cc0bf86c70472061c24684170d3a0aea20bcd4f1bd236046e88d21054a50b215dc0150466073c2528077257a00440c386c10d8e08e40bf84850a1615e415d843f082d15e66c186ab19421c1a0e7c0150d821b1c36940a58022142c0bf8187002a175435d86c109b2100435b85910096128c25484ab010215e40698c6d014a073a14dcee908a635d47378ceb1db6372c023829a8b23175436386c109b21004379859101a60b3462a808111321bf622788908de732844728e0f1bc6353c6f48ca71b6e3604978822700861ccc80e87491c024b1c4cb45918092171c35d84010de6164421085fb081a104484a8c830d8e328435d86c10da6127c70488f303be559c6c187070d551bce36386c10b160aee20e848d0da614f436a82bb0dfa105a35bc0150baa10a400a86c70d820b3400a84d90802012405580808d3b2e845f68bcb04162f622fcd2eb1a2100560088185002916e640f87c10ead155e399809a853704bc13784fa802b005414d84a91a810a6e008817f002a0a6a1ecc7650ece1d4481e91a902110a6e34e85f9091a2e0c65f82418252036c10acd510211082e6a8881e802b00440c2903b230a00520f0c81f12f64a42071c0db24ed005681d86d50d6e136400a84a927c2544200ad03b0daa004463a81870d6e1b1426c84d7091a005425286f90dea14bc6a58453048235242ab80e31b0e0a748cf40e3994235242ab8d8703c240fa00ad03b0daa004463a81870d6e1b1426c84d7091a24dc37b820b28b60a6c00a845301c6085c6e981e106e60852071cca107b2038a0f0c5b903c10f665c7903f19e900566508c75002a35f413783d91962380c84f8e0c802b32cc00a43d9994235f41c68c811abd0a6e20589e6841740ec00886b7030e05fc49b86f709421bcc1ac84a1009e1b5426c869909ae082c5ed8be51f15082e36a829b041643cc1ec49378d3250d248fcd950605246e0628ffc90d318245ff43018cde0c02402d377123510ce1f28432867304bc19c42cf8a120b3a189c13d06251f46061809a8dff180c83446af8c0218aa2d4c3e3123d161e34f8bf081f3049c07c457d824e344a2bcc40d2955067609e819c8657203419541f38baa07ca209c52d17b90e9e20983a68aef37344a544fb818224da219c0c50fa10e7633c8ed486730304a1942cf8dae4eda013c68921c1004600880270d8a1b1c51882cf1e420b9619d8a130a0627fa167d0f7004e1b1c3628c290d7e1a6426c84d723a6109c81a82cf0dfe1c0424f8eeb05ca2014159833905364d6a167c011004e1b143638c29206a0cf421394c71462266435f86990a7a108c126839d08da103416781ef18910cf635f84d917f60b9ca88433b8a0a14044fe42cf8d3223cc2bc417388d63c02013c699004e05ca166cd0f193d009e01386270d6e0b3c38786d506b2161a013d0f7004d05ce2bb8426804f1364008802703ae109c0b986830d020b320b9c69902e6506c36541738c4e1c3c35b84d90d82004401381d700ca01dc0bb91ad038a109c81a94c7059e12341ac8423049a103496081cf03de30646248bdb02e6379c1ad833b067a14142be8b991a56336a19ec9cb1faa26e219dc9bf1faa27420b9c4d70c4e1c3c36086f919a9009e9ee8427206a531c8e982cf0d320044313818b067a05cc34086bb2792009c19d87010a7a35020b9c011059e531c81a818b0d3203ac1ab8172867b1a6435b870f01d605cc19d833d1c12544a166d2c104990aee4708e230b5221a472b41cf89b2073a0f1c60117d5073e0259511094623ca008c1cf00220b0436286b30d8e1afc61490351349073e0f18011039e068c36286c71a81078e0f181cf00221b1c0c581af1a81078e3628010839f00440f1814d09ae073c60b91d304cd078e0c580d30022053426b8c1704c6058400886c70d8a28c435981b1035226642138c0308d9038e658903f1afd00566c58d551cc6427c733401181c6051c00a8627084e40d41fe9273298e1a640c08433009200445e986bb0b4e269433784a3093e312416481bd059a078a008c3fd24e61b0435b858705920aec387801109f510ce21383fd206a49cc34c81810c4e1abc0dd849f0b4e063435b84328b4f1aec2d346af86b23e022d3c6af05762692219c70f0daa51ac02580dd1f02128c6188432834314c422184ab0375038e26c84d701c6169c00a84271aa606840d1819b1a8e333263bcd37175a33a2071c69909ae169c00a80e30316355c77284471ae23a247368ce91b9231dc652844d25e200cc1138131208d355e21389991e9a355c9e4802b005a4eb26abc6810baa1b2a6a8c97b2525351e34c8cb50d9617545e08d468b4f354c2d381a100921adc26b8f4d23a635447db82648b4f169c8e9826888db4f2445d846d09850e7621181f3073926664cc893f0a0625d22d3cd53034a169a695c44f1a55354e00a818a9aa3108c213839d873a4f220dfc1b9095206fa00ac015084e1a642bbc423049a0e742bb4d479176130a3efcce91ae234dc3ef8dae9a1f35446a647df8fbe207a65ac6990cb23c1c2614c999cd2406464f4c8da4f20e345d68cc4981f06c4474c8e120e516a66c8919f1ab5005600a81af0b4f440481d42419a1e23a464c401582ee1a6435b801483c3169c646401589b21b0426b81e1205606a40d880d323a6) (ReplayFast.packedGroup 6 0xd7c5be45e59db63bdc2cb8e508b63100431c41e187fa109a069c6a7291d02ae2928fee815302a413c80ab01a6002451040ab81560784054450f8d1a0d8414185e48417450481185e7109a1bba055c357041602ac06980a909b2135c448827c8417082c29984a501560d4c06985b1132a101c4cc850e8c2f01240278442841702a405580d31fde1bf430b8f2904162654203850f931e1a2428746fd89b2135c4cc827c8c2f034c0558fef069216c44ca8975038624822d8c0ab0152082e26c84d704f902ae0698009144200240698b4716d22bcc1a4850328b22df4055835f041509d61b581be81a70d5c2d880d30152136426b8617101a09d230bc61701a600241a486fd1409185e8c280d28b1f185c2c740d381a616c613c80a884fb09f413f808081a70024054870f01a6136426b889d04e915e628085b081a702a406981e189ae149c40184d904e9034e004834903c214c41a4800903c210a406940a981521c1c2bc800928b202a2379c70920fd15e61ab80a900121bcc2bc87010e0e28122bcc0a90a4a15e2380c0a90e021c1e30a87090c751c0637980a900120d2437ed18910763f744f486fd13ae4f8429789f928c6286237ed1891076210450c82871fba19dc2309463222627e451490450d8244e2379d18501511b6e37186db0dc11b4e33c8a548d6f14040e146ab8d1243147ff469d8c32176e05382688bab0d6452945b18c8e0d7c376954d109a138c38d88d48b4f140c0e1446d8b9e0232054c0a908da2072253c35f1e063f62236c6c108a7186431c443f89fe1fba21bc32101010cf62308f6b28c5070e7d78fb10dc106fe293880318c106362e38f3e82df04640c640d3816634d2054c70f06ae00241a480a924ba485c0a88a2d1e2e27a2054c009015228140698a19145a27a4510835f037d02a626b800906920784205853102de254c5a98b4715b62cfc28089131de62a740c280a9063a1b4a0b7c00901a60d2400481e102de2bb45ba898312260f34557416f869200240f0853108c20cf4105835b02de02cc25581c28417082c0df899312260f3455a433d8cee0d245be8b01231221044d880af079a2de4166d515157d07860558b53168e2c2c56d8b3f080a191c280954d09c502ae05580d38a0614145b440ab81a60784055835f15d902ae1af846115e602ac56641e181a619dc0f08aed16d22c748c486110dba21220f0c1e1041706fc57940d381a62dd20f0c46101a606fc591954d1f7106fe81181a1909a1bb20c6c371243d034e2308b7d165e02ae9259188814b173c9a2920e80132934004408d8156108a004c009034202940c68627011a4bbc38780d3094e10fc21b825509520d5c2fe866918960c2495441a1811a034c252899081a7068406980088343470c046418d801202340c684a504b226420c6c08d001209648e140a5811a02cc0c6817f0149063604681a1030a02969ee808da3ae0234172818d011a0294004814b091a06fc25484a7094a14f4311870104b20b947728d371c2636bc76b8453017e04a421592071771052e0a59014837f0b9477940a589fa0634052408f819e023c12e41a980e2284a0c6c6270e1e188c26c84d70d820234004818d275e09d20c6c6270e1e09b41a4825327d6063400882750dfa21da0c6c6070c1627da052c18702fe00240c2848d031a1a7c8538623095212943808259014906360bf81870a1600240c2808d031a096429e848d18da38647628dcb19d635d41c1820b1d1a0cf46d8418d8a1602340c381850a7a38647748d3b19d6324c6ba40a598e20292046c009011a034e02484d909ae09d2046d25d0012034c0c6808d01a2052c0c091d3084e0ff4849826b02960ff434c80d1212612340ce81a508da32d49e388c91ef226642ed418d8c4e0782055c40d2809023600480d304da12340c69055037e05ec63881a90952176c16685b1011a02ac98441a9a8fa0d240e085d5120604641ac8b25151a292c3048f04831b034c81a842703520ff424f84a70362062c2d3818c835317542468c710d5606a40bd8e19011a1a72355c699084e0ff481a818b0376063425185a68d3b02ac0e540d38c4e034c0f0d1850e1d034e0c28c7102fe061c246869d09521294052c1e101a602343b2872f03960294792809b07ca113c6438c910b7231e234ec18502fe06ec26b8141009609d400445db9a6e3b5c772842b0fbd17567798ee90a8e38622d8ce0f219e35322c8c6011f3e005a2bcc46b081e13ca242c25b0bf9070ea4b81c2889b2e8420bd37d176500463008f9d002d0026ab58011030a0022166cd6d135631646d442bb87ca016a0e7c3e51f51034e046873b0ea235dc084881f01b63512004c0090952073a052cdbf25223362004c01102fe002200ac73b2af1002600a86c70022061c00486c1091a073c25280a481571d943b38751207a02ac97b83d919f102ae643881f1921029663a81e1014a06dc6468c98814b23846a48d91196e082c6dc4009802a002405286270802176c008850b0d8e1b0426c86d3015612940698ec90102555c29e41e19a9e329c6db81e11b0102ae20084d90092020431385db0022142c36386c10da61294055853d0c3616c214dc3591eed002600a8011001212a425592cd0d8205fc0c3829b1c3100260088187002a08e42428233042e1b1c3608ca1057633cc63a88990012)) (q (ReplayFast.packedGroup 6 0x10c633a954e84130d344d5416f8a66146c0b78a6d0a4e14c45b587ef069639ec55b8b2516d608245be860100e22d22104c34b164a2dac202899506e2418434e94d9204e2dec1068209013a02b43078d4b189212e41e08f790862417c3e58cb316ed05be28d85330a4e14c473d816f156d39ee5b58b25169239e61a6907900e21fe42f190132009391e5d68cd0863f13540e8831e8247048c0738e469cef1c2c290909689ef058427b4bcf83da2f3a73ac501069a41742714e398c02493a146c28d1c71399e1428679069e45747694e638cf20d3c76982851ced1f0605f842b0f81396e27e8f0105c93956a168d749ca74e840c44e0f86ba383a728c69529e52d2e33b86751695079e1a881e68c77121431d4e47a22e490c7b34cbf86be32fa71fc361139d38e60f682ca863f146c18f866f0d4e04641b894cd1c7138ee9d38a7a9c73312410683089c6f0d545ea4a43869a0d445214c1b86b248aa108c61d21ce48fc1ea821108de306a714c67913712f3e34c8c49179d19161af834b0c89241e28f89069c1f0d3451b4d778d321a0c36682b31c1d29365268d768d6329343584dd7949a375a5e9ca4d17a52e3e5268b8e946329345184e27949a49a2242ca4d0909389652692e6991329346444293949a0a4a17aca4d05e938865268f62929f29344a74e1f949a3e9a4d2ca4d13492eee5268bba91bb293446e44b5949a12d24a1ca4d128523ae52688ea8d5b29343564577949a15da70dca4d236d242e526890a974729345d14e0f949a503a706ca4d2a21382e5268fbc9c132934a424e07949a5232702ca4d2901380e526947e9c0329348794dff949a3d625e7ca4d179d0976526825c81d72934075443d949a10f2162ca4d05890b1e52682c69bfb29349894df9949a4c9225bca4d096d37de52692089beb293489d4def949a47e25e3ca4d178d37b6526920c81c329340704deb949a3dea6f3ca4d1c1137965268dfe8bfb29342fe4671949a19c26f0c09d085d37763068b9a931b16cc4c6838e9bb33e4ca8e4dd587320f2a6e9cf031ba11c8630c916a8dbb0d4436e87209ba3244ca954dc7942e0d944e74dbf904e2a2a6ddc6092a62005a047ca4d011d36de1af89e09b674e9c4e44da78cee5242646c65b191923960488a06866f0d3c19b44e9869a13a227cc4f91fc913fe28088e4867b13fc19e45db84ee176a6cdc34d1e2d1a7613c869c8af30d342bc40d38232034a63dc07d18f534060958d008603198418048d58c3e23526c9c0412605000e1f580029b1f1a6c6cd488d826e22326c6c0332039252e01a894a8af718742bd4c7b80fe31ea680c21d1a01362e1f38f608e3300d438c4d8987b2072a054c4d50151361e05487909b0714e41b78536824312cc0904d7f85820f426bed5630571003e1f5800e9af708e490a4d79836a4e826bbc6a7146212bc7b44d738d423da26b6c757091514fe75d85491d7903e68af80f882e714f40b9853e9ad3330c2224bff97fe371a6a7d0c91a9d150e7548ea50a863a7a004c009001925f6353830491e31a6425d8d55097a013c4be88f09a9f38146a78d031b0243442dc8e069ac3087c0b64d5f836a23a26accd591cd112fe34c933b097d35667328d111cc238c46dc4c9d845632726abc139026235826a0cd411d45355632986590979354e76e8d6908fa3b2a6a6c24d04d23dfc1314d4b89b2135c04045cd8b9617326a4ca9906c22d226a3c2311f051c1629a8ddf0e091e7e33f845f0f3d2dfe3478b7e9a8b3c6449a4d419d3615246f84d35a8b62412695c5b516dd3486233911c8ba723145b743bd8d02174c1de44eb88ce13aa689d151154d343e0488b4099eb183c66dc3c50f9a203c21894990b3933660488b0c99ab03149e146ab8ae21aaa327c4050c9d10de3418436879f18741e785cb26a90e9607483a4886f10dc3664cbf86c229ea630c7e709a1127677e849d2295193eaa6954518c113a6323835f09d23c547c3864e996b0c2c52b4cb38e36212a658c1e52371327e13693e483ef07dc9e045db8c3e176a64cc6770cea2b5a327c64f2811324e1d48f3e992318749e24c8d8cc61b320b4c16906d652145c88e7a893b041424e4c87883610645c8802e92ef06dc1334651850e19444bb4c838cf2443a369c6770da532063498287105d31d630c905a98c30d7c93686ee98b32edc747491f9b9a247a618c6570172340a614c017226a281200ad1c1002a1d1227cc4ef09f1301e11b82fe98070d341a889b497ff3ce46db4bfb980e38625f8cb9706392f96043808918f103b660b80ec97bb3aec2a18ec297a71a6c51846b18d7a1ac43384bb9aa9239641bf8e5e85b30b645fe465d81ae1f8a19bc679050a0cda181c65d0cd20c0a5cccf3f03f12e3e35a86a90ce12e0e33c867714b5295e10982fe94631a0c91649e78cee19d433c8a56925f0b2c914866f125e13e246ac20f04cd13ae3048f3309d5232646a88c8935719dcaa748f391e63cba21bc323086d265e32c86610d91257690786c891ab23542a285471d2d252e112895c926f08a47f948f39dc638442a18e0e91cb3ebc92948e1898e34ba052c5d7014923566f685431bd523267508def0a923a62380c70115c111b62eb846c9133540c5a14849a5d21c3a40ecae70a062b523f7c50316911f7e2f98d1a8e032b9ca8f8ad48dfb0dc417f463995e6) (q (ReplayFast.packedGroup 6 0x7bc1b68433029626f44fe8a1b13e2285433f86110db9052e27387f7108a214c4e28fd7140d026e1ab834323f6057c08d81d304a207bc7ef809b0322023403e90148137026c1ab834323f6057c0128fdf0db2250c1288c4d04b6382c0b18de50236074c201815124d607bc0ef823509fa05e420e81d50806382c219814b0a7a38620a5ce0b04da1b649b890a9198609fc0a7859b097e1b4433983fb0b6609f40a589c92a12275a0eac35718de10cc0ea9371056226e41a88df0883b0d5c1a191fb02be00947ef86d9128605e40b1825b1bca313408d840302a249ac12881dd03de077c0168433083a382c250409b86ae31341a1825b1c1600948fd815f02c6379408d84031fbe1b644a1815124d609440ee81ef03be00b40e2809b083a10cc250c4a117f60db429e44a18db21b1c35986bf0b5619c423a849f0942240c2f289f6886707c44df8a13143a180c1a888a8883b0db40eac3571091026e0e28357068647ec0af80251fbe1b644a1825b189a382c08d81d318e249ac1ad815104a207bc04d8c6f03aa21249b8826d0562272c4dc8a0106a255a2158cfef056210742c689d6883b0d441868cb8856326f44e181e3136d075663781d481370d5c626834304b6382c01291fb02be058c6f2811b03a607146508191083a3f7c36c894318e213f412881dd19e649ac0f781df046a363c1588cc3091a10cc2ad81cb07121d9c3b5903d013633246578db51995156e6cb8d89198910ce29e81c50db209fc7438389213909fe2628de71a9619cc13f814b13922bf44eb42b19d560e2474641d5838a32840e58767207a1d1c04d8d09191e330447a8cce83a70d5c8fd825103de05f40e9411b86860d5c12881ef0a1a046c9e881d3a586109a08dc35704a20d0c286825b23f6057c0128fdf0db2250c0ee802d046a07540e9817520ea109c8d990590b5a07540e9835704a23f7c11a850d084e41640f083e102c648d4ab0811b19ba150436882b10ab61e0c2198127119e244c44c893f106e1c1c5d680c51951226672688991c8124fe10e821f1d15244e66e8e4b1dde3b7c697821f19a9233e6708ce519ae226623d8d8a84b70d5c1a18fdf04b649aa443c25b1fbd0d0e1a181638532058c87f434386ae314c7ef86d9110e12141a1488786ae46446298165005e0eec210487590fe01c44444825919624744768baf122d192660485cf0c911eee06493b4886733dc6478da1086636923c1cd67190a35ac2198cee8e0f035c94f88cf0ea6124481e8d2325ee335a35ec0a915d51a96ab392710d9d1a76250849f2159133623d84cc8d0b3d3c0ee8f8326a90ca61948b088b2302140188d9288630b745c3809e82970b4c21880a902961364860859126c2270a2c8d0450b224d844db45918b224d844df4591889e31f2218c2d3208a1a1434e84310b211a76169869d086219cc822826d0da216cc1b689db2a1227a234ed0450daa08ec46e95610d7a2604129862329aa42542fe45918d2a09b436485b306da276c4f48c030c161642342d0450d2a09b41ad832729e614942188c0304f20a1c3428a0513f239e450c4685985220ec4238f3b0e3e0cc42f4898d0b2110c621882e48be3343416d8cf88b1b18044e794fb139510c627e949c883f135400643a58a1a15a21d0c2790e0d0e7e8478e2481f303e440f4221809629c20fad131129235ec89741f193fe07c4a858ad483e307d454c839f169207c45a393a710a2201c304822114aa16345f48c1b16850e7e4ff81f1168e088452a834d0be23d042188b4283eb07d42d981f1168e0e7c5a185b50d390e7e0fa85b304422ec452a41f593fe088452a828903e22d1c341869b063607d436a8bc706ea44546b98f951bd60d34a388b39074a11d41d0839f083e005a0fac1f504420d6452a41f59692088452a831b27f2088452a8289059607940f88b4706be163443a8ce7104a18fc3dd858521762d0a0f8c1f116921c240fa89fe8ca325248a291310bae486a0fac1f11eba2d220f8c279069a0d7c0fa822114aa0d640f841f58b92173c5a28c5d168507c630c822114aa07c40fa8a990b62510a0fac22114aa2fa43428b4283e319444ff822114aa24fc3c181f115323d345f48b4303ea2312328c35f069a088452a830b06361a9454c8b450d1a221c32841f193fe088452a8bc90f0607c454c478397ae510c06984de83e327fc1108a55127e244c5f484fd168653240f846a58dce088452a831b1a92317444c469d860e2d12110c69d169208845a3834b23961a944ff4221853a1b4c313834b050a163490e88411076211c3c48f3b0e3e1e0c54c835d061a2d3c886918d055a08841c7478386960a7436987830b1a209c5a4835f20e24d923c1c29d0b1a1a745a4878306960d7c369895520e24d9a3c1c69d0e1d1a96304835f0b1a210c41d88071e062f0c7e08a99066a2d1234ec9ff0b1a48742f8d4710d2a2ce4a3483a08443088406382730f064b720b9d36b0a1605ca1d0c3a10cea1b4c7a08b42874320ec58389ab169227fc8c28b3306ee188c36a8843080a0e842f4950119b62a645a285fd081a4e221d0c69d160e0d342c686df108620ec2f88f3b168a401430f89ff15321a9410989ab16921b548c283a10bf926ae79d8f030fdf0d34a99469d869a163434e883b1e7640144ff8a99222a2d241af907110ba2d1234ec58d0dbd) (ReplayFast.packedGroup 6 0x20c6c880db00060fe47348e651a2a4c5c29b873d09c231fa07dc08907fa39a47309317073242d204fc0831b2239bc0cc8db901b6027c735848b0eae1d040d18d112af232da04fce6f0332068c04f807701f6013c7a640fb9cde068c7348ca5010636440cc8db901b6069472f8d11000630ac7328d59034e0f9407d85b90eae356c16c89151cad027e1fe83f91ab101de03b8083013d01de17380771b7206560d88e6e81f30a7407c4077832a01dc03f8003046e08046f180831b2208fc0c1825b1eca22f4212425b894a39ba100c23700ee0c2c00181c5040108fe0018d5b23b61234054825b233d08de03b830b046e3644041823e846f01dc73582371bc60b0403b82371bc6036c0218139042e1d4c16c8bfd1cde397c16d81b71c6a3444119822d017639c471183f5006a1c8a11bc0db046e1d4c16c8342846f40f465b92f7046d0d0e72f81a51cdd0b9e03b830b11d106560ca808300ee0c2c11fcd5f1cdd0656732809f1bc606546dc8d91047e038c3a982c1a07a325211fcd910006123424891db1cd5065603b830b181e39ba04fc09f032a36e207dc74101f5027e04f8d111b2201dc06d8e6f034a397c20e82d8846f027c6884201a3b602a41c541a7a032027e0d18e6e80f7350c73640779cae0b046f1807700fe01ec60b8e35008a08fc7388cb7013e069c73781b11b7208041f98e688403085c27d41a79bc604a46c881b51cdd027e72f82c11bc632dc06082371c4600d403b807f00f6305c71a81db008a08fc7388217000630ac04f8d9102520b74100872d0efe1c5c3ac83f507de4a7c7358e61122a356a04fc21700ee01fc03d8c17047e08dc7118e3503b600d41608de3196e397c04f8d11034e36e41738137025e39ac6ad80dd192a1ccc3be820104060b4c2d28cba85cf085c03b807f00f6305c11f82371c4638d40ed80350582378c72f809f1a22069c6dc80c11ce20b9c399929285cf01143be8727239a080410183f51cca0b4c2c983db1cd5027e0608e35008a39c4042809f0e7e1df4100820305a60b742c98cbb1b220f6c735813729b50b061608195832a34445d68cb6858301dc03f807b182e38d46dc88f70302356c65b80871cde020c6c881a3034a344472f80b908610ac60418d9101b6035c21a8db884b70a8c72c411d81523d7a041c0031c3a3444041813d0006075c05b8cb7010a2ea2041c19f1cdd000e0018d910106047473581331ab6037409c8e57026e378c8f581810491047604180031b2230ac2508de3026a04bc72b8d5b01ba047404184a11bc604d472b80031b2204bc6ad80dd19363e041608bb8823b12b404ac4a3058d020e0018d91010639ac04a825b1b7103ee9758cb6812b02541738de2812b12bc041c0031b2202546ad808301f607449d040fb8a1a000c6c880951ab613141584083812a356c262850d0106378c2a0850d000636442628569012a356c09d93a1259606cc67d4095898a14342b68e6f0a1a39b407d8db9012a45da07dce69000636440cf80fb0a1a39b423d811d072e145c1cd40fb8a1a39b423d8e57012a45dc6dc80fb06850e6e9968ca481f703ec15181771cb10e5e0018d91229212340c9813d01ca150499185171cd24cb480c866c86871434262856c812b32dc3a787ed0e961cd4262850d1cda000c6c885411cd215b42b283f1027a1334978848d0b79000e001850d0685000e00185551cdd000e001885b196d000e2a08433094239ac6dc80031cca32dc04380970e661f9c46940038a8210cc73684a11cd6159425f8d5b000602547308e6907ee0e6c73583f11b72150404192bb07ae34442148712812b39a41f880951b71000e73483f1025a36e424684911cca32dc42d8087012e1cbc39c873b0fae156c22b845b1cc210a423c87ad00060e5c9c38e70897f39b425f84331b72049c06d8e6901ee1d2c39a92f1196d156e95a90d91a2232948bd4433886610d60ba8d5a886710d4688855b024e035c21944358ab639a42a0932d196e10a40ba885b1ab6049c06b84351cca0f9422b856701ed10d6996843502f2108a2adc1751ab605e473684bf88f612be73584a18ab239ba20ec41d0ea510ce65b91b525ed107681e841c8687378c1a18e68883b4bdc65b4343825239b46a18767207a4a8c65b42e78a8249fc65b427f90b6464a041ce6f05623644735848d0a2e146c734856d07e209fc0ba8e651b72036c24587530eae40f43e08d11294e020c65b885b012d0ac661580dd02763e0434182b10a3635f41448df8856315a40c0824e84ff39a41f884b31b2212342a08e6d0562356c0ba827f1b72398404ac47901290ac623d865c84ff0fdc73483f1096636440968043009e12340ba8db901b6122c3a89075196e085c8f741ad9cda32dc09b85450182072c3b3827f1cc209f46c8911727421a9c25781ac84ff0fb423c92e084fb04dc65b80c103961da43f388d31cca1d9439d83f7073609f424690d9257610a42fc427d826e32dc0608d8884bf34440d78e6e84b74b6c73741df843e097c71a41d588f607c20e9c0c1196d06b6615911714623e020cecc2b026e04d4094812f1cd6395c6c88d5b222e03749d082f305ce2f14251867082c708fc608414f835a4a8c792414b92d633da04dc343004a0d5c8fd815f02c6096c6f28c4d1c16046c0e9926b1fbe026c0ce819109fa100c1ad815104a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51414e814e828b012c67c804d1a1a0a9c68281452111053e025814f19f1051668f804b19f2049c06b80c31a2e013c692857f028a24c407b410b809e34940258cf90252042c0b68d05211215fc63c865707a233c40bb8d1f0732477c0278d251a3e0f8c0258cf90186345c8f68145828a3cfa0bbc04f1a4a013468684470b1634f410f83e9106d05b60268d0d0216012c67c82a7034d042e14e804b19f2042c678814f800a1d2c39a814f18f1042e14e80c31a2e013468682c31a0a195c63c91710ee6155a07dc04b19f2049c0618d17009e34940268d0d003e358469e80fb0d8e08646988d0508fa076207dc04d1a1a013c692804b19f2049c6b08d3d0186345c2238ff307ce03ea061c04d009633e42f881b70186042c0ca8cf0821731e401881b7009e3494010810b1a0630c40b683e907c634f468f91b325fe34142bf819c82db06dc026804b1a1a33e4095817701b60e2467e817b1a35042e63c81b7009a012c2f88d0d043a33e40958067088e06040ba8d1b19fa2f9406d8d3b02161d4c3a8875f070e0ca40018d1d10be15646968d3107e247ba061c29d003e074c68281b7009a012c2f88d0d043a33e4095804f1a4a111c63c803103aa33c42be82a30eae346c1238003018623bc0b683e31a7a07669a68d1e83ab0a741e841d3836e012c67c82a5054233c468d818102f6340c63c824119f906de0db829d009633e40278d251a761244698848d0616019c03584df07a215646788d03054a0a8c93c8d05048e346a0dbc1b7009633e40268d0d03a61e5c68041d3809e349469683e5009a012c2f8885919f234ec2488d311a1a08740958447032e3fcc681855911b6114422a88cb0b1e239a0dbcd2d009e3494025804d06160bfc67c8d3b092234c4686821d02561a6c68083050f2e0a2442b81971a0615640d6c1a512cd069e1e88cf0833b013468681db009633e42f8819d19e20f4414e92b90ede1cb4ab7419d854a06568b0857c82ef087416d886e828b11f407dc6c71a6101ee21c90d880ef0e6401b8047001f089403187a72669000e0078de3000639b40c2824e8007093c0078de300ee000c15881771b7232dc13f84e105c9003e0018c2b038a003c7358195034e01ec27e8191122a109a03dce6d0a1639b473781451cd206540078e6b0d8e39c41f980fb1b2201ec6dc817d1ab6069c65b80c1006201dc0ce80030a7614f424684a50852207c73285b90eae34440b681df177105160ca8e6d01f636440078e6b00f636e40be8d5b196e01dc0ce81ad001a12340a241ad832a39b40078e6b1cde1b1c31e8e7101f6364403d8db902fa356c0d38e5900ee309c5028a1908c244ac3f981ad091a12948cf8e6528b60aa414f8a290b2a20ba0d6c63d1ce2065407d8d910086003c735814d196e030403b819d0006137c8ed853907fa0fe41e786b31cc228a4a56894b1976388c1748684834f01ec6dc8195001e39ac001817f03c2361a0cac0770006065473690f705c906560e2838b00f605fc6dc414581ae0424aae875281f7003c7358077185606b203dc00f1cd601dc0018c2b196e01ec0a380fb1b22065472b81a7028a137a0d3c00f1cd60f842008e6912de39c20cacc2b00ee003c735807b01f6364406d8cb7033a06dc03f83e108020fe46a88e691ce2041c98a8225043e0b4c71186851c6901ee65b808702a2003c7358077033a356c06c81a71b2206540db83e107f239a47328c97262a1ccc39787550e761d7408392d902ae01ec68841b7801e39ac00181450f21065672b8d5b196e074c0d38d9125221ccc0ca8755013d069e6ad8151001e39ac0e28077000630ac0a081ad1cae069c0e98151001e39ac20083f91ce2399464b8fc70e6506b60a086b30d7e0e7c70684a31c35069e26f80a9031106566768732828b036c03b819d091a085207dc1472742445c06e8f811ede128c518407b86220d7472b8e5f03be1b1c738400f801e051403d940c801f03ec7348cb7028a356c03d8e6f0a92003c5dc8e6111b209f46c841459cde01dc0a281a71b71051603d81c5028a0e2c03d93d6828b32dc0a2807b00ee07141c581951b22036c0d6832711f21d8c39a9292835b396403b8c02834f05f40d6419581ba4c820a2c07b177103ee03d81c5071501ee65b80fb1b7201ec2a48e6881f7000c0bf817b1cda356c2a281d48107167c21c83dc80f701dc0ce927e80ef01dc81e80831bc6325c03d825e80ef01dc041807b1a2223a40db8e6e80ef020c6f18cb701821d4c3b380fb1b2204a403d8d1100ee072c73781af036e36e472f8bb9013e021c169835d028a2c240d3876081f701ec68881b31cdd01ee07d8db9032a03ec6dc807b1b2206ac737407b81f636e40418de302522ee40bf8cb71cd24bdc398807a834f020c6f18d5b025e000c3a4875525ba50ac071809f098e0a74186848d05a639ac72b814d2ac2137a07dc0831bc6561c39e903d01764a4465b409f825245f2041ce6f03460694131809f091a020c6c88e6f033236e406d81a5034634440218003034e00b40ec88d503ba250471183df006a39942488e6b01f63d7a0d3c04d00ee3d3404f80831b2239bc0cc8db901b6068c68881a50086069c735812d092239941fd83f71cd239c47308ca5006e4acc39f87552696041c72b82d31a8e09a20d3ce6f034a068c4d7809f091a06646dc8d110112) (ReplayFast.packedGroup 6 0x34004880d18023a6c1a688fc8297013c76780491a52012c0a584bb1a5e04b4248896129d605846e1427d80ce013c024806b1306203426f825f1a5d09ce38480268443555c0278889112a203444183c51d9e113c384889c837725d40a78161007503d60139557009e012407a81bb1a5e08842278ecf087e1b044a6827d04e508867f786c112a619dc5f9833d1926267a0ddc027037603d4027804b098a12ec110870912d9088602780490096131425d85011222009caab89690296113c3008ecf17de09f46c58273210e1b0c0c1818719fd06ee07a8049009e012c0a5848d0376113c00689731d9d06ee07a850108ce1234aab95070fe61f8438489a9078a1a3c12f849681eb3fbc01ec1f1121e264a01dc37724cd009e013803b007a03d40dd84ff2a3e07c20ddc995091a019c027804900d6137c470895a81eb00f401d802701ea26544b88501044213144ad867717e60cf457e89a30752261a07ac03d0076009c07a804f12ca14047d9896d12660d4c870868912d103d601d8027009e0134025822101ea13f47d786c10d321b149ac955308ba19bc78883050d1a1a2447140f58092013c013803b007a13844cc8910807b00ec013804f009600f49a8804f009214344888503126500f601d802704b61014024804b2a3e3cc4426887f0fe2074493181ba807700f407a81f1127600ec43f40f58a8203d44b1946f127503d6285893a807b009c033804f009201ac33b803d0a821414488850b131603d44b084df11c103d6027804d0096088434c86c10d8a554c9ac827308ba19bc4bf897d0d5609f446b8e4105aa39fa01ec03d12ea51bc2858962807b01240259423131622240e881bb02a2057c6cd88fc8077012402581d129cd009e024804f0886007400d801f004224b401389210076247401e870d2aa100f6024804f0886245c024804f088600f448c868b0cee1824300953d09ea23b201ed4cf10ed00ee024804f088624b4025803b26a2246201dd51f122d009e024804f088624b401d89170092012c01389192a3e03d448e81c529ce21da013c04f06a6200c4928027123900ee496892b122e182433b94030a0a00ec41d803d12323c0c343868d0dde554c465835b172d09f602680490b2e342c2158e4484e7013c0248ed91a7210ac77342638d2e419a12fc96d098e254a12dc09112b5090681c86e2847f182ca7142378d461874a1d913908023efc119823729ae05040408fdb0d7611049d185fb1c1908de30e869c8423088410841e19126078210ad42d0935080620585fc83fb1a0c628867083c30ddc38241df8a0234820edc53525c5076633f943e83ab18546ff41d38dae103c242824e836f162433841a9878a3aca0d3c2fb05ea4e820cec227045618b20bbc53f1bf505b61ae89e882cb02a46bb414f82da053c4f18165137e0a141a681f10cee05dc4e8835d061a3c4c3c687ab169e0e3c063819d143e15c4348906b228e07f409481cb0ed61e14139860121ae320c22f904c833b053c4f1834d02ca26fc0f8828502da05dc4e8830d06ba19dc78987ab071e2d3c0ce8a210b921c24816419d818e05944df89d1061a053c4f18285069a07c433b888f11161804104826f108621044048789231a0ab40f280f327824c3450e83ad0b76160a0bbc6230d2a0d341b993e12102288430082091086210440381772882287c10993b9200e09ac305857b13e505de9f08a0b2666526c0d4416d829e278c0b289bf050a0d340f886771446522c00c936d13a21a2450f906110d228820b2c14f13c60d340f8867702ca288ca45801913a23d0450e8c5d143e418430f816d144105960a789e302ca209c4e88287069a07c40bb8a1f0d22177c7018a1282ef188c7a08a1d02ca0d640a789e3069a42140b688432a5e28820b2c6230e1228840b28a1f03ee28740b6c14f13c607c41048843101218041ac816d0b6651e45f0416d829e278c1a693c5060e27441ae824f04a609546638bad1a3105960a789e303e21c245108209108620243008f41143a16d45f0835928f1053e0b28357029e1bcc5104165944605940b68a2082cb0d5c0b291fb1122314c704416582ce284c51181f10a060d5c0b38a1302ca07c4448951f141605dc1a889bf179e09420bbc16714261b640e1803913e5053e0b68a2303e222440a78677297a20ec7ee93cf02a2059c8958a1282db1b9c0b689d1052205dc0cac35b228505de373816d13a207c433b889102ee2e7c1b28a1e82ef053c1a4886882db288c0f8867711220d84a5b8f910692053e27e8f3505c9051607290fc823b12dc260410b87f215448e240fb8b162f046eb409581ba047c9ae80948187042c68d80fb0186345c0338069023a0b4c1ac8324823b042c68d804b19f2060467881851a6e34ec0358c1f08f634c42ac811c81f7042c68d80c31a2e340c32b80fb1afe33c207dc04b19f2035c0198129028a0b4c60f942d020e0a7407d8756828b00cc0618d17009e34940268d0d009633e40338069064a0a74002919f0e9612446b08d310d8e34f2085c10b1a0605140ba8cfd17ca31e40618d17009a34340a7829d05861cdc682414f87a205160618d17009e34940268d0d009633e4033801f19e20a9c6828145029e4d3469e85970f3a16bc1a888be829f008403583bf19e2012c67c804d1a1a0a9c68280c31a2e0ad41a49126828b)) (q (ReplayFast.packedGroup 6 0x97e004895c84b70024497422180124eb20ffc0090579075e00482928377002483a41ad80122e9a057c009015d002e004800a835300247a6416b801205aa081c009079903d60048458818700246ca40a58012317a051c00918b50206004864c80db0024627406b80123fda034c0091891019e004831c80cb002426e404f801230ba026c009102d012e0048c18805f002401740498012020201fcdab1b0215246d4403b8bde39d2013c4cb038e1532010c6d51c01007e30a85fc803b17fca76401b9c7a0b6c73940098012029401f8049003e2674496801d132a006c22780c3175a337a00fc01d009e01248eb8991003e2474490857911da542c43b401f801201240618bad003d007600480a5007e006c024804f003a264449691d70075007e02780492022337a00ec009014a00fc00d91d70a820124061804f003a24ec4c889171206040c202887f03a2146c8688933025217cc275401d809e0024052803f0036012406185410a1a007433b899d123a222400480a5007e013c02489030206006c30486010a82030c0e8851b21a215b44b081290be61a2c6cd925500da101a00ec5031dca3b5c7d983e5017e115c3e7873b0145006e4d8801d0036007c01080271326012caa8889d009a475c4c1404d8af21adc486835102be4494461404b8c2e012c298889c8097185c4d8896d0d162274295804a804f26c4013892b0c2e144428b898312da547c4a94027809e01244818027136225b4345804f0092240c44e85150097260c8708952807f0294004803f035206ec12d804b04fa24aa025d0ab00ca012c02640658a5e14cc43b404b80ce01940eb8533001a019c03281d7009e012c0d685351b3a3acc8278ebc809b003412f8bfb009a01a443b86210a52099a034c04900960ddc0dc404d97f623cc033804f0092012c034806b044205f40d88cbd0a7e353a01fc009014a06a40dd825b009e012406180f5053e01240278903035a4344081804d2aae00fc00e801b04e6113c768837710aa225443983c50786220c4068cad104e22246e2886b02aa054c0ff80e284e70ddc0a741a984e606a47aa8876835306a413f829f86ee227213fc1bb009e01247aa8873069a240c300851310e906a673b870304b6555c027827f110606a444a427f84e621da0ddc36d037509f630b8535113909ce28e861684bf24840a785350c2d096e1ad81bb8daa2e4431185fc82070124061804f00962b2c6d140f59d7610ac75940a5801231d2026c0490186013c0268e430856392201ed2b923462f7a004c00901ea00f438781bb035a475c12d835b009e0d4c31a9259014a417c21084030206180c875883b1e06097c4ca898b125a2fac4ad410380ce0194034806b134625e48a08946814b019c032801d004201ac05283bf118a2ec40818189048e114a12fcfff1fb2249212dc99909fa43da0ddc0f5007a06ec387403d81ea00240278049007a14b422585250e1222740a78877110601cc43f403d80121bd407a8709007a096c12f4267809e01246b4853884bf013c02488770a5e35a212dc89d0c02053c4448beb10fd00f638480090de21be4aab86d501ea019c034853303c2097c35c86c304ce0b4c1928341104a00f412d89931352260c139896c84b70074010806b0c02182c4cc84750ce20b14159935b1e7e096c8758d5d1c5a210c403837d0c5d099e00480f50df21c24299825f0d720784378955700ca012c03582671256232c48e89251232180490f8bf11bea15c43478467114a320c4764267801203d437c87090a66097c35c830b0de2555c032804f009601ac13e89751306235c4bf896104ce01cc90f8bf11bea0f1445a88fd1b3e307c733427daaae012c13e89a912d2263c4718e39243e19e445f427d8092012c307827d12da2594468844f243e22c41a88679102a09b45d2427d8ae20194025806b0d1e119c139899311b6180490f8bf11bea22dc641890084e70f14347860f080a00fc28090532a0e3fc43fa87f7099613243e6880f108a10b441990eb089e114410f88610b85097e0f09557009e373412f88e711a2232c47188db11ae36141e284671f963ac212fcdcd03c2555c026804b05ae00f4495891d1242249448c869104be22941a0882484bf472c33c828303bd00f612f8267007a25b4227896484cf25d4227898284bf26a4227898e807b097c01e426397de07c212fc3c50d26113c280825f1fe1088600e801b0f3506ee02680490c3209aa0a5c42926f903d600480f50296154c38681bb0442260c28a889c84433ffc426902312a506ee3008fff10a2201c30681bb0c5a09b4026804927da099a0ddcfff109a1c6c2d985b503762674110425b80ce0194034806b128e2fbc4bc4221a39622945d88922837716cc7ff884d0e36472c300802100d606ec5d89404837722b45f791d71169052e385825a81eb03d4004870b0296098c49285110a2e25fc4b4951f1299052e027804d125a26b430e911a81eb0024131870d135218044a68bef12fe145444a403b9316243c4ad40278a362272004c0270e1601240278443001221dc024804f088600244908027230a24640a588ed01ea013c0258501007605447c287f90fee3f7480988450ffa06ec9d981c502f236b42a641bb86b644f20a5c01d00920dbc0af9157121103d6a38891c8013009c07a81bb044209cc13e844f0296) (ReplayFast.packedGroup 6 0x4945c285750ae615c492891ff1ede12342518c3914620f2c3e2877f040a03b205ac05f00ba04945c285730ae2033405a925123fe3dbc24684a3187228c41e587c50efe0d04076cc1505de30b47c08131177d02d602f805d024a15d42b985710056008c08b80dd016a2efc2148131185a0bbc1798c1504061e043e383c918720fe40b180ec868315d42b88202867b066c066823105de480c6098f4722ca49c46a39236864b0c6c526431f8d2a03aa18ec40508ce39d20ebc1d716990c1618a81c707210c0e30f82131dfa206c13583d3015a030a174c7311a850b9e26a9172857b3f8c1838efd103621741d19386813302643248099057a0b9c17481d70a06556c230857f0cf627140a789eb0c061b9441d8e751e7617bc49a835b05f753647bb906c85d3102c70442e7857a102c2bf80b32a4a4d3a15ec1d70132140c15e953f08c220ec7ee82e710821e242bf82e905f60bfe0f2906c85f7026c567857f17ce0bd41868a9285eb09e41b8824d1eee5362174c46110763f7417388410f1219eca31809b15ea0d3c13c824d03ca3ddc8c694d906e22ada173cfb9149d0af64fd81d70a063f0c3fb88451096026caad4099857a02640eb809b160217fc173955b1152101417442e7960217fc2bf867b02a22c048e5884110761f6c7ee82e705d32b3c8c3870f053627aa173cbeb15ea27ac28681d128ba0b9a15ec0990136291204cc1d70afe19ec301850308c249342bf809903ae19ec30182bd0e1e0a6c174857f0cf6180c281834d0dca211c38f883b1fba21043c48843100e202452788a115263c2420185e7066a2cb4aa1922085d32cbc5f58b7c857b140c1a686e510763cec7ee88410fb60744286918705ce03c40c58151057a4f9c1428a4e85cf140c230848907521094079c4031e1102662bf81d70cf6180c281834d0dca211c38f883b1e7621043c489c5050a228407982bd02a6055404c85410a1a461c47294c719d231dc93f94a71c2d02664ec834d0a060a140798a230e1e2fac4fd8e01188e2e84634937d013206145d98733180a1d543be810717b20b9c62583850706000c5f3825517be3082173c25905d6000c1c68c32853710a414d42bda80e22a214dce01016611320ebc09b15ba15fc52d867d0c06075c503834f04f24ba412681e505363fb41b88a9f231a19243c481f11082140437241d78136281c5a98add14b60d3c301867d2396210c420884710121e2438f88a1153e075c2c285b30b6a0c1c5a841d794b60d3c5a991cb10821e24423871f11422a7c4218807050a13840f2942104a2093413682e905ce0c2c15281d703e21c3c280823f161a380463481871795075e1b881d10a1a062c7c082bd03ad0b9e1368b53055a0e5407881c50316559417342e982b605fc11042e784da0dc40c5850d03e208fc58681031c024dd479e82ef18650b66186945082d3057c0b442d780264a5a16ac3ab0e2103ce18a80f3073909ce50183651395097e139807d04bd0b1628086da8583140c90942bd8ca64ca2070c0e101d60622159c3070d86295a154c85d02062d5a153c22d180d0a8e1448683274238941798f6684d31a9c518426584f20dc4059902484c30584418424b86aa20aa0ebc3710d360bfc0dc9257060609840eb411b84960d24134811b168209941538a5284cb046c5a0826515a60d7c4fe8955119a2a5c42682a88237046c1d08b3e8237092c13481f10692189c08d4269854609a45a042b18c460dcc9c642a38c922cfc300824b0692099456986090546210c41d88071e062f0c54b835f1f822cf419a89fc8547192459f824b04ca2b4c76985d484970ac41328ad304962a5c1518b4117d2255459d950314a5092e12582a316820acc52982b104ca2b4c1a6835f04f2489c59d8c5d13fa3c8c59e42b184960994569834d05462d0415e8a970566294c15889fc857b2cfc300826515a60d341518b410c122fa44aa8bc31676294c410922a8547092c134c623271a0ddc4fe424b84ca2b4c1a68269167e0a8c1348b3f108620ec40482bd16821c24571824b16750af615e884d04ca2b4c1a6835f1f822f0c59e9061152d0af61328ad3069a1c6c151d08516762b8c1518b4084d307c4134826515a6189c1a6835f02362d02134c26515a607c4313834d02362d0459f826910760a8a134cf032a3909961ab8a8513f9046e59f82bd160a182c13286d50236150431189390bfa103420882c12a9e2054420826d04de09c43c4824f1fbe09341ac8ad303ca294c731918d17ce04c454b830b07021a541b98ba5123e38746514265967e0af4582860b0daa046c13289fd230a0ddc0068269102a0b0633a867916763d0452942698a8a0e1475a42658c161b5408d8623002e0044421826d0f9a27f41bb826904ca027421784031bdd0af60ed89fc8237113c7008b0481eb03d408d42b393fa4eac56989a704fe2cc2108c51705420842158d38f15a60d7c7a08b3b210a2fa441d8a971e060aa6377860d0c222cf442e8b04854f0a8c41d89fd2a162b4c5e18a9706e20d6437394730e1e41f2151d08516763d04529809b0cf2341c569941f0dc22cfc1428a971e16460c32386aa8543145c11bc3d5046d0a7e2a985610aba45ca149c04b0bf907f609b914c801300240fe411b8012046a13fc009063d026e004809a84fb00244834273801210da133c0090b99))) (q (q (ReplayFast.packedGroup 6 0x1ac6168259012903a6388943080f701645fb806b185a30ec02a8b8502820ff403d8c43068237b408f407b8282032402a80510aea15cc11583f300f6302c11a8e5d17562e54020803123de02140d3871101aa047a03dc22b00aa00d40d381e905722f8c5df874d04ad01660358c2d00aa15c42b7807b187a0ff4005804f036e310c64e8235182a302c02c82b9177e0a948f14059806a15c42b780ed034e01643e2407b81a204f40358c2d187615d42b8807b2126012460a8217047a310c09291bd102101ee1f8813d00aa15cc2b883ff07ee310c61c812510221ef41e5848d251e3102035cc3b00aa2e142b98571027e08ec03581ad1172416462183fd187201ec5fb805717c623740e7819b175501ee11d88b907c201542ba85730ae215bc03d8bbf057212347c083cb053a0b0c3df8c0b0ee208940f5407b972a03c461e8c3b0a92071403d8bab1336071409f80551dfe062203dc42b067101ae61d8051019e2eac5ca807b187a0fc4035859080f704fc02a8b850ae615c462092db09522f8c08f81cf005630e4578807b241501ae0308b95019e2eac04280d117ee02dc09f8c3b00aa15240358bbf188243045c2829d0d0612d40d5927517c501ae02a8b850ae615c415c848d1f021a0c15b84b718720f2c3a192d880ab014402a8c3d01d2305407d813f040e30dc1028217043e086c6218c2300d603440678c3b17ee2eac5ca854924f908160748c15008a015461e82d300a215d42b882050e5a30ec1f891ef1729081e07d80e9182a081c5df80dd046608648f58c0a840f015461e83ed01d2305416985750ae2044c3dc877f040d03ee0748c1500aa30f416985750ae230b410e82050ef61de407d8bbf04d230dc1f6811284d330b40748c15043a0b4c2ba8571040a1dec3b880fb177e095c605913700aa30f43c087fb024a310c1ff858b269a00b41df42578aea15bc15281ea81f7015461e8c2d05a615d42b880e9182a087410287810ff604946218b85046630dc7c088c10d3603ea119c2d30aea15c40748c15040a1dec3bc872d008a015461e80510ae615bc01b83ed0e2e0ecc23c8c3f030608be5fb819381822e52092c5710ade08ac1fa85c081d30be461a82ef185a015461e82d300a215c42b780e9188608ac1fa85c110261fec3d987790f320c5c1c18381053a2fdc6118f81027a03441178bbf00922e540898c3707ee30e461d80470e49044e2b9856f08fa0eca074c2f9186a0bbc61682eb01d2045c61d8113096230e40c980c51729044e02a8c3d01d2044c61d83f1091a049411982f9186a0bbc61682fd05ee2e142ba85730ae215bc13486711f0216245df8c0b054a07ac3b787bd079630e41c18c1101a22fda074c12505de30b417e82f705a601445c285750ade03a43388a310b123e046058bbf054a07ac3b88793062d03a617e82f7170a19640748257032630e41fd8bbc84af0bf45c28c3b019202fc5fb8bab033638820c9c055187a0f9c023812505de30b40288b850aea15bc70f88c118163e0401a8bbf0e460a9484c412585de30b41118c0b024a2e141138c2303ba095c32c82f905fa15da02ac14100aa064c60a82ef185a08ac1138c431846100413b8c548327015410e821f00bf30b43638c4280ab01545df803302820b4c02885750ae2017c60a8045040a1cb43b2833d17ee0d040c98bab01761c5c1f084df0a820144a4f419386820b4c2ba857100be3054102877b008a01545df80330ae60bb40c9433d867a0d062548c40867b0b4c2ba857100be3054102877b008a01545df80330ae645240c9cbe301b20d0c38a405f85de0be46168c3503262fdc02f914917c605042b985710702308c62280d1045e158c7a38e1d187230ec0e78baa80bf064c5fb82f9186a0bbc6168055177e00cc02885730ae2123408c84ab1872011c19e8c3707c60f2c3df87bd0ef21c5c02f80b708fe30fc2af9464867b0ff40db82eb8702308a0dbc22f009d069e2558c39008e014407683e9261d064e17c8c3505de05161c18c2c824b2e1410e822b044630546218c0b05ee0bf40db40ed8ae615c424684ab18720fa41e540b58016093a02fc5730ade0ed202ac05f00aa2fda04ac3831869017e02e8c2d170a0e0c61a81a7036a310202ec2eb05de47247c040518aea15c402e805117ee04bc09a8129177e30b45e8805f05a60bbc7c08c15234a03b202fc05117ee04a45e8812f177e04d46168137187a04945c2809480a302d4028805717a2049c0ba8bbe80af064c0a2405180a230b409c8131025630f45df8bd100ab22cc620405197c6015c5df812717a204cc61e80d900aa014402e81250aea15cc02f88110e5a1c440448bab067a0d0460a405f8d8e310c02f805d0ae215bc2e04057816a015c02a80510aea15cc5ca8087072a2f4406d8388872b2e5488b819b175a2eaa076c5750ade03b205ac05700ba15d42b882d3016a30f4099812d02722efc5e88c2d02ea0bbc5f18c15040a1dec81e839481db0a7416180ec872b4a445ca40b5816a2f440938bbf00ae015402885750ae605d45f18b9501b6021c1c4c7110e5e025a1c3c0871d824bca1a1c08717290bce044820382ea2f8a076c1eb181502d605a819f188102d6169805500a201742ba85730ae202d45d580ed01aa039406e8be3177e02240988715185a1dec1778205182903b6169805f00ba) (ReplayFast.packedGroup 6 0x1163db80c5009a0f8411280631d4a04cc5c682d11a3601145da406387c20fe41fe8e951d260e649d8405f81aa16241d48235188e03440058ea507da018c6b1948900be39cc0a481631d2a01ac6fb8d99092203e44a2406b85e21682031c00b1d4a03440a180dd01be4b946cc8dbd1d2a3a7c12a84911c62346a02fc00b1d4a04e418583ed01aa008c01581dd075208d46b181ff291207e42bf91d9076d016e06483e523ed015e32f91b080ab0e641f183ae809f08d402740518452031c4404041a36600ac70f401381ca31045ca806b002630ec0318bf700aa30dc02b8c3d00822f440288b8500b6154461f8d430ed206443ca80df277e201414e807b185a340402f8c2280b701ac00981af00c62fdc02b8c3d1876053c2a38c3f188a05f42768bbf00b630d4362814480b701045e886f918de14ec21d848d00b630e203dc767207a1f42035c013187601045e88bab00f62efc06b809500d501ee0318bf7187601440be8b95187e0ba497b401397c60d0c0318bf700822f4406d80430aea15cc38a80130ece1d4c3b1809f00c62fdc0208bd101b630ec02885eb0c9617b46a1815702b240143d284e280c730ec0208bd1008615d42b9806317c6036c5ca8031070d018e02a8c3700ae30f41fe8063091a3d7c2ac8c4080c701045e88175177e035c01980430aea15cc40f87530e2a05e45ca93dd010a4cb45d5405b8ae615c415d405780ae2fdc61d805b177e01045e8806301b6080a031cc3b00ae2fdc02d8bbf00f62eac03180a102ea0d0c5f1406380c63102050c04117a2010c2ba857309161d4c072871480f730ec02b8bf700f60394035c0bf00aa30dc0208bd1008601442ba85730e2a01ac3a984290856042461c848d21b101ee02d82f3177d016e02a8c3700822f44021803301ae310402d848d0922018c61c8bab21b202fc214809500d715d42b980a080b731040208bd101ae00cc1f880430aea15cc2b8881f00b61d4c61c8715172a02140438bab11be2f8a031c055186e01045e8848d09224ad461c40579876152406483f100aa30dc0208bd100a2072c3b287bd00ae30e43b6842921b212341ec8b9480af15cc2b88491079501562b9856f00aa015c61e83ed0761015e02a85730ade015c62183ef0761016634c84de80af1b04622405580aa0fac61d405580aa2fdc0c980370f4e015c61e804117a2010c028806300d60164611406b80822f4402180510f4e00dc031821700ae30f40358bbf028e1de403d8bab1cba1004621957300bd01ee3da873325ee2e52035c0370f4e015c61e87b10ea201045e880430aea15cc06b871100f601ac5d58095810a2e5203dc055045d01ae0208bd1008601440318059184601ac12c8c3480d701045e8929f05ba017e12a8c1480b3089c114805e80af01545fb87a70e9e01045e88057177e035c23e937e80af00dc3d8805917c601545fb87790fca014402b817d187e1514824405980822f4402185750ae6016202bc7b1006e01045e880430aea15cc23c8c3f02fa015a02cc0db06861c4202ac7b1006e01ac02a8c3d08fa01645df40558f6a1ccc61d8055019a2eac9c08b9480ab1ec401b8c4100aa3092035c7a70e9e01045e8806b23822efa035c7b1006e01660208bd1008615d42b9817500af2e545f1808701b61c4202ac04117a2010c2ba85730332068c5f18bab01b601ea020cc41008204f402b8c3700aa15c40cf8121222e45944ab8c39177e123461e83e71baa4b44089404180ae30dc01b85750ae62fdc02c806b177e31040d981ab17562f8c02080bb0112036438a873d256501ae02c8bf700ae30dc02a85710572123462084a9036606ac2598c3d17562f8c61c83ed017637543d792de80b32fdc02a9117177e015c61b857100b230f41f6847d022631043d887a70f7a1d3c96e937f17c603547e89041091a375461c405980aa016202bc05518760254035805717ee152461e805992ae310202bc05717c6015404a9117177e01646118b8522ca43f401580290046039c0748c4301da047c61681ff0eea4d343a580fa81d3025402a9165091a04f402c8c23187615cc2b8856f04520fcc31485bf10221ef462083cb024230e2035c055012a445c61d8059184615c42b7806b22ca43f407380e90faa1dd408f8c4304520fcc31485be823f008c014802b177e2e140768c2d03fe089c12b934d181503a604a805500d643f40738023005200ac8b2805717c6445c5df8b850e9603a462180ed185a07fc9a680fba58e302a076c46f0d6103a63f4809500aa01ac8b2848d222e2efc0198059184630ec065805104520fcc0d384d1187901ae04a805918462e145fb8385071a30d46168c450d5a4c8202bc055012a445c5df803300b2308c61d80cb00a2015c8618f731fa22fdc6168c3d091a152411383f100d61fac3f487770f66065c7f98257024a30e40228c0b188630540ee9300812b01646118c41033e06d404a8bf681cb00c45ca4095870a30d203dc0890e2101ae02884d080b3016403d806b091a2fdc61d8c3d0a920fc40648c3d111a2fda035c05917ee30ec03d8c3d0a92032402a80510aea15cc15c8bbf006602545d5804100d603540728be3011203a2035c0951756010402a82b9177e00cc02c8bf7187601ec61e854907e203240358c2d00a247d40288b850e4e088c10e8c0b1c3e305204ac05917ee)) (q (ReplayFast.packedGroup 6 0xc46cc80071ac6049c0198043009a1b1c0018ead01960fcc49b4029806236640038d63024e00cc0218e7320f6013c00180cb044e3fcc1f980b51d59003e74f80311b32001c6b180d7024e37cc0078ea91a861d943b387510e8e207c002848d0f220212007c00f1b7a3a7c6f980c9006236640038d6301ae334475584ed00522edc1c58e8f04b206c468d80530a7210a4975873f0e921d5404a4053806236640038d6301ae049c24684a502123a543ab803587ca1f02014ce9f006236640038d6301ae049c0198043029a1e443638055021612347568e9502121d5c7f987c1042e08a468d8e5d1cb1003e00381510311001e74f8029001e001c0c18eab0ab2227a014c00703063a941f88cd1018a150c02d8dbd25221ce43eb8457085200c46cc87330eaa036c00792c91d2a4364213400f800e05d40188d991b7a036c00780531d26123401480351d4a0fb40188d990a861f8a01ac183000d00a60078ea500a63a4c0148006801f135c00381751b7a014c7498037006236640218c4719a23aac485800f00d639cc01a9291025638ac3998727009e089c0014053800e014c02c805d8ab23aaa02ccc47000e014c1fe814300b23aac24f805d00564efc3418dd71912002c124405d83064f2434089a5298e002202dc175000d014e02980070306150a029c0311b32001c0ba8dbd1d4a12347e48e9e801f0fb41f18ea5094a3a52003cdf3000e003c6de8cd1213a00c46cc812924fd003e0038ea51d5637cc007817d1d52151466880c100623664094814f039606bc3b393471a35003e0be856d000f001c74f8df3008a150466880311b3204a40e58767207a4a8a003c1471d5600c46cc8df30252010c6238e9f0192001c32c8661093e137c45e83e107f210047498e951d5a1b2c01b839900a6003c7154007988e001c7398dfd0d660b1a003ce9f00ba051c0188d991be604a4021800709be22f41fc84011d263a5475680370456016a003cdf31d3e032402e848d000d01766f9805d1d52151c74f405d9be601140a38eab006236640948c4702fa042c6de8e9500ba137c45e83e108023a4c74f8ead006e01dc71580531ce608ac1c683830142396474782db04a638f202ecdf3006236640be8dbd091a038c3a9957f19a1001e0188d990252001a029cdfd23d5006e16980311b321b1c7ab801a808f00c46cc8df302520114003c1cb0ece40f43b2875124ee001c04b8cd08083436441f8f07234249bc648403d81920fc444640319d5600f40cf80531ce6018c6de80310ab212a445992c51ac604c48528e95008e3a7c020805d19a10106739821d044e08ac11180411c7a39647568e2b00be3a4a02ecd8d206e3a4a018c03100af01ac668403199a2014c7398ea50272018c6de803d00ba3a5425980bb115e358c74f8057006239cc7528139291201ec95a80412136346a02ec0631b7a021c01880531ce63a9402e8bf9233101760318dbd010e014c739803d033e031c02e406380a639cc01e914925b605d424684b31d4a355c6b18e9519a21e8c0bc8d1b1d5202e423d8ea51d3e150c031866c80bb3a7c020805c80a7014c7238d1a80a700f43d18053115e03342aa818e819b387401e4053807a014c70e405d9d2652247194053807a1e8c0cf8c47096a194c09e92bf0aaa145ca53818f00460b1a01ec053213a00f496d818880a703346f980cf1d2a014ca298dbd01aa037c68d85f3025e358c02e82b881ab37cc066805328a636f475281370fbe06cc7294053819e3a540668df3008a39cc09a80e51d4a02ec07381b3256a4e8474994891d3e334406a80531235039e0728ea5017637cc0668045088e03546bc8c5881cb37cc7398135019e3a5406692db1b7a1f7c06fc3f903664aec01592c4819f039473980df25b636f401e8d631be604bc0a0804524ea072c83d87650ed21cec7e38ead1d3e100411c931700920e3468d80cf1cb1039606f92db1b7a00f46b18df3025e00cc02281cb0eca1dac39d86c71d3e3ab498b81971ac208a468d80dd9c7a095472c403d819a311c06e8d7905723a3c1698bb720963e044028e3d053a0b0c74986c71c563ab42c0803c81bf03346f98ea5026e037c09d93a1259606cc3ef8dbc81bf3a941f38df3008e033402280d528a6062206acd631d4a0354a4480df008339cc111804081bf3a946b180331be604dc98640d59be600cc739838d1cb204dc7be8e73043a38f41298c588083010471540cd89523a942598e9507ce37cc2468045213a2232063c13b01ba311c10e822b044638f47568e2b0b122eea05dc3f11d3d028606d80430192480204ac005010b36646f98e73026a0c3408340419ce6311c10e8227045638f472c80411d5901ee0238447256a3a5201ac12b0086088c01a81751b7a33445c9806b818a3a7a02ace9f07e61b1c756404581823342000c14901a21edc0008ead02c606b40058e951d263a9422480551ac600a623c81831d51000674f8cd1000238ac0228d6302ea36f4043873525e500062d98cd11d3e013411d806b07ee00041618b99005247aa035c7b70e6a3a7c66880c5009a0f8474a806b07fa3a4c1cc83b10afe24a46b185a9252201ec754406b9d2a01ac668407b82f236f2035c7350f863a7c06292911b7a018c89081790a85018e214842b265a346a000c7b70e6a03146b183f907ee3a947498001012d) (q (ReplayFast.packedGroup 6 0x34dc6e4800307ea00dc05e80db045242c2044c149025a041402690c107c20b4c1848bdd021a3ddc3a987570eb61d7c3f684cf01123bd47668d371c5e08945c540899aa63704693818101120ca474c403d8262385c776848d11e600f477241319b5e067c779412b81b241dca154129939e0d744f04127857e534a092c51502d5048e36b8c870bf904864ee89e913b601cc4ef411f852e13e41a3841908360a64017411da8e2053a01ac491006904560a19015049d044e144913727425002088c31b02220d6489b411182220b245eb811309be09e430c85b082270c6c08882c90ca21a6c34186cf0c66093a088c31b06b22302085c285109e2134417871b29e9042634f870b0a3253ca083c2a122e504067a08a0081f71c2c9cf40f9940e070c08d4035806a481c6b640edaa3e4e92056ca1b13c201544e7404f8d3202a4027406986e23f34106806902ba02b4793400980d20022074d3ab029d039e04c8a6e80ef113c217842d00ee4b7a072c53b1c31038e6a385fc81bf054490b40dd82da275a05fc141017d035e65f902081ab1a6c36b868317460e7c90f40cf80ce1af2066cf03220a1caa063c46108ce2942062c04b04b9030630c863a817f442c34d8e24817702443858a06817318bc09a819d0f7502dea6a94bf041e315a05ac0af15c9028e056937881430dc4a124033851200cc7f18efd0426047418040978a020176a31805c812b0d640004085874e00ba041c31b03da0d6412d407f8c22193a03ec70b268501ee1ac8079a7b2088203bc23f2b0618aa036c06d157601dc55c864900f901b64e9806d230a2a92036c07900f601b455d407b953619dc03c89d303b62a3ca388aab063a4f3453f4079956601dc3248ab880ef274c03c8077157614cc55281db151e14845598073153501e603b8abb0d2a3f9c4e9407780ee01ec53f8a3500f23b4a03bca9b13a601dc41d8209271e29fa03ec06d156501ee03d884d0e36472c51a407b93a654741ad901a80f320ec03bc6091e06274ca8e835b06be29fc03b8aab037e1ba43458aa480ef3c0c7ee8077151e3cdc2818a9a80ef3c0ca5a8aa513a654741af8a7f015e04547cb8dcf1f1101b603c8a7f00da01ec5558167082a01dc78f8aa515361a2c282895f00b62ae43f08f43078254dc29589d280f7274c03d835b04162a6a03dc079203629fa036c07914fe2a3c0368aab0a023ecca3b8ab880db01e453f85410dce059c036817280f3274c0368579155501b60368505153501de33b8a9a80db0584207850b24ba43c454d8aa508ba19dc34584c700b24fec241406b89aa0142031ce551b610186191810117a9017e5d881ad21f5017630084050c161abc227823f2a0e10bc216854b0a9e08a405e83e903f9016e420884f1e1d01663ec87db1e062104787401f8daa007a02bc2a3024501561b182870d1a20d2029c68b08ce3cac41d86e30bba17847d6405183a2146c1d2404f8d06097a023d47305f501161b1892680830dc4181403385120af2018c22d0d0900a603c8c7a8037028c04d4015846e48fa009c69909b201f40889390801f0264513400b991a196c331800b0d95001e34c80a90d990016200806c8003015c0028ea5006236640038d6301ae003c74f909d0a86000426381791b7a3344814848a800300c46cc80071ac6035c09380f7000a3a940188d990026124474a848d1d3e3aac1f880071ac6049c0198043188e1d2c7f980011ce608741158e3d1d5a168c0418efb0bf900060188d990086001c6b18033024e00147528e9f07e21d2c7f987450ea2004c2488e95091a003c84e8001000608a410d8ead1c7a55f47ab400f800a3a940038d63001e00c46cc8e9f19a20fc402380151b7a006c39987d325ee115c68d84292659006e0028ea5006236640038d63024e318200ac0d7252225ec24540138062366400391a71ac5003e0028ea5006236640038d6301ae010c007801325ae3a7a009c0311b32001c6b180d7024e003c07b874f0fda0014752806109a5003e0028ea5006236642488e95091a001c0209488800b00c46cc80071ac6035c0938013001e150400a8df3008a006c7ba81cb0eca1d9c3a88747103e4a7c002845f0cfe0a0c18792491ce61e1c36382ab044a3ab200dc00f002a37cc0228541006236640038d63024e00cc021930d1d3e003c00a8df3008a15040188d99000e358c09383e507e63a5475681cb0eca1d4440f929f091a006a00ac05d001f3aac00780071ac600c46cc802900c2013c6f98015183e0c4473986c71d5a014410f80dc802b346c00780071ac600c46cc801519a1013e02792f91a36003c0038d630062366456c8cd0809f3a7c064804f1be500a6014804f001e3a7c0188d99000e358c06b812700861ca41f290a51d29013e74f80b7017e51940d18d1a80533a7c6f980c9001e00c46cc80071ac6035c02194fd07ca0fcc1f58e951d5a3a4c25291a0801f3a7c0188d99000e358c007807f07c20ff41fc84011d263a5423b8481009e207c94f849500520b4c7568e951d2600c46cc80071ac6049c00980531c7a1a1403b8e2a80a7049c01995730e8e01dc8848004809f3ab474f80311b32001c6b1812700661d4c3ab87470052358449e8e3d1c560774002829d173100a60628cd0801f3a7c0188d99000e358c06b8127001e3d7c24681090eae013c014919e809f) (ReplayFast.packedGroup 6 0x36e045834d1e823262064c08b069a3d0464c834d01160d2406493d90daa1a0c701824f0c46380414985fd01fe100c06d94bd09fa0c7c0c740db84da1804421883b100e3f74317860b1e122b12064c34d0c021b541a480c91086201c1278e0104da2b04305862e8193022c1a694bd09fa3d0456b80c902362a040f893ed0e163fac0068f4b13b90326a3889dc81170d341a8808b2ab6032451f8f5518050326045955b2a76290c300834d06a2032451c81e11369022ea9d8a430c020d341a8808b23ae0d24373825101b60d6c1b092a7145e04bc37386010a82414451c840b1c024dd442e810328da3d4432a8f7729c245b206dd53b148618241a6835101b6022a097ca3f230e28e45f781e681b743b40f340c9869a0d440458beb03cd023e28087f10e363f4c7dc403f8dc21b8c31f8f0c80070d247088ee10192318c63288f309fa2fec2a0817f030e2ffc6b78ce301b2021c949872f013e1cec3ae803f01b6056427091fd0006080475e81b50a71000e63283852566000c698843d0366023a04fc12f013d036e95a90d9029634c204fc7330e9255c496e867f01b61ccc39787550eba562404f815702b21a4c233828319022684a2b412d8d1e077a094c50322690046227801082432334426834f201a402478e4117a10200ea086c7f10e360b12067c9d7140a283c06e8a36807731cc0a79513019e04840948539022e006c4e4810d0075045e24684fd089e182c300801b022e0d346998011107a0904421883b04e209bc0e387cd100e3cec35783f5025a2fac43c887d229904b63058885139e505480285ef00ed04a628581219c06033c639814f0242272c4e781e3139104860678c73029e006c086812100770cec4ed89ed13e20a1c300834d0cee118401d882c824331cc0a7833b021a113c75b411793ba078c4f0410d86ba04a44ed81e313b9033ea8989d713f228140678a191cf2006c4f440cf98e6053c5028505248e283c707812109de43d2065c36927a502a634a870b1f75022e8eb8a3c808710a4421880f101212347ed89050b6a488440c882927320f1c8f98bde803b010c00e947314cd010e0218aef069a0074533811b20ca0252021c01d1ee100f6443801a803b0a7404d804316ea472c42087891086201c4048aef007a090c12285e90bc60a141a88679130a262400e80cb022e46345f38ab1062a022c06780010152091c5ad80030702435c06c810d0b664e645b7933716e64fbca20846905ad0436183810d16e5045e0218b752396210c403803d0bd2178c0f293cb01960a940f2804316ea472c41d8f3b10821e3c577803d048a0a141a885b323722dbc2da8b730c3e1a5c18385ab1562035c0fd94151faa0b8416f812f022d032e0218b75239621043c48843100e2bbc01e85e90bc60a141a88679017a0abc55881e501174f2c2d98307237234ac5b9401d80862dd48e58843100e00f42f485e301162dcc00e8ab1066a286a00ec08b16e62bbc142803d0bc619e41a88043003a435c5ba91cb108e1c7c420878f0f12090c12285e9130a2624186918d017a3f541c781e501b204bc138826f27822dbc06585b705c20b7c08bc693232d032e69f86ff07d619ac16a94fc81172bbc142803d0bc619e41a88043003a435c5ba91cb108e1c7c420878f0f12210c40782450bd2022c558830d231a02f47ea915b0d220e3c171812f05c209c48cb84930b6e1662045c351008600745ba91cb108e1c7c045830b0722071406790b716d63d140bb408b8d36010c5ba91cb1086202404580cb019f343c38740cb8d9a1b4434085b327322dba045c03d0bc6010c5ba91cb1086201c2f481e50236419436885b3279500760218b7523962104421880715de00f42f485e3050a19e41ad80d7200e2dcc08b8aef007a17a40218b752396210c40380d70bc60d6c8038b73143621043c4827f02062dac58f823f089e18ac1c0801d0b662f9c6588b6e8087010c08d8aef007a0c34558906116e60c2c1a886790bc61b7c4208279050a0a74a208b5b049e02a404582f51435022e34085cf11f5010e1a88679007a178c36f88410f12032c577403d95de00f43d08843126a472c5ba8351025a0d6ca6c82790c320a743c58f76807b2bbc14283510cf2201c01e81e5019e2dd430091cb066e210441d87891e7646345f382af126a2ac41858315070203641ad869b1436010c5b98607267218b404585b30b6a05645b787610d021d24365906501ed033e4078351053a04c4802893515620d6c13c94d9204e286c0fd8ebf1eee029c0598b1f0b3a2d6c12783bd0d02173c0674131a026211c3248b6b1fae046a01ecaef007a24d4809884723962dd41a8812da10a174a01ec80715de0a141ad80d7143641b45ba91cb00862dcc01e884080871804803885d008500f68e5883b0c02201c33c9339080604b458f824d04da00f4211412d8206045e5ad810da2ea4fba065c2ff17cd02f6141943c811304443874035815200d477640438c162c7a01ec23f0a1a2daa011c02b0046045c48f40379012201c2c2944927d100d601a81c511e500d601b8e17007a041402180d1047a23c40d181a907f63b5c69b80351dc9010e01e812d091a000c77280cb1de6068c0cc8d371b925374ac44037807a041434c848d0da21b2432d8683130235543408f071c2e068c0cc81a5011204b40218ef51d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x53c8c488410c4620ec7ee86d5018a27dca2089ef293603cc4f840c9880617f2062d3e106e6024c06291d70a710316413821326be0aca00ac9db06be002c049814f13da00548c489ef10761a2c95240938126272406289db019227ec05680188193024c4e480c513b60a1c005870b18e653e47ad89ef0d2617144f885df13d903164f680931392002c32489f90cee553c41d8f03274e02a44fd4093a7fa024a056c67713d9024e04982b113f5024e4ed835f012627c432489f9001640044f7868b1b4e27b2049c9db012626dc18d8359015a010c0894093934e010c4f740559e063cec7ff953313ee0d944ed4043802a010c80080c9012603144e5836113da3f6402a80c0818b005402190010192024c00585030252070c41d89c91fba3c0c5e183610a1e1a3437589db136e179ca9a85068127002c4e7811b0cee507c07a89e080ab1924426871b0016281468380311371010e06480550016024c02189f70b4e280a021c09300aa0b4c06293370085031600581c30182140c139408599560212049c00b00aa024c0e1859313da02b4094829110763c0c0ca8fc08127005402a80930a0603d44ee40938b260c9c8c380ac8087015400a804301a2280404980c481a3010c1af800b18ba0342021c04327fa276a068c0c90016421442188090cea180c02a82d3002a27b44fb93fd0a06276c274815502a6084c183861f0b662fd42c283ab03ca1c64a10850d1c9e30740978293052a2e3a064d187002903164fa82111449030600581c30a0627741af89ab024220ec4dc9085020102b600580ad0386140c4ee8a0306be048462e8101137102b64ed89ed13ee024e3448ddc8087010c9fe89e480870054169800b210a19d49fe80430c9227a202ad3fd002a400400a800b023636dc33b88690c92286200ac01527fa0152045cfff1b8d01560a7805505ca00fc41d8f031fba00540458fff1002551c139408b829e0154172801500161b9c045870f011b0d5c000408b807e20ec7818fff10023ca44ea4055a432005201fc00b2312421450091111852540c4dc4015829e002c00a884d1e321c6c046918913ba0d7c2bc913d023605442358ba31cb601544e54015829e002c00a82e50116024c7ed803f10763cec3f789e10386276a049c6e725521bb40564015829e1b9c00a92a906be2e8c046882301262bdc4ed40b78e1e13cc00040939ffe241418390610b661abc4f4401580163f047ec80932312141441d8f3b002a504c4fb401588d6148c78f801502a224146e8915313aa2e8c4e0409394061f744f6408d80161c6c8c489dd13720d7c466408b80f2002c08d8db7142e3f148c44079801604342bc884d11450196005810d0341018e1b28a0c80bf0d54000404d8daa3fbc38490811986030201ec15109fa4352014c6950c4644a48a8836d0a52045a005c00b005200c601e91228053026c005c0c901160d341a491d7001600a4018801d15ba3d0457d8bf3159e102c974870f0c4a093c2fe8c4b1742096420b40318062013408d85010dda3d044268ad70e362a02026c6770a0a082c0268aed2a062ba43019169223e24143469083042629ea026cdd9280500c60f8820b15cd00a68c380290192022c1a4831b009a13f47a093ed00f2023421394c701fe0a3c45d83ff27a200c40e893f0809b0d241a6808b00520c6c8eb92e90016032402f806306361b0c5d88c99009a02441058a7b296e2bb2031c50d1d860de40e890b680bf0c8428684db00ca06ec09382770491013656e8a77296e2b6a014c50d01160d24076400b8192022c1a4835b06fe0df41bd800b25520a248a2831b2392515407f8213005219240fa829f00f100a618d9145022a376c06d8de880170d2412780b70192022c1a480db018a00a45e4800b05963d9c0f68183044100a606280d1039a022c06480b701b6475c1a8834d06920c6c02f80d7274a140c014804d04aa31da026d39304a20884494815b031d00a634180db009a0c6c01480d1039a017c1ad8179030609449ec82b501263d3c071826b2516066c757806281c717d42fb80e280531a5c2e580290d91038e700802b009a0c6c34185fd01c6187c482813101de4bfc210413187fa1082077c02b132e1b24077869906260f7c2f24093809604c4049802f07721082098c25d034631b2062c08b019202dc06d837b06fe0d246028de91e82094465393d912522eb40c48d0302b6031206dc2790e1d02de1bd837f23ae0324045834d0692074428694c901b602dc076cbc900f502de38681d10a1a0d6c18d86c301ae4e945d880910a060d840768e15150601b453c85b50a36532c05b890481b737a470b831b01ae140c9d240c9aa76036c064834d13d1036e064808b069a04c40f08acd28e23d0457680db15f104c6a39808a825f11bc025866681d71414280811a81b72fcc56d40c98192022c36a834d06923d0406d80eb03e2113c0998ac081d74f6436a868318e64fb4385850d1fd603aa06dc08b06924f6436a868301b631cc9f6870b0a1a161c075c221001a03fc2b2818f0df603aa06dc34d01163d0406d80c90daa0d24097844f026204ce310840b28da22ec222825d049d04c6a01883b1fba14148eb8f4115922b141278f0904da100c2f38421231e22ec2d985b51a6903ce07985fc825f475c313881d15ce52f441d8fdd029e078456395072735) (ReplayFast.packedGroup 6 0x44340a880d100122faca8d8a1880774bbc01d40a980aa00ac00180710a0a00fc41d8fdd29360dcc50c92ef08c201d67dc800880ab00ac00180710a0a00fc42087e10fb6002c01483270cee283c067845f098e121c078882706e600b44e18285288228a477e82b30782041424c402d86b24512015c00300e2141401f883b1e763c0c01487ef1459000e01480710a0a19dc0168055000600ac5ba400380e2150402a802d0152118438780290a0a19dc00585791cea00045b285e1080610142638e0f201653ec5978abf038a05441b880b31ea2000c0dc91db00ea322a054c46100e2015401485050cee002c2bc86e1108220ec7ee8fb9165e02bc08182cd0c09015602a83750d42078401680710016462442087e101522c7499f918516b2131c5bf8b711dfa0acc1e0810508be1262054c07108c21b5401486770c46032473a405583c200b403885050016462441d8fdd00aa02d4557405580e2078401680290a0a383c8c28b591cf22c52016d4710cee01c4282800b0dc221043ed8029005a01545b2807ba116548202ac00b00e215042358527081e02da016c0710a0a03a2015c00b01c61b82014c00b00aa0544015802d00f600a44f4407b815200b601580710a0a19dc01689e915da07843708acd29d220ea016c01b005701c428286770dc2210441d8fdd005601ec01640c5815e2de203dc7e12a1601ea05ac4611f722a42016c0710a0a19dc4f48aed160211847dc925300f202d4566402b80e2141433b85410dc220ec781805502a203144f48b0110023ffc5418b7906e22174020861f271200ac0168122818b01c428286770dc220ec42087e100f63f3c337952280f701ec51640a588d63be202ac0a500e2141406289e91852210441d87e100f628b434a836d0c464b3c02a407b8cee010c507845f00f5031605280a980e214142a0867728e21b8441d8f03018a2c044008fff15062de442e8041159a3cc457240a580e2141433b80a514322bb4370883b1e06006c5ba836b0a8220047ff8aaf16f24544148941c8037188c00d40a580e2141433b94450dc102462ee911e81030d640e980d480f73c0c3458fe9019a20047ff835b0502275c24e8a2880e3035c03d80a5015219dc005809101a61b7c41d8f0300e2142427b8161294202040768f31159a0d7c80f9071165503b60058ae506be41c480f8b6280e3002c33b86df10763c0c7d280ed03a24eac077850300e22b3458a941109d103be13f8b5881db547c7988b1c81a7035c8c380d700f64fd430180d70122002c03d80ed01a62db407a8f4115da048453240d38c0617742f181290b4e20ec593900f1e82034a076c00b06be03b42d380f515d903b6a858acc8123002c03d80a5012217849fa801d1ea604a2048c07b014a02449fa8b748123029403d809117de2cba048c0910152074428f856b00160744000817f27ed02a69fa80a90a060744a8580ed01de02445808e0f00d62d92077c00b0a0619dc0e1951f003204a45668ae51076147c0838dd281db002c2818a83157e0d7c0e1951f02522a44553883b015e3c0c7e08abc815319dc5ba8aaf0032542c57640a59eaa01ee052870b00f64e7c507407b80f6029405489e90e16002c2468827019d029603d800b145a010c89a8a0f1076547c7818a191e620b3c004407b8a06286405285031432400450789e900f6270c4d38285145a31cc9ef85c506b6054430d91530f3e28a203dc503143201ec06dc70b1f1901ee4f4850314321b5c27e8677145a00644eb8bd308e601ea06bc0db0016035c89a883b023a3f7406d80d716d2053c0f080ec81b7036c57980d716fa03a6005913501c726ac41d40db81c62da400580db16fa1c3c000835514d6143c0748ab481b7035c0718b69001644d441d8fdd01b6035c278814f1bbe03b67e18b2281b70dbc0a740d78a062da407180db01ae140c5b484fd15e603b45af932b294503b606d88ff1569038ea1c809a81b7036c06b850316d2103c36b870f0dee17f206dc4fd0a062da406b835b01b62d7c0a7947106ce2df4579800b134e00041ac8a6a81b74cac90c8ba316fa036c57940d78a062da406b811d16f9035e2818b69081e13f406b8af30dce1c3c31c800b00020d6406dc12114d5035e0b384f881a7026c56640d18a5e20e2065c1510c6d01a628d81d106e201a2062c36b264e43d2056d23b097101a614480d302321a9c7e6806904620c640e084c3097a029c7a340ab8d360c1c52b9091211e099a049c14f0a0a281a02dc171023d0166005800080ab032c01d40339c02002200fc00b2a9d002600f800913f5007e0058093029e007c4f6940310763c0c02a8db28013002404d833f0011007e049814f13f200cc4f68505008600fc4fd883b01563f744f88f090806007a019c9f913de27b422f8093029e131c01989fb0d1602b4282805b0fc2125c1e080592a420ea482f835313ea2e244fb4033812600248408fef03aa360a00ac623022d00260058093029e27b48c488410fc21f6c2828677002a27ec36a80c5136e1a0c00482d306e600cc4fb80d113de121c347821481a31b541b9832527c1002606289b7002a27ec3118093029e27b428286d513b62724707869513de0d642fe8411081a4f6400440c58016024c0a789ed2312211c38f88410f1219dc00a89fb13b6031445089c8818b27b400582850126)) (q (ReplayFast.packedGroup 6 0x3c7ee9463001202c47d5803317b6031c04240338a7631b2010c00b000200440c2818723ae05fc27e814f004214ec0728dcb18d633ac6ba81c9038e0364043929323261ccc04f85790e9236c450880f7098e003c7788681017d008627e814f23ae00fc0218a071076286c00ac4611fba3ee4019401180160252006c0211c06002c080803d0dc220ec7ee8021002a0d74008832700ee053c00681090e161434744889301c6490c004841f012236bc77689bd1376123c7dc4077802a040401e835d00423c4c41187ff0f961eac00880770126044c431886500161b8441d8fdd00bb1b5402e803281270054080835d1e261eac01e800b0dc221043c482d880ef002c37088410f120b644de403d8202005478987ab0022002c01e80770a0226f401487870f123cec4208fa3200901de01e83270042040400a835d0022053c08480e3012226f4a8089ba807b380c010c101002a002ca0f8021142229cc22f8a06804300541ae81011e261eac005941f00222714186838f04da0a1c0108009007a286c03086e110821e24a268be680c3140c503403d9e3e00f47904021802a0d74080800b283e0a1c01090010126037c86a4021802a0404005941f143639e45034015802226cc00a89d9134e010c4e6401582260c9c03089cd0212053c00889b3050a219c080800b0c02472c01088431076211c00480150f9a201c79d871f0c160d6c11f90d7126a09c42f7830500ed018600889b300c218048e58021108620ec00487cd100e3cec30580150c460d6c49a85ef0122053c315844f0b6610b41e083c526aa2752048c6010016040414290d702a2472c423871f10821e24008800d07220ab40e280f100f714340c5406182020184004807b01c6053a03dc31d1c06273a030c6d50071004600889cb00c2273c230800b0202024406d86e110763f747dc80210011018600581010022024406d86e110763cec3418061139a253c195828102a20ccc010835b00290186030814f00160404008809101b61b8442087db00f6272a030c01101221b9c0308f8c81b7272c093850501b6053a048c0111396040419392a913b2010c4e6951f139e0244a11814e81231a2c282809115fd004608083270016507c1ae828723ae00441bc8a1b140e11842818f490d2228ac1ac81f7000202ec81d80468023002c1ac8001024a04048eb81270dc220ec79d90050bd202d4005824f004209b4008412580160492093c00b05ca049638580948203048c33b86750201048e33b8e28823f010c05d40fba30e0022063c3bb005d01d601c94630011003607d8f5518e61c2c449854101c6006c72885130a1a01d408d8601061600342cd86810ce61b442d9801b003e210c0638dbf006e01b2063c30d14ba51d451e4075861600342cd86810ce61b442d9801f00b2210c41d880900ea0c54186806d27320a940638d71030205ec7098ce924fe3722063c6010a0600dc54340759fba031c03a811d8a0626e208bc4e10a0214f4779400382d2000a026c04d000504460888002822b1c84001404f809e000a089c3a10005042e3139064820f09940014047808e000a082cc75000503d6236800281e7231400140ef981a000a076c27b000503a6571800281c7192400140dda9b2000a06bcffb00050356703800281a751cc00140d19fde000a01cc0390005033e2e88002819b418400140c58b9e000a05bc5c9000502d6384800281671c3400140a98c66000a052c6310005026e30a80028107176400140818bae000a03ec601089e41ba008c14f00220022018c031013501ae33c810a80cb1c2c9cb40618e1655b202dc70b19b10156005881480a7002c838403b80163172011c6a7004500ae1aa8060802f002c00b402986962282012c0252951000e015803b0052000c7d28b0a805300ac029803b0016000c000835906ae296456d802900d62cd2014c6790052000c4d3950116a6290454e405380a603d401d40538076000c502800315b601f4029835f1fb1014e001884d06be366c46681510c6e296201dc03b0056461401d802b0052000c0f88b5300161adc0868b0b109a3ffc062403b8006281401d93cd00a500ee0018b3500062b6c01d805303c2000c5858029063a19e402a8f411695014e01d80290a02014c5b2857900ca2b941b0815f1a25014e01d80290a02016c005805280b7000c5a940558006296201dc00303e100a6005803b00aa00a4001802b08262d4c400884d0e3605c4001836b118e016c52c84fd222101560158055001600ec0b093f328e21c3c04a405580aa00ec0018b3515b629644d3947116a50156001811b00524004005802b01021c3c000827500062d4c56d895500a902068c2802a80ab059452c4029800600a401d8a050006015454e8b5317464eac52c8adb00e30d7c09040558006029454e4029805200ee001811a8053000c54e802900062d4ca38802b80062812014c003166a1b9c014870f2aca281400193a9024a2b6c4d3816101062962014c003166a002c000802b275200a2015c00b00020d5c0018b3515b6269c0408a5880532b6c4d3835914b1000e00180710a0a00fc41d8f3b1082002c44b889b00520c9c33b80a901ba275c8868f8f050e090c122802b1452444c230846508c64e0a015c0030056015431180a9007601c4282803f10763cec4eb802900160c9c06e8f8f0bc6) (ReplayFast.packedGroup 6 0x2a4a003c371006e0dc400d8579050a002c6838679165a008c003812d162d001e59685011a0e20ec30080250bde0cdc0a881190d360dc401a8099030a2ca40dc8681218e029c0338006804b180499c832d11522c32011c5010016341c41d8f3b1fba0a1419891531d8617bc0c281871bf6334c6b28f090cc9006e0058d071086201c33c8601164a18241af900700a62c8200bd1d70016006c0ed803f002e008c0128f5514962b1c33c8d07050a21041bb91851622119ca8093ef151a2c8441382b3021e0082012c1db004a2c62011c017007e006c8eb86010c16008c01388431082211c40387890e3e3d5452f8ae70cf2188c1bb91851c0a2d5420180291552401c67a8b66804f472c7aa8a5e80473d5400b860104c5005e8eb86010086182c227801710861f34403823f04da009c202842f013a008a013d185004d005e0758016804f009c021844f0c1600fc8eb800b14ba19e46838055108609b43e68e050046100c6f040278086475c0134043807e006c0ed91d70c024614702840d00862b145878a49050a19e490e8841108e1e2438f802915164e2408d81d91635010e311918503b61b5400586010a021b8c41d8fdd019214048018f09160500fe36a835900b200fc27e93d90c460a4c07f8bc911d6063a01fc00b0c021b8c423871f06b21a5434186d527b2188c127829304da2f24070830b285d00f61ac80008073056c13e4037860e176c2e58067015500ce4bb80dc805b0c6c14494190221000681d800080571804280808f089e53ba013c073023500967aa800880472e941bb8d4c80433bf418385a30bb63fd49024015837a0022007c51b05cd00363048f1b07260e3c05c8ce68013005406a8009002a038c0a7800d067600fc41d8fdd001e27ac503801d0db201d2007c01501c6053c19d803f10763c0c0078123001a010c4008fff00460084929808a8047008c4ef4009802a038c0a7800d00161b5404d80b501a203a401289e513ba4214282883b1fba475c4f08fc3006641140044025802a02d483f4015802a006c0128027017640ea013c01500160232012c00f0016010c091954f004e20ec78193a70049009e9fe8014804b52d44e640158c02003c006800b136a19e400a89eb0c12184c0124015801a1b5400a814f001e26d48e588450e3a20ec7ee8843100e1f3443688711c0638044f0809700110056007800d136a472c423871f10763c0c42087890cf2002c00a89c7231a4e9c18681e513d631cc1ad9295071d005600682b113d6182400789b5239620ec781800d1f420092007c00b001a005401589e5210a210c33a802713d61b540078601005a380401b8008805b002c00680150056279484288450e3a20ec7ee8843100e1f3401389eb001e21b443886830b6616d4482861b26aa4f14016814f23ae2784280805c805b1c2c20f926e8057003400a802713d600ac385802d0b662ec2016c14f001a005401681f7120900b60068015001e181c4ee86770a0a327c8c7402b801a005401389eb0d2a003c300800b0002277433b954f1086201c01585b30b8e24143038c9f0c5900ae34186cb057e46e2013c00d002a010c4ef868b001e002c4ee867710f5003e0068015001e00844f540258086277a010c02110763c0c0068fff1002241406689c68043038c0a7800d001646244ee400f801e002c07180b50002013402780f501d90056010800b06aa000405d811f004a005436c802b00ae009c08d8a090cee1a2ca48835b243e38fa013c00b06aa000401280210176047c013908502524dec50040278c1220ec7818fa1274e48d44e6402581c60082011c063139900860058021003640ec02f4021867e0d54005814f002a0a2c36c800f0d060084464802305ca3a9a011cde70a7500861aa828b01de0d1200ac24b001f0054a1c8021029e0054007833f09fa00fc0218a07224a20ec00e846102a23f7427240158042003c006850b13c2003401186d5029e13f401f89dd002a20ea011c00d008627aa010c00f0042003408f804313d6209c0844021801e002c1aa811f0001003e286850b09fa0a74006800b029e003c4ef89e1021a1ffc013803f13ba210441d86770fb63f742438f8520061024095400f86aa000419f853b224a05f40bc8e370d8a3502006c00f001a008419380bb018203ea007c00d004600848eb800b003a0d7c08f811b141219dc345949101c50036011802123ae003481d8039001e009400e400f829e14042bc803f140e210433b84610fb640bc1d4848901e200b400780c5022900e601080232076053c8eb803d1436140401f8a07107611847ee8fb90072002201ec0210046475c0068025807a010c04440238042475c00686d50e160dcc9f086231c0217f4012853908221034025812f0186389c0114033998617f2010c00d104e00cc03080210016038c1af8dba80c300cc8eb800b00020d64038811d137900ce8eb8a1b00c2008428691d7143600840058001001a0d644e280332222284441d84d51fba159428b80091f8603e2019c4670016271433c8285222221049f78a2b266e003a010d1d7002200f450d80330042053c7008116807b053c1af8579024226f2019c02123ae0b94634402180160004008814f23ae003427e817f030e061401086550cd22f2c5f68c05174203640e481c72526464c39985790e92271407b91111076))) (q (q (ReplayFast.packedGroup 5 0x3e8eb8017000e00744878000801b005c00391d7003a00043008bef0002475c00b8007003a101400580052a9e20ec7ee88410f12210c403860114b6256454f80bd001a07c411f86af0a0200ac03e827104de139c1fa8bcc801b002c002954f10821e24003801714b62a7c8c681e523ae007404c8b4d03a24f045a8911922ea003c59b4007a3ae000400280070016553c41d8f03274e3cec300800d2a161fbc71d400d9e063cc400585a720a207c454a81d1001d001e005954f10763c0c79886012756001c2d39051135607c413f8ad0800f4eac005954f10763c0c798800715be010445140078016553c253883a800b542c000800b0c02190400292310cee005c003835903e2016433a800b0c6e3d040a8806500fe3262003c00b0c02190491886790cee190c31f86d3114e28ec4f38a5b11560744286835f247201fc1de81f30f5220840a880a3001a01ec136824d03de109c1dd802f01fa505c02440058cee475c08d4001a3ae000400391d7002e000400e800b2a9e20ec7818015000a0d7c00d885d2756228a00dc01723ae000400e950b197d0016005954f10763c0c9d386011f32014c34582a9000a02bc5504015a3ae005c000801d0c12002c30080072a9e210c41d88071e064e9c54593ab06e22b141af8053200e2c6a003c6770235001600586011f22014c556400180023e9400b80070036293c33c801510762104000805b161a026402c84610a062ca41ab8acf050a0014286805118ce2c5c924944115264cdc5964005959e0a1458687db098a120c1d480051526444c0c68b2c800b001459681d904fe2c5a002c37127720c1c01082130bb6001408786fc8037001c000805b0021005630082c11619001e000950b00360dc401180150a36009400380cb003d00963048601104621348038024803f1c6c81191cb148d0056000801b06e2074400f80150c6e3e0403d401f8002006c01183712a1618243008151000e208c426900704fe0092003c00b1e321c6c00f8643000e0d7c1994025a96a2b0c5ce8b128047074401c93f68037542c0008fa503a2180400d82c12a3e20ec78193a7001e2a2200dc01b02a22b0454389550c6e291a00dc00b00362b040228a868037140c4a884e9109a4e9c53a400792a22b02000d50b0016180400385010dc620ec7818843100e000400d860900f211c49d3833514ea02bc53c401b802e40ec000829b159d001ea8580172076000414d8ac68003000400b903b0535000600b800b00020d6400b8007149615e4527400780160a1400b903b0002001c00d8023061a2a4c2bc8a8c8047002c68388470e3e21043c48679289e0aaa00dc35f06ba) (ReplayFast.packedGroup 4 0x40c1308013001e2bd440e8ac703862b9a009c00514da297c2d38a4a801f00140f8800100060044066810304c219dc08c8371292a0a1400a816f001e2c945b5801301e61a0440582a702a2033c6664015850a0d7c9b688cd0d1221347ec8b20802300440008003292a07c433b925d002a04a441d8f031e7654cc51f850f14f9005657380191551004600280010006525457a8ab714da2e0c1ae800f01e607948c687870f123cec4208fa31269003e0028b770132497400e400d96ba269c534400783e200145b5850316c200c457a8e0f156e04445368007019a2dea003c285001607644208128800b044c000c0090c02002c000860b000a553c421883b100e3c0c003938f001a4e9c0078f2d13561a2453b8335120900360038017001a042c008400da3ae005c00e8007271e002c002954f10763cec4218807108200043008add007a00349d28a9f01964432006d38f15ba10147ee860b00d20cd459b801b065e2d42003c0050002005c8eb800b0c02001c00e800d001e00540f89231005601bc3e4845d098a2cdc1e080ac802b001c00b91d7003a003c52d800d0002101400580052a9e20ec7ee88410f1218040e8801509fa007c0a880a1166e4eac1b88add03160a1419780f11f022d4465a82ac803f09fc00dd261166d0056a83827f166d)) (q (ReplayFast.packedGroup 3 0x4009835b008d004e018801b00263f0401d85e3109a29846a28ae88037298c038890480271a24306800b21be00ec8b7400f8cea19e40074011802600540084005800a007200cc00501cd005e00281d6802b001404c4013800a2c7a008c0051651003e0028a6e801b00145c0400780020412001c0090002034c002800f0002000c0038af500221c02003c00d03e219dc007800700322a8c3228a32800f0004003400d801e00040f880cd00260034003c011000d0036000835f0c8e003430686891f822e6c03580d514bd004e00281f10002000c57a8ae12a3e2b9c008c16101ad003e0028001000652540f88011019a) (q (ReplayFast.packedGroup 2 0xc000811480070004002800b0166000c35486c30d6a02dc04080830d8202a40528359051a00240d4802d1a821a9401940058002004c00580b30006001428080b7018a003c370884110763f7400b801500321184a31800d2232004403681070011004e00080d30002031405b80130166000c01880788027) (ReplayFast.packedGroup 0 0x80d5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29766 : (runProg 6 (evenMask 217) (s29766,get4 s29766 0) p29766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h62 h64 h78 h86 h87 h96 h102 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u70 := (R u102 (R u86 (R u78 Z274 78) 86) 102)
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u23 := (R u87 Z1129 87)
  have u38 := (R u102 Z1924 102)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u117 (R u102 (R u86 Z2789 86) 102) 117)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u85 := (R u117 (R u87 (R u86 Z1053 86) 87) 117)
  have good : Claims4 f s29766 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u23 23),(R (R Z5015 u15 15) u106 106),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u68 Z1864 68),Z6342,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u62 (R u53 Z2755 53) 62),(R Z7467 u64 64),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4086 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1235,Z5426,Z1235,Z1235⟩,⟨Z2156,(R Z6739 u70 70),Z2156,Z2156⟩,⟨(R u124 (R u121 Z2974 121) 124),(R (R Z7720 u47 47) u104 104),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z478 78),Z4396,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1389,Z5583,Z1389,Z1389⟩,⟨(R u62 Z2351 62),(R Z6940 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3259⟩,⟨⟨(R u78 Z690 78),Z4634,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1611 32),Z5856,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2576,(R Z7201 u64 64),Z2576,Z2576⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R Z5038 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118),(R Z6448 u64 64),(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1973 u70 70) 102) u104 104) u118 118)⟩,⟨(R u117 Z2846 117),Z7510,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4120 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1299,Z5473,Z1299,Z1299⟩,⟨Z2217,(R Z6782 u70 70),Z2217,Z2217⟩,⟨(R u121 Z3038 121),Z7759,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z544,Z4528,Z544,Z544⟩,⟨(R u124 Z1435 124),Z5733,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2437,(R Z7016 u104 104),Z2437,Z2437⟩,Z3341⟩,⟨⟨Z739,Z4690,Z739,Z739⟩,⟨(R u65 Z1698 65),(R (R Z6028 u64 64) u70 70),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2648,(R Z7275 u47 47),Z2648,Z2648⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3876,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1018,Z5335,Z1018,Z1018⟩,⟨(R Z2024 u104 104),(R Z6557 u47 47),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2917 57),(R Z7615 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4297,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1326,(R Z5532 u106 106),Z1326,Z1326⟩,⟨Z2240,(R (R Z6836 u47 47) u70 70),Z2240,Z2240⟩,⟨(R u124 Z3095 124),Z7792,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4565 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,(R Z5767 u106 106),Z1496,Z1496⟩,⟨Z2454,Z7042,Z2454,Z2454⟩,Z3386⟩,⟨⟨Z756,(R Z4947 u15 15),Z756,Z756⟩,⟨Z1765,Z6142,Z1765,Z1765⟩,⟨(R Z2690 u60 60),(R Z7384 u104 104),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3958,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u87 Z1174 87),Z5391,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u57 Z2089 57),Z6682,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2937 121),(R Z7666 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4350,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,Z5552,Z1363,Z1363⟩,⟨Z2295,(R (R Z6875 u47 47) u70 70),Z2295,Z2295⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7836 u64 64) u104 104),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z629 78),Z4592,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 Z1560 32),Z5801,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2496,Z7132,Z2496,Z2496⟩,Z3445⟩,⟨⟨(R u65 Z851 65),(R Z4971 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z6246,Z1818,Z1818⟩,⟨(R u53 Z2724 53),Z7432,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 Z948 87),(R Z5021 u15 15),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u53 Z1891 53),Z6354,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2808 53),(R Z7474 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4092 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1265 121),Z5455,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2161,(R Z6748 u70 70),Z2161,Z2161⟩,⟨(R u57 Z3010 57),(R Z7729 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4405,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1393,(R Z5712 u106 106),Z1393,Z1393⟩,⟨(R u78 Z2378 78),(R Z6965 u104 104),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u78 (R Z699 u70 70) 78),Z4647,(R u78 (R Z699 u70 70) 78),(R u78 (R Z699 u70 70) 78)⟩,⟨(R u32 Z1618 32),(R Z5958 u70 70),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2601,Z7229,Z2601,Z2601⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R Z5047 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1977,(R Z6490 u64 64),Z1977,Z1977⟩,⟨Z2878,(R Z7525 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z316,(R Z4274 u106 106),Z316,Z316⟩,⟨Z1307,Z5481,Z1307,Z1307⟩,⟨Z2222,(R Z6795 u70 70),Z2222,Z2222⟩,⟨(R u124 Z3083 124),(R Z7765 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u4 Z551 4),Z4538,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1450,Z5742,Z1450,Z1450⟩,⟨Z2441,(R (R Z7024 u47 47) u104 104),Z2441,Z2441⟩,Z3355⟩,⟨⟨Z743,Z4696,Z743,Z743⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨Z2660,(R (R Z7282 u64 64) u104 104),Z2660,Z2660⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3880,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 (R (R Z1123 u70 70) u85 85) 86),Z5365,(R u86 (R (R Z1123 u70 70) u85 85) 86),(R u86 (R (R Z1123 u70 70) u85 85) 86)⟩,⟨(R Z2028 u104 104),(R Z6578 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u57 Z2922 57),(R (R Z7622 u64 64) u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4326,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1331,Z5536,Z1331,Z1331⟩,⟨Z2247,(R Z6840 u70 70),Z2247,Z2247⟩,⟨(R u124 Z3099 124),Z7801,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4569 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1500,(R Z5773 u106 106),Z1500,Z1500⟩,⟨Z2472,Z7071,Z2472,Z2472⟩,Z3415⟩,⟨⟨(R u32 Z778 32),(R Z4955 u15 15),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1788,Z6162,Z1788,Z1788⟩,⟨(R u124 Z2697 124),(R Z7394 u64 64),(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4062 u15 15),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 (R Z1179 u85 85) 87),Z5398,(R u87 (R Z1179 u85 85) 87),(R u87 (R Z1179 u85 85) 87)⟩,⟨(R u57 Z2097 57),(R Z6700 u64 64),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2941 121),(R (R Z7677 u64 64) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4366,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5560,Z1372,Z1372⟩,⟨(R Z2320 u61 61),(R (R Z6880 u64 64) u70 70),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z7841 u47 47) u64 64) u104 104),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z637,Z4604,Z637,Z637⟩,⟨Z1592,Z5819,Z1592,Z1592⟩,⟨Z2503,(R Z7159 u104 104),Z2503,Z2503⟩,Z3471⟩,⟨⟨(R Z887 u22 22),(R Z4975 u15 15),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1828 4),Z6274,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R Z7443 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3793,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5028 u15 15),Z958,Z958⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6382,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2820 53),(R Z7482 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4096 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1274 121),Z5460,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R (R Z6763 u64 64) u70 70),Z2198,Z2198⟩,⟨(R u57 Z3014 57),(R Z7742 u104 104),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z526,Z4420,Z526,Z526⟩,⟨(R u32 Z1399 32),Z5718,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2429,(R Z6981 u64 64),Z2429,Z2429⟩,Z3317⟩,⟨⟨(R u78 (R Z704 u70 70) 78),Z4658,(R u78 (R Z704 u70 70) 78),(R u78 (R Z704 u70 70) 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5982 u70 70),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R Z2611 u118 118),(R Z7237 u64 64),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3841,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),Z5316,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2003 u47 47),(R Z6530 u64 64),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2890,Z7567,Z2890,Z2890⟩⟩,⟨⟨(R u87 Z323 87),Z4280,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1314,Z5487,Z1314,Z1314⟩,⟨Z2230,(R (R Z6812 u70 70) u104 104),Z2230,Z2230⟩,⟨(R u124 Z3087 124),(R Z7776 u104 104),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4554 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1469 u61 61),(R Z5753 u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2445,(R Z7030 u64 64),Z2445,Z2445⟩,Z3373⟩,⟨⟨Z747,Z4720,Z747,Z747⟩,⟨(R Z1735 u38 38),(R Z6098 u64 64),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,(R (R Z7291 u47 47) u64 64),Z2665,Z2665⟩,Z3632⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3884,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118),(R Z5373 u106 106),(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1127 u70 70) u85 85) 86) u118 118)⟩,⟨Z2039,(R Z6642 u47 47),Z2039,Z2039⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7631 u47 47) u64 64),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z377 68),Z4336,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1339,(R Z5542 u106 106),Z1339,Z1339⟩,⟨(R Z2267 u60 60),(R (R Z6847 u64 64) u70 70),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u124 Z3103 124),(R (R Z7822 u64 64) u104 104),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z599,(R Z4574 u106 106),Z599,Z599⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5782 u106 106),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2481,Z7107,Z2481,Z2481⟩,Z3422⟩,⟨⟨(R u78 Z788 78),(R Z4959 u15 15),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1802,Z6193,Z1802,Z1802⟩,⟨Z2704,(R Z7410 u64 64),Z2704,Z2704⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4067 u15 15),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u32 Z1202 32),Z5408,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2126 121),(R Z6716 u70 70),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2945 121),(R Z7687 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z440,(R Z4382 u106 106),Z440,Z440⟩,⟨Z1376,Z5567,Z1376,Z1376⟩,⟨Z2336,(R Z6900 u64 64),Z2336,Z2336⟩,⟨Z3243,(R (R Z7847 u47 47) u64 64),Z3243,Z3243⟩⟩,⟨⟨Z641,Z4620,Z641,Z641⟩,⟨(R u87 Z1596 87),Z5828,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7169 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3489⟩,⟨⟨Z899,(R Z5004 u15 15),Z899,Z899⟩,⟨(R u4 Z1836 4),Z6298,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7450 u47 47),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R Z5032 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1914 117),(R Z6426 u104 104),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z7487 u47 47) u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R (R (R Z253 u14 14) u22 22) u38 38),(R Z4106 u15 15),(R (R (R Z253 u14 14) u22 22) u38 38),(R (R (R Z253 u14 14) u22 22) u38 38)⟩,⟨(R u121 Z1280 121),(R Z5466 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2211 u47 47),(R (R Z6773 u70 70) u104 104),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7755 u104 104),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z538,Z4520,Z538,Z538⟩,⟨Z1423,Z5725,Z1423,Z1423⟩,⟨Z2433,Z6992,Z2433,Z2433⟩,Z3325⟩,⟨⟨Z735,Z4674,Z735,Z735⟩,⟨(R u1 Z1663 1),(R (R Z6006 u70 70) u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R Z7256 u64 64),Z2634,Z2634⟩,Z3587⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3868,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1012 68),Z5329,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2020,Z6541,Z2020,Z2020⟩,⟨(R (R Z2908 u104 104) u118 118),Z7586,(R (R Z2908 u104 104) u118 118),(R (R Z2908 u104 104) u118 118)⟩⟩,⟨⟨(R u4 Z335 4),Z4290,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1319,Z5495,Z1319,Z1319⟩,⟨Z2236,(R Z6829 u70 70),Z2236,Z2236⟩,⟨(R u124 Z3091 124),(R Z7785 u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4559 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1474,(R Z5761 u106 106),Z1474,Z1474⟩,⟨Z2449,(R Z7034 u47 47),Z2449,Z2449⟩,Z3380⟩,⟨⟨Z752,(R (R Z4942 u15 15) u106 106),Z752,Z752⟩,⟨(R u102 Z1739 102),Z6114,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2673,(R Z7342 u64 64),Z2673,Z2673⟩,Z3639⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3914,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u87 Z1163 87),(R Z5378 u106 106),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R Z2053 u38 38),(R (R Z6662 u47 47) u104 104),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2933 121),(R Z7651 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4342,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R Z5546 u106 106),Z1347,Z1347⟩,⟨(R u124 Z2278 124),(R (R Z6868 u64 64) u70 70),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7830 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4587 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5792,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2487,(R Z7115 u47 47),Z2487,Z2487⟩,Z3428⟩,⟨⟨Z811,(R Z4965 u15 15),Z811,Z811⟩,⟨Z1814,(R Z6232 u64 64),Z1814,Z1814⟩,⟨(R u124 Z2710 124),(R Z7422 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4081 u15 15) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 (R u86 Z1212 86) 87),Z5422,(R u87 (R u86 Z1212 86) 87),(R u87 (R u86 Z1212 86) 87)⟩,⟨Z2147,(R (R Z6730 u64 64) u70 70),Z2147,Z2147⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7703,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z464,Z4389,Z464,Z464⟩,⟨Z1384,Z5573,Z1384,Z1384⟩,⟨Z2346,(R Z6916 u64 64),Z2346,Z2346⟩,Z3247⟩,⟨⟨(R u78 Z682 78),Z4626,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1602 u96 96),Z5843,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7190,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3498⟩,⟨⟨Z914,(R Z5008 u15 15),Z914,Z914⟩,⟨(R u68 Z1853 68),Z6314,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),Z7459,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z940 u23 23),(R (R Z5016 u15 15) u106 106),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1871,(R Z6346 u64 64),Z1871,Z1871⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7468 u104 104),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z175,(R Z4088 u15 15),Z175,Z175⟩,⟨(R u57 Z1239 57),Z5427,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2157,(R Z6740 u70 70),Z2157,Z2157⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z7721 u104 104),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R Z490 u106 106),Z4400,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1390,(R Z5708 u106 106),Z1390,Z1390⟩,⟨(R u62 Z2354 62),(R Z6945 u64 64),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3260⟩,⟨⟨(R u78 Z691 78),Z4636,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1612 32),Z5865,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2581,Z7220,Z2581,Z2581⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3827,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R Z5041 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),Z6453,(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1974 u70 70) 102) u104 104) u118 118)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7511 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4260,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨Z1300,Z5474,Z1300,Z1300⟩,⟨Z2219,(R Z6784 u70 70),Z2219,Z2219⟩,⟨(R u121 Z3039 121),(R Z7760 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z545,Z4532,Z545,Z545⟩,⟨(R u124 Z1436 124),Z5734,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2438,(R Z7019 u47 47),Z2438,Z2438⟩,Z3351⟩,⟨⟨Z740,Z4692,Z740,Z740⟩,⟨(R u65 Z1700 65),Z6030,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,(R Z7277 u64 64),Z2649,Z2649⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3877,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z5336,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2025 u104 104),Z6561,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u57 Z2918 57),(R Z7617 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4300,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1328,Z5533,Z1328,Z1328⟩,⟨Z2241,(R Z6837 u70 70),Z2241,Z2241⟩,⟨(R u124 Z3096 124),(R Z7793 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4566 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1497 u85 85),(R Z5768 u106 106),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2465,(R Z7052 u64 64),Z2465,Z2465⟩,Z3390⟩,⟨⟨Z757,(R Z4948 u15 15),Z757,Z757⟩,⟨Z1777,(R Z6146 u104 104),Z1777,Z1777⟩,⟨(R Z2692 u60 60),(R (R Z7385 u47 47) u104 104),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4057 u15 15),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u87 (R Z1176 u85 85) 87),Z5392,(R u87 (R Z1176 u85 85) 87),(R u87 (R Z1176 u85 85) 87)⟩,⟨(R u57 Z2091 57),(R Z6685 u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2938 121),(R Z7667 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4352,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,Z5554,Z1364,Z1364⟩,⟨(R (R Z2316 u47 47) u61 61),(R (R Z6877 u64 64) u70 70),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7837 u47 47) u104 104),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4594,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1566,Z5807,Z1566,Z1566⟩,⟨Z2499,(R Z7136 u64 64),Z2499,Z2499⟩,Z3446⟩,⟨⟨(R Z859 u85 85),(R Z4972 u15 15),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R u4 Z1822 4),Z6253,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),(R Z7433 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 Z950 87),(R Z5022 u15 15),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z6361,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2809 53),(R (R Z7476 u47 47) u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4093 u15 15),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u121 Z1268 121),Z5456,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2162,(R Z6749 u70 70),Z2162,Z2162⟩,⟨(R u57 Z3011 57),(R Z7730 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z517,Z4406,Z517,Z517⟩,⟨Z1394,(R Z5713 u106 106),Z1394,Z1394⟩,⟨(R u102 (R u78 Z2383 78) 102),(R Z6968 u47 47),(R u102 (R u78 Z2383 78) 102),(R u102 (R u78 Z2383 78) 102)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u78 (R Z700 u70 70) 78),Z4648,(R u78 (R Z700 u70 70) 78),(R u78 (R Z700 u70 70) 78)⟩,⟨(R u32 Z1620 32),(R Z5970 u70 70),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2602,(R Z7232 u104 104),Z2602,Z2602⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3833,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R Z5050 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,(R Z6492 u64 64),Z1984,Z1984⟩,⟨(R Z2880 u64 64),(R Z7530 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u87 Z317 87),(R Z4275 u106 106),(R u87 Z317 87),(R u87 Z317 87)⟩,⟨Z1310,Z5482,Z1310,Z1310⟩,⟨Z2224,(R Z6797 u70 70),Z2224,Z2224⟩,⟨(R u124 Z3084 124),(R (R Z7767 u47 47) u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4540,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1458,Z5743,Z1458,Z1458⟩,⟨Z2442,(R Z7025 u104 104),Z2442,Z2442⟩,Z3357⟩,⟨⟨Z744,Z4706,Z744,Z744⟩,⟨Z1720,Z6061,Z1720,Z1720⟩,⟨Z2661,(R Z7286 u64 64),Z2661,Z2661⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3881,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R u86 (R Z1124 u85 85) 86) u118 118),Z5366,(R (R u86 (R Z1124 u85 85) 86) u118 118),(R (R u86 (R Z1124 u85 85) 86) u118 118)⟩,⟨Z2029,(R Z6600 u64 64),Z2029,Z2029⟩,⟨(R u57 Z2926 57),(R Z7624 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4328,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1336,Z5537,Z1336,Z1336⟩,⟨Z2249,(R (R Z6842 u70 70) u104 104),Z2249,Z2249⟩,⟨(R u124 Z3100 124),(R Z7804 u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4570 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1501 32),(R Z5775 u106 106),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7076 u104 104),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3417⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4956 u15 15) u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1789,(R Z6168 u64 64),Z1789,Z1789⟩,⟨(R u124 Z2700 124),(R (R Z7396 u47 47) u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4064 u15 15),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u87 (R Z1181 u85 85) 87),Z5399,(R u87 (R Z1181 u85 85) 87),(R u87 (R Z1181 u85 85) 87)⟩,⟨(R u121 Z2121 121),(R (R Z6705 u47 47) u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2942 121),(R Z7681 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4378,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z5561,Z1373,Z1373⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R (R Z6882 u47 47) u64 64) u70 70),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7842 u64 64) u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z638,Z4606,Z638,Z638⟩,⟨(R u87 Z1593 87),Z5822,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R Z2504 u104 104),(R (R Z7160 u47 47) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3472⟩,⟨⟨Z888,(R Z4978 u15 15),Z888,Z888⟩,⟨(R u4 Z1831 4),Z6286,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R Z7447 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z961 87),(R Z5029 u15 15),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1909 117),Z6394,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2833 117),(R Z7483 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z225 u70 70) u85 85),(R Z4102 u15 15),(R (R Z225 u70 70) u85 85),(R (R Z225 u70 70) u85 85)⟩,⟨(R u121 Z1276 121),Z5463,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,(R Z6765 u70 70),Z2204,Z2204⟩,⟨(R u57 Z3015 57),(R Z7747 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z529,(R Z4513 u106 106),Z529,Z529⟩,⟨(R u32 Z1405 32),Z5720,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2430,Z6982,Z2430,Z2430⟩,Z3318⟩,⟨⟨Z732,Z4660,Z732,Z732⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5986 u70 70),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2613,(R Z7242 u104 104),Z2613,Z2613⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3854,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),Z5320,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2014,(R Z6532 u64 64),Z2014,Z2014⟩,⟨Z2903,Z7576,Z2903,Z2903⟩⟩,⟨⟨(R u87 Z327 87),Z4281,(R u87 Z327 87),(R u87 Z327 87)⟩,⟨Z1315,Z5488,Z1315,Z1315⟩,⟨Z2233,(R (R Z6823 u70 70) u104 104),Z2233,Z2233⟩,⟨(R u124 Z3088 124),(R Z7781 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4556 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1470 u61 61),(R Z5754 u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2446,(R Z7031 u47 47),Z2446,Z2446⟩,Z3375⟩,⟨⟨Z749,(R Z4937 u15 15),Z749,Z749⟩,⟨Z1736,(R Z6100 u64 64),Z1736,Z1736⟩,⟨Z2666,(R Z7292 u64 64),Z2666,Z2666⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3885,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u87 Z1160 87),(R Z5374 u106 106),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2047,Z6646,Z2047,Z2047⟩,⟨(R u121 Z2930 121),(R Z7637 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z384 u70 70) u104 104),Z4337,(R (R Z384 u70 70) u104 104),(R (R Z384 u70 70) u104 104)⟩,⟨Z1341,(R Z5543 u106 106),Z1341,Z1341⟩,⟨(R Z2268 u60 60),(R (R Z6855 u64 64) u70 70),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u124 Z3104 124),(R Z7824 u47 47),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z618,(R Z4576 u106 106),Z618,Z618⟩,⟨(R u86 Z1531 86),(R Z5785 u106 106),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2483,Z7109,Z2483,Z2483⟩,Z3424⟩,⟨⟨(R u78 Z797 78),(R Z4960 u15 15),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1805,Z6206,Z1805,Z1805⟩,⟨(R u124 Z2706 124),Z7412,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4068 u15 15),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1205 u22 22) u23 23),Z5414,(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨(R u121 Z2128 121),(R Z6718 u70 70),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2946,(R Z7696 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z456,(R Z4384 u106 106),Z456,Z456⟩,⟨Z1377,Z5568,Z1377,Z1377⟩,⟨Z2342,Z6904,Z2342,Z2342⟩,⟨Z3244,(R (R Z7850 u47 47) u64 64),Z3244,Z3244⟩⟩,⟨⟨Z651,Z4622,Z651,Z651⟩,⟨(R u87 Z1597 87),Z5831,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7170 u47 47),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3491⟩,⟨⟨(R u86 Z903 86),(R Z5005 u15 15),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u4 Z1837 4),Z6302,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2742 117),(R Z7452 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3801,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5035 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1917 117),Z6430,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2843 117),(R Z7488 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R (R Z254 u14 14) u22 22) u38 38),(R Z4107 u15 15),(R (R (R Z254 u14 14) u22 22) u38 38),(R (R (R Z254 u14 14) u22 22) u38 38)⟩,⟨Z1282,(R Z5467 u106 106),Z1282,Z1282⟩,⟨(R Z2212 u47 47),(R Z6779 u70 70),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 (R u121 Z3029 121) 124),(R (R Z7756 u47 47) u104 104),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨Z540,Z4522,Z540,Z540⟩,⟨(R u124 Z1424 124),Z5727,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2434,(R Z7000 u64 64),Z2434,Z2434⟩,Z3331⟩,⟨⟨Z736,Z4677,Z736,Z736⟩,⟨(R u65 Z1689 65),(R Z6010 u70 70),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z7259 u104 104),Z2635,Z2635⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3873,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5330 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2021,(R Z6545 u104 104),Z2021,Z2021⟩,⟨(R (R Z2909 u104 104) u118 118),Z7595,(R (R Z2909 u104 104) u118 118),(R (R Z2909 u104 104) u118 118)⟩⟩,⟨⟨(R u4 Z339 4),Z4291,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1320,Z5498,Z1320,Z1320⟩,⟨Z2237,(R Z6831 u70 70),Z2237,Z2237⟩,⟨(R u124 Z3092 124),(R (R Z7786 u64 64) u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4560 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1476,(R Z5762 u106 106),Z1476,Z1476⟩,⟨Z2450,(R (R Z7035 u47 47) u64 64),Z2450,Z2450⟩,Z3382⟩,⟨⟨Z753,(R Z4943 u15 15),Z753,Z753⟩,⟨(R u102 Z1744 102),Z6118,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2678,(R Z7352 u64 64),Z2678,Z2678⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3934 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u87 Z1164 87),(R Z5381 u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z2056 u38 38),(R Z6666 u104 104),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2934 121),(R Z7654 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4344,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R Z5547 u106 106),Z1349,Z1349⟩,⟨(R u124 Z2285 124),(R (R Z6870 u70 70) u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u62 Z3175 62),(R (R Z7831 u47 47) u64 64),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4588 u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1553,Z5795,Z1553,Z1553⟩,⟨Z2490,(R Z7117 u64 64),Z2490,Z2490⟩,Z3430⟩,⟨⟨(R u1 Z814 1),(R Z4968 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1815,Z6234,Z1815,Z1815⟩,⟨Z2715,Z7423,Z2715,Z2715⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4082 u15 15) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1218 87),Z5423,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2149,(R Z6733 u70 70),Z2149,Z2149⟩,⟨(R u57 Z2954 57),(R Z7704 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4390,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1386,Z5576,Z1386,Z1386⟩,⟨Z2347,Z6917,Z2347,Z2347⟩,Z3256⟩,⟨⟨(R u78 Z684 78),Z4628,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1607 32),Z5846,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7191,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3500⟩,⟨⟨Z917,(R Z5011 u15 15),Z917,Z917⟩,⟨(R u68 Z1854 68),Z6322,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),(R Z7460 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,(R (R Z5017 u15 15) u106 106),Z941,Z941⟩,⟨(R u53 Z1885 53),(R Z6348 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2806,Z7469,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z176 1),(R Z4089 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1242 57),Z5430,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2158,(R (R Z6745 u47 47) u70 70),Z2158,Z2158⟩,⟨(R u121 Z2981 121),(R (R Z7722 u64 64) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z493,Z4402,Z493,Z493⟩,⟨Z1391,(R Z5709 u106 106),Z1391,Z1391⟩,⟨(R u62 Z2360 62),(R Z6958 u64 64),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3261⟩,⟨⟨(R u78 Z694 78),Z4645,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1614 32),Z5914,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2582,(R Z7221 u104 104),Z2582,Z2582⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R Z5042 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),(R Z6470 u104 104),(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7513,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u87 Z310 87),Z4272,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1302,Z5475,Z1302,Z1302⟩,⟨Z2220,(R (R Z6787 u70 70) u104 104),Z2220,Z2220⟩,⟨(R u121 Z3040 121),(R Z7762 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z546,Z4536,Z546,Z546⟩,⟨(R Z1441 u96 96),Z5737,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2439,(R Z7021 u64 64),Z2439,Z2439⟩,Z3352⟩,⟨⟨Z741,Z4693,Z741,Z741⟩,⟨(R u65 Z1703 65),Z6038,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R (R Z7280 u47 47) u104 104),Z2658,Z2658⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3878,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z5339,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z2026 u104 104),(R Z6565 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z2920 57),(R (R Z7620 u47 47) u104 104),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4310,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1329,Z5534,Z1329,Z1329⟩,⟨Z2242,(R (R Z6838 u64 64) u70 70),Z2242,Z2242⟩,⟨(R u124 Z3097 124),(R (R Z7795 u47 47) u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4567 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1498 u85 85),(R Z5769 u106 106),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2467,(R Z7067 u64 64),Z2467,Z2467⟩,Z3412⟩,⟨⟨Z758,(R Z4951 u15 15),Z758,Z758⟩,⟨Z1782,Z6150,Z1782,Z1782⟩,⟨Z2693,(R (R Z7387 u64 64) u104 104),Z2693,Z2693⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4059 u15 15),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u87 (R Z1177 u85 85) 87),Z5393,(R u87 (R Z1177 u85 85) 87),(R u87 (R Z1177 u85 85) 87)⟩,⟨(R u57 Z2093 57),(R Z6688 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2939 121),(R Z7672 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4354,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,Z5555,Z1368,Z1368⟩,⟨(R (R Z2318 u47 47) u61 61),(R (R Z6878 u47 47) u70 70),(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z7839 u64 64) u104 104),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R u78 Z633 78),Z4596,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u87 Z1590 87),Z5813,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R Z2501 u104 104),(R Z7144 u64 64),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3469⟩,⟨⟨Z864,(R Z4973 u15 15),Z864,Z864⟩,⟨(R u4 Z1825 4),Z6266,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),(R Z7438 u104 104),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3786,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 Z954 87),(R Z5024 u15 15),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6374,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2817 53),(R Z7477 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4094 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1270 121),Z5457,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R (R Z6758 u70 70) u104 104),Z2189,Z2189⟩,⟨(R u57 Z3012 57),(R (R Z7731 u47 47) u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4408,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u32 Z1395 32),(R Z5716 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u102 (R u78 Z2389 78) 102),(R Z6970 u64 64),(R u102 (R u78 Z2389 78) 102),(R u102 (R u78 Z2389 78) 102)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u78 (R Z702 u70 70) 78),Z4653,(R u78 (R Z702 u70 70) 78),(R u78 (R Z702 u70 70) 78)⟩,⟨(R u32 Z1623 32),(R Z5974 u70 70),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2607 u118 118),Z7234,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3835,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R Z5053 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1998 u47 47),Z6493,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R Z2881 u64 64),(R Z7533 u104 104),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u87 Z321 87),(R Z4276 u106 106),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨Z1311,Z5483,Z1311,Z1311⟩,⟨Z2225,(R (R Z6800 u70 70) u104 104),Z2225,Z2225⟩,⟨(R u124 Z3085 124),(R Z7768 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4552,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1461,Z5746,Z1461,Z1461⟩,⟨Z2443,(R (R Z7026 u64 64) u104 104),Z2443,Z2443⟩,Z3359⟩,⟨⟨Z745,Z4708,Z745,Z745⟩,⟨Z1726,(R Z6078 u104 104),Z1726,Z1726⟩,⟨Z2662,(R Z7287 u47 47),Z2662,Z2662⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3882,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118),Z5368,(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1125 u70 70) u85 85) 86) u118 118)⟩,⟨Z2036,(R Z6630 u104 104),Z2036,Z2036⟩,⟨(R u57 Z2927 57),(R Z7627 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4329 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1337,Z5538,Z1337,Z1337⟩,⟨Z2264,(R Z6844 u70 70),Z2264,Z2264⟩,⟨(R u124 Z3101 124),(R Z7814 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4572 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R Z5778 u106 106),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R (R Z2477 u47 47) u64 64),Z7080,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3418⟩,⟨⟨(R u78 Z785 78),(R Z4957 u15 15),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1796,Z6174,Z1796,Z1796⟩,⟨(R u124 Z2701 124),(R Z7397 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4065 u15 15),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1182,Z5402,Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R (R Z6708 u47 47) u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2943 121),(R Z7684 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4380,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,Z5562,Z1374,Z1374⟩,⟨Z2325,(R (R Z6883 u64 64) u70 70),Z2325,Z2325⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7845 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z639,Z4608,Z639,Z639⟩,⟨(R u87 Z1594 87),Z5824,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R Z2506 u104 104),(R (R Z7162 u64 64) u104 104),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3475⟩,⟨⟨(R u86 Z895 86),(R (R Z5002 u15 15) u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1833 4),(R Z6292 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z7448,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3797,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z967,(R Z5030 u15 15),Z967,Z967⟩,⟨(R u117 Z1911 117),Z6409,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2834 117),Z7484,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R Z4104 u15 15),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 Z1277 121),(R Z5464 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,(R Z6766 u70 70),Z2209,Z2209⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7753 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z532,(R Z4514 u106 106),Z532,Z532⟩,⟨(R u32 Z1406 32),Z5721,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2431,(R Z6986 u104 104),Z2431,Z2431⟩,Z3319⟩,⟨⟨Z733,Z4672,Z733,Z733⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5989 u70 70),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2621,(R Z7245 u47 47),Z2621,Z2621⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),Z5321,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2016,Z6533,Z2016,Z2016⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7577 u64 64),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨Z329,Z4284,Z329,Z329⟩,⟨Z1316,Z5490,Z1316,Z1316⟩,⟨Z2234,(R Z6825 u70 70),Z2234,Z2234⟩,⟨(R u124 Z3089 124),(R Z7782 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4557 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1471 u61 61),(R Z5757 u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2447,Z7032,Z2447,Z2447⟩,Z3376⟩,⟨⟨Z750,(R Z4938 u15 15),Z750,Z750⟩,⟨(R Z1737 u38 38),Z6106,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2667,(R Z7301 u104 104),Z2667,Z2667⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3898 u15 15),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u87 Z1161 87),(R Z5375 u106 106),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2050,(R Z6654 u104 104),Z2050,Z2050⟩,⟨(R u121 Z2931 121),Z7641,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z387,Z4338,Z387,Z387⟩,⟨Z1343,(R Z5544 u106 106),Z1343,Z1343⟩,⟨(R u124 Z2274 124),(R (R Z6857 u70 70) u104 104),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7827 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z619,(R Z4585 u106 106),Z619,Z619⟩,⟨(R u78 Z1532 78),Z5789,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2484,(R Z7112 u104 104),Z2484,Z2484⟩,Z3425⟩,⟨⟨(R u78 Z799 78),(R Z4961 u15 15),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1808,(R Z6210 u104 104),Z1808,Z1808⟩,⟨(R u124 Z2707 124),(R Z7417 u104 104),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4078 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u87 (R u86 Z1209 86) 87),Z5420,(R u87 (R u86 Z1209 86) 87),(R u87 (R u86 Z1209 86) 87)⟩,⟨(R Z2131 u106 106),(R (R Z6725 u70 70) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7699 u104 104),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R Z461 u14 14),Z4385,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1379,Z5571,Z1379,Z1379⟩,⟨Z2344,(R Z6911 u104 104),Z2344,Z2344⟩,⟨Z3245,(R Z7851 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z679 78),Z4624,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1598,Z5834,Z1598,Z1598⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7171 u47 47) u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3493⟩,⟨⟨Z905,(R Z5006 u15 15),Z905,Z905⟩,⟨(R u4 Z1838 4),Z6306,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2743 117),(R Z7455 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z5036 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1955 102),Z6436,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u117 Z2844 117),(R Z7495 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z281,(R Z4108 u15 15),Z281,Z281⟩,⟨Z1288,(R Z5469 u106 106),Z1288,Z1288⟩,⟨(R Z2215 u47 47),(R Z6780 u70 70),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3036 121),(R Z7757 u104 104),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z541,Z4524,Z541,Z541⟩,⟨(R u124 Z1429 124),Z5728,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2435,(R Z7008 u64 64),Z2435,Z2435⟩,Z3337⟩,⟨⟨Z737,Z4678,Z737,Z737⟩,⟨(R u65 Z1692 65),(R (R Z6018 u47 47) u70 70),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,(R Z7264 u64 64),Z2639,Z2639⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3874,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1015 68),Z5332,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2022,Z6549,Z2022,Z2022⟩,⟨(R (R Z2911 u104 104) u118 118),(R Z7596 u64 64),(R (R Z2911 u104 104) u118 118),(R (R Z2911 u104 104) u118 118)⟩⟩,⟨⟨(R u4 Z340 4),Z4293,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1322,Z5499,Z1322,Z1322⟩,⟨Z2238,(R Z6832 u70 70),Z2238,Z2238⟩,⟨(R u124 Z3093 124),(R Z7790 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4562 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1479,(R Z5763 u106 106),Z1479,Z1479⟩,⟨Z2451,(R Z7036 u64 64),Z2451,Z2451⟩,Z3384⟩,⟨⟨Z754,(R Z4944 u15 15),Z754,Z754⟩,⟨(R u102 Z1750 102),Z6122,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2679,(R Z7361 u64 64),Z2679,Z2679⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3942,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u87 Z1165 87),Z5382,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2083,(R (R Z6670 u64 64) u104 104),Z2083,Z2083⟩,⟨(R u121 Z2935 121),Z7658,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4346,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R Z5550 u106 106),Z1358,Z1358⟩,⟨(R u124 Z2287 124),(R (R Z6872 u70 70) u104 104),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7833 u104 104),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z627 78),Z4589,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 Z1554 32),Z5797,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2492,Z7119,Z2492,Z2492⟩,Z3441⟩,⟨⟨(R u65 Z840 65),(R (R Z4969 u15 15) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1816,Z6238,Z1816,Z1816⟩,⟨(R u53 Z2721 53),Z7427,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4083 u15 15) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1221 86),Z5424,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2151,(R Z6734 u70 70),Z2151,Z2151⟩,⟨(R u57 Z2955 57),(R Z7711 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z467 78),Z4392,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1387,Z5577,Z1387,Z1387⟩,⟨Z2348,(R Z6931 u64 64),Z2348,Z2348⟩,Z3257⟩,⟨⟨(R u78 Z685 78),Z4629,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1608 32),Z5849,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7196 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3501⟩,⟨⟨Z926,(R (R Z5013 u15 15) u106 106),Z926,Z926⟩,⟨(R u68 Z1859 68),(R Z6326 u104 104),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u117 (R Z2752 u85 85) 117) u118 118),(R Z7462 u104 104),(R (R u117 (R Z2752 u85 85) 117) u118 118),(R (R u117 (R Z2752 u85 85) 117) u118 118)⟩,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z943 u23 23),(R (R Z5020 u15 15) u106 106),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u53 Z1888 53),Z6350,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2807 53),(R Z7473 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4090 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1248 57),(R Z5454 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2159,(R (R Z6747 u64 64) u70 70),Z2159,Z2159⟩,⟨Z2999,(R Z7726 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z514 u15 15),Z4404,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1392,(R Z5710 u106 106),Z1392,Z1392⟩,⟨(R u102 Z2376 102),Z6964,(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3263⟩,⟨⟨(R u78 Z697 78),Z4646,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1617 32),(R Z5954 u70 70),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2585,Z7227,Z2585,Z2585⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R Z5046 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118),(R Z6489 u64 64),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118),(R (R (R u102 (R Z1976 u70 70) 102) u104 104) u118 118)⟩,⟨Z2859,Z7520,Z2859,Z2859⟩⟩,⟨⟨(R u87 Z315 87),(R Z4273 u106 106),(R u87 Z315 87),(R u87 Z315 87)⟩,⟨Z1305,Z5477,Z1305,Z1305⟩,⟨Z2221,(R (R Z6792 u64 64) u70 70),Z2221,Z2221⟩,⟨(R u121 Z3041 121),(R Z7763 u47 47),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4537,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,Z5739,Z1447,Z1447⟩,⟨Z2440,(R Z7023 u104 104),Z2440,Z2440⟩,Z3353⟩,⟨⟨Z742,Z4694,Z742,Z742⟩,⟨Z1706,Z6042,Z1706,Z1706⟩,⟨Z2659,(R Z7281 u104 104),Z2659,Z2659⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3879,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1113 86),(R Z5363 u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2027 u104 104),(R Z6568 u64 64),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u57 Z2921 57),(R Z7621 u104 104),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4312,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1330,Z5535,Z1330,Z1330⟩,⟨Z2243,(R Z6839 u70 70),Z2243,Z2243⟩,⟨(R u124 Z3098 124),(R Z7797 u104 104),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4568 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1499 u85 85),(R Z5770 u106 106),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2469,Z7070,Z2469,Z2469⟩,Z3413⟩,⟨⟨(R u32 Z777 32),(R Z4952 u15 15),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1787,(R Z6158 u47 47),Z1787,Z1787⟩,⟨(R u124 Z2694 124),(R Z7391 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4061 u15 15),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 (R Z1178 u85 85) 87),Z5396,(R u87 (R Z1178 u85 85) 87),(R u87 (R Z1178 u85 85) 87)⟩,⟨(R u57 Z2095 57),(R Z6697 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R Z7676 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4356,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,Z5559,Z1370,Z1370⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z6879 u70 70),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3211,(R (R Z7840 u47 47) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z635 78),Z4602,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1591,Z5818,Z1591,Z1591⟩,⟨(R Z2502 u104 104),(R Z7155 u47 47),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3470⟩,⟨⟨(R Z885 u22 22),(R Z4974 u15 15),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1827 4),(R Z6270 u104 104),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),Z7442,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 Z956 87),(R Z5025 u15 15),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z6378 u104 104),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u53 Z2818 53),(R (R Z7478 u64 64) u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4095 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1271 121),Z5458,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2193,(R (R Z6761 u47 47) u70 70),Z2193,Z2193⟩,⟨(R u57 Z3013 57),(R Z7740 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z525,Z4418,Z525,Z525⟩,⟨Z1396,Z5717,Z1396,Z1396⟩,⟨Z2428,Z6978,Z2428,Z2428⟩,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R u78 (R Z703 u70 70) 78),Z4656,(R u78 (R Z703 u70 70) 78),(R u78 (R Z703 u70 70) 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5978 u70 70),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R Z2608 u118 118),(R Z7235 u47 47),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),Z5313,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2001 u47 47),(R Z6510 u104 104),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2883 u64 64),(R Z7563 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z322,Z4277,Z322,Z322⟩,⟨Z1313,Z5484,Z1313,Z1313⟩,⟨Z2228,(R Z6808 u70 70),Z2228,Z2228⟩,⟨(R u124 Z3086 124),(R Z7770 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4553 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1464,Z5749,Z1464,Z1464⟩,⟨Z2444,(R Z7028 u47 47),Z2444,Z2444⟩,Z3372⟩,⟨⟨Z746,Z4718,Z746,Z746⟩,⟨(R Z1734 u38 38),(R Z6090 u47 47),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2663,(R Z7289 u64 64),Z2663,Z2663⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3883,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118),Z5372,(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118),(R (R u86 (R (R Z1126 u70 70) u85 85) 86) u118 118)⟩,⟨Z2038,Z6634,Z2038,Z2038⟩,⟨(R u57 Z2928 57),(R Z7629 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4330 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1338,Z5541,Z1338,Z1338⟩,⟨(R Z2266 u60 60),(R (R Z6845 u47 47) u70 70),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3102 124),(R (R Z7820 u47 47) u104 104),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z595,(R Z4573 u106 106),Z595,Z595⟩,⟨(R u62 Z1507 62),(R Z5779 u106 106),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z7081 u64 64),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,Z3420⟩,⟨⟨(R u78 Z786 78),(R Z4958 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1797,Z6178,Z1797,Z1797⟩,⟨(R u124 Z2703 124),(R Z7405 u104 104),(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4066 u15 15),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u32 Z1200 32),Z5407,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2125 121),(R Z6710 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2944 121),(R (R Z7686 u47 47) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z436,(R Z4381 u106 106),Z436,Z436⟩,⟨Z1375,Z5565,Z1375,Z1375⟩,⟨Z2334,(R Z6898 u47 47),Z2334,Z2334⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7846 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z640,Z4617,Z640,Z640⟩,⟨Z1595,Z5827,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7166 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3488⟩,⟨⟨(R u86 Z897 86),(R Z5003 u15 15),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1834 4),Z6294,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z7449,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z5031 u15 15),Z970,Z970⟩,⟨(R u117 Z1913 117),Z6422,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2835 117),(R Z7485 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),(R Z4105 u15 15),(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨(R u121 Z1279 121),(R Z5465 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u47 47),(R Z6768 u70 70),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7754 u104 104),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z535,(R Z4516 u106 106),Z535,Z535⟩,⟨(R Z1418 u60 60),Z5724,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2432,(R Z6991 u64 64),Z2432,Z2432⟩,Z3323⟩,⟨⟨Z734,Z4673,Z734,Z734⟩,⟨Z1659,(R Z6002 u70 70),Z1659,Z1659⟩,⟨Z2623,(R Z7247 u64 64),Z2623,Z2623⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),Z5326,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2018,Z6537,Z2018,Z2018⟩,⟨(R Z2907 u118 118),(R Z7582 u104 104),(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨Z334,Z4288,Z334,Z334⟩,⟨Z1317,Z5493,Z1317,Z1317⟩,⟨Z2235,(R (R Z6828 u64 64) u70 70),Z2235,Z2235⟩,⟨(R u124 Z3090 124),(R Z7783 u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4558 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1472 u61 61),(R Z5760 u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2448,(R Z7033 u64 64),Z2448,Z2448⟩,Z3378⟩,⟨⟨Z751,(R Z4941 u15 15),Z751,Z751⟩,⟨(R Z1738 u38 38),Z6110,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2672,(R Z7306 u64 64),Z2672,Z2672⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3910,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u87 Z1162 87),(R Z5376 u106 106),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R Z2052 u38 38),(R Z6658 u104 104),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2932 121),(R Z7642 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4340,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,(R Z5545 u106 106),Z1346,Z1346⟩,⟨(R u124 Z2276 124),(R (R Z6866 u47 47) u70 70),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7829 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4586 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5791,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2486,Z7114,Z2486,Z2486⟩,Z3427⟩,⟨⟨(R Z809 u96 96),(R Z4962 u15 15),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1813,Z6226,Z1813,Z1813⟩,⟨(R u124 Z2709 124),Z7421,(R u124 Z2709 124),(R u124 Z2709 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4080 u15 15),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 (R u86 Z1211 86) 87),(R Z5421 u106 106),(R u87 (R u86 Z1211 86) 87),(R u87 (R u86 Z1211 86) 87)⟩,⟨Z2145,(R (R Z6728 u47 47) u70 70),Z2145,Z2145⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7701,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R Z462 u14 14),Z4388,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1381,Z5572,Z1381,Z1381⟩,⟨Z2345,(R Z6914 u47 47),Z2345,Z2345⟩,⟨Z3246,(R (R Z7852 u47 47) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u78 Z681 78),Z4625,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u87 Z1599 87),Z5842,(R u87 Z1599 87),(R u87 Z1599 87)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7187 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3495⟩,⟨⟨(R u86 Z908 86),(R Z5007 u15 15),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1848 68),Z6309,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2744 117),Z7456,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z5037 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6442,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7501,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R Z4118 u15 15),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1294,(R Z5472 u106 106),Z1294,Z1294⟩,⟨Z2216,(R Z6781 u70 70),Z2216,Z2216⟩,⟨(R u121 Z3037 121),(R (R Z7758 u64 64) u104 104),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z543,Z4526,Z543,Z543⟩,⟨(R u124 Z1430 124),Z5731,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2436,(R Z7015 u64 64),Z2436,Z2436⟩,Z3339⟩,⟨⟨Z738,Z4680,Z738,Z738⟩,⟨(R u65 Z1694 65),(R Z6022 u70 70),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z7272 u104 104),Z2645,Z2645⟩,Z3593⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨(R u68 Z1016 68),Z5333,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2023,Z6553,Z2023,Z2023⟩,⟨(R u57 Z2914 57),(R Z7599 u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4296,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1325,Z5505,Z1325,Z1325⟩,⟨Z2239,(R (R Z6833 u70 70) u104 104),Z2239,Z2239⟩,⟨(R u124 Z3094 124),(R Z7791 u47 47),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4564 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1495 u85 85),(R Z5764 u106 106),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2452,Z7038,Z2452,Z2452⟩,Z3385⟩,⟨⟨Z755,(R Z4945 u15 15),Z755,Z755⟩,⟨(R Z1762 u106 106),Z6129,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2689,(R Z7382 u64 64),Z2689,Z2689⟩,Z3644⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3954,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u87 Z1172 87),Z5390,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u57 Z2086 57),(R Z6678 u47 47),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2936 121),(R Z7659 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4349,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1362,Z5551,Z1362,Z1362⟩,⟨(R Z2290 u106 106),(R (R (R Z6873 u64 64) u70 70) u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7834 u47 47) u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u78 Z628 78),Z4590,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1557 32),Z5798,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2493,(R Z7122 u104 104),Z2493,Z2493⟩,Z3443⟩,⟨⟨(R u65 Z845 65),(R Z4970 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1817,Z6242,Z1817,Z1817⟩,⟨(R u53 Z2722 53),(R Z7428 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4084 u15 15) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1224 86),Z5425,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2154,(R Z6737 u70 70),Z2154,Z2154⟩,⟨(R u57 Z2956 57),(R Z7715 u47 47),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4394,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1388,Z5580,Z1388,Z1388⟩,⟨Z2349,Z6933,Z2349,Z2349⟩,Z3258⟩,⟨⟨(R u78 Z688 78),Z4632,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u32 Z1609 32),Z5853,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2560,Z7200,Z2560,Z2560⟩,Z3505⟩,⟨⟨Z932,(R (R Z5014 u15 15) u106 106),Z932,Z932⟩,⟨(R u68 Z1860 68),Z6330,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z7466,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29766 ok29766)
