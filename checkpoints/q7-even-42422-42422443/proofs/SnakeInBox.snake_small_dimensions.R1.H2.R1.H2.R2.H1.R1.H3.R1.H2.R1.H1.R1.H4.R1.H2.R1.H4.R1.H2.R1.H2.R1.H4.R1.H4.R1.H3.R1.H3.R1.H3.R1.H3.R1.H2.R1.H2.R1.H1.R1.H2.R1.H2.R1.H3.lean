import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s19880 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 119861129429038) (lf 548875) (lf 548875)) (node (lf 97318390292621) (lf 1022435875017654328) (lf 97318390292621) (lf 97318390292621)) (lf 1859779) (lf 3228009)) (node (node (lf 13624270987) (lf 1117019159478976566) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 6125012664882062114830) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1941731) (lf 98964972617780)) (node (node (lf 118207768879251) (lf 1080990361923141710) (lf 118207768879251) (lf 118207768879251)) (node (lf 1026932878448541828) (lf 7305604289999667413014) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1859763) (lf 15033491534)) (node (node (lf 12013838499) (lf 1022408384407977998) (lf 12013838499) (lf 12013838499)) (node (lf 132505178579089) (lf 8560036937906308562980) (lf 132505178579089) (lf 132505178579089)) (lf 3277077) (lf 1144050653854679160))) (node (node (node (lf 106501) (lf 123157382348852) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169894) (lf 1022431477910601798) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 9003056068993060733092) (lf 3473791)) (node (node (lf 79174434898054) (lf 131953878499386) (lf 79174434898054) (lf 79174434898054)) (node (lf 1414164371814629402) (lf 6125057700878335901710) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 15906676941) (lf 117653515976709)) (node (node (lf 10805780631) (lf 16107962480) (lf 10805780631) (lf 10805780631)) (node (lf 5436416069) (lf 96767089967126) (lf 5436416069) (lf 5436416069)) (lf 17114800375) (lf 15301640197)) (node (node (lf 8412526040113556504708) (lf 1044959918052671508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12618104419557713690646) (lf 101166881374256) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3457327) (lf 963864884029276204))) (node (node (node (lf 139269) (lf 12482723894) (lf 139269) (lf 139269)) (node (lf 3691421747) (lf 7010483400919983849484) (lf 3691421747) (lf 3691421747)) (lf 9076870067985174806694) (lf 1080958477495304236)) (node (node (lf 9731956877) (lf 15436709990) (lf 9731956877) (lf 9731956877)) (node (lf 69823216705583) (lf 7674701296663068655630) (lf 69823216705583) (lf 69823216705583)) (lf 1974385) (lf 963872580610506757)) (node (node (lf 119859250946194) (lf 8486529212276024311894) (lf 119859250946194) (lf 119859250946194)) (node (lf 1663051) (lf 87971265249306) (lf 1663051) (lf 1663051)) (lf 136905641238713) (lf 1117010364392734806)) (node (node (lf 3288670245) (lf 1022413883174158368) (lf 3288670245) (lf 3288670245)) (node (lf 136903762043081) (lf 8560181067388035842110) (lf 136903762043081) (lf 136903762043081)) (lf 3522875) (lf 9371972904725949218860))) (node (node (node (lf 1253509) (lf 16643981366) (lf 1253509) (lf 1253509)) (node (lf 101716973625493) (lf 81373390077966) (lf 101716973625493) (lf 101716973625493)) (lf 136905372803301) (lf 117656804573230)) (node (node (lf 10403111059) (lf 1080990368097239142) (lf 10403111059) (lf 10403111059)) (node (lf 104465954111648) (lf 7305658332095684329492) (lf 104465954111648) (lf 104465954111648)) (lf 1085497268139327664) (lf 13691314254)) (node (node (lf 2214780943) (lf 1022399588180606988) (lf 2214780943) (lf 2214780943)) (node (lf 1062962225558880396) (lf 90170691190816) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1148555360443678910) (lf 1035953267681312868)) (node (node (lf 1400875) (lf 16845684774) (lf 1400875) (lf 1400875)) (lf 17114554583) (lf 3424599) (lf 123157785034798)))) (node (node (node (node (lf 1597573) (lf 131956025983022) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 15235317828) (lf 130304007577741) (lf 130304007577741)) (lf 1603338648727339076) (lf 3285391)) (node (node (lf 1155085) (lf 13691732026) (lf 1155085) (lf 1155085)) (node (lf 11511308765289750265880) (lf 7010456380421731205134) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1958115) (lf 123157382996020)) (node (node (lf 117657878806662) (lf 126458199326806) (lf 117657878806662) (lf 117657878806662)) (node (lf 98531217785703672605851654) (lf 6493974572352735019030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712114357) (lf 131948912164869)) (node (node (lf 1351717) (lf 1022425976594284558) (lf 1351717) (lf 1351717)) (node (lf 1080978823225868432) (lf 104464611000356) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3277079) (lf 119858310529068))) (node (node (node (lf 1155205) (lf 1008908583192444980) (lf 1155205) (lf 1155205)) (node (lf 1450033) (lf 1044959922079203408) (lf 1450033) (lf 1450033)) (lf 108203214782563847118798918) (lf 117656804573189)) (node (node (lf 9597698182) (lf 1080983769819512890) (lf 9597698182) (lf 9597698182)) (node (lf 105015911211163) (lf 7010510423617259749390) (lf 105015911211163) (lf 105015911211163)) (lf 7584211047) (lf 15033491510)) (node (node (lf 12416393365) (lf 131956697071716) (lf 12416393365) (lf 12416393365)) (node (lf 7047094345) (lf 101165136543766) (lf 7047094345) (lf 7047094345)) (lf 17114783959) (lf 15436144742)) (node (node (lf 56628540203047) (lf 15234940950) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564384967) (lf 114361021104176) (lf 14564384967) (lf 14564384967)) (lf 3424565) (lf 136350985551916))) (node (node (node (lf 204817) (lf 1116994970222805046) (lf 204817) (lf 204817)) (node (lf 12148170915) (lf 7674638245168773726220) (lf 12148170915) (lf 12148170915)) (lf 57731273498665) (lf 1144008872412823596)) (node (node (lf 10805715085) (lf 119861130395734) (lf 10805715085) (lf 10805715085)) (node (lf 8523341879) (lf 5903633724897170210836) (lf 8523341879) (lf 8523341879)) (lf 7583965233) (lf 123157785665594)) (node (node (lf 2214813709) (lf 1080990369439416422) (lf 2214813709) (lf 2214813709)) (node (lf 14698504387) (lf 6789149501329412243482) (lf 14698504387) (lf 14698504387)) (lf 1121531563521933496) (lf 125358956388452)) (node (node (lf 7046832169) (lf 1022425977802244128) (lf 7046832169) (lf 7046832169)) (lf 1117015867454570696) (lf 3195205) (lf 837768490630152238))) (node (node (node (lf 1384593) (lf 1117010363385823286) (lf 1384593) (lf 1384593)) (node (lf 828761849185206420) (lf 7969660050658608447502) (lf 828761849185206420) (lf 828761849185206420)) (lf 136904835899561) (lf 125353251864622)) (node (node (lf 14161240211) (lf 16107044942) (lf 14161240211) (lf 14161240211)) (node (lf 14161584323) (lf 101165002326036) (lf 14161584323) (lf 14161584323)) (lf 2056437) (lf 14631403653)) (node (node (lf 4228079639) (lf 1022408384273760268) (lf 4228079639) (lf 4228079639)) (node (lf 12322920481182758551566) (lf 7674638256163890004000) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 3416479) (lf 1144039658134208517)) (node (node (lf 11611234467) (lf 1022431475763118118) (lf 11611234467) (lf 11611234467)) (lf 17047486682) (lf 3277145) (lf 1144016568389681198)))) (node (node (node (node (lf 1597575) (lf 139653010145326) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 15235416144) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 130307766132901) (lf 3449251)) (node (node (lf 918813498284261508) (lf 12482887738) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16711622837) (lf 6125039686479826386958) (lf 16711622837) (lf 16711622837)) (lf 1859787) (lf 1144013270325116980)) (node (node (lf 5972893719) (lf 1835226) (lf 5972893719) (lf 5972893719)) (node (lf 963880284776317062) (lf 7305631311597431685142) (lf 963880284776317062) (lf 963880284776317062)) (lf 8121147495) (lf 139647037456462)) (node (node (lf 99517413499043) (lf 1022399588717477908) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430134467) (lf 7010591501604692099110) (lf 14430134467) (lf 14430134467)) (lf 3522847) (lf 119858310594604))) (node (node (node (lf 122887) (lf 15033860148) (lf 122887) (lf 122887)) (node (lf 132503030833321) (lf 78074720927756) (lf 132503030833321) (lf 132503030833321)) (lf 135805324288199) (lf 837764097616855084)) (node (node (lf 3288473615) (lf 9372026955618059157562) (lf 3288473615) (lf 3288473615)) (node (lf 1126004372998013082) (lf 7010555459613533536270) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7449927727) (lf 131948911968261)) (node (node (lf 14564139161) (lf 136354877866086) (lf 14564139161) (lf 14564139161)) (node (lf 14564270279) (lf 7674701301061115166742) (lf 14564270279) (lf 14564270279)) (lf 8121032793) (lf 16644087928)) (node (node (lf 1035920284480454790) (lf 1022435872735952918) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430036119) (lf 108863999754296) (lf 14430036119) (lf 14430036119)) (lf 3473719) (lf 9150548925446248644652))) (node (node (node (lf 598057) (lf 15034056758) (lf 598057) (lf 598057)) (node (lf 837768498751226002) (lf 114358605185036) (lf 837768498751226002) (lf 837768498751226002)) (lf 132506789404901) (lf 102263507337262)) (node (node (lf 14027071633) (lf 1080981572004216918) (lf 14027071633) (lf 14027071633)) (node (lf 12819308721) (lf 84672327663636) (lf 12819308721) (lf 12819308721)) (lf 132507057856721) (lf 1035930177937129530)) (node (node (lf 221197) (lf 9150621013826612281444) (lf 221197) (lf 221197)) (node (lf 112713566560397) (lf 8560081968405024210970) (lf 112713566560397) (lf 112713566560397)) (lf 1121530463204868280) (lf 136354072682616)) (node (node (lf 12416524455) (lf 1022408385884373028) (lf 12416524455) (lf 12416524455)) (lf 9150593986187843141784) (lf 3211591) (lf 13690650670))) (node (node (node (lf 1646761) (lf 136354072559670) (lf 1646761) (lf 1646761)) (node (lf 1098977826827436180) (lf 6789077437138304417806) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 9150666052579048063144) (lf 136348368306222)) (node (node (lf 810731505810817156) (lf 1035945568885194830) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1613893) (lf 127553281785876) (lf 1613893) (lf 1613893)) (lf 2056439) (lf 126457528492134)) (node (node (lf 1288063580436119566) (lf 1022425976460066828) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1513254010252492816) (lf 114359947362336) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3211529) (lf 1080990363466727526)) (node (node (lf 12550758539) (lf 15235153968) (lf 12550758539) (lf 12550758539)) (lf 15101272225) (lf 3514795) (lf 15034056750)))) (node (node (node (node (lf 1335443) (lf 1144050653250650158) (lf 1335443) (lf 1335443)) (node (lf 34637904994343) (lf 15571116136) (lf 34637904994343) (lf 34637904994343)) (lf 134705543946405) (lf 3359103)) (node (node (lf 3154255887) (lf 1116994970222968890) (lf 3154255887) (lf 3154255887)) (node (lf 16711622809) (lf 7010483402019495477262) (lf 16711622809) (lf 16711622809)) (lf 9224444023323630321834) (lf 8926117942)) (node (node (lf 3825475609) (lf 16644784248) (lf 3825475609) (lf 3825475609)) (node (lf 1035945575395639430) (lf 6789149499130388987926) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8523800631) (lf 1835013)) (node (node (lf 125906229502117) (lf 15234924564) (lf 125906229502117) (lf 125906229502117)) (node (lf 981902380672499858) (lf 118758396592166) (lf 981902380672499858) (lf 981902380672499858)) (lf 3391789) (lf 837764093925867564))) (node (node (node (lf 1171591) (lf 9371972909123995729972) (lf 1171591) (lf 1171591)) (node (lf 16174686377) (lf 82472767504396) (lf 16174686377) (lf 16174686377)) (lf 9076870068535266394310) (lf 963864884028997637)) (node (node (lf 5435957261) (lf 14362968150) (lf 5435957261) (lf 5435957261)) (node (lf 34638576148527) (lf 108861181181966) (lf 34638576148527) (lf 34638576148527)) (lf 16175194343) (lf 139646903238710)) (node (node (lf 120409073868947) (lf 139654620758136) (lf 120409073868947) (lf 120409073868947)) (node (lf 15638012101) (lf 8560226081394077073430) (lf 15638012101) (lf 15638012101)) (lf 136905775456473) (lf 119861129830486)) (node (node (lf 2751782949) (lf 15234973722) (lf 2751782949) (lf 2751782949)) (node (lf 12691900403601495359512) (lf 114361960628286) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3359035) (lf 1144037462198173740))) (node (node (node (lf 1253511) (lf 15033024566) (lf 1253511) (lf 1253511)) (node (lf 11363446580124630417428) (lf 5534689832924518449166) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 132506789404873) (lf 1089582)) (node (node (lf 10134659219) (lf 126458871251046) (lf 10134659219) (lf 10134659219)) (node (lf 104465954111648) (lf 7010483405318030360596) (lf 104465954111648) (lf 104465954111648)) (lf 1085498367919587536) (lf 1144016568860000314)) (node (node (lf 172045) (lf 9372026979807314968678) (lf 172045) (lf 172045)) (node (lf 1062963875027697860) (lf 118757591285786) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2089087) (lf 126458870669414)) (node (node (lf 15637749925) (lf 1044959919126413348) (lf 15637749925) (lf 15637749925)) (lf 1126020317460381850) (lf 3178833) (lf 136347495350318))) (node (node (node (lf 11476770955) (lf 139653010145334) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 7674521152677973508110) (lf 31339772698647) (lf 31339772698647)) (lf 9150666052578913616040) (lf 139647037456430)) (node (node (lf 98966248267908) (lf 136354072559694) (lf 98966248267908) (lf 98966248267908)) (node (lf 125907840344261) (lf 6493947550754970746902) (lf 125907840344261) (lf 125907840344261)) (lf 2056419) (lf 139651668041854)) (node (node (lf 15100813457) (lf 1022399588314824718) (lf 15100813457) (lf 15100813457)) (node (lf 123709085556937) (lf 8560145022098342395936) (lf 123709085556937) (lf 123709085556937)) (lf 3326217) (lf 1144040758250029158)) (node (node (lf 1351106279510458404) (lf 15235219512) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 827491) (lf 3408231) (lf 1785902))))) (node (node (node (node (node (lf 1138821) (lf 123159664312366) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 1044959920468590648) (lf 95119232770189) (lf 95119232770189)) (lf 1859747) (lf 3260777)) (node (node (lf 11476885643) (lf 1144040757645852726) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730988573316399126) (lf 6493947546356924235790) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2056429) (lf 12080685108)) (node (node (lf 83573018345606) (lf 14631485526) (lf 83573018345606) (lf 83573018345606)) (node (lf 1630279) (lf 7674539171474529533974) (lf 1630279) (lf 1630279)) (lf 1728691) (lf 125351037091845)) (node (node (lf 11476983971) (lf 1022413881966198798) (lf 11476983971) (lf 11476983971)) (node (lf 132506252353737) (lf 96768029491236) (lf 132506252353737) (lf 132506252353737)) (lf 3326229) (lf 810742494416715820))) (node (node (node (lf 172037) (lf 1144013269854765108) (lf 172037) (lf 172037)) (node (lf 91277957943850287122169870) (lf 1022435875957178438) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 9003074083391570215076) (lf 3506559)) (node (node (lf 79174434898054) (lf 8412679170193105797178) (lf 79174434898054) (lf 79174434898054)) (node (lf 1414164371814563866) (lf 90169483231246) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15906676909) (lf 117656804573238)) (node (node (lf 12416393367) (lf 16644833400) (lf 12416393367) (lf 12416393367)) (node (lf 5973286981) (lf 7010555464011580047382) (lf 5973286981) (lf 5973286981)) (lf 16712130791) (lf 15301910628)) (node (node (lf 8412526040113757855876) (lf 1022401787874983958) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12618104419007622332438) (lf 104465416306736) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3522863) (lf 1026915279751987244))) (node (node (node (lf 204805) (lf 119859250151478) (lf 204805) (lf 204805)) (node (lf 3959857203) (lf 90169349013516) (lf 3959857203) (lf 3959857203)) (lf 1908841) (lf 1116987274514333740)) (node (node (lf 10805715087) (lf 16107798640) (lf 10805715087) (lf 10805715087)) (node (lf 8523341883) (lf 7969849201842958352398) (lf 8523341883) (lf 8523341883)) (lf 7584161873) (lf 963872583899070522)) (node (node (lf 119859250946186) (lf 125359359737956) (lf 119859250946186) (lf 119859250946186)) (node (lf 13758980291) (lf 7010483408616565243930) (lf 13758980291) (lf 13758980291)) (lf 136905641107641) (lf 1144031962157006934)) (node (node (lf 3825541157) (lf 1022418281220735008) (lf 3825541157) (lf 3825541157)) (lf 136903762043033) (lf 3350935) (lf 9371981911925203976236))) (node (node (node (lf 1384581) (lf 17046683702) (lf 1384581) (lf 1384581)) (node (lf 134702591025317) (lf 7010429358823966933006) (lf 134702591025317) (lf 134702591025317)) (lf 132506789388489) (lf 14630838318)) (node (node (lf 12013723795) (lf 1117019165116268646) (lf 12013723795) (lf 12013723795)) (node (lf 12349472928) (lf 96766955749396) (lf 12349472928) (lf 12349472928)) (lf 679987) (lf 1671301)) (node (node (lf 4228128791) (lf 1022401787203895308) (lf 4228128791) (lf 4228128791)) (node (lf 1062963875027648652) (lf 6789149504627947126816) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1040505) (lf 1080989263955099748)) (node (node (lf 3154485291) (lf 1022421580158320678) (lf 3154485291) (lf 3154485291)) (lf 139653010899158) (lf 3473751) (lf 1026922976333217838)))) (node (node (node (node (lf 1138823) (lf 136354072559662) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 16845930564) (lf 130303739076749) (lf 130303739076749)) (lf 1603338648727339044) (lf 3482023)) (node (node (lf 112711552835723) (lf 963882482926272570) (lf 112711552835723) (lf 112711552835723)) (node (lf 11511308765289616048152) (lf 7305604285601620901902) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 2056431) (lf 1035926879268028468)) (node (node (lf 1253401) (lf 131955757547606) (lf 1253401) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 6789122477532624715798) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16443547829) (lf 136348368306254)) (node (node (lf 55528894308389) (lf 1022431474152505358) (lf 55528894308389) (lf 55528894308389)) (node (lf 1080987069898621072) (lf 114360215797796) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3326231) (lf 1026915279751725100))) (node (node (node (lf 1220741) (lf 8855274923874838855732) (lf 1220741) (lf 1220741)) (node (lf 62125695688749) (lf 1044959922616074328) (lf 62125695688749) (lf 62125695688749)) (lf 108203214782563847118798886) (lf 139647037456389)) (node (node (lf 1187857) (lf 1117012566838542394) (lf 1187857) (lf 1187857)) (node (lf 102816351084699) (lf 7231871352502177021966) (lf 102816351084699) (lf 102816351084699)) (lf 7584210991) (lf 125353251864630)) (node (node (lf 14563877013) (lf 136354743648356) (lf 14563877013) (lf 14563877013)) (node (lf 7047159881) (lf 104463671476246) (lf 7047159881) (lf 7047159881)) (lf 16577781975) (lf 16107217008)) (node (node (lf 88859811120685952419553286) (lf 16845553686) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16577667287) (lf 118759067680816) (lf 16577667287) (lf 16577667287)) (lf 3473717) (lf 139649520484396))) (node (node (node (lf 335889) (lf 1144016568389681206) (lf 335889) (lf 335889)) (node (lf 12148170899) (lf 8560081960708442816524) (lf 12148170899) (lf 12148170899)) (lf 66528037642343) (lf 98964972404782)) (node (node (lf 11879456909) (lf 123159665279062) (lf 11879456909) (lf 11879456909)) (node (lf 8523341871) (lf 82473304375316) (lf 8523341871) (lf 8523341871)) (lf 132507192074449) (lf 1026922978548154426)) (node (node (lf 270363) (lf 1144040764222718054) (lf 270363) (lf 270363)) (node (lf 14698504331) (lf 96767358402586) (lf 14698504331) (lf 14698504331)) (lf 1121531563521802424) (lf 125358956404836)) (node (node (lf 7046897705) (lf 1022431475360464928) (lf 7046897705) (lf 7046897705)) (lf 1008925627905540248) (lf 3260741) (lf 123157382332462))) (node (node (node (lf 1646737) (lf 15034171446) (lf 1646737) (lf 1646737)) (node (lf 1098979476296319140) (lf 5682272792713718054926) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 136905372803273) (lf 125353386082350)) (node (node (lf 7748434236364146507923) (lf 16643981390) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13624729795) (lf 104463537258516) (lf 13624729795) (lf 13624729795)) (lf 2007267) (lf 14631403655)) (node (node (lf 4228079631) (lf 1022413881831981068) (lf 4228079631) (lf 4228079631)) (node (lf 12322920481182758518798) (lf 101165807632416) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 3482023) (lf 1144039658604183652)) (node (node (lf 12550774955) (lf 1022435873809694758) (lf 12550774955) (lf 12550774955)) (lf 17047486678) (lf 3293529) (lf 1671214)))) (node (node (node (node (lf 1204363) (lf 1144039658134208558) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 16846028880) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 134705812644037) (lf 3187075)) (node (node (lf 918828891447050372) (lf 119859250315322) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136901614280873) (lf 6493974567954688507918) (lf 136901614280873) (lf 136901614280873)) (lf 1859755) (lf 1144013270459334708)) (node (node (lf 2214797333) (lf 15302606948) (lf 2214797333) (lf 2214797333)) (node (lf 1035937878814244998) (lf 7674566193072293806102) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 8121147447) (lf 14362386518)) (node (node (lf 125905692565667) (lf 1022401787740766228) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134419) (lf 104464745218086) (lf 14430134419) (lf 14430134419)) (lf 3260709) (lf 123156845477932))) (node (node (node (lf 188423) (lf 1026943872423198772) (lf 188423) (lf 188423)) (node (lf 11879686289) (lf 81373255860236) (lf 11879686289) (lf 11879686289)) (lf 135805324288167) (lf 112161729847340)) (node (node (lf 5435957263) (lf 9372062984415078187066) (lf 5435957263) (lf 5435957263)) (node (lf 1126002723126591642) (lf 101164599672846) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8523735119) (lf 131950321729590)) (node (node (lf 7969822190145161576596) (lf 139653412798566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15638012103) (lf 7969849206241004863510) (lf 15638012103) (lf 15638012103)) (lf 8121032761) (lf 17046683653)) (node (node (lf 126455112851590) (lf 1044959918186889238) (lf 126455112851590) (lf 126455112851590)) (node (lf 16577650839) (lf 114361557975096) (lf 16577650839) (lf 16577650839)) (lf 3522871) (lf 1026940573351444524))) (node (node (node (lf 79791760605869320014184452) (lf 126457528238134) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1482805) (lf 118756651761676) (lf 1482805) (lf 1482805)) (lf 136904835916005) (lf 13691297838)) (node (node (lf 14027202705) (lf 1117010369023246422) (lf 14027202705) (lf 14027202705)) (node (lf 12819308705) (lf 7010456383720266088468) (lf 12819308705) (lf 12819308705)) (lf 132507057856689) (lf 1116994971095728186)) (node (node (lf 2214764557) (lf 9371981942711529554020) (lf 2214764557) (lf 2214764557)) (node (lf 114912724033677) (lf 101165404979226) (lf 114912724033677) (lf 114912724033677)) (lf 2089211) (lf 139652607565950)) (node (node (lf 15637749927) (lf 15235055652) (lf 15637749927) (lf 15637749927)) (lf 1117015867454455960) (lf 3227975) (lf 442414))) (node (node (node (lf 7379454317793767374980) (lf 139652607492150) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1098979476296204436) (lf 82472901722126) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 8855486620552901755048) (lf 136348502523950)) (node (node (lf 83572884127876) (lf 15034171470) (lf 83572884127876) (lf 83572884127876)) (node (lf 1459205866317692932) (lf 8560226080294565445652) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 2023651) (lf 136353133158520)) (node (node (lf 1288063580033433614) (lf 1022431474018287628) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 12396716465226540187664) (lf 118757993938976) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3227913) (lf 1117019160351539302)) (node (node (lf 837764100167843978) (lf 16845766704) (lf 837764100167843978) (lf 837764100167843978)) (lf 15101206689) (lf 3375461) (lf 139651667968046)))) (node (node (node (node (lf 1597587) (lf 98961281433652) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 16846225512) (lf 26941189316623) (lf 26941189316623)) (lf 9003074085041039229124) (lf 3383707)) (node (node (lf 5301739535) (lf 14631256122) (lf 5301739535) (lf 5301739535)) (node (lf 1116994424494424216) (lf 7305631307199385174030) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 16175177957) (lf 9060335670)) (node (node (lf 5972959257) (lf 17047437438) (lf 5972959257) (lf 5972959257)) (node (lf 1646665) (lf 91269531746326) (lf 1646665) (lf 1646665)) (lf 7986798679) (lf 1835141)) (node (node (lf 6641602578041397330052) (lf 16845537300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1761367) (lf 127554489745446) (lf 1761367) (lf 1761367)) (lf 3457325) (lf 7896044227642150830124))) (node (node (node (lf 1237127) (lf 9371981916323250487348) (lf 1237127) (lf 1237127)) (node (lf 16174686353) (lf 7010438364923710062604) (lf 16174686353) (lf 16174686353)) (lf 9076870068535266394278) (lf 1026915281966759980)) (node (node (lf 3288604689) (lf 1786060) (lf 3288604689) (lf 3288604689)) (node (lf 4228341815) (lf 114358739402766) (lf 4228341815) (lf 4228341815)) (lf 17114734831) (lf 139647037456438)) (node (node (lf 120409073868939) (lf 1080983771698561110) (lf 120409073868939) (lf 120409073868939)) (node (lf 14564335817) (lf 6125039693076896153626) (lf 14564335817) (lf 14564335817)) (lf 136905775456441) (lf 123159664713814)) (node (node (lf 3288670247) (lf 1044959918455324698) (lf 3288670247) (lf 3288670247)) (node (lf 1549304248486395928) (lf 118760007204926) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3391803) (lf 8486529189186280128556))) (node (node (node (lf 1384583) (lf 1785910) (lf 1384583) (lf 1384583)) (node (lf 1387137825643986964) (lf 5682263785514463297550) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 132506789404841) (lf 1105966)) (node (node (lf 10403094675) (lf 1035953272311824484) (lf 10403094675) (lf 10403094675)) (node (lf 12752191664) (lf 7674566191972782178324) (lf 12752191664) (lf 12752191664)) (lf 1085498367919587504) (lf 1144016568994218042)) (node (node (lf 2214813719) (lf 9372063008604333998182) (lf 2214813719) (lf 2214813719)) (node (lf 936861435992506508) (lf 7674701303260138422298) (lf 936861435992506508) (lf 936861435992506508)) (lf 1720444884563640382) (lf 126458870685798)) (node (node (lf 12416589993) (lf 1022413883576811558) (lf 12416589993) (lf 12416589993)) (lf 15101288663) (lf 3244369) (lf 139646432886830))) (node (node (node (lf 13624254603) (lf 1035953265466703926) (lf 13624254603) (lf 13624254603)) (node (lf 30239992635415) (lf 7969669057857863204878) (lf 30239992635415) (lf 30239992635415)) (lf 614443) (lf 98964972421172)) (node (node (lf 1237015) (lf 126458870415438) (lf 1237015) (lf 1237015)) (node (lf 918844288368394372) (lf 6789095455934860443670) (lf 918844288368394372) (lf 918844288368394372)) (lf 2056403) (lf 638981)) (node (node (lf 123156108083344) (lf 1022401787338113038) (lf 123156108083344) (lf 123156108083344)) (node (lf 132505178579145) (lf 91270471270436) (lf 132505178579145) (lf 132505178579145)) (lf 3162383) (lf 1144046255204073477)) (node (node (lf 1351106279510458380) (lf 16845832248) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 843875) (lf 3424615) (lf 1835054))))) (node (node (node (node (node (lf 1204357) (lf 15034171438) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 15235268670) (lf 97318390243469) (lf 97318390243469)) (lf 1876069) (lf 3391851)) (node (node (lf 13624369291) (lf 1144046255204073526) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 6789095451536813932558) (lf 1515577) (lf 1515577)) (lf 1941707) (lf 963869282075574277)) (node (node (lf 963853893275631750) (lf 15034138710) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 56630687948871) (lf 7969687076654419230742) (lf 56630687948871) (lf 56630687948871)) (lf 9224480056518695862450) (lf 125353251864654)) (node (node (lf 12013854883) (lf 1022418280012775438) (lf 12013854883) (lf 12013854883)) (node (lf 132506252353681) (lf 8560081973902582349860) (lf 132506252353681) (lf 132506252353681)) (lf 3162391) (lf 837764092583591980))) (node (node (node (lf 303109) (lf 837768491972378676) (lf 303109) (lf 303109)) (node (lf 91277957943850287122137102) (lf 1044959921408114758) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1892455) (lf 3539327)) (node (node (lf 79174434898054) (lf 8855401027962940342330) (lf 79174434898054) (lf 79174434898054)) (node (lf 11584834533905444192282) (lf 6789149494732342476814) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 15906480301) (lf 14630838326)) (node (node (lf 14563877015) (lf 17047486590) (lf 14563877015) (lf 14563877015)) (node (lf 7047028805) (lf 7674638250666331865110) (lf 7047028805) (lf 7047028805)) (lf 16712130775) (lf 15435874309)) (node (node (lf 1368103) (lf 1022405086409916438) (lf 1368103) (lf 1368103)) (node (lf 14564384979) (lf 107763951239216) (lf 14564384979) (lf 14564384979)) (lf 3309873) (lf 14631141420))) (node (node (node (lf 335877) (lf 123157785034806) (lf 335877) (lf 335877)) (node (lf 3959873587) (lf 91268860657676) (lf 3959873587) (lf 3959873587)) (lf 62129454243941) (lf 1144008871808172037)) (node (node (lf 11879456911) (lf 16644669560) (lf 11879456911) (lf 11879456911)) (node (lf 4228309039) (lf 8560145012202737745934) (lf 4228309039) (lf 4228309039)) (lf 7584161841) (lf 119859250782266)) (node (node (lf 981886983751221386) (lf 1080990369036763238) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14698520779) (lf 7305631313796454940698) (lf 14698520779) (lf 14698520779)) (lf 136904835801273) (lf 15034171527)) (node (node (lf 7046766629) (lf 15235022880) (lf 7046766629) (lf 7046766629)) (lf 136904298930377) (lf 3547567) (lf 9372026947921477763116))) (node (node (node (lf 1646725) (lf 119861129429046) (lf 1646725) (lf 1646725)) (node (lf 134702591025301) (lf 7231790287708884205582) (lf 134702591025301) (lf 134702591025301)) (lf 132506789388457) (lf 15033475118)) (node (node (lf 14161207443) (lf 1785934) (lf 14161207443) (lf 14161207443)) (node (lf 4765294659) (lf 7674638249566820237332) (lf 4765294659) (lf 4765294659)) (lf 1666396739890462770) (lf 1671303)) (node (node (lf 4228128783) (lf 1022405085738827788) (lf 4228128783) (lf 4228128783)) (node (lf 44535523106831) (lf 7010510433512864399392) (lf 44535523106831) (lf 44535523106831)) (lf 1040497) (lf 1117018060839911524)) (node (node (lf 3959791659) (lf 1130507971215212582) (lf 3959791659) (lf 3959791659)) (lf 15034171606) (lf 3178841) (lf 1080966172666970158)))) (node (node (node (node (lf 1204359) (lf 139652607492142) (lf 1204359) (lf 1204359)) (node (lf 792728653582860428) (lf 15235334214) (lf 792728653582860428) (lf 792728653582860428)) (lf 1603336999258325028) (lf 3391859)) (node (node (lf 112711552868493) (lf 123158994042938) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622761) (lf 7674539167076483022862) (lf 12416622761) (lf 12416622761)) (lf 1958091) (lf 1035926879402246196)) (node (node (lf 1677910037) (lf 136353804124246) (lf 1677910037) (lf 1677910037)) (node (lf 98531217821735768226848774) (lf 87970996813846) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2023543) (lf 136348502523982)) (node (node (lf 55528894341157) (lf 1022435872199081998) (lf 55528894341157) (lf 55528894341157)) (node (lf 8855446076609772716176) (lf 96768163708966) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3408159) (lf 1080958476085477420))) (node (node (node (lf 1351813) (lf 13691682868) (lf 1351813) (lf 1351813)) (node (lf 11216124826914660876304) (lf 5460875833932270125068) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 108203214782563297027211302) (lf 94566925844524)) (node (node (lf 1140973581) (lf 1080987068354396218) (lf 1140973581) (lf 1140973581)) (node (lf 1126004372998078634) (lf 7305658328797149446158) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8523735143) (lf 125353386082358)) (node (node (lf 12416458905) (lf 139653278580836) (lf 12416458905) (lf 12416458905)) (node (lf 13490512069) (lf 114359276273686) (lf 13490512069) (lf 13490512069)) (lf 1144050661371723990) (lf 16107233392)) (node (node (lf 92370185240710) (lf 1022425977131155478) (lf 92370185240710) (lf 92370185240710)) (node (lf 14564384919) (lf 127555160834096) (lf 14564384919) (lf 14564384919)) (lf 3408183) (lf 8412679162496524402732))) (node (node (node (lf 335897) (lf 1671222) (lf 335897) (lf 335897)) (node (lf 12550824099) (lf 7969822179145682452492) (lf 12550824099) (lf 12550824099)) (lf 66528037642341) (lf 3624255493)) (node (node (lf 14026940557) (lf 1026938376475672662) (lf 14026940557) (lf 14026940557)) (node (lf 17114325179) (lf 7010438369321756573716) (lf 17114325179) (lf 17114325179)) (lf 132507192074417) (lf 1026922978682372154)) (node (node (lf 1812111373) (lf 1117024664016584816) (lf 1812111373) (lf 1812111373)) (node (lf 981896882577490058) (lf 7010555466210603302938) (lf 981896882577490058) (lf 981896882577490058)) (lf 9187586568371679461560) (lf 126458468032614)) (node (node (lf 11342766245) (lf 1022435873407041568) (lf 11342766245) (lf 11342766245)) (lf 1117015867454570648) (lf 3342661) (lf 1144013269854748718))) (node (node (node (lf 1384601) (lf 126458467762230) (lf 1384601) (lf 1384601)) (node (lf 1098979476296319124) (lf 5903633721598635327502) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 136905372803241) (lf 126452763508782)) (node (node (lf 10182836929063844724740) (lf 17046683726) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 14161600707) (lf 114359142055956) (lf 14161600707) (lf 14161600707)) (lf 2007251) (lf 15034056837)) (node (node (lf 4228046863) (lf 1022418279878557708) (lf 4228046863) (lf 4228046863)) (node (lf 12322920480632667160590) (lf 7969822190140798730272) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3547567) (lf 1144039658738401380)) (node (node (lf 11611234443) (lf 1044959919260631078) (lf 11611234443) (lf 11611234443)) (lf 17047437526) (lf 3342681) (lf 117661435084846)))) (node (node (node (node (lf 1335435) (lf 1144040757645852718) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 15235481688) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 134705812644005) (lf 3219847)) (node (node (lf 918828891648401540) (lf 123157785198650) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 136901614280857) (lf 6789122473134578204686) (lf 136901614280857) (lf 136901614280857)) (lf 2056395) (lf 102263507337270)) (node (node (lf 3825410069) (lf 15436824678) (lf 3825410069) (lf 3825410069)) (node (lf 8486466154191170060422) (lf 8560009908611962896406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8523800679) (lf 14362402902)) (node (node (lf 99517413531813) (lf 1022405086275698708) (lf 99517413531813) (lf 99517413531813)) (node (lf 14698569923) (lf 107763280150566) (lf 14698569923) (lf 14698569923)) (lf 3162407) (lf 1026915279751790636))) (node (node (node (lf 319495) (lf 1080987067951743028) (lf 319495) (lf 319495)) (node (lf 16174686381) (lf 7010429357724455305228) (lf 16174686381) (lf 16174686381)) (lf 128108608413863) (lf 94566926106668)) (node (node (lf 2214731789) (lf 1671246) (lf 2214731789) (lf 2214731789)) (node (lf 9224227823600260169882) (lf 7010591488410552565774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8523735087) (lf 136348368306230)) (node (node (lf 1269787) (lf 136355548954736) (lf 1269787) (lf 1269787)) (node (lf 14027399365) (lf 8560145016600784257046) (lf 14027399365) (lf 14027399365)) (lf 8120901689) (lf 17046741118)) (node (node (lf 126455045701766) (lf 1022405086678351898) (lf 126455045701766) (lf 126455045701766)) (node (lf 9076770979996205891734) (lf 118759604551736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277113) (lf 1026943871886327852))) (node (node (node (lf 1106053) (lf 139651667968054) (lf 1106053) (lf 1106053)) (node (lf 31339638464533) (lf 127552744914956) (lf 31339638464533) (lf 31339638464533)) (lf 128108608659625) (lf 8926117934)) (node (node (lf 1204243) (lf 1144031966787518550) (lf 1204243) (lf 1204243)) (node (lf 12819243169) (lf 7674539170375017906196) (lf 12819243169) (lf 12819243169)) (lf 132507057660081) (lf 1116994971229945914)) (node (node (lf 270357) (lf 9372026978707803340900) (lf 270357) (lf 270357)) (node (lf 130306155323533) (lf 104463939911706) (lf 130306155323533) (lf 130306155323533)) (lf 2056411) (lf 125359359041636)) (node (node (lf 11879653541) (lf 16845668388) (lf 11879653541) (lf 11879653541)) (lf 14698569883) (lf 3342663) (lf 14630174766))) (node (node (node (lf 9597722763) (lf 125359358771254) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930791) (lf 7010438366023221690382) (lf 34638441930791) (lf 34638441930791)) (lf 9150634525732254580904) (lf 139646432821253)) (node (node (lf 810731505810817156) (lf 126458467762254) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11953940559313576148996) (lf 5903651740395191353366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2023635) (lf 139651667968005)) (node (node (lf 1318945) (lf 1022435872064864268) (lf 1318945) (lf 1318945)) (node (lf 12396716465226540187664) (lf 127554087092256) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3260681) (lf 1117019160485757030)) (node (node (lf 1417261) (lf 1022431476434206768) (lf 1417261) (lf 1417261)) (lf 123709622460577) (lf 3391845) (lf 14630371374)))) (node (node (node (node (lf 1597603) (lf 12080037940) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 1044939574134726718) (lf 34637904994319) (lf 34637904994319)) (lf 9003074085041039229092) (lf 3408255)) (node (node (lf 5301985295) (lf 15033909306) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 7674566188674247294990) (lf 1531963) (lf 1531963)) (lf 16175177933) (lf 442373)) (node (node (lf 5973155865) (lf 15302656100) (lf 5973155865) (lf 5973155865)) (node (lf 4899528773) (lf 7010510428015306260502) (lf 4899528773) (lf 4899528773)) (lf 7986798647) (lf 1835015)) (node (node (lf 8412490009117514285188) (lf 1022425976996937748) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48934106587159) (lf 7674701309857208188966) (lf 48934106587159) (lf 48934106587159)) (lf 3408175) (lf 13691617324))) (node (node (node (lf 1368199) (lf 9372026952319524274228) (lf 1368199) (lf 1368199)) (node (lf 1080961228892078224) (lf 84671790792716) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 8781695141208057757862) (lf 1035922481221517356)) (node (node (lf 5436088337) (lf 1835212) (lf 5436088337) (lf 5436088337)) (node (lf 69823216705591) (lf 118756785979406) (lf 69823216705591) (lf 69823216705591)) (lf 17114718439) (lf 112162669371450)) (node (node (lf 102264984453258) (lf 1035951073959657558) (lf 102264984453258) (lf 102264984453258)) (node (lf 15638077641) (lf 6493974574551758274586) (lf 15638077641) (lf 15638077641)) (lf 136905775325369) (lf 1080981565829988357)) (node (node (lf 3825541159) (lf 1022407286104293408) (lf 3825541159) (lf 3825541159)) (node (lf 136904298930391) (lf 127556100358206) (lf 136904298930391) (lf 136904298930391)) (lf 3440955) (lf 8855464070661142249516))) (node (node (node (lf 1646727) (lf 1835062) (lf 1646727) (lf 1646727)) (node (lf 101716973740197) (lf 5903624714399380570126) (lf 101716973740197) (lf 101716973740197)) (lf 136904835915977) (lf 117653515911173)) (node (node (lf 12013707411) (lf 1080989268585611364) (lf 12013707411) (lf 12013707411)) (node (lf 12752191648) (lf 90169885884436) (lf 12752191648) (lf 12752191648)) (lf 1085498367919390896) (lf 13690847237)) (node (node (lf 2214813711) (lf 1022395190134030348) (lf 2214813711) (lf 2214813711)) (node (lf 8707800064226900869260) (lf 7969849208440028119066) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114783935) (lf 139653010219134)) (node (node (lf 15637815465) (lf 1022418281623388198) (lf 15637815465) (lf 15637815465)) (lf 17114603739) (lf 3260753) (lf 12482723886))) (node (node (node (lf 10403045515) (lf 1117018059967332406) (lf 10403045515) (lf 10403045515)) (node (lf 34638307581975) (lf 8559964868217642598414) (lf 34638307581975) (lf 34638307581975)) (lf 1630363544824922154) (lf 837768495663366196)) (node (node (lf 5838921751) (lf 131956428636238) (lf 5838921751) (lf 5838921751)) (node (lf 8412634141899923931268) (lf 84672461881366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056371) (lf 1105998)) (node (node (lf 2617548835) (lf 1022405085873045518) (lf 2617548835) (lf 2617548835)) (node (lf 132506252353741) (lf 7010510435711887654948) (lf 132506252353741) (lf 132506252353741)) (lf 3178773) (lf 1144046255673950320)) (node (node (lf 1351104630041640972) (lf 1022425979412856888) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1876195) (lf 3457383) (lf 16643981358))))) (node (node (node (node (node (lf 1335429) (lf 126458467762222) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 16845881406) (lf 130304007577765) (lf 130304007577765)) (lf 57731139018789) (lf 3457387)) (node (node (lf 7453250302387237781643) (lf 1144050653250650166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136309) (lf 84671925010446) (lf 66524279136309) (lf 66524279136309)) (lf 1941675) (lf 963869285229969460)) (node (node (lf 117657945956486) (lf 125358687682646) (lf 117657945956486) (lf 117657945956486)) (node (lf 98530627489893313900199942) (lf 6125039690877872898070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16712114405) (lf 126452897726542)) (node (node (lf 8338730055520019054755) (lf 16845488142) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1008921229187940496) (lf 101166076067876) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3211543) (lf 963864884029014060))) (node (node (node (lf 565253) (lf 7896044232040197341236) (lf 565253) (lf 565253)) (node (lf 91277957943849737030778894) (lf 1022435876628267088) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 57731273252903) (lf 9060335621)) (node (node (lf 9664848006) (lf 9150548933142830039098) (lf 9664848006) (lf 9664848006)) (node (lf 105015911276699) (lf 91268994875406) (lf 105015911276699) (lf 105015911276699)) (lf 1080994217999302828) (lf 15033475126)) (node (node (lf 10805780629) (lf 126459138850916) (lf 10805780629) (lf 10805780629)) (node (lf 5973352521) (lf 8560081966206000955414) (lf 5973352521) (lf 5973352521)) (lf 17114783975) (lf 15436128358)) (node (node (lf 56628540153895) (lf 1022408384944848918) (lf 56628540153895) (lf 56628540153895)) (node (lf 119311441748119) (lf 108863462883376) (lf 119311441748119) (lf 119311441748119)) (lf 3375413) (lf 15033794604))) (node (node (node (lf 598021) (lf 1026922976333217846) (lf 598021) (lf 598021)) (node (lf 12550840499) (lf 96766418878476) (lf 12550840499) (lf 12550840499)) (lf 66527500755045) (lf 1144008872278605868)) (node (node (lf 14026940559) (lf 17047322750) (lf 14026940559) (lf 14026940559)) (node (lf 69823216672815) (lf 5682272796012252938260) (lf 69823216672815) (lf 69823216672815)) (lf 62129454063665) (lf 123157785649210)) (node (node (lf 2214813717) (lf 1144039664711090276) (lf 2214813717) (lf 2214813717)) (node (lf 13758980235) (lf 7674566195271317061658) (lf 13758980235) (lf 13758980235)) (lf 1121531563521933528) (lf 125358956118021)) (node (node (lf 3825606697) (lf 1022424878290599968) (lf 3825606697) (lf 3825606697)) (lf 136904298930329) (lf 3178821) (lf 98959670804526))) (node (node (node (lf 1253521) (lf 123159664312374) (lf 1253521) (lf 1253521)) (node (lf 134702322458773) (lf 7305577264003856629774) (lf 134702322458773) (lf 134702322458773)) (lf 136904835899593) (lf 15033491502)) (node (node (lf 12013756563) (lf 1835086) (lf 12013756563) (lf 12013756563)) (node (lf 13356277955) (lf 8560081965106489327636) (lf 13356277955) (lf 13356277955)) (lf 2023669) (lf 117661435486294)) (node (node (lf 1812127759) (lf 1022407284762116108) (lf 1812127759) (lf 1812127759)) (node (lf 43435743043599) (lf 96767761055776) (lf 43435743043599) (lf 43435743043599)) (lf 991345) (lf 1117018060974129252)) (node (node (lf 3959808043) (lf 1022425978204897318) (lf 3959808043) (lf 3959808043)) (lf 139653010899158) (lf 3211609) (lf 1116994970222805038)))) (node (node (node (node (lf 1335431) (lf 131956428636206) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907620) (lf 16845946950) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 134706081112293) (lf 3252619)) (node (node (lf 774698310208405636) (lf 1080976073238118458) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416622745) (lf 7969687072256372719630) (lf 12416622745) (lf 12416622745)) (lf 1958059) (lf 1080962874132037637)) (node (node (lf 3825410071) (lf 139652339056726) (lf 3825410071) (lf 3825410071)) (node (lf 127008023060679) (lf 7010483406417541988374) (lf 127008023060679) (lf 127008023060679)) (lf 8523817079) (lf 139646433083397)) (node (node (lf 88253503491431971867082756) (lf 1044959917650018318) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698602707) (lf 101166210285606) (lf 14698602707) (lf 14698602707)) (lf 3490079) (lf 963864884029079596))) (node (node (node (lf 1613957) (lf 14631206964) (lf 1613957) (lf 1613957)) (node (lf 11879686313) (lf 5903597691702104670220) (lf 11879686313) (lf 11879686313)) (lf 131407277777095) (lf 94566925910060)) (node (node (lf 2214731791) (lf 1144037463137697850) (lf 2214731791) (lf 2214731791)) (node (lf 1126004372998078618) (lf 96766553096206) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7449927759) (lf 126452897726518)) (node (node (lf 14563942553) (lf 131956831289446) (lf 14563942553) (lf 14563942553)) (node (lf 14027399367) (lf 118757322850326) (lf 14027399367) (lf 14027399367)) (lf 2039929) (lf 16643981317)) (node (node (lf 1035920284480454790) (lf 1022431474689376278) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430134423) (lf 104465953177656) (lf 14430134423) (lf 14430134423)) (lf 3424567) (lf 8486466138791496826924))) (node (node (node (lf 598041) (lf 117661435084854) (lf 598041) (lf 598041)) (node (lf 12550824083) (lf 104463000387596) (lf 12550824083) (lf 12550824083)) (lf 108807751488355205353373736) (lf 8925921326)) (node (node (lf 11879587985) (lf 1035945575730430038) (lf 11879587985) (lf 11879587985)) (node (lf 17047216314) (lf 5903651739295679725588) (lf 17047216314) (lf 17047216314)) (lf 132507191877809) (lf 1035930177802911802)) (node (node (lf 221205) (lf 1144046261780856944) (lf 221205) (lf 221205)) (node (lf 114912724082829) (lf 7674638252865355120666) (lf 114912724082829) (lf 114912724082829)) (lf 1121531562716496056) (lf 131956025982981)) (node (node (lf 11879653543) (lf 1044959918857977888) (lf 11879653543) (lf 11879653543)) (lf 1117012018962432152) (lf 3162439) (lf 102258474139694))) (node (node (node (lf 1646745) (lf 131956025983030) (lf 1646745) (lf 1646745)) (node (lf 9002839869819446395028) (lf 6493929531958414721038) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9150666052579048063176) (lf 131948911902725)) (node (node (lf 99516071190675) (lf 119861129429070) (lf 99516071190675) (lf 99516071190675)) (node (lf 8338874188302428700867) (lf 118757188632596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2007219) (lf 125358016864356)) (node (node (lf 1288063580436119574) (lf 15234859020) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1712209) (lf 104464342564896) (lf 1712209) (lf 1712209)) (lf 3178761) (lf 1080990363332509798)) (node (node (lf 12550758563) (lf 1022418282294476848) (lf 12550758563) (lf 12550758563)) (lf 15101272273) (lf 3318163) (lf 14631403566)))) (node (node (node (node (lf 1597579) (lf 1144046255204073518) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 16846094424) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 128108474179749) (lf 3416479)) (node (node (lf 1171471) (lf 1080966172667134010) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 87970459942926) (lf 16711622825) (lf 16711622825)) (lf 1663147) (lf 13691297846)) (node (node (lf 5972893717) (lf 16107913328) (lf 5972893717) (lf 5972893717)) (node (lf 1035945575462789254) (lf 90170020102166) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 8523800663) (lf 1785861)) (node (node (lf 125905692598437) (lf 1022413882368851988) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698569875) (lf 114360350015526) (lf 14698569875) (lf 14698569875)) (lf 3375405) (lf 1144008871808253996))) (node (node (node (lf 581639) (lf 1144037462735044660) (lf 581639) (lf 581639)) (node (lf 132503030833297) (lf 5903633720499123699724) (lf 132503030833297) (lf 132503030833297)) (lf 135805189808295) (lf 11543814188)) (node (node (lf 3288473613) (lf 117661435084878) (lf 3288473613) (lf 3288473613)) (node (lf 1564735) (lf 104463134605326) (lf 1564735) (lf 1564735)) (lf 7449731119) (lf 139646432886789)) (node (node (lf 483355) (lf 139654083887216) (lf 483355) (lf 483355)) (node (lf 14564270277) (lf 8560181045397803286550) (lf 14564270277) (lf 14564270277)) (lf 66527500640313) (lf 17046757502)) (node (node (lf 1384489) (lf 1022413882771505178) (lf 1384489) (lf 1384489)) (node (lf 1549287205854838808) (lf 107764890763326) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3309881) (lf 1080987067414872108))) (node (node (node (lf 1187975) (lf 14630371382) (lf 1187975) (lf 1187975)) (node (lf 1387139475112869924) (lf 8560226075896518934540) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 136905372803303) (lf 376837)) (node (node (lf 1543675923) (lf 136354073247864) (lf 1543675923) (lf 1543675923)) (node (lf 12416589985) (lf 87970862596116) (lf 12416589985) (lf 12416589985)) (lf 132506789224625) (lf 1144016568389681157)) (node (node (lf 270349) (lf 9372063007504822370404) (lf 270349) (lf 270349)) (node (lf 130305886822541) (lf 114359544709146) (lf 130305886822541) (lf 130305886822541)) (lf 2056379) (lf 125359359058020)) (node (node (lf 12416524453) (lf 1022424878559035428) (lf 12416524453) (lf 12416524453)) (lf 14698504347) (lf 3457359) (lf 15032827950))) (node (node (node (lf 10403029131) (lf 131956428636214) (lf 10403029131) (lf 10403029131)) (node (lf 34638441930775) (lf 7305586271203111387150) (lf 34638441930775) (lf 34638441930775)) (lf 9150666052579047833768) (lf 139646903238702)) (node (node (lf 98966046916740) (lf 131956025983054) (lf 98966046916740) (lf 98966046916740)) (node (lf 1459221259681832964) (lf 6125012669280108625942) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 2023603) (lf 139651668025470)) (node (node (lf 15100813465) (lf 1044959917515800588) (lf 15100813465) (lf 15100813465)) (node (lf 1513271052884049936) (lf 7674701306558673305632) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 3293449) (lf 1144040758115811430)) (node (node (lf 26941055082509) (lf 1044959919931719728) (lf 26941055082509) (lf 26941055082509)) (lf 123709555343520) (lf 3457381) (lf 15033024558)))) (node (node (node (node (lf 7158066364012550996100) (lf 963869282075590708) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34637770711055) (lf 1044959920871243838) (lf 34637770711055) (lf 34637770711055)) (lf 8707908163813707907236) (lf 3441023)) (node (node (lf 81605370723237347941498886) (lf 126456320278586) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1414164371814629418) (lf 8560009904213916385294) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 16175177901) (lf 1089590)) (node (node (lf 10268893333) (lf 15436873830) (lf 10268893333) (lf 10268893333)) (node (lf 5436416071) (lf 7305658333195195957270) (lf 5436416071) (lf 5436416071)) (lf 7986667575) (lf 1835143)) (node (node (lf 8412526037914533249156) (lf 1022435872601735188) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48934106488855) (lf 7969849215037097885734) (lf 48934106488855) (lf 48934106488855)) (lf 3440943) (lf 963882481986748460))) (node (node (node (lf 1630343) (lf 9372062981116543303732) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 87970325725196) (lf 1466419) (lf 1466419)) (lf 9076843046387410583718) (lf 1035922481355735084)) (node (node (lf 5436219409) (lf 15302492260) (lf 5436219409) (lf 5436219409)) (node (lf 4228341807) (lf 127552879132686) (lf 4228341807) (lf 4228341807)) (lf 139654084813030) (lf 12483338298)) (node (node (lf 119857170497674) (lf 1080987070233444438) (lf 119857170497674) (lf 119857170497674)) (node (lf 15638143177) (lf 6789122479731647971354) (lf 15638143177) (lf 15638143177)) (lf 136905641238745) (lf 1080981567373705302)) (node (node (lf 7046766631) (lf 1022408385615937568) (lf 7046766631) (lf 7046766631)) (node (lf 123709622509721) (lf 127557308317776) (lf 123709622509721) (lf 123709622509721)) (lf 3473723) (lf 9150611975841031946284))) (node (node (node (lf 1187973) (lf 16107044918) (lf 1187973) (lf 1187973)) (node (lf 99517816152213) (lf 6124985643284297842702) (lf 99517816152213) (lf 99517816152213)) (lf 136904835915945) (lf 117656670355502)) (node (node (lf 14161191059) (lf 1117018065604640868) (lf 14161191059) (lf 14161191059)) (node (lf 12752126112) (lf 7010510426915794632724) (lf 12752126112) (lf 12752126112)) (lf 1085498367650955440) (lf 13691297870)) (node (node (lf 4228128795) (lf 1022398488668962828) (lf 4228128795) (lf 4228128795)) (node (lf 1062963875027697804) (lf 8560226083593100328986) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17114718399) (lf 1035953267547095140)) (node (node (lf 15637881001) (lf 15235072038) (lf 15637881001) (lf 15637881001)) (lf 17114603735) (lf 3342673) (lf 119859250151470))) (node (node (node (lf 11476787339) (lf 1144039658134208566) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855654) (lf 5903651735997144842254) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1958125) (lf 112162266718260)) (node (node (lf 84023517546404981246148614) (lf 1080989262411497550) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1026930679425286276) (lf 7010456384819777716246) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1859795) (lf 14630838350)) (node (node (lf 11208532131) (lf 1022407284896333838) (lf 11208532131) (lf 11208532131)) (node (lf 123709085556881) (lf 7305658340891777351716) (lf 123709085556881) (lf 123709085556881)) (lf 3195157) (lf 1144050653720461432)) (node (node (lf 97318390292645) (lf 1022431476971077688) (lf 97318390292645) (lf 97318390292645)) (lf 1892579) (lf 3539303) (lf 17046683694))))))
set_option maxRecDepth 524288 in
private def p19880 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdf41b149e5829a26d24f0c1e7178d275607e8305163d13e622b852309f126ae1b08652933708a4110498788ae250e25c84da8eaf1d5c5de45d78c16175a3abc407176d1d160f3829e8dd31ba451f814d16811ba60a3815314791b461fc8029005e1b441a083610ded1b4636c867703ce090c14f84b108f913a6015802d09d11b360f382b9053d1b0e1fa817a8bef095c2fb860b0b551a8e14882688d3708d410b468d88561b4414f466b891e1372330c5a10b7d0896258851d035230d4112463f831a274a2b9c1b913d915a625d856089fb00a401684db091e084224ac1e3031a125227cc4b9087513c629283bd0a8d125628a84b3058e06a45508b7f06ce15a2245c3fd0a0e118420d400f801e00a4017849506c2122a274c29104dd122e2aa86e887c7182c2fb437586ea15cc029400f89fa13e4335800f0916137436685550aa613c4274823b18ce2f9c2a583c3078e0f8a272c6af09ca152a2c2c6130b0918361e3807289cb04b4346400f8916003c26e427b895e147462785f904f6185c30684e4801f00e401f803d0076003c50989fb130e278450789ab04f20d9434d400f88ae151427d803b007e13c41da800f0aa6155c148823505a21d5c31f8661142e283c1cf89aa8cd713e436684d70e8a250c4cd89d48cc300f42a985570e861b0c351866b0cc1266e27d803b09e200fc1da803d0072285c4c389e113e6283c4cd89aa93ab13c42748be70a95266e10d839f0cc115fe30a857e8e8b1d144a1c3850aaa154c1f447458a8a135c23683ef0aaa1d14636807290670f1c3a4c38500e516be30885ae8af7184c2bd466b858219aa368cc270b7d1abe097868d819e01ca27cc4fd0d9a122c26d84d909f200b40178a1b13aa101c50544f981a613a4278854903b620cc2a984f90916155c0398c07001e00fc21d8291046a0b443ab87490c7f1b443bc868d0d5e18fc0c682bd171119ae0d489e489fb1b3427c84f1091613a427e866b08c2136c26c841b0a9210740ed80d3005e01cc007875783b60a4411a819a8e93286c4f08427141d19ae366848b0e9219ac0ed846d09b51b36278848b09d211ac26c86ad8676151a335c74909fa19ac2a985570d9a08ec63582d10eda0b04503466b8e9213f424584dd09b6115c3ab8bf113c2250c3b086ad035219aa4a1c72317cd1d2627e84e909e2152423589430aaa1d224a1c4fd0916250c26e44fd9066118427e483389e213a42a381310a9113f62458c6f09ba0a6427884e90a960f1c095823509fa13a4136806100da068c27e84e904da27ec4cd89d504aa20ca637c29909e213a42a4854b09ae31b609782e2928713a4278854908d611b42a589430eaf0e143ab494387de1d2a3abc55512851d2e3aa875700e51d263a5874918cd31ae335866918cd1b3636686cb18cd16b65e485ac8aeb014c2ba85e88ae715cc30785da8edb1dac3b6807298d304c403941438aaa155c0a0c14300260502633c23b047201ca632c38f05da0c42631cc5307b212641cb839503da07a400f4c61849e093461d4c5f8aa6149c25e856098a3147c62845e18c221782624cc490ac1317609881db18b7034c03945c18b8a170262cc5b1184f182c2fe447d88fa309c2df4c23857a308a62bc24505760a7a614c3fb1851315606280a298a7124427f83d898a303f41414c4f860a10a2569c14b02aa2b4a61ec33900e52f0e2ab847105662f0c126824f187931362ba805288e3155c24b81ef03e211c22dbc5ef0b6d312e21a8474989313dc15646078c0e11f2623c06b188b01bc0bd43cd81c204221e4c3c900de0f32621c0fd058a06a458e4c4185360b8a216c3fb085930fe0e981cd083906be1ff8403035d30f61a58349003d30ee1a38343003d30e600d813e986f17ec30f46058802100c00f45bb894a30222d1c3fd094630222b4c3fb08fa18142b4861d0ab515ae1fd85bb0b7e15a42b5859d0bf2181c113842d06ce11f22b6c56d0b4530d62158c338b3e17ee30885fa9863079c1104c2f83c608ac1104c2d891e11fc1074c2b891e122c1564c29860a10b2613c60b0c0d309611a820e9847091414f4c2183ce09141524c1f824a040a2d0c60b0b4130762d0860b0c41306e01e81ac8b6b0a2402985b50aeb18242ba4c1985ce0c4a139c02d039a05fc0cf426984d213bc1394c17807a073c0d64c1581be03742824c13848e0ab2608c02b0a1203e21d5c3f309b90e961d283ab0a09303e015812900e5303613682690a12142c0ec8474981700fc17583109813155c0f58498980f00f40e8807281e3036c0784c05827a04fc1548c0387ae1262600c0db025203c25ffc32f07152ff601f833300e52fee14d8453033d2fe61ff85530a4e14125fbc08f01221294107408f8052023a5f8c03d17e12fce0e68bf297eb0b4c16b8ba297e700f40bf81b097e306c4003807297df00f40e781b28b9f184c2e74bed86f201ca0b9c2a502e62fae2dd86170b192fa615f809d02e12f9e14b829900e52f9628c82c90ab52f8e19e807297c3036407b4bdf80ce0f2a5eec61b0b712f6e2ab81eb05612f161fc8bc497b3091c1384bd787fa106a5eac555068a0f625e9c1e505452f46148826c979f0cdc2a34bcd81fa05ba5e5c61d1793185c2dd4bc784860a7a5e2c18d0819186630d861897870f6428182b288e30f641ca8397003d11be237807108e1) (ReplayFast.packedGroup 6 0x30fe034806d02f530ae27384ef1856158261ac067071930be09b82a09843091c1364c1f8242040a60ec1991833128c2114c1389420bfa603c1eb055902a6123850480ff01fc0544c0183d61a625fdc079011d1b460968072887f148c2298439087e11fc3688c1b02fe10725fbc30308812fc6173831097c30f1422e8546979f074c60d4bc785e6170c0294bb786620ccc2a3441b88ce106a5bfc4a105f22f5a5bec0e10246040a58fc01b06252b660ef84729543077c23b4a41825203d250dc07d0151285e0cc826a935701f44d54a1380fa028a419c0c7014d1a6e0ea81a28c6307742394617846608bc03945a581c2040a116c5770b4a08b2204c443081118560ee850708e5184e067817a854b079c15245cd83ba11da062c0c5014d06b60f185cc814306b4050427b87f609ea308c55518c5183e0eb8bfa8c170e0c419460980522fda303c2c50c61106e1fe841a844b0fec11246038a36313a2cbc553189104060808596874f13d41d34601893e1a6a27ec52509f917d62558c2e8be30ae461040f9805203e2204c3f9081110a61fd8428831f00940c742f3804e0bca17ac02705e903fe01980fe81db008c076409f8062027a17bc02705ed06ae01a81aa861300dc184430b806e0c2a183c037060d0c3601b830c88570fec21545998c2e16622f7c6170be9172e30485ca8b2718242c945ed8c12180a2eec6090bb9174e30786008b8b183c2e945b38b8a16ca2c8c5c50b21163e2f8858e8b9b182c30345a98c2216a22e1c5c30b99177e2e185ec8bab170c2ef45c98b8617522d2c5ef0b49165630a85c88af3184c2ca40538af2014a2bbc57700a515c62b880528adf15bc029440b87f2102a206c3f9081918de01f8636810300e40404a0f8076307a4fdc553141d15a62a98568935700e462a4759893a27ea382c03f18c91bde0e68c1a8da30ff461f46cf807e30621e6c03b07991a662ab8c128d1b00ac60040f1805603c20d8c03d036106d601e81b4862b00fc18a4319807e0c62189c03f06250c4601f8310862f00fc18b45618aa615820d9c03d03650676016819c856b155c15a43d98aaa0f62049c029012502460148090830f100c0c342ef88020bba07bc02b01ed03ce01580f2815300e4054444187fe1102345c02b17c1041601d8104821300ec08441078076041a053c039014d028e01c80a2812b00a404a40f5805603d2081c03b02051a0601580f8883b0ff420e442187fa108221fc3ff087d10f61ff843c88770ffc21d443987fe10e20cdc02d0335068e01681a2833f00b40cf41a1805a068217ec02f05f90bee01782fa860300bc18042ff805e0bfa156c55705590abe2ab82ae8563155c15842b38aae0aca20fc3fd083d108e1fe84228917126c245467d8aaa314a0d7c03d035d1836165860c8ccb0f740a0464f892607c40f7850507230e441c9801e8c972e345d08279164118de17583128c6b13ac2798546810302040514631896a02745f28c1d044d18be28384610a8d186e0c681f88c1b12c42a8c5150ab5106e2838bcf0835153e2a784e70aa117f62a0853f026516e62b583f68b2f0e4c27e456b878a183227ec3c3076913a6520815915b11256005800d027d0156015802d0d4601520d6c62f0c5a0ae431840a587f612c428e8a12814318f4317862d0c620fec258851d0352079c34640558d0600bc2458723001e02840528495141e01540038063031a13a40d684fd0ca219dc15e869889fb165c27c818d005a2df40d486d10eb113a600780a1014a12540c68a0f09d2194433b82c30d3113a60078a0f09d215ac16086b889d3063434c4495941e0284017848b092a19a4365863b0ed608d427e82c1096a261c22189e10ebe16fc1fd85150c1617f421581a90d5512565078029005a1254274862d046a084424784dd0cca0df432944e9814213a42cbc2b9058e1b62274c05500c6001c0d684f9014200a401684e88ad70b2c36c4495805200b40178637046a084424b83610d2d02960508055000e018c15b864f035a13e4052864b0cfa1a2c0f38245053e06a428e84b10ad61a02052c05500c6001c050864f035a13e415b802f091618d405286690d961d7c0f189e103521474258856b0e09029632c80a10c9e18d40c680070006015403181ad09f20adc02f8029001200b4017806503c61b3c4f085b90c36165c24684bb014a0c4c1b086f10dbe125437b46cf831a13e40168a170d9d18d6014802d005e18d431682350422125c4d544e989d218dc11a84fd0422110c24784dd14360df43714a1b896a14641fc86c713c216fc30587590bfa284e0d4842a8c6b01540318007035a13e405086d10c6927560d489d48c6b0adc36381e713c2284c31e81a90a3a12c42b58634942700a4016802f046a084424b83610dd916d608a85b48da327ec37143a789da0e9c2a544e9805e122c3b58647046a261c368877681430284284824709d11a9e0d48b928d3300b45c4464f8d4e27ec34b40a1805e122c050802f09161c8c031800700aa00b40148a13035a13e431b8683005a06345bd872703521962050c02d0052284c02a800300be0284355867b0c9e18bc0c68699013a2a8a50bc1a916f513e61ff84f8942708d40f58210941f14842b4459787f217cc2cb840b03f2110c11484da94172e1c58b827916f516ae2d5859b8c16166a4fdc029005e)) (q (ReplayFast.packedGroup 6 0x14f45d5829b0a5e014402682e51b660ee42f3859505e509ce06480908397036457180e11696072c0908db08397072c5d681b7003206f45c681b1086a2e9c00d81c3170627c44f9843319d209cc6648ba505ca094c21280d915c6014402680d501da15f42e7830b1b670e6c0834db1828e2d9a6d7c0d915c636760708147169514f614d853d0a8633a266fc12319be03944f889f31b5e2e340dc8d9d170536be0db8cfc9b5303240474d9d84ba14ac0834cdf836e006466f8bad037e36a266fc25301b22b8c028804d036e03544f889f31b3a33a4285850919be11d26d5c0a3155d367612980d915c603845a580e3036e003400284e704da048c6d580731b3a2d9c0618bf51b5b05ac5574d9d82460ecc6ce4dab80a2013406a8cdf86660ce45d38ba501da16042e58cde9b5306c45c64da782c2057459080e116953696173832d05f5368e18f83069b43077c0394d9f88c2126c26d4d9d82b6041c5904d9b837a0a226ccc1611b2f330455740c180ea03040484d9586a602426c9c0d9020936460de81b9174209845c14d8f80ee18226b8c0db1ae13636002800d00e5362e001800b00e5304660880f29b133054079425d84c609742824d87867636161d483109b0703d4608cc1118292f1e01b82e5178d360612e819e9aff077c23a4d7d80f201ec24c4d7b867604941d683ca99930ce46644d7985ca109c1844d3d893e34f26bbc0c1011d35d601480c900e5105618d85c719bd09ce20a8272875f0ebc07281049ae703845074d71825603ca5efc06b17bd2fc61968bf097c7034c5f14d6f841e085406580909adb124c1fe84031a96024403480cb033e083a6b5c39f1365352e2498d4a9ad335644fc4d57815e262a6a5c2151ac2084a493c44b124d27661ff89d91a95238e22288e293b3113422388e08ae7355c2b989d89acf01d40514d65937205244b74d63805a00a410a4d6187fa100c65e4d5f82560f4a6aec33705fd356e08f80d901e5207613c881c9ab3266412a89d29aaf07140df89d093af009c01289d69aab26640a389b89aa702d405e89729aa3002c02b80909a9f09846a249f79a9e27dc0dd89ec9a9f07240df89da933b26741cf89909a9b049c3404d4b87fa0ffc49a8931925611144984d49918a230422388be9a8f036c07b4d4587fa100c6984d43802602424e3c407138d24262e58588920f0ff41ff8909088e241a6a0c4f309fe0ffc20083130769280e50185310a662802501ca030a6a28aa69fc3fd080607640cf4d3d846e137269dc3fd08020bfa69cc23103be136a69bc1290d010a8630e8bc9054134d60aa815712bd26860a589a09a6728a426489f68d5b13cc275833d0d592ede27984eb176d34c60eb819e9a5f101c12b49bb839e06c24d0c9bb02aa055c4d0897701b601dc3024d2d80de01b42394c4b8666312a2bac575076d312e0e98c4a9a570b9c17f4d298b9617a2693c437036134960e881b09a47032c0474d21843e2e3268fca4504fa28e268ec24d03de0ab25e7c441179e10e268dc42303b22f5a68cc4a50429345e5c48b7b04fa2c5a68ac13b18d9344e2908cfe9a23034406982de9a1f032c069835c9a1b12741c080c906bd342e0618a129a13137c16b854e9a0f2f9c039846d0a9d322e2958c8a9a0b12e422b84d8991f137c0c48c8e9a0712ec67f44e198ce137e270847f09bd180e24e837d09b10fee1fd86029a0305b454b45038a060f5423882b499ff0b342b04cfd8032306a67dc123020d33e61258c1504e133de0ec81a299eb079414f4bcd85922f32679c4f704d533c60cc84a3041d33be09583ca9917155c64545b3814a06a42ff85b3050533b6236805500e51b0e06886c299d714fc29c850499d30394071850481af035c0764ce788fe12341ae4c8188e6320423c436386c612141ad4ce5849a07bc1594ce3885e0c4a670c487092e0d7a265c4d1099612620c5c18b05e9172628584228b1717242c54cdf85ca0bca66ec0cd0715336e199831699b311fc246835e99af121424b820e85b30a3416c4cd5869e0d5424c4cd3822e035c1cf80fe99a300440394ccf84960a6a666c0e70a09099e0ec8019182a099c20a819e9997036c0794cc9882e0bfa663c0770121331618984510711330e26b82e0998301d406080a2997f01e40668090997b07540cf4c3d805e30f265dca2313d6109c515418f83ce088a0bec17d031d2fae102819c97d30afc0f38be917d60a8a65cc1a90c0d32de0958680996b04bc1e58cb380d605ea658c24f056532be0648094995b04840834cab831a2a8a654c0c3014d329e1658ca5896a156a651c167153132861668c9f855e0ac427b848f0ac1326e6268c9a993b03a41cc8017027d326e2f483b8993303840824c9784820a0264ac1e318d5324e03380f2992306342054c8f8886102a646c19904e1322e123864f0d31285e2858a1698fb0ef463e4c898a561412643c50b17ad321604e82249907079c6354c818a46110263fc52318ed31f62928c7698f712cc5f24c798a4231de28482910a9531d6247869898e70c141d14c71848e0aca637c51d0352029462ccc5904fd253e12382ae929b25342b1894e835b12dc0d64c6d83e20ac262bc1e518ad31ae04e84b70445319608483cd01c60aba631c24518a12f462848bd098ab125c1094c53824a041a627c2c505761f92624c1d10365) (q (ReplayFast.packedGroup 6 0x6ae01980230aea026605c809882272b8c0aa8b671b720e6c5908051175a03ac5d5832b009e2b8c06a800d003205645238d75025a2e8429b83b90bca161407f8c1b036d03ae57180eb16ce06ac6cc8ae281d7013c0288bad15c6008c025800d000a006409780eb17520ca40858b2100660fc408980730156030c2bb8aaf0b6e05b45fa8ba10a6610541444113825e32ca04cc0b30131042e12e8ae2809f2b8c0868b2101c22d2c027814d148d03ae19d80ea809f2b8c08b8bab02262d9c024804f021601445d68013001a00640648d7506620cdc19d8ba7174a2ea413282170b9e17642618372842f0b946bc8309171a10940d841b7824204b4325417d867a128c2688478828f0954145405195c606dc0a38b210c1e2b8c0db8147164201440be820d82b2291a0dfc20d090e085a0bec10d1706012c06a8013001a00646ba80c9011e04b40fa8ba104aa03b42c0859302fa36da0a3c00d01c22d2c0a3814d16ce291c0908d74836f0c6c199833d067e0ce45d38ba917562e9408b81b7037e2c820dbc33f17560ce45d28333174e0b9419e8ba900d6004c1cf81b70b9e368c132c3651b5506fe011804b01c22d2c0a68a47198206fc557405195c60144590825d81c2053c5a541bf81662f1a0d5cd9d164102666cb8a4680a3006c0288ba7037e2e9404c832306422eac6c38ba881d704bc0688d8c813301445d380990666006c6c2409980a22e9c0df8ba515c62eac04c80eb03562e842028333021a035400d82f70b8e16542e185850bce160c06b8311073603fc14383b8835700640cd8405021a00cc011804b0356014c2e182f683570ccc002801b13e227cc0558bfd025a2d9c05a80bd148e2ea41018ce319aa3312075c099080a2b8c0df8ba5021a094c06b85810b960bda04cc051174e0ccc571810d006603ec011804b0032067c129824b01ae15f42c08579189a02ac12e8c0d04da109421a84ed171a192c07581ab013236d212ec00501562ff400c819f0666006c4f889f3052a11d4218825d07260c42028cae300360edc0288bab19be026e1cf810d0066008c025801300320b9413280d704a6067c20282f50b8e16542e7809b0ae109961cf80330096004c2be85810b9e313404dc3070156026c6d54051876e014457180fb003227c44f9833f037e2e94219830b033e099420a443381f600340028019015610cc039430b85ca0cfc086803301f6008c02580190ade173c21b8d8d061606c4325854507a605e4307430b867e1094229830b07360f3a21bc0fb086704c420acc1b0c950ede18e81bf17490146571810d0066008c025805117560cfc0df8ba505ca10cc02985c3082a00641db819e8867004c0068005015601cc0978b67015e36aa20ac40505e90ede1258ae300a22eac0df8ba505ca0cfc08680d5003227c44f9819d04ca09b46068509084a11e424f84b9076e0e6c1e483ef09b90ede07f858b06150996125833f0026003400280190a8a10641318475072232220dfc01b1991014600c801b19be334c2c3857f021a014406b840504a6067a0dbc339082a2e920c5c167155d01461728cd312120bd2025c04b174206dc0de8cfd1719013620b84748097012c59089f113e610dc5d3818b04a6092c0df805115c609940268bab074a1062132c18b036e00641318b83037236da028c1bf0316092c0db801913e227cc06f82651b2214145c68433036101361cf8051009a035c2c185df076d06fe00c853c834f004c047418b836e00640df8c4b086e2e9c0258b2100a206dc00c801b13e227cc2e88bab073e062c202843f03622e340dc8b8319922e941728ccf15c60bd42e385cf0b0a0c2c0d38cd2999f04a460a853b05352c7e69483b6887f012c59081b7087e2c7a0c5c04b164206dc00c801b13e227cc0cf8b8303722e340d8842508663054571818b1b5d174609885450535062e1728051073e0c2c2e8857f0b2a062a625c04b164206dc00c853d0a822c7e14d8129025a2b8c307cd9916cd14f60db81be886f06dc00c8437037f2eb40df8db6886f312c21b852f00962c84028804d036e001400c89f113e614ec19985410a8a333c60a8bab171a2b8c0dc8b83163e183c12980d70b06177c29e83b8999f10d40d84c4b853210da29ec01b07360c4221bcc4b1a4e2b8c0258b21036e00146dd8b67025a2fd46678437171a06fc5d68bfd018605b4557443780962c840db801913e227cc0d884370a79349e0db801913e227cc0948c15053636446938b8c9b77012c6cc8b209897012c0db84ed09de312c14d8067025204b40758da716cd36e600d83109b6f306c5c64da79b4e36d65098aae9b33054c6cc8a46989713b427389f113e609742858b83037207145c68c4b175936ce199831283170144026818b01ad36be5d28dad86720bfa66fccc91749177629883b88a7b14140748169169510660988545067e0f3a0e5c3330621012e06c8ae301c22d2c0db81cb1742048c66f829b00962e946d88bf50832030c6d64419836e003400c8d8d187a0cb45d681c5037e2e0c5c6819f0362106421f404b93e627c40db81cb1742048c66f853d17560a6c2978051009a012c6d983b8809736d45d381cb1742048c0db8daf16ce036457180e116960144025800d000a17a42ee814d148e03246ba8bfd065e2eb45d484c306ed36d60e58ba10246337c0db89f313e2) (ReplayFast.packedGroup 6 0xa86259813705860a842ad4ccf860e04f25eecbdd0be5333622884da998b08d416f4cbd891e084a5ebc49b17ad32ce24f82128c0b00b40158270827704ec09c8604993730341b04c8d897a10e2644c02f005a108a643c37d18d3127462cc34506bd3136034847486570cac64d4a698a0e29a259bc445166d1f0e3e084450f85312e29184388beb00f401f84408a2306a42fa442b8952112c288842a988b019c6a14c39871e14121dfc3bf026511e6037806d08f130ae1108c33085506461248190983b12f4293843a98271984635419183d20642606c485092e085220ec02d005206fa17dc5c905f610725fbc017003604f217dc33905f52fb600d814497d7142c6464be98252332a1abc1eb18e10d461a8835709312f8e6be809097c30f6c09f4bcf9ade01dc10a4bcd819602525e3c47f091a0d625d3c52308752e9600b8c38946b006c07b44e989d205540ab8a3496ff04ac07a4b1f819a03a24a9c44b12a52ae604d813e818f160450980c719b129a62118d1b033510b6613842c946301dc04949f3846a249e24f84dc9213079c12281a904fe08843a4c5a10b611c162738cf28def158c2b289348d8733ec083811f04d916ee1a285ba8c9f007c01f853c85db0074176853c832306440c3437f86fe2fb2325c49f0c4707ac10745df8bbe3392307c5210ac1179e0d48c59088e0292085c4b5013a042c2ad45e5894a346465e82128bbf005400c813e8bbb11fc27385608ba30e0c3a445cf8bae1684255809d18d6089c26481a517ee0daa2e5c24319e9171e226892686e711ac6764323805e0dca132c32304c9170e18e8bc68b67155c32745ad890235b22cbc51d0b6514f625e853c81ff0d2407f4595893e34e22c9c1270d8516462918be0868f0cdc1e7404d83b20132043c347010d163e0eb8d808b17047c6c9458987de35ea2c3c1df0ba116162408d4a87f712bc1fd458383aa2faa080c525020103e609380f88b0301d46bb457f824e332a2bec32d1a5515e619b8d3a8907142c60e400f8906003a2b8c17f0ded15be19686ce8a7b149c5e742f384960bca29bc46316fd13460f58455859a165a21fc09d096e0b2c2ad86210b42175c113847b06d910de19f83d2886b076c634443383aa066a218c33d09ae10560ee8478880b033404a43b9865e0c5a026c33900990ede0cd8c8703390e56283841c8727031c509437386fa0e1466882fa86b7032c074432981a205ea190c12f02f50c2e00882fe861307745f14307810a020c24c42f781a6077426b823c85eb03346ca42f38492007a145c139003d0a0e12282830b5a0a7a144c32104cb2c7c17941b78a5215a2054c557015105c627684f50a95043e197831281ab24443fd80d5117a0d140ba89250596239c087809d026a05c42c8862518f62172087c3d9071e0faa06ac8bd068a06dc1ec87fb11ce0d141f0810f120a037c04e8a1b01aa296407e885c81ab0d141f08cb5021e239c50d8265013a04d438d871f02ea05645f4889d027604e430280d51a1a127425d8c09011e28c206ac2cd11ce0274482871b0e3e03545188a731a3a03241cf801f00a20b9c55c4265813a2af20dbc8bd11ce0d141f08cb501be1c7c1ca83d5036e019c14482650ff6029c04e8a69029e2a3a144c8bd068a1c7c1ca81b700ce311c38283d511ce037c3fd809d014e2a2c0a78a6684cb0d1438f8395036e019c1ea88e707c2043c48280df073e1fec053809d14b2053c5354217842e2f3212ec24717a1085e2c8862517c9083622b854e80a301441ac41cd859a30aa0dbcc47187e05ec6ba80d106b6304c1af410b821605c2089c40107fa01bc17f410f82420ebc64c83d88217163c31140df824e03cc66580df07b103fe00b801b072a04f41ec40ed84562ac2075c0c901d301dc04740d581a231141c54087811607b40434051894a023c1b1404f80e201b41e5404b80962c8406c810a80970354025839b00a22eac027807100da0f2c1f882e281ab012c1cd804f00e201b40288bab079e01a4006800517cd026e0748ccc80a3012c1cd804f00e2006c1cf8311174d012e02581b716ce013c03680690135012e0db8b671752012c086810f15c62e8406d8b4b02d22fd2025c04b00a22b8a04cc2030931014606d80eb1695012e04c80230066013c02580d501fe01440e881cd03a62e845c18bad04aa0ca4626858101d903fe2c480230096044c626820d174901465c681b716ce03ec06a805101fd0836027807100360ca418f8bad174e0c4c22a8dac81d7013c03480ea836f013c034815b1b4e2d2a0d5ccd50121044e01383211899013e02780db01b22d2c590811302b62d9a0c5c33100e5044e02781270226363406d8b4b01b22c84061818a8227013c06c8b2100d6036c5a580eb8026059c6d5404f8216013a06bcb4b1b622b8a04dc3f302f50146325827d17e9013e590803300a22eb40758bab0656013c57180230096006406b8ba7073e05545b3809b174a044c05580c301a215bc5578ba90b9e0d9418684271b6d026e0758bab073e01445d6832b009e2b8c172809b1706101c17a85950bce1772089cae30026044c5d48d950419044e0288bad01d62eac0278ae30656012c0d540d79642044c197832d17522e9404c80eb17562b8c0198051175a0cac02780230096006462685710b02165406b82f704a61014203819f1705)))) (q (q (ReplayFast.packedGroup 6 0x77c0d884e5052234fc2eac50107fa0ffc4a58947102221e441b81a913c6274415c818d115e301c3dc44e580a6110c142849307fa120414882d11a7e083c4a38879106e1ee412085f68373077c27983fd07fe13ac56c84e5138d014e1ff83fd08de077c41f8475067e0c6c26089a3080606c4244848113e6137447582d713ae271450a8a1113a6277c08d80bd006a06e402985d506ed1a4e6488bdd0b95079634981e50db527966c5808e93270cfc612415393ca054c0a489929937077c41f4c2583ba156a4dac493090230924d1c3fd07fe077c19c847492f7268c4bd8161136927964f28994835f073c0d74c9983a606c24e3c489090213721a9c33d09b50bf61a982fc8f031de42238780927324cc2238938937b271c4de49578ace24e24a9c3fd07fe01ac03484728f8b0ffc2008db28c370ffc30d47c387fa0ffc3e1461b8c361134222895a8c370ff41ff895312ad16ae0ea819c84af06343e241e5848607940c6861b0b56095a647c49107fa1204200833519170d7c1804c6d8a960cfc3184a1f867e11ca4f6c98f143e087c4f64c6386760e2a41fc33d0ab520e641f8839088e20ea116c487091e136a086c10d045925364a68922989b0cec2e883d29873150c1d24c2995c605545b34c2388d611b40394a6780ba01641e545f5897a149c2fa4a6588ae312a3a4c1d118351b3e53386cf14c9042e165810a8b6b024404a849f1af9062e01f818a875f0ebc1ec459b98a21d24113425b848a37020fec123193107e630e8bc90c3e16a4310859b07c60794121818d1922308c0fc825703fa096c2068325039216d2110c4b104412fae0ed823c94c303f404e8a72925f0aec631492b85520b7a330c0a3142631b218ac32f06290a0e07e8282895f146c257427f8a3a09fa131c1e704c5156e1ff83fd08e90bae28b855a8397110421d82eb0395088615c86cd03521984110491383be0a6a475c1d90339218612681ef05692156565816114c11ff655b8b6f02c22caa3abcab302c22ca2257c4af1851142607b8d471961115625d845487f30d5c1238beb17d2285a0b9c077003d03fe2aa8c3881170b0c2ad408980f2091c3028c8a80f3022448888e70ff601e404480ff1242022c44e84e703ce15a41f082b710ba02740b989048683129464d408980f20f74472807909ce02242b482b707be0f74045889b0ff2216c48181e7013a05ce12280fd026e05ca044c07901120f742b3891681ff159c044408b839a01e61fc80890a16142427788c70ace24dc492808b093a01e2045c3f90112159c49b88c7124a1274285850909da246c1a1808b01fd01e61a1808b06820d6c691807905650d061be849d1b56137c247848d09720acc1ac80e906723132045c37d046a1d5c4f9808b011a137c24684b9009a014207fc49d06860df407f8bd506821fce24e837d0fb30d141ac47a9892e0d6221fc06b1816343a20ec3dd117510263f982c510a90fe62b1808883fb07f405b81f885470694151434186b624ba181c4a506b10a8e181843e84c70afc15140898a12370c49c80890a12218463d88ea835b050466381eb042506563ec82bd0fcd02263108dc707c6244c495850b0a120654462849d06fa0d0c044849d0b360f8c1fc87a911d61ff40d681e3068207ec1ac822905e2102426f4195922624ac0ca837d191d0656495849f122608d420e8c8f197e0624131819508160b8c221817709b617442478d510425323e11a8c8f0ead371e2848922991b127c6464dc588ea137a3abc49f185a1372216c75717110e8e21683a2925724ac28486f6925724ac6e1c50912460f7448c4dc181fa05ca6dfc0d3071124ae284893892271424489850b1255244e28589130ac624b2489c50b123a0f744894dbd89a61262498c1a9058a2e4a497cdad09bd24a64948935088e24ba2e3c5c7126136ee037806d08e6153a6cfc5070976148462e4cb3846a32ca62ec49b08c2367c317841b09b231742a44da1867a36826dcc1cf0306306a1b6c5d706d936de08381030a4a33a26dac12701e136c6009806701e936ae24e8daa8b2b08c42ca4d798a2e35e22c7c1810b1d36661468d988bef32440c685f69b5f127426d4d81888e2552646c235191909fe122827f0d99323617184dd051a3602609c1e718262782301c52719190d0e1be835f06c633641a18dad0c0536ae1be84dc9b4f079c6cecc130d9936660ec82689b0b01bc6c24d97830606d26cac37d1b2712ec4f94d9183aa0b8a6c6cd7d046a348a678c235090606646788c2d0c0207b417a89f29b0f114420f4d8580ce0e22617c245057630ba366c2450d99360614785d09af7127c65fc235037e30b41078cbf13e535e6259855a840f01a4033829a83ff07fc10384989aef0b3c16f4d6f982e0b8a6b6c37d09bd10f625c843c9a9708d41714439984e0292187c4590a5612e418784389a870b3c16e4c958456325264bc287192d34e607181089a57127c26d4ccd89723332607c1db181d34a616288109a4f019c11e4139849e04e41574d1b8352199a67ec12d02f5192e11a864a8b2b075c616859484ff06a42de85af04fd33d600c813c99e70b244224ced857220422f1cce9021110b621685e299cb144c0d480a50a6609fa671c1e31971333624d8ccc929b14bc2b3894c99bf06a404e8aa899a7074c0d94cd1824e05ea139c07704e5) (ReplayFast.packedGroup 6 0x44e0ef8c3c800328241fe8401090200042488c8a800328240898d3b00ba0ff42be8631000200bc4d08d5509fe13cc0b983b50f2e204c0aa899c902705544cf479789e613ac48385471219044e0898ccb0f2d1f361fe83ff089a112c3b047978002052c4dc411382262822318c813141102ee05d80b512d515d61cf85748b8b159c4904119823228022bdc0bd1aad030e48f84471239025e5158d6b144900060008a0901861f0c04b40c39412171406142fd89b21bda061c57907fa10040618dad0af5030e0618d6705f9186e2618d3285fb120424882fc8bb304840bd45c58f8628222bdc98f0902122426c8635131a1e5c4c5444989e6122416a856086e328a41b28a24863f0fcc30d430d87fa0ffc26b863086030f7c0bd42fd86be0c0208bc4dd08dd000600089c4812f15e422440018002025a04fc999029a25ba04bc7cd1411000650483ff0ade283408b8a090af213fc24883d9102a0bf418f80b30912025c27983ff0806204c69d807106e218d42ed85d911f217142bd8a0305a615841f681b107360c346d18cbb000214c44f6809e902b205417ec2fd142120561ff856f06ca2832180c3fd08020c0217ec3fd08020cd417e47cd991e34ea0b9c03b01c205ca08bca09022e1f0e19a8d3a86eb26540ac8964822f1f3450483fd0f8615f440a8117188e34ea08bc48900620ff4240840107e234ec6d6805d0636323c26c817301c226444d989ad135e26c4011811709860d940598374902b122427984ff07fa120420080fb1a7636b42bc8c47076a136440a83dd00a618d437b481589e612241f68cff02811f0e50485790f85204e1fe84011b591f0e50484498f8634ea1bac3fd07fe23fc480844906e91f0e19c89cf139a272c2798489090213ac3e147cd9412036c69d806f01e51f0e2a384d90f2f14c426189348f0313cc27f86db807600fc1da46bb86760f2a324c0c902f518fe44f88a7060a226230dc127065117de19d8d5e80fb00e403e431587fe100418a41738806100401481728bab077c2a2883e86e7077406783fd09020ffc2ad83730c6101d603a80ab01450a7628084eb04da358212bc0af0176260a129c1d3107d047e22384451269036608f815b02ba25e2029c0d900a6094c15d82c50fd1094e06c82b709261404156405384ae036415b805305b5036606c829d04a613cc27580530a92152c19f86bb07fa21fc249850109020ffc171812f0bee175423945f78912120426e80d106e5094e14e83fd01b221fc02984890926140424084eb04a6136c26e883f0bab0764107826b0f2e18fc411429d81b2095e35c86bb00a613cc28083fd080613ac12b85490a9607940ee846b046a08ec039819d025609ac6b4882284af0ffc44183fd10fe014c44384470ba9094e44385671109079627983fd07fe13ac6368548823f26940b3897c80fb00ac201840100fa036c00f40d983ca0a74029850109d6047c4d480d91ab609b206cc0d90f99047e06c805313f213cc28083fd07fe100c275827913be06c45f981d304d628642a4883881b30ffc201825700a627e412983fd080609e44d480d9020601b408f819f1ab10366129805313f20ff41ff8403080203646ac8d3f033e286403884270626283214ec3ff102a07960f2805309e6124c28083ff09d60a740d482b313f209e42fb89570a9635cc4d445f787fe014c2758279050e20ec6108d5b13510a761ff840304af06d44ef41e5853a0ffc20181b503ca095a2eac9f9143214d4612833f14290a761ff86db07fe100c0da829d04af0b3c4f141e5913e06a43f4405380a6286441e80530912124c1fe848107fe175430d81e509b624cc4ac8885052206a46a289d1041e095a0f2c61b0baa0a14249850107fe08a416882ad0f0207944ac88851162147425882b9121107960ed85f702620a6c280849305a20ab4114848100a60a1424483fd09b208d411d80550676319c3b681e50c911e060ed85f70262014c244850107fa12041ff84eb0522181449984d904760cec63387810ed9186e2ea85f70262014c2448501090213ac30d81db0f860a44302893309b208ec19d867900e51f0e0ed85f702620a6c40b84810bee014c24484d90476015419d867917cd186e2ea848100a6122426d88168bab1304409861b0522100c1fe8297033e120424987c305a2256c6b1823308060a441fe8297033e17dc41e83ff13be13942b585d492b7130411e8d11098628423e1c4930902083c4f8822b0f85204e1fe83ff102a205c222881292af256c44381a9103125564ab893692731f6c15d87e88bef13ac27980530a8e17dc50c492d925a2882475c8eb139124ce30d83fd07fe24d46c08958925b28a421389e891d726fc21389ce907b0ffc2018d248bef0ff41ff89391259139635d8779035219e213dc9bd139d014e2728053052234fc1fe83ff04f62b6419e84930902083c4f88a1113a6132412bc95504ae20f2272c27b00a60ff41ff8ad9067a13942a2839d85ae0fda13dc0530a8a0ffc20181df0362110c24085f704f60a6411d837284f713cc27f83ff007600fc35d8779076a1c443a1830513ce288c4d6839d04f51b6e49981a910c517de029846b0a8a0ffc20181df03621f142fb83ff00761aec3bc86791a8206a43a189eb134e0e7c4f345f780a611ac2728489090213741c2873517cd139602983ff0806)) (q (ReplayFast.packedGroup 6 0x1462f80a1000e00bc031806508e611dc0a9860f08fe29a2001c00300c60a240028c5f084e1a0c050806500120d842bd86430b0602bc3b24009813a1b7a001c427095601940048289000a317c189800700c606c434180a1000611cc076821f0ace09bc1b086df00521af2137c09d0e1503b6144800518be109c050826f01da0d843b984450ec90d860028361051103b637884450ddd000e144800518be109c001805f014602840318065015e054c36f86bd047a18cc04e82bf01d9087e001805f01462afa014c1e700522f0450e89e106ce11f2014c21f173500161448005059a109c01485670da500a62138029000a1a7c15b82890d0610e42b38923020a1dca014c005080e109a002c0050dda017c03280a1000a0e2c014802f06c5001634f828900c2001408182cd056e109c08283df088e019400483130142018c32a86530cda197c1cf830501fa19a42398b36888f1c9c34186bf0873278411085bf098a10e21b0c029005e183c23f848d06c1109e050872a82a700b4017806300ca054c2518477083d101e2b38670851302ac39a4105800e0024032857d0a7902860828055093a19fc02a849d0d2e09040318007183613e402a847f005e122c014802d0c02130405584270c8e18b4144863b1a2606a40508b7b080e2e52213c063000e306c02a847f005e122c055806100be00a40168065088e1db421386691a2606a43658a4516f607dc1104447805a06340148a430056056456e41058e6200a405580610056001422386910cf61a241ef81050d0e03f456581591471111e0318061088e0a6c38d83df0d3e0a1c0028061020a2ca434f80fd0e25111e014802d0c0202ac32380ab0cee018402f8007005a018c0328c1b0d720a6c1438b87171e06340d4876d08921dda110c1e7044109be223826e8b07017c016806303ea08ac0c6823d1709111e22684470edd15f61ef831081571594055457b805200b40f58d188ae712e453240ab81561cac02a849d0dc5112624d84488a9b00ac016807917b11126016802f1b0d109e017848b09f21d7a1cfc50706290dce03c831f8522152218ac02d005e12842114153805a00bc0a9430d805600b435142fd834a13e214ec52308ae151a144c64109f218f213dcd2f178909be225875e835f2d0c6518b0e82a7141c60c40b7893602da05dca3315ae052456840af805a00bc25080ae816f159c3be40af9912107c28384768157158c398407d996e01e46c4404980fa01241f980d500f9012602480ab00020bc424884ff09020d6466380ad87b222ea03ec07513890126024807d015e02dc03a89c10156334405b80ad130602ac4cb814d142626da057c0bb015e027c18a8049015a01d4055800105e20ff41ff825704de06bc16b89a512fa27344e788eb13920e7c4a089bd1426353c0a9426f817602bc03e84f304ae13ac2a68a031245027e27984ff013e0ed205dc0af00fa012405b80b900ea272c4fa82d713fe289c27984eb0a9602ce29a8922815f012405b80b900ea02bc4e589f505ae13cc27580bb0662012405c80af016e27d4056898b035e27a401c8075139604bc4d7848907fa12044ff827906e628a4059854909b214cc08f887c8177012405680b9015e262c01c8075139604bc05b89f505ae02ec19f83728177012405b80b913ea06bc49680b3809202e405b89f5035e27a44d7800105e21244240835d07fe27fc13c8852815f01f405583210676012405b80ad00ea02ac00082f107fa0ffc4be89c100720c3412b81af137e23ac0578435005a09ec3af40af939e269427983ff09d6270c2a482790a66220203ec04900fa0fbc05c807507e2272a03ec4f3091213fc24083ff080201f41da83df00a60c3418987c5176e0bf203ec04900ea01f405780bb04de02cc1f989a484df0fcc4e640bb80020bc405ac49109020d82059c0b700ea0ffc1f989c11392095c0d7839f11d6233a057c07d009202e400082f1092212041ae89af1442289c1cf88b880fb0ffc200831880932584024807512ca02ac1f9897301662574509807d12c5027e1978d40809301244b8807512ca0ffc2008c47062501f60558167014e2572024c07d00020b944b0807512ca012404f8973017e25ac0d78969016a02bc1f88975073e099205ac95f12c21404275812d053a25b44b3826f04aa2072057c07512ca02ac0bd409f815e257403e8393013e258a057c07d000201d44b280b3016225cc4b583f304ae25dc057840712ce0b5c14e40af87fa247203ec96100ea259409380b507360e7c4ba83f100fa257405986bb12e501f61cd807512ca124427f807d015e25cc05f83d912d611241f340b580020b941788491090202d41ae8973017e25ac0d7896900ea25944b0804900020a244ba83f105ae25b413c8850816b01d418f8964815f0c344b8839b073e25d41f7833b19dd01d605a8075015e25744198d5280eb02ec03a857a8177100c05d83ff137602bc03a8573131a0c344c480010176095c4c7840307fa160c4bf840709e60ffc2758981084e15f42a389508afb095c298898e8ae702bc03a830d1312000405d8257131e100c1fe858312fe101c01480ab07fe0cec2c48979035e26042138761086a261413c887a861b0ffc200810e84af0cf418640bb84ae330405d4001941215e4000417387fa100c4fb85830ae5000650487c30001) (q (ReplayFast.packedGroup 6 0xa3412c41478386051a2e9c2cb05921f422d8ca971682059c58640bb8dd202ea2cdcaff16860584544415f8b3605ac0af816914d9166e0d7815d02b629d213fc8fb112a1fdc13f885886db06a4182836c8a9b032c5f5449b8a0e1532222c49b07060e14222806504720b82031c12d01a2018a1b6c09d096e31442cd85b108f60db21c4c0d309ae0cf41c441d38ae2074c1d045d190be0a1c49a45c980da349a2e1ca83167a058457c4251802a0942121c2430b85094600982508b87090442245b98d9a1e222d9c1a319ee0a5c2a745a98a4611ca2d3c06b00e208f22c4c589099213145af4589969e130c5a84583971607dc52842bd857a22bc6768878857b33cc16082bd0fad15ee16282bf0596212a2a8c7e905921f3a13dc2430d26172c22185bf0b7a153c1f185a9050a09ea0f9c017003a07ca29bc6630d4a09fc3a644e7908e06a43f1444f85961f72151c7b30f6a113c3e085650ac61ef43df878b0f2a14641ed87ad0f460d843dd84f9054615ca270cb89175e095457544a9849206721fac17902ee12a42ba83c507ea1382254c17902ee139c2ba83831a11126e1c2838300ca330c2a7445380d2306a227c7b307ba1ed2214cc1b03a2074c2a4433980de30d2174c33905d20bfa206c1db03ae06fa1d0c02d0492306a0d5cd7d03550dde1fe85070a090dae2518394862f0b04652425985b6089e0ea802c843f148c22985070a91078625685508373024c04a8013192506ce16689fa808f0b3463a8d12808b14941de862e808714842a5404180ee04f2011c72f0372010402180470e661c9401380010046154c29087210a0e151c2a483c5077a0a446248317008a06cc32e86a1058a06a410f82cd15bd06ce01186fb0cae1a7418281a915c1011e02181b3008e1da20d9c46904b21adc38784430e4a12a426080270cea12fc0d9809d058a06a405282250bfe08a4115856d0c8a089c25181e103ce1b5c2d18cd70426105c6608aaa84b30f7438b421f8d421a1421c86c0808b30545bf404380860114023846107ba1d3a023c3dd0e8d011639085210e4a141c2a38549078e0f141de8c53052e312418b80450916126c25d821f09b10116384866f10be275439e40438ed218ac3bd80430de901060dc872f00821c0c31386dd0086159438440438a0e11846b68537080e0f1c206404183721c8439785650e4a09640dc85150082329c63d864c80830c1425685150082011c02286210c3e175c61385e10852113c2e985ed0bb617a402180fd0c9a02741bb836a8087010c02383bb07410d86163836084b3096431485650e7a15ec350863919c6197212cc507077a149463e854b0c5e0a142b2802500461ac4347824104b2169c30c8c7a837306e42f986190e4a195c38b83dd0c1a1cca2bdc235000e11840cb84df088a13ec206c2990a9d06e601280270819000e00181b88aef000c62645758006308a0c5c003031515ae0018d9e8a9b000c62e44e180061382285c00319190dfe001837e8a07000c32744fb80061742179c00305e510d600184348613000c18444e78006341a257c003134111f600185028723000c1c84471800616ca22dc0030c2d112600185b8888f000c2b544458006182a213c00318c110860018470883f000c30844078006319a1d9c00317850eb60018c3a873f000c5fe401f8006007a039c00300e50446088857486cf13dc2a5436183520d82010c5b7004106560ca82c7058221221a6c08506990d862578c371af10d0e0d98c4903a6153a191c4ff09ea13ec27685e284b7000c19d8c5a815f0aec12d4061825e0182041c083015d0c561b7861a839712340e5408b8966022a13fc2b904fd0c36123802c85f701e461040a980f202a2138c07904e109b603c826c825304a4095854e85170c1c6024289893a0d0a137c0790d8509ae28582fa843f0e0c1914217804e170a0d8c07919f10606001833f03ba1aba0a9c20506b504ee001813b0cf9048e10b885e820b04dc13140ed82ca05b458940b989ce13b41da40b7807e00ec1c78525076902be00181ef051502ae1d68c528143048c0818107076633a203ec45b128501960018be680c7000c6d04061988e0f42010c021017215da02fc00309ea151c0b881df0da10156095807c805f005c5f6402d80f209aa015c079049609c2014c07717c100260018073086a07742a44007893611841ca400580f20b44134826d03aa06040ce40038006001411f80790c09001638d8005000e1ad42b386b30eb21a5a003c00700520a1400280ab00121dfc3388105057209fc3b940098156196400481050e690026003851300520a1400482b90bce1c9a003c029050a0014004800701561b6432886950da6144c3638105113e0b142f34029800600ac01682688013001c001807900121b2c18a86bc8013002400180790156018402f802d005e018c03280290b921db435586cd048a0ae42df85bd184e16bc050876500aa1484148854908e604143a540a18d5602ac031806100be01943b68ce50eaa04143af4029800a00a40018079005a00bc0318065014213042b3876512461084082847681431c8c24d872a805302ac3b580b70efd002600180790cd20c5432940078a9a000a002c30d00070a242138005000e002407680030ca60d842034009805a00bc21085dd083d000e0038427043e159c00140078512) (ReplayFast.packedGroup 6 0x1a1e0ab8b6e8d0b158c4914669852a19a2341c5750a8d19fe1c0837b00e519ee0f4801e861711ac185462799aa13720e4c2c30c4d07060e481c103762e022f3c5e715be086c531432589720c946e246778976249a336cafb150a058459f4325867e0cec26f431d80020c9418e8a24846f12743364231846208dc039467591522024366886e8ce3121424684dc8cdf127426e466d99ce1372334c29300e50c5e5e583168ccb005467a462785961f92185c461061615d22a8c8b1057e205a163c2bb058e1542304c6270c11198e3318a9b1622059c5a246638cc62a2c0b08b008cc705740ad8a768cbb0ea429e465981920c8232bc5c5124510e61c78bd485730ae421c4147822a051a314c1270c91065e23481968c132ac45378169150517ce2b288788b37166c2f685f28c03081c07445e98aca20421c5c0d10715177649185631249176e51b81591591112e517815914b906560ca88b30572221a0cac195103110d6225843487a30f443348ad68b9b198c5b845c3854e0b3a0d1c1d5034512be1ad844c86d712bc4e74197832e0daa0d1c4a903450e360a7838c8af300540c186088a872f6c5fd82b0886b238c46f43cf85220b8a1e4c5db029e162206bc5dd02b2176a030c0611ae2035a179cabb02c22cb20e6c4a505150496179827080c3018409280d7039a196407441cd839a0f7406b806100ee050409f80e706730b346034201894a30240a04061839a035c1ee8ba507de08041b18d5d039a035c1ee83ef04020d8c1788001066e33640a08ce1092a0494030855309420f3c24c8131084e0b3432c865709820b84603823c8403080406b8665039901861f880608403130409281cd07e20b341e4833901ae35cc50d82008793317c19f85cd0c01080616685e9040107361e4812581ae04941ee814101ae10d403b812507de0f742908553039a150c2e185791571183626184c91759073606b812507ba0fbc21a85c300ee14842bc8553039a14fc55c41cd8a4207342a445c3883a049221ac12507e21132100c59b09861842092c20102490bb61768398875f093400f4125875e10d409282cd17be183429080d70aa615e402085c30a0e026a1d7cbdf0c1a331c06b412594ce183465a852101ae15841d78bc7066e0492306ccb508990db6162836c8b8701dc0288bf71ab90ebe5ef8cc683cb216404e87d681af035c0f283ef075e170c2ae85530af201522e1c1e5075e04ac1f783f101ae170c3068cc1068e0d8a306c58b02bd170e2a985210c1e122402a43af83ca0ebc66083f118a618341e8c669029e2d021d7c1e507e202ea0f2c1e5040313045ef8c6283cb0ebc6608c53196a07942e182d102bd079665a80d7086a0ebc1e48bdf009e154c26083d103ca08f425282010c520b7221ac34507c90ebe1e48c530a422f7c53380d7196a10d420c8065066e339c2b082d1075d10d665a83c90a42154c26083d103ca015405d43d1996a314c5ef83d081b303644bd438d82b228f2104c20916062a340b68b5a841308243368a78841305ac0b38b3082972abc5a581671641049616f82dd019610d206bc41d079214842a983e50cfa01542608bdf071a186c226814b0182024404a80d7024a07b403d82090c53157c24c461b87e232d230bcb2d1576059c5ab4009819600221d7c6450b12056c1d784c90c350ebe3228629098a0eba305c0c502bd177630b84c50bb90f4605385c286730cec1f7833907a1180662f8aa105c1176e30084c50bb5170e2e186770ce219d4305414b8296197456d438d86760e321d7c66f0b110c5626083ff07fa287c18a41258ac2057c2468125075d19de26485c28ceb05740ad84c914f119c626486708b87170c33a815d02b629ba33aca9302ce2c22338cb13153a059c5a3466f82b62ce20a5c15502962b5206bc4c901ad19b60b48ac088bf117c03943159a660c5426289f482c7058c0b28a728cd305540a58ad08af315e432f466382ae294232fc48109220d62254c4a904d919163228b74895312a4134465d829e2d1a01bc2f304d900ce01980368caf01c432b465980d6019c1e7465780da0f3a32ac1310535194e0ab814b147919466b289c48bd305542f4464f8402082424c42138902124c109464d96ea055c52a405180a20242323cb7502aa2bc2322cb67098e2dc2321c48518a9190623f8cbc889b11340aa81571465113651f815915ad112e226844b11b518f604d8cce8c7712941af420b96522ebc13e8b8e8133082c04c462d8c5a2b5a31ccbb315da09545c54145802a0512302c16302c22b0201bc0370c09166e54f8b1502da2de20afc59b02bd051600c8144835f121c3d440ed94f203b4598415f835e057c53f816d15e918ce00e83108c6318ac594462d96d609545b0462b84aa2c5a314cb69169e056c59246278c4e2d340b68af88c4f05ac0b38b228c1b1834313815d02b62962313cac902ce29722cdc15f0b3605940b18a6a8c37130c593461983aa076c13446179496130c5244611953a03b45bb460195ce130c57245e98c0217a452c45038ace248a183c553097a0c1c281460d94b62b3c0b08ac688ef11dc2fa80728c172a340b08b02854707dc1514605806229da088c033022118060b08165159917ce0b18a7c8bdb05840b28b348bd3058c53145e78432087452f45e3876204222eec4c914ad176e2648af284b3))))) (q (q (q (ReplayFast.packedGroup 6 0x152c107831900d6015c06880030c690c6605684f309d633f42a5420f86ca087418c80cd0bb613cc27585470a961ab412b80ad092612041078d3f0e3e19a21b2c21d0632176c00082f100ee124402884f3091213ac2a38d3d12a50c66056844a823b047408d89c2815b02b41b283190ca10d961b2800105e2107c1f7865f1aa204ec45d441f89d202b420f436586ca13a6056800105e219f427483ef0cbe22ea274c67d09e612241fe83ff09d6151c1fb854b067a095c56c843b9b5622ea1b2c3650bb60004178870b00ee02b420f83ef0cbe14045e885ac883f13cc24483fd07fe13ac2a383f70a960cf412b85511b562b621b2c0ad0ca202b418cc21d04ff13cc2758d7117d2152a056c00105e2124427f83f30cbe09fc13980ac84ff0fc427584f30a960c6400082f107e6197c13f814107ba0b5c2448481042613741698a050d2a27c218cc4930a020b4c156427f892213fc056416581b2069c03c81650aae356c05082fa82cb03646ad816507a2097e07080408373356c05d41659ab6113206cc1650bba12ec2a980d9019616d424e8d8c81b317740b2825f097609fc337855307a203640dc427f8bba154c0b2825f0976033434e85b507a2127c1a7816d083e244212fc1a70976097c27484bb0b4608d41ad425f80ee12ec2a98141027a1c2c1eb824b04e2054c34f85a28187030c491416d801a1c0a0b2c71302ca182c226816517d20b720b2c713089a097c32981a700f2154c2ae8c15059a157c168823b142605b40b2814117ee199432685cd07c2305c21d8319124614cc5598bb106ca09fa12fc713089a194c16881a700f2036c0a1816d0c9a170c12f871b124614cc29886ec8b87170c01647138e26194a343c687149d1c6e1d283ea8e2711345f482e28ab7017402d855a8e07016407946ef87aa327235fc4cd1b7919b6627885e866b08ec2478487080e118c26c833517ad060e281885e80fb121c0c1807c8c8715546014601891226d411a8d3f1a55176e00082f114622c7c32f444b8cfa24420d3c44b014e32840d3844b0871069e22580a71942069c22580a71aa20ecc1f4443987d210e41f545a389ba249c24e8a3089d3155c58f855103d63352225c657014e069c22580c904ea11542ee444b8cae069c053844b059a1772225ccc50c020b721bac641037e190c2d1819e834f17740d38ca1014d090e03f815e82bb19b40ae8a9502ce2c2a0aec15d02b629c2042c08507ae04fa10ecd3506e9069e06a86aa82db1334269828a82cb133c26a828a82930524274816502da176a0a4c21d0895036624f84bb17c6033469e40a78dde029c12187030e261bbc05381a7048608ec6688652814f1bbc3458911048608d41198cd10e26029c6608555129a03640af855f0d7d029e3778243046633443898cb702921bbc668868b0486029c0af82d1124614d438bc75716d51c4e6a386ee8bdb2b142f68b788ddf03541e88243089a0d6c11a865684871c4c37786f11a6e090c1e8407180de01c414d467795fa058454342438e2624443778d7707c2195c3328bf7050a12ec1038cc701d236bc33b8443067a0c4416f853d056e20c43fd891f10ba090c63747138dde34dc377820719fa1c5c38984e88e2f0b4c22647138ff60afc44e470f956e2cac0b38b54871b0e34519815115a11a5634a844f8586113a385c0db00811c260678cd08e07172434046fb85aa0f42304c4bb07d1082630484c904111bd609b88a88de3032467e46ef81aa0b8a151c1c905451b763068bbf098a2ea210cc2190db919ae575814f16a909d60f58bfa841709d41058b2b04f22e4a1dac6f7126d08de2928171076901366d5837d09720844026407d80fa306a108c4870cd5013626f849f046e0134108407d80fa06d2376cb6d02ae293213ac20b04ee09d458d41a78d0203dc03381a68d730564575421d82ae055451641ab819a06aa10cc219043902fe08e811515dd02c605880bf15751abe24886b88ca7194c35746e982aa2b2a0a4cb7302922d621e0c3c3078201ca2c7cad316dd117e22e845e8af3163c60341498292294a10ec21d154d05365ab8aed029a29420bfc17f0af1163e2c78622833707640cd46e380ee113236fcb53029e2ba236ecd21155d1b665718a47029a2d2a36bc1271b050e5e6a380f7072e2f5234ac9370d2a1eaa04ac64b0bbe067a049c0931b620252287c5170a1d1b4e1be849d06bd1b4668f8a4e8d970bdc2a7450f8a32143a363c563123107ee11581e303f5143e28788688d87158c469459180f231fc2c883cf078e116a360c095011e1a741a8849d00f60d62192c32509b90c5e6aa89c485830b0418b89e08d7f1ae432746bd819608144f2424d879e32da0c3c1ef049a061a242c485091a136235dc07904da13dc2a442a385462e8a35cc555090a12341a28be288fb08d4695446588fa0f62216c1d7033505a635c81691666059c561416982d205ac53d42a3885a2e241518a4e88c7119423180728d732a3c5ae816d16091ade2a0853b0a091ad60ae815b14e51ace0f58cb28d6312e402684de8d5f28fc0a88b408d57351c22646a3906e159441a46a18aca248234fc0990d3b03342028bfb19a915460668cc6839307242a84697976a2e6413c8b2e8d2b08ac3ff4693834a24ba348cc7709ee2f42347c235079d1a2619a832f05dd16162d680770b09) (ReplayFast.packedGroup 6 0xedc490408b8a42217415d824502de2484045883100f231e414880610ff6152447381e70956110c0e9809d053e16fc2d08c27027602943d3891f032219720fcc06118f105be0fc89250786022c418890500a6217407e851f0576091409b8c2f02de2bf42de81750b5e0a0414281571a960b8c1ad8a3883f315642ee808b106201e40fc891f08ae148c18f41f9895a07e448282c305d618745e481050ff507e60fc8515001e022c41880790a4a152c02a826d047e0a8447341f981160a4441840af85fa247a045c0af124a022c482851707c5022e1fd83ef123e0edc49084b90a5602bc492871f0e321c742ee85630936115c48e847d11ce1e9c0fc808a87f702bc492851910b90ede05783b687df02bc492851507c70b043fd43c387c22442057c85d0ff6079c48883e111ce241404e8137015d0ede2b2892482df0aec07e816f0b1a2f242f887fa81ff149407f43a586d2235446583dd11910dbe4198ca907ed0da6427851906d2222c12282a1116d0da61b4879f0fda213c2b288d1116e078c6718607119e069427c86c286d31594468884f046a127c3258189116e1fb463d862107c6309c1b48443014a102c4678ccd11990da645b8c7b0c42175c04e84b309be136c1b784b906d2233c23d8cb8874706a42158c330a210a0e0f3851b03520a0a135c21b1725006e13080f3003609aa1d0c57107410e2637b88170ace20621bdc0790a4a0a4463b8549078615d20f6c1ed0cf50dc626f841905c5030e454893b11ee2514061880886d7159408c43678ace24621b2c513192d0d46292839101510d3636582e2835b01a40ea81ac823f0e2408f433b89ae050c5d28141069a24ac19d40018002190a19dc00109950c7600086be835700040d540d9800203620b2c00102c90c6600086d6862f0004360431580021ada183c0010c9d0b96000869c85470004313429380022f8a0e6c0010399080600082008517000431e40998002026213fc001060d09e6000835083ff00040ff405580020152137c0010b69099e0008c3881ff000407f4265800236da12bc0010b7502a600080a88137000404d425380023042126c00119d106c600081b084870004675422b8002099a111c00119a908760008c14842f00041d2421380020a2a107c0010931071e0008504837b0a3414784fa8377159c43841a18aca245a0b9c49d1a09025611a8095052e0b8a09dc22b0445047e168854e8183121c24784d880fb030403e411d84860ad208cc57b1271045e4f982350d62192a088c0fd03522c6a013c4e3004d030e122836c816b2ad4554827914e9029e1fd880680fb01f40af40a1979630ba04fc10702bd025e277836680fb041c622810880eb00042a080a080bf0fd422240539a7209ba024cdb900f9009e28d83a2801313b402f4003895e0f42000c00101aa0022000c0030012000417880268007000c46288bb07ba0682013c3f30cbd002600480270e3d0026024800105e2000c013805300020bc4024865f00120cec01380030a020f4c098826d122204ec0534053801217dc32f4009804e000c1ff83fd01860dac013800300020bc41fe83ff080211bc024865f06f6095c64d82530626002408c8923123e239c02982e5042e0c1403a82651399014e511853513f9012645e802780a6027c1f7802706fa025a013c0030ab600fc01e803b00020bc40dd80b502e6047418e80490002009c51589b30222289204fc00300a6156c244848109b2027a04bc03f0076000c2ad87810dce06f404b409f80a60004178865f022e00e401f800105e2197c001855b131e0dc43704053813e0fbc029411780060ffc1fe843511ba047c4704053822e1224240809f09b20004178865f0006230c37b805307be018208bc09f000612241fe848107fe264c08b41bd80060ff41ff8d48813f0fdc0de837d083a0fdc0de81c71ab6027c1c1800300020bc4244850107fa12041ff840307da19f45f48ccb1a8e01b401684750a160eda0e3c3f706fa0e140e383db1175071e1f6867d198e08720dec00307fe0ff4237811d06d506ee01d803f0006156c3c086e7012e0ff40dd87cd13b21d9a0ddc7810006156c01f803b07fa0ffc39f87630ee2047c04b41198232276c0e389dc823b000c1fe83ff0b8e04720d0c56300a5047600183fd07fe24a208cc1bd037627ba056c3b1020d002608e81191399000e0568003001204bc1948009015a083c3848481091213740d08291000613cc28083fd07fe13ac1b285488343083c00480ad0c520682107c003001204bc05686130a0202b400180090cb2000417884810806084c0d0826d04e2151414983b68343084c244848109ba002400180ad00020bc427984930a020ff41ff840309d6068461f8a1f062a152416982ad0c1e0a8a004c003041e32dc00484f309d6093412b831e849b000c126820f800608740048317163e0cec05684890a023374107827104da054c2ea8d2a841f002410e83170c022c7a004c20f09e613ac004854905220c62107c00105e2124410e831700ee014432f85db01960f3c2c24009841e002413f86508013000c095833f0a8a13cc244850107fa12041ff84eb063205b400484dd06cb00b40ec8a1e863332dc001420f843a000c2a2850104da34fc056800105e2124c240865f08962f3c518400389e613ac2a58003052234da001c4f309d6)) (q (ReplayFast.packedGroup 6 0xf7c053cda711e5021e053808707ba140a053c087005e001416a8229056e0f740b288fd1b4e203a043c02f000a08a415b8087014e369c1ef8804814f0f7c4794087805e00141668229056e021c11a80c30b7e16f42d08c270b5e029c0f3822118d623d447786930289029e122880b1002144c07e892f050206942998145014e1fd2061cc570b71021e043859d17921b3433a85671015021e043880903ce31ac47b40878ace202c64188f8805f030c017800505a20b5411482b7020e08d443583df018a21c43ea81e70f22215c635809d010d041e42f80c3005e06ea07dc4a501f5030e017813b05a20b542a985210186217c43580ad0a96153c1fb80f70abe141c0ee811f06f212942398199190215c46dc80fb84460852061c235047608e40598048805f001415b83dd07c200bc42f8061030608a463c87d710b2304c410402f818a0f7409d82d1046a08ec11c80c30ad600bc34d879303ca21d46558820818708d406283e107ba001416882d504520adc3eb89230f2621640f284b7031e021e54b8ab30b3a14d45e48abd17a6314c35a4005859a0014420402f8ad61484061400585a20b3416a802f010e00142e48049018a03dc1de80ad020e22943f28a61112d03de1a683f6815b0ef40304005800a021c017852102760b4416a8233045e0124223854b0a9e11242838309067a34b40568199026614f400c80f6800b021c017852102760b44166807918f215240ee800504660f042238061115900160178c79010e0b340028c7d00c22282002c02f05a2148403c8549010e172422182cd05aa08a415b8109000a087c44f80fb014a1f8207dc5ff0ada1f840d480fa821314842a9825281f712c4112810903c602743cc4087805e148409d82d105aa08d411d82390ad602cc04380c380f231e42548549025615d2059c447069a1122043c235027600bc2b5869b059a0b541688087113e2fbc11c823b0aa604442a7846b01f6356c05982370c6e030c18940fb847600bc09d82d10a9e15d4290854b05aa17f401782d10a9e110c16682d50276021c44f82b701f6055c1e686fa82af08a41f081570482165c3ef41578f92321441241118782314c059c829141602cc0c6878502221e6a059c4e7114603f458d4087847208ec25d8457174e15cc1068d6f06620f04319402f85a20b3416a802f046a021c44f8157028a149c25d8441018a0f7c1f083b1075205040ae80b30d2d055e0db8165018a0f7c1ee80ad028205740ab82871155055e3e4882714c220920a2c5270976154c60e84410396116418880c383e60c72043c02f05aa059416a82cd084a2fbc1ee80ad11561f7c11482b70352055c2998225013a224a017c2cd005e2fbc16a8087028a0f7c1ee83f700c2030a0a2c2cd0399021e4198086815b356c1ef8190810f07341ef83dd0772021c2b380c2810f227c3f3863f113206a404e8aac805f0b5416682d102760314043802f0c0630740e78d6f0032178c05681ed065e0662056c01d0b4e08f406981ab062100be16a82cd05a204ec04384bd018a05f42d385c905ee02b40178d6f1b72006408181b100020512017c527097a00ba056c4150a4e12f42078185005f110405681e903620f74017857c830b149c2a98d6f030a00640e3810303620f540a2417d83ba0b5416682d10276021c06282330326128c0be8479073e14f400c810303db06c40a283dd03d106c60ae81fb0ba220aa0d5c3df03d1064e16a82cd05a204ec04381ab03620ccc20a8193050907a60fd88ac83270774119839f0666149c25e813b05a20b542a981e903da07fc0c98c0b075a0ec41d4822b026507b629384bd02760b342a98c0d042a0d7420982e7051607b410e86fa83d3154c1838c0b068a0f7c48841b18a4e12f429e81b10881073628188ac836315c40f482150aa608cc1498019039a03dc37d41ab897a154c19e8431033214f40c981e9035608520ccc233097a154c5ff8dbf07be302c5f8830703fe0d02043c527097a03142a98079036e30742208333082a06640d8802d04920a7c251848308b609341738d85003e09fc043429f8332149c0db8c1d097a1104199841500f20bdc12684a1050b07ec447424d884607ec45683df17e106660db8c1d0a4e12f42208333082a07740cc8411082e08f417b81fb115a0f7c21f888e83f7140c1ef806107ed06de0e783a083230f341e8415785a20b545b1815713562c640ad8b4882af2d8c5528161163104ee166813b0d920f74362413b8bea08a415b81570cb6079c09d41578d520f74352413b84421b342df85a118d61c1a084c2dd05c60adc4cd40c7849a0422024c0490f4e04ec44e80c7180e13dc277885d1a3a2f6c05789250ff60b140ab8c5f0852247c4738a1b19bd055e32b813b113a01243d381eb015e115449240c7815e249409d82cd1139012605789250276227402480c7124206cc0d340c7809204ec44e80af124a0b340fa87fb0e3e140c689848d11ce02740c8859d0b3207ec45e891101aa05640ab8465018e0e5c52e41918ff6239c64a82c510b9012609d889d015e24940238923059a1a6405789250ff604ec44e85c518be06dc024891f10ba24146328c42815f244435088bd0ff604ec44e80af04ae1acc32584b911ce21746608571123e05be04e81a9154d02be34287a711ce21743fd81e30c0e338c057413b82de) (q (ReplayFast.packedGroup 6 0x24c448a416f837a246c2ef816f12320b3441787f910b60a1c1628baf040e198455b809d11c905be16687f91a2612f464f88e5143624540da816f10b506f636385650092071c48b4089848e01e42ab82cd0a4e2fe44a7808901360bb20ddc82f113606ec48d851905821fe20ddc82f00920aec0de87a50b9616f42d781cb0376245a0e5c3df120603f41b28919038f001c45d41bd9176365448b82bb03770d9c29088e50ff2079c4f082b90b7e245425e85ce820f08ec09d400b8016041a043c00b010d022e005808a8373002c1bd41b180160d420d5c00b03790666005833480c7002c03141938016117a0c8c00b0781063e0058590831b002c2314185801611920c0c00b181d05ce005868282db002c33f4037801600da092c00b0249017e005805e82d3002c1fa41138016044a004c00b0011020e005808282bb002c12d4157801606020a2c00b0aed04ee00585748113002c044411d80160dfa06cc00b09f502be0058d748153002c1844091801630f2039c00b07210196005847080bb002c22d405b8016112202cc00b088d015e0058426807f002c210403d8016101a01dc00b0765007e005801e8073002c039401180160192006c27519c1002e02c8057002205ec01e805b001a08f416f800b059a02a2006c0a900160b34006805900ae00440bd82de801b002c05485f500b2015c008817b007200ec09d815f180e125411f83e10cce1cec380875b06da1aa2005c05900ae00440bd800d001604f401f4011802202a201fc16d07a100462fa83dd07be0044005800d027e05740a24011807a016402b800d0016004402e83f107e605b4057813f015217d418083990122036416b803f0a9e185402140d98bea154c01e805900ae00e401d805b00ba08241e482d30aba11dc239809706ed00fe005800d027e00e401d800505ae05a401f86de815f0f74054c0910aca1cda048c03d0e5900fe29a8750807b02a401f80910152015c01e805907e604741658563096a02bc3a082eb0c3a2f2408286d500b601743a886f30fe60364634411d8122158c339409181221cda06cc11713c902be0548091015e0f6c3a940af8ac602a41ed87508153016402b817b007b02bc24a803d01b202a42b1870c815301241ed80d9007a02a42b1874081530034057800b009204f402b83d707aa0f6c06c811d0da609d42aa87f304f212e404881570a5a02a20abc03d0a2e0034057800b009204f402b83d70072036408e86d304ea15543f9827909720bc409a805900ba03d40ab86730eea0274085830502aa1b3a0abc563007904760b9803c81b3012401fc0070dc900f6048875d015e024402c8057007e00f4006800b0072016c02e80d9093a0df4388813d092a0f6c3a18c5913ca19e412b809d09721de418284e51559036604886f8815f024405786f900ae0244057875d0016001c06c808f0309036601c803b00b2016c048815f059e0d5c11a8c40815f02bc0a2801100ba04740c687f301b20bfc0ab8728831b04741ed8145007e0da437083050e5215cc0b9c5630de5047637580070ac61d4206cc3db0e2a0c1437e4091812200ec02c805702f603642fa800d001606cc09e86c9026e04743ad8d1b0d51047601e8039007605cc57b816115010246005805709760f74006813f007200ec08e815f027636ac048818580b2003407980ba823b0f7425d811d027610ea08ec3f1023a002c00683dd027e17d401c803b13f605a43a885350a6e1b1208ec00b001a0f7409f84bb00ae00ec67f82cd09a213dc08e82b5011e1bac1f98ce082e700f401c803b02e505f625d820e82e72c1c5488167167505760ae873882af00fc01e815682bb1d3418286fe82af114421e40b5813a0b1405a4145807e00e401d8662823f0c544894111871e1554084c52506ed041e07383af0279040e0a9844c81db184430280ec81f728ec0ac8acc81ef113c08c40cb81c2307a061c1211ab6040c125826c816f0fdc10b8418812b10bc66d408b82f205dc039404589ae0fda00bc3bd0a4a005c27884ed0db6153c02284df07060e140324045877a005c2a781db0a4a13c427686db053213ec045401787b6001c06183bd008a11ac00b845708da0fd463e809507ee0cec202838509f601940dc80b681870ef400b83df07ea0fdc167805e816f08dc053c133146a0c4a017c51d005d005e00383bd016e22ea003c0c306fa0fdc00b80a7000e0df40b9800f0192032c5e381af1b5608d418b40cb88c215bc18582e9024213f200bc49d06fa005c06183ed0fb2029c1fb80c9000e05dc18540c3814e001c1be849d077a0f1c06183450fb20c2c68680cb06e1030e00b83bd07d902ce29080050ad1029e00384610511005e29084bb0ad200146d54007800e0fd46b6837d090a1b4c24e835900ba004400b839505fd005e02c805b00ba1af2003cd6d06fa1214369849d06b20fdc1e383c5002e016c0088d5d0d7a001a00bcd6d06fa0fdc1e383c504621214369849d06b2032c22381d5072a0bfc00b8d2281170e742a7408787ea0b8c11c823b016500be25881a9185500160028087005e0f74045402f8ff20adc09d8005005e021c11480c3014e01841f283c7078a101c6d388f6814f021c168854f03ba14842a58507005e001416a855304520adc05380f707ee08d42af811f067a11cc0cc84410ae236e407d40c38452) (ReplayFast.packedGroup 6 0x3c17040e58afe1a34171408982d2003c171801782d2005c14c82970112036420c83f681130a6406c808881c7094400540cf82ee05e400c818d09bd01be036806f0b5204a2060c3f3034d02f65cb8ba904362aea059c00f079d011602280a782d20352022c0a700a60f743f880b3014e014c1f083a5017a0f74428804511b102f602983e107ba029c25d800f08ae312c27c84df065e0c441c3801d08a502ce0d9805307ba2234053c00f0976127426e83811b5e11ac00882e2801f02cc007404d859e0092022c2c5050500d6003804c804b033c16d400f803208ec11c8025001e0164022854e804b08e411d8019004a016c007c00f07d5009614c800f047203641f5400f847208d411d8019037214940c8800f00220a640b98025065e02e43458002804b149411d82390322003c14c817309de00441878bef08d60b443178235037216cc00b839b00320304156852f057a2ee45b78bbb17122e4c5de811b017a00940e280350655003e00c82dd047208ec0c8854f09a604ec266800f014e0404109823b047206442a7813b02e2029c27e8d5b0df5029e11c823b0322153c09d820d08d606e400c83b1014d033e00c82dc816b12741ac401985aa042c07289fb01ee006405a80cf05ae3344190854f01c620840da84e081cb03dc072410b816a00640c182d505ae048462f81190a0e042c0978dba8243006405a81078be6217a07bc019016a033c16b82d502ae03dc090856909ee334413640f7847208d416b80f7024e041c01e415780f2006405a817502ae21da0bac019016a060a0abc019016a0b5c08c85f282431a1443c4107820e153c19b848b038d030e054815d0a9d006600c81270215006600c82d705f6030c072c0b5034d030e16b817500320b5c16a82ad018636e410540c38196065205fc9490aca252a00cc019017e02d416b82d50452030c07282450e8a16fc2d08157024206942b88c3109c212d441b4121819e04820abc0cf18be2fbc090c5d9041503960728c5f17de1a9c44f40e5819e20a427081d50ae2082c5c980e5024232b40d4894d113e06440c9854e81cb082c5c98121195a06a401c830f113d038e16b823508c2068a00cc0bf016a0b5c16a8a0701861f2c27081d50ae2082c6568c1f00320394071819f086608d4084814e81ef0b5c35d81570d2102fe16a82d7017e03da0b5c5e9102d053e281880e823314840a7804281ef046407b820a8233305c5f78d1d18be0b1c08c40f7819e032c60f8b530026028c0b58ab281870b5c16a80c301ee082a0bac09709de13dc0a7c1570a9102fe13b80bf05ae0b540ba814f0c5615c41054175816a0b5c0a982fb058a1f2a0a9c2bb058a1f7205fc0bf029f0484085c0b50c2502fe16a82d7017d03de16b81b6817f2ba45758277159502d606782d705aa05d40bb80b507e602fc68e8c170216032c340820b026a216c1ee83db01ee1f4c43182cb15d613840ac8153149d042e158803b001b003445d40f7903e208c3e3881b0a2e042a05fc3f307e205dc05a868105ae0b5407b8bb9175e2bac5dd8327017e14d41dd85eb0b6e051c0a78b8916aa15c4065820b1b362e4a07bc177016a1a0406781cf0cda08d407b855307ba12ec0a0838d03db2fec18b41cf85ae0b541b583df18be0f746568bef03e50656157824f183d03ce1c481c90596159c0ca40b585ae030c0db82d5039e253c0798ca903da0f7442d80b511c907b606181e081e70b540e7894f05ae030c0db8177019e07b40798013014607841ee81f38416216a0f6c2d5039e253c1f982d7019e09b4134861909ee07a41ee85690ac208f424682050c761fba0f4c0f70cd5073e16b80c3036e05dc06782d502ea08a409a8ccb039e09b413482fb047e092c0a98141010a0f741ed80f703d20e24369804e83d307a40f6820b109507b6287810b112107a60f382a50b7e17042d0862518d623b42878ca683cb0dac33641378ace04dc45541e181ee1c3a0eec3c508ce153a0e9c6f712a9071e25480f3003216ac0e341cf8d221aec6cc8058839b15943dc41cb82560d1a0e3c24b005906f61468d91005906ee1e5852507a50556575815516dd06d60da82c91a5106d63eb82cb10f1009e1b680fd060a009a0d6ccb71a9a0fda0b7c57905b504160f58bcf0bbe06b40cf40ad81360102027c04902de159405688c3117a041444481b3118e21343f588c3002e22e402788c106c222d2082c8bd020a05be0b788c6820b013c46082c303c218745e481050fd5013e461804f015b231405681a180a6062e1ee8048815b158c463404f815a231c027816f87ba014a027c0ad118e27ec15b85731b4a122c45f8457097205bc444804f105a11f4002879d09be244413d832f070e0f845ef404f8ae6148c22b8079053a15241d4804f17be0a540c5416f815a06cc46340ad89f2115c25c81a508fa1e7442687eb03c6181c45a408982d2137c1fb823b04720162029c049037a246c023889b10b606ec04489190ace245c25d83df00a6240c15d80fd1656001421d4089808e06ec03c889b048a06f448d852118fa31e414887f90a92239448180ad03a60db448b84f91229021e10880630459011e0b78089008e0a4448d81b50092021c0d041b5811205bc148824717a20fe41ab857f1ae2332c63f868f1b75022604486c7123502260b787f9059a1a64044885b1b2e)))) (q (q (ReplayFast.packedGroup 6 0x1cc021801907ee034c03f801117d61a645ed841b06f20412021c2df00be183c1f9807301360f7c0308cad07e6183c23f836f008603ac10440438a4205bc283841b032e010c09680ae80e7017c26083df00c201cc1fb83dd028214841b78c5f010a0a6404f408585c201fe2a7854b067a1852039c3dd02820f7c030836f07e600646568208804f24ec40488f7004e2512038c03301e101b616684f7055e13dc038833900da03ac1568487092e0f741f9835f117501b627b83390a520f34012852100da081c34680e909ee01fc0a4406d80e213dc19c80250d3201b416f81f107ba153409f80db089901c6290807100e6060a038c52100be01c429380851292053c01388fc810b14840394083963a02ac67d8b9f0a6a2e42038c0710a4e148429484f7059a301c3d0878f0f621ebc3c3809d058a06a403f8aa91892334c55a8533158901fe03f8a1b056901c629385210a5201c44338923127a200c16283a3127e01ce03681a680e314a41d2807307ba01c449d4073897600f46d540718a42017a036c2cd0d32006c10880190065009e0d484b1004d00fe148802480730cfc0988038803f00fc4308185056a0d241a5824f003d01a61e880ad089901961ed805280c70774234808a80bf140c02f83dd06cd017e26081d280af005401240338066006c1fb8048806700f405982470036084415984df00f2155c6b8826d026202dc21b402f8a720152016c1e3005d006e016801b048e00cc13681ab07d500ce019805700da332c01d405780ae049c09040578066155c02b81ab01b20094171803b01de133c26a821280af006c01683ea80a30a3c14680388067006c1f6802d8036091c1668d0308aa253c01282591a2213d424b828f035600e4344808307c9006e123801b056600b414681bd0afe0bea016c05100ae03641948164803701441238079092e07c40f581ef00e6006c0698033033200e40ce8689005a09c400f82d101b6253a00dc247091e121c028806306a6006c06882d300be00e200dc48f048e0144243807900ca018c1a9852b003601a4038401b891e155c0f582e5048e121c1a982a900ae05b411682e31afe021400d8270810b098405d4071848e01440de803880c7014403180d906520b7a031c05100d20b640bd81ab0049017e2478487005a076426d405180a20a3c17d812702020b8a02bc057052a0bec09380b280af0a4402b80d10165015e028813b0a9d0146123805117a2091c028826d026209c40eb814480a304ac0288145048e164c0de40518b2602ca019c1db044d0056096801480472abc2648aba802b0064169801500be03ac06482730c92018c02b8023022635b2011c2d3002a017c07582730c9203240318057094a07d40288db50032028c057831b065a024417c857902821994020825f07ba067c0198c2d01e614bc6258023183607940258aeb16561b7405881c10219015e25287d9060606bc0a080570559018e00a805f0c9209cc1be80a30239017e169806300e20ca402f80c080e3018c05380630032244c26f406381e6028c00a8db505a6006403880cb01ba018c04240cb87e60ca2042c0f3010a344c06a83f301370f7466c88ba810b03cc051811900e2026c07980a300e200546da808481370054065805105a6006419480e2810b050c00c817901160fcc06b81130a8214ec22e846706c6026c25f84a7010a083c15580650dde0c52079c0a30535038e2f485f3043203e409440dd828605045fb83d501ae038c08f4071802a032c05180511b6a0b4c00c807101e6347408c80dc81e7199460d80dd885a04da038c85f037e19042b8860f0da2018c0e486b880c734741ba40519a16005608d8cc10236032406e811302ae028c03180af05a6006400a805100e230b45e38cae80a30b4c028811b019203740ab854301e503e62648ac104362e72079c06305a603cc2a081e5140e2fd45dc8265099204ba079c2d301e5014608d80c9003205fc3a44015823603240ab82d30a86005402840f3871203cc55b826b17e9014669b81e50cd50056169811b01920374089806302ae028c057829b0c1e119c246819f002a014206ec11b02ae032416985430de200641f980f907ba037207cc0c905a6150c36e81c901f219aa06ec2d30dba0372038c60f00e1055e08d86f10032055c26f8d6d01b232bc0eb8d7a82af046c37881691225028e0ab80a3052e03020abc29703be00640ab80c10db9055e065829703a230fc0eb806905a6006442f812902ae03ac1398d8f1982335c616820103d60f74079838904d62ada0abc01905a607440eb829703be10346858db50196030436e813790be1b4468b812903ee1e340ac85e682532e8c590827d1719028e14b81df187e01a416980190146150c66081290d5e0f641c7832307ba0782094c0dd026e162206ec66d0dea2d52051c29b03be081c1698019071a290434580dd0026012c0518129025f19b438741298c1a13145df412181b20ca208dcd37071904661698d1d183503763468a4101ba0aba085c55302f900f6080823504720064001812b007a057419b833f090a042c05a8bcc8217040400c8235000635c43294101846a08e411d800f003205941fb84d506fa0e0c20284cf01b204640c0810101de042a08cc0190005042e16e86530286084a080c019001e05941fb837d046a10146a3865281ef) (ReplayFast.packedGroup 6 0x17c1f98091011a00b4028868c806301941c983f3001700b40fe8030800f000c2268551000e002c32384c51851002e2268b1f00ae15441a7814306aa083c03280770dde0bd404a82ef00160c54016405d80ca0204034805d07ed02066b883f680d301940a186ef07ee30a42628647048614fc29c82a700d101e603080e880d700440294055803201ac1f883f307b60f746568039012e05c41ec849701020acc1678208808b1a4400a4011800a01141ef80110316028c2a98141002a01e42ae80c700aa0fc41f982d3007a02c40bc80ad06de031408288d7019214d40a88a5280ab0504053805507a1029e1fb8091013602bc329409981aa023e02280d880b70b4c02d40858102038a041c04503f2001400a406d89860212030c07f00c2069c002806103d60194033805f014202ec1f683d700da030413980ef06b101b60f580bb00c20b8c10380a70caa331c04d83f680cf001401d805280c3017c0f586990006018202bc07703d6080c385801517ee0492025c2cf03c10106050803d015600b405380f101ae0fda018c7fd004f058c0204023921e0f6c0244015804e005406a40218dba017c011819b0a5e064c0188c99009613245718a4717562e845c18115064e070c010814680972ea405e86390b061e0a00ac04b002a05041ee82ce8097015c013c04b004e0054041802d0d1a0dac0aa404b804e00d2020cd01161900d601e82de804f00543558027002a050c0a083d700ce02642af82ce804f00543858003005a019c6168041004e017c0d380350151010600a870b0082191c06184c50095019e00a8cc104be1c2c0208003163e019c036808a80cf005403b808f00ce0504016804101ce0f540a1811e80db191c0258645098e0bca013c1430a8214ec0344015802a194c1e8868b1982009a026c05f0135005600a806507e6013400c8cad1952040c036804e81932d6429a88d6802b00540d381010032009402685530aba0c6406880c9029a132436c40c98032032466085d90205034662380d0809b0054026410596522d4c0b38ab28207052c264861682030114026405387d201941f6400f8982003a01ac03500a501860308052807b00f40294073898201ca05ac0b500a501c6038805280df01bc0294087810e014a044c08900a5005e00b80528037006c02940f98216014a07bc0f700a500ce019805280db01b40294045808a014a067c0cf00a503ce6438052800f001c029405d80ba014a078c1ab00a503be08b805281c71b4c02940e198d2014a06ec60900a503660b2805281af0c9402940d38422014a068c4c1071503160f68052818711f402940bf8ce2014a05dccb300a5016602c8052816f13042e440b382d2014a058cd9300a502be1378052815b36ac02940ab99e2014a054cd7b00a5029e2ca8052814b0eac02940a38976014a050c49f00a5027e24e8052813b130425f409b86fa014a048c38500a502361c180528117137c029407f807a01fa042c59b0bd901fe02f805280df00f44c3406d897636aa02ec03d06e1016624e82a2805b00b4012405380b2014c02483dd07690166490805d00a600ec02e805310be0164485800f000a24dc07e8135079a351c47484b30dd2048a02ec1a110be228449b88e9014231ea02cc05307b62482017c029007d00b600182e28053000c1e7400f84ba0a4401d857f05c6003c0124005859a020a001c03d05a20014001805b001e024401485a70b92253415b8229020e0b3c017854f18fe110c05f802d00d900be4a6802f03760dca017c557005d003e0428019001e00a42e482d10006091c0de80c307ee0bec63e80051ae200ec1f64029800a074c0148233045e000c00282d100320162014c003000a0b444a68091005231dc04b854f18fe1c140838a170886062405f84b1014a17e42fd85ef0c3e102c5f289468053001400182d10052016e17d82ce805300140018029059d01660c7805b00b20b3c03f80c30d220fe403740299ae20d5a001c03d0006003e00281d280070064001800f004e3304329400f8006006434583d08007003c00283eb001e0f3400c82d11a8e00a41e383c500ba000a014c54f026602a41fb400f801e001416880190a4a00a404589ab1a8e02341de83f7077e153c069819300fd023635181030119022e06280268053006434583d101c20b441d3800f000a006450785a5012e01241fb802907b6050404585c8812317a4407408d8c5a1c5c42a82550c620584551408b83d6155c2ef8d850bca04241f64085800a0b3a041c011009101ce0398107058a05aa039c559036901b60e687b680730a4400a403583be00d41be808d00720fda030c49f0066006c359835709ba045c5e382728087009400a82de804f16c435a86768023004462f83df0086217c1ee802680870f7402184bb0875010e00c806d0ad214341ee89fb0086317c1ef80730faa010c0a983df00c101ce5f780c5045201cc0f382bf010a3674041822111e1020e15f80fd11f223d40d48082810b08a442b82bf03ce02746358a990b3e16742f08bc904c61d14432886d02b6138c6394073913e210c16281a916ca2aa40b0809d01062262036c01100860f7c336806187ba01841e6858b0b1d0186062814102bd010e1ee806d0ac2123c34c8c9f055a00945d2868d0dc6002a008cc5f07be1304030805f0a420f74307847f091e)) (q (ReplayFast.packedGroup 5 0xd5c00180490022003416781e8801300240018019001e32bc04f8da900f603e40098c1f0b02006c638804a8037003400a800107a10066024800f000600f424784870149003e1e8800d801a002431480030022003409380190196019405f80df07d90036004800300920194044800d001e006c001803d017e0fdc01981cb016a024a00dcd5b00120124007858102be000c00882ce801f000c044806100820052006c0650006004404d840500fa01841674009809e0024001801101e6014a004c003013210e2001c0490036017c00181ad005e012400180650036017c00680830012014a006c57f0101000e02f80490036007c006800f0016000c02e400f80be0124007800d80ca003200fc04900ca017c00683d08013017c02480650c36013c02a817900122f5200dc04907e6012400383d1003e005400d80cd04ea142200fc0490042356c00f4021800e0f4200fc049000e017c00d8cc10052057a00dc049000e194a007c02f00290036000861b00890006000805f0002018403380eb00160b4c006830d034e030403580e1009d00360058067054e0004002800d0036069a006c00b00ce0a9c0008061000600141f980cf0116006c67b4001801a000401d400d800a0fa4005800105a60fc40bc803b012e0acc1f9800c8003002c1698003000a0aa468580d502ee0fc40bc80630166153c0c9834307e6011c04e8001001e36d402784a501d616cc0c380208017008c04882df0046002c002803d1a3a007c34c8c0103e206c402b83e6803f007c01380250d1a0552011c07f05be017c00580510049002e00f8065004600644d5800a8047008c60080428047007c0138039006203a43438023007e017a018c17905bd008e00f80e900ca0f3401380051b6a03ec023804f01e6159443180fd0045007e00f8046804f00c415b8035004e00140394031856e01340188024809b0adc01cc03d004a0b7c02180870d3100c601c805e804f01a415b8005004e013401e803305c201941038cfb0062057c660808500b500c603280070061013602f8027856e009415b8069007e155c01380750b0e0fdc003883302bd009e15b8069009a009c002806519f602341658873003e001c50d806d01d9009e03482b7000a019416482c5101a007c1e68a1b004d01a615b8069012300e4012408d8aca1f6a031c3f10072018c2a74069856e00140308047003e03ac02f80f300b7174c2044057816e345409c8d23089a00fc07a4051807a021c1698cfd0d32081a026c01701ed006e00d803d0066034c159857f00b61a62018c3f70832022a003c04d07e600c40038003079e0392026c3f300a21134026855080a3) (q (ReplayFast.packedGroup 3 0x4001c0030012001c008808e800f001c004c00902820024006807700120f5c001804901c6013a006c00917ee0f5c001803d002a04f406d802b006e04b4065808b199202d40274007800e0122005c00d00c2000c0508009001600cc1538143000e00b401e862300de2df41f483eb07aa044407f8267062a34c405c808b003a043a006c0030066001c0d380030012002c01982a9054e050c003802d007a03942268a31163e016404580dd07aa0c52003c003006a0b3c0068009000601c4095800707ed00360068009000600f41718033089a005c1038078801b000c01e8009000e022c1fb80650832350a004c0090036) (ReplayFast.packedGroup 0 0x60004002800a8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19880 : (runProg 6 (evenMask 217) (s19880,get4 s19880 0) p19880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  intro h14 h15 h46 h62 h64 h78 h79 h87 h91 h94 h96 h103 h106 h111 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u58 := (R u64 (R u62 (R u46 Z3170 46) 62) 64)
  have u54 := (R u64 (R u62 (R u46 Z3172 46) 62) 64)
  have u30 := (R u64 (R u62 (R u46 Z3174 46) 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19880 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5277 u45 45) u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1105,Z6514,Z1105,Z1105⟩,(R u121 (R u117 Z2550 117) 121),Z3795⟩,⟨⟨(R u65 Z214 65),(R Z5500 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1364,Z6919,Z1364,Z1364⟩,(R u117 Z2738 117),(R Z4270 u103 103)⟩,⟨⟨Z523,(R Z5743 u103 103),Z523,Z523⟩,⟨(R Z1763 u106 106),Z7181,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z2943 121),(R (R Z4528 u48 48) u103 103)⟩,⟨⟨(R u65 Z845 65),Z6050,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2072,Z7499,Z2072,Z2072⟩,Z3417,Z4728⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5320 u48 48) u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1151,Z6630,Z1151,Z1151⟩,Z2610,Z3884⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z5547 u42 42) u106 106),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6946,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u117 Z2785 117),(R Z4333 u91 91)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5770 u42 42) u48 48) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1831 4),(R (R Z7228 u30 30) u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u121 Z3026 121),(R (R Z4565 u42 42) u106 106)⟩,⟨⟨Z915,Z6162,Z915,Z915⟩,⟨(R Z2214 u47 47),(R (R Z7633 u30 30) u94 94),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3540,(R Z5139 u103 103)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R (R Z5421 u42 42) u91 91) u106 106),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u57 Z1239 57),Z6784,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2665,Z4174⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5667 u38 38) u42 42) u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1568,Z7003,Z1568,Z1568⟩,Z2859,Z4385⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z5802,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1871,(R (R Z7297 u30 30) u94 94),Z1871,Z1871⟩,Z3093,Z4612⟩,⟨⟨(R u4 Z982 4),Z6302,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2276,Z7780,Z2276,Z2276⟩,Z3596,Z5182⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5470 u42 42) u91 91) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1328,(R (R Z6891 u30 30) u94 94),Z1328,Z1328⟩,Z2703,(R Z4220 u87 87)⟩,⟨⟨(R u65 Z424 65),(R Z5698 u38 38),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u96 Z1657 96) u128 128),Z7100,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R Z2911 u128 128),(R (R Z4472 u38 38) u103 103)⟩,⟨⟨(R u15 Z710 15),Z5962,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1975 u110 110),(R (R Z7401 u30 30) u94 94),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R Z3259 u128 128),Z4676⟩,⟨⟨Z1023,(R (R Z6412 u30 30) u94 94),Z1023,Z1023⟩,(R u111 Z2439 111),Z3719,(R (R Z5228 u48 48) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5288 u45 45) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R (R Z6538 u30 30) u94 94),Z1118,Z1118⟩,(R (R Z2581 u54 54) u58 58),Z3823⟩,⟨⟨Z228,(R (R (R Z5522 u38 38) u42 42) u106 106),Z228,Z228⟩,⟨(R Z1419 u32 32),Z6923,(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u117 Z2742 117),(R Z4286 u48 48)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z5756 u42 42) u106 106),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1788,Z7190,Z1788,Z1788⟩,(R u121 Z2976 121),(R Z4537 u103 103)⟩,⟨⟨Z864,Z6074,Z864,Z864⟩,⟨(R Z2079 u103 103),(R (R Z7522 u30 30) u94 94),(R Z2079 u103 103),(R Z2079 u103 103)⟩,Z3427,(R (R Z5065 u45 45) u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5333 u48 48),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1182,Z6666,Z1182,Z1182⟩,Z2634,Z3938⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z5562 u45 45),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1487,Z6962,Z1487,Z1487⟩,(R u53 Z2807 53),(R (R Z4344 u48 48) u91 91)⟩,⟨⟨(R u68 Z586 68),(R (R Z5775 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1837 4),(R (R Z7238 u30 30) u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 Z3037 121),(R (R Z4572 u42 42) u106 106)⟩,⟨⟨Z935,(R (R Z6194 u30 30) u94 94),Z935,Z935⟩,⟨(R u111 Z2220 111),(R (R Z7646 u30 30) u94 94),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3566,(R (R Z5154 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5428 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 Z1270 121),Z6823,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2670,Z4188⟩,⟨⟨(R u68 Z371 68),(R (R Z5672 u38 38) u45 45),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u15 Z1572 15),Z7038,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u64 Z2879 64),(R Z4396 u48 48)⟩,⟨⟨(R u14 Z654 14),(R Z5843 u48 48),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u117 Z1914 117),Z7321,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R Z3100 u128 128),(R Z4626 u45 45)⟩,⟨⟨(R u4 Z989 4),Z6322,(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2289 u106 106),Z3633,(R Z5194 u87 87)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5478 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1335 u94 94),Z6896,(R Z1335 u94 94),(R Z1335 u94 94)⟩,Z2707,(R Z4230 u87 87)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5713 u42 42) u103 103) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1694 65),(R (R Z7118 u30 30) u94 94),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2931 121),(R (R Z4482 u38 38) u45 45)⟩,⟨⟨(R u15 Z717 15),Z5978,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z2001 u47 47),Z7428,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3331,Z4689⟩,⟨⟨(R u117 Z1056 117),Z6426,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u111 (R (R Z2451 u79 79) u103 103) 111),Z3729,(R Z5234 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5297 u48 48) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1125,(R (R Z6546 u30 30) u94 94),Z1125,Z1125⟩,Z2599,Z3861⟩,⟨⟨(R Z276 u78 78),(R (R (R Z5532 u42 42) u103 103) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1433 96),Z6933,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u117 Z2747 117),Z4310⟩,⟨⟨(R u4 Z555 4),(R (R (R (R Z5761 u42 42) u45 45) u48 48) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1813 u103 103),Z7195,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u57 Z3001 57),(R Z4552 u103 103)⟩,⟨⟨Z895,Z6102,Z895,Z895⟩,⟨(R u121 Z2123 121),Z7579,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3467,(R (R Z5094 u45 45) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5375 u42 42) u48 48) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1221,(R (R Z6721 u30 30) u94 94),Z1221,Z1221⟩,Z2647,Z4134⟩,⟨⟨(R u4 Z340 4),Z5583,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1497 u94 94),Z6973,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u53 Z2819 53),(R Z4353 u91 91)⟩,⟨⟨(R u68 Z592 68),(R (R Z5780 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1853 68),Z7259,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u64 Z3069 64),(R (R Z4578 u42 42) u106 106)⟩,⟨⟨(R Z967 u91 91),Z6214,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u111 Z2233 111),(R (R Z7690 u30 30) u94 94),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3577,Z5162⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5447 u38 38) u48 48) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1282 u91 91),(R (R Z6842 u30 30) u94 94),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2693,(R Z4198 u87 87)⟩,⟨⟨(R u68 Z378 68),(R Z5676 u38 38),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1637 96),(R (R Z7058 u30 30) u94 94),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2897,Z4404⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z5854,(R u46 (R u14 Z661 14) 46),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1957,Z7341,Z1957,Z1957⟩,(R Z3104 u128 128),(R Z4640 u45 45)⟩,⟨⟨(R u68 Z1004 68),Z6350,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2293,Z3644,(R (R (R Z5210 u38 38) u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5485 u45 45) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1339 u94 94),Z6906,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2714,(R Z4242 u87 87)⟩,⟨⟨(R Z487 u78 78),(R Z5720 u103 103),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1712,(R (R Z7135 u30 30) u94 94),Z1712,Z1712⟩,(R u121 Z2935 121),(R Z4494 u38 38)⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z6002,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z7447 u30 30) u94 94),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,Z3352,Z4696⟩,⟨⟨(R u117 Z1069 117),(R (R Z6454 u30 30) u94 94),(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u111 Z2487 111),Z3763,(R (R (R Z5251 u38 38) u48 48) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5311 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R (R Z6562 u30 30) u94 94),Z1134,Z1134⟩,Z2606,Z3880⟩,⟨⟨(R u15 Z289 15),(R Z5539 u103 103),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨(R u96 Z1439 96),Z6937,(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R u117 Z2752 117),(R (R Z4326 u91 91) u103 103)⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5765 u42 42) u45 45) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1817 u103 103),Z7216,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 Z3012 57),(R (R (R Z4561 u42 42) u48 48) u106 106)⟩,⟨⟨Z908,(R (R Z6130 u30 30) u94 94),Z908,Z908⟩,⟨(R Z2131 u106 106),(R (R Z7592 u30 30) u94 94),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3528,(R Z5104 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z5407,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1226 96),(R (R Z6754 u30 30) u94 94),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2660,Z4153⟩,⟨⟨(R u4 Z347 4),(R (R (R Z5663 u38 38) u42 42) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1564,(R (R Z6994 u30 30) u94 94),Z1564,Z1564⟩,(R u117 Z2833 117),(R Z4366 u91 91)⟩,⟨⟨Z644,(R (R Z5787 u42 42) u106 106),Z644,Z644⟩,⟨(R u68 Z1860 68),Z7281,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z3086,(R Z4592 u45 45)⟩,⟨⟨(R u4 Z973 4),(R (R Z6254 u30 30) u94 94),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2266 u42 42),(R (R Z7735 u30 30) u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3589,(R Z5177 u48 48)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5457 u48 48) u91 91) u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1312 u58 58),Z6884,(R Z1312 u58 58),(R Z1312 u58 58)⟩,Z2698,(R (R (R Z4214 u42 42) u87 87) u106 106)⟩,⟨⟨(R u65 Z415 65),(R (R Z5688 u38 38) u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z7073,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,(R Z2906 u128 128),Z4418⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z5865,(R u46 (R u14 Z670 14) 46),(R u46 (R u14 Z670 14) 46)⟩,⟨(R Z1971 u110 110),(R (R Z7357 u30 30) u94 94),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3211,(R Z4654 u48 48)⟩,⟨⟨(R u68 Z1012 68),Z6394,(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2346 u110 110),Z3689,(R (R Z5219 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5493 u48 48) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1349,Z6911,Z1349,Z1349⟩,Z2718,(R Z4252 u87 87)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5729 u45 45) u103 103),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1750,Z7176,Z1750,Z1750⟩,(R u121 Z2939 121),(R Z4512 u38 38)⟩,⟨⟨(R u96 Z804 96),Z6034,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z2067,Z7459,Z2067,Z2067⟩,Z3359,Z4708⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z6494 u30 30) u94 94),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u57 (R u53 Z2512 53) 57),Z3786,(R (R (R (R Z5269 u42 42) u45 45) u87 87) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5278 u48 48) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1108,Z6526,Z1108,Z1108⟩,(R u121 (R u117 Z2551 117) 121),Z3797⟩,⟨⟨(R u65 Z218 65),(R Z5502 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1367,Z6920,Z1367,Z1367⟩,(R u117 Z2739 117),(R (R Z4274 u42 42) u106 106)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z5753 u42 42) u45 45) u106 106),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1765,Z7182,Z1765,Z1765⟩,(R u121 Z2944 121),(R Z4529 u103 103)⟩,⟨⟨(R u65 Z849 65),Z6054,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2073,(R (R Z7502 u30 30) u94 94),Z2073,Z2073⟩,Z3420,(R Z5057 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5326 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1153,Z6634,Z1153,Z1153⟩,Z2611,Z3885⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z5553,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z6949 u30 30) u94 94),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u117 Z2786 117),(R Z4336 u91 91)⟩,⟨⟨(R u68 Z580 68),(R (R (R Z5771 u42 42) u48 48) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1833 4),Z7229,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z3027 121),(R (R Z4566 u42 42) u106 106)⟩,⟨⟨Z916,Z6170,Z916,Z916⟩,⟨(R Z2215 u47 47),(R (R Z7643 u30 30) u94 94),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3543,(R Z5142 u103 103)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z5423 u45 45) u91 91),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u57 Z1242 57),(R (R Z6796 u30 30) u94 94),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2666,Z4178⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5668 u38 38) u42 42) u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u15 Z1569 15),Z7004,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u64 Z2876 64),Z4388⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5817 u45 45) u48 48),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u117 Z1903 117),Z7298,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z3094,Z4620⟩,⟨⟨(R u4 Z984 4),Z6306,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2278,Z3613,Z5186⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5472 u42 42) u91 91) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1329,Z6892,Z1329,Z1329⟩,Z2704,(R (R Z4224 u45 45) u87 87)⟩,⟨⟨(R u65 Z427 65),(R Z5699 u38 38),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z7108 u30 30) u94 94),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,(R u57 Z2928 57),(R (R (R Z4474 u38 38) u42 42) u106 106)⟩,⟨⟨(R u15 Z711 15),Z5966,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R Z1976 u110 110),Z7412,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u64 (R u62 Z3265 62) 64),Z4680⟩,⟨⟨(R u53 Z1027 53),Z6414,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u111 (R Z2448 u103 103) 111),Z3721,(R Z5229 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5289 u45 45) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1121,(R (R Z6540 u30 30) u94 94),Z1121,Z1121⟩,(R (R Z2582 u54 54) u58 58),Z3830⟩,⟨⟨Z264,(R Z5523 u38 38),Z264,Z264⟩,⟨(R Z1420 u32 32),Z6925,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u117 Z2743 117),Z4294⟩,⟨⟨Z546,(R (R Z5757 u42 42) u106 106),Z546,Z546⟩,⟨Z1789,Z7191,Z1789,Z1789⟩,(R u121 Z2981 121),(R Z4542 u103 103)⟩,⟨⟨Z879,Z6078,Z879,Z879⟩,⟨(R Z2081 u103 103),(R (R Z7525 u30 30) u94 94),(R Z2081 u103 103),(R Z2081 u103 103)⟩,Z3430,(R Z5067 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5336,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1186,Z6682,Z1186,Z1186⟩,Z2635,Z3970⟩,⟨⟨Z334,(R Z5563 u45 45),Z334,Z334⟩,⟨Z1490,Z6963,Z1490,Z1490⟩,(R u53 Z2810 53),(R Z4346 u91 91)⟩,⟨⟨(R u68 Z587 68),(R (R Z5776 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1838 4),(R (R Z7248 u30 30) u94 94),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z3039 121),(R (R Z4574 u42 42) u106 106)⟩,⟨⟨Z942,(R (R Z6196 u30 30) u94 94),Z942,Z942⟩,⟨(R u111 Z2221 111),(R (R Z7647 u30 30) u94 94),(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3568,(R (R Z5156 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5430 u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 Z1271 121),Z6827,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2671,(R Z4190 u87 87)⟩,⟨⟨(R u68 Z372 68),(R (R Z5673 u38 38) u48 48),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u15 Z1573 15),(R (R Z7043 u30 30) u94 94),(R u15 Z1573 15),(R u15 Z1573 15)⟩,Z2891,Z4398⟩,⟨⟨(R u46 (R u14 Z656 14) 46),(R Z5846 u48 48),(R u46 (R u14 Z656 14) 46),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u117 Z1917 117),(R (R Z7333 u30 30) u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z3101 u128 128),(R Z4628 u45 45)⟩,⟨⟨(R u4 Z990 4),Z6326,(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2290 u106 106),Z3637,(R (R Z5201 u48 48) u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5481 u45 45) u48 48) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1336 u94 94),Z6901,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2709,(R Z4232 u87 87)⟩,⟨⟨Z436,(R (R (R Z5714 u42 42) u103 103) u106 106),Z436,Z436⟩,⟨(R u65 Z1698 65),(R (R Z7128 u30 30) u94 94),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2932 121),(R (R Z4484 u38 38) u45 45)⟩,⟨⟨(R u15 Z719 15),Z5982,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R Z2002 u47 47),(R (R Z7434 u30 30) u94 94),(R Z2002 u47 47),(R Z2002 u47 47)⟩,Z3335,Z4690⟩,⟨⟨(R u117 Z1058 117),Z6430,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u111 (R (R Z2452 u79 79) u103 103) 111),Z3730,(R (R (R (R Z5248 u38 38) u42 42) u87 87) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5302 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),(R (R Z6548 u30 30) u94 94),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2600,Z3866⟩,⟨⟨(R Z279 u78 78),(R (R Z5534 u45 45) u103 103),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1435,Z6934,Z1435,Z1435⟩,(R u117 Z2748 117),Z4312⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5762 u42 42) u45 45) u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1814 u103 103),Z7196,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u57 Z3003 57),(R (R Z4554 u42 42) u106 106)⟩,⟨⟨Z897,Z6106,Z897,Z897⟩,⟨(R u121 Z2125 121),(R (R Z7588 u30 30) u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3493,(R (R Z5095 u48 48) u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5397 u48 48),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1222 96),(R (R Z6738 u30 30) u94 94),(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2648,(R Z4142 u38 38)⟩,⟨⟨(R u4 Z341 4),Z5585,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1498 u94 94),(R (R Z6982 u30 30) u94 94),(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R u53 Z2820 53),(R Z4354 u91 91)⟩,⟨⟨Z595,(R (R Z5782 u42 42) u106 106),Z595,Z595⟩,⟨(R u68 Z1854 68),Z7260,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u64 Z3070 64),(R (R Z4585 u42 42) u106 106)⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z6226,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u111 Z2234 111),(R (R Z7691 u30 30) u94 94),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3579,(R Z5166 u45 45)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5449 u38 38) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1288,(R (R Z6843 u30 30) u94 94),Z1288,Z1288⟩,Z2694,(R (R Z4206 u38 38) u87 87)⟩,⟨⟨(R u68 Z379 68),(R Z5677 u38 38),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1638 96),Z7059,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2898,Z4410⟩,⟨⟨(R u14 Z663 14),Z5856,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1963,(R (R Z7343 u30 30) u94 94),Z1963,Z1963⟩,(R u121 (R u117 Z3142 117) 121),(R Z4648 u45 45)⟩,⟨⟨(R u68 Z1006 68),(R (R Z6362 u30 30) u94 94),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2294 u106 106),Z3645,(R (R (R (R Z5212 u42 42) u87 87) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5487 u45 45) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1340 u94 94),(R (R Z6907 u30 30) u94 94),(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2715,(R Z4244 u87 87)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R (R Z5725 u45 45) u48 48) u103 103),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7161,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u121 Z2936 121),(R Z4504 u38 38)⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z6006,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z2053 u38 38),(R (R Z7448 u30 30) u94 94),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3353,Z4698⟩,⟨⟨(R Z1070 u87 87),(R (R Z6456 u30 30) u94 94),(R Z1070 u87 87),(R Z1070 u87 87)⟩,(R u111 Z2489 111),Z3775,(R (R Z5257 u38 38) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5316 u91 91) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R (R Z6564 u30 30) u94 94),Z1135,Z1135⟩,Z2607,Z3881⟩,⟨⟨(R u15 Z290 15),(R (R (R Z5543 u42 42) u45 45) u106 106),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R Z1444 u91 91),Z6939,(R Z1444 u91 91),(R Z1444 u91 91)⟩,(R u117 Z2780 117),(R (R Z4328 u91 91) u103 103)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5767 u42 42) u45 45) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1818,(R (R Z7217 u30 30) u94 94),Z1818,Z1818⟩,(R u57 Z3013 57),(R (R (R Z4562 u42 42) u48 48) u106 106)⟩,⟨⟨Z911,(R (R Z6132 u30 30) u94 94),Z911,Z911⟩,⟨Z2189,(R (R Z7595 u30 30) u94 94),Z2189,Z2189⟩,Z3531,Z5106⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5411,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1228 96),Z6755,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2661,Z4166⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z5664 u38 38) u42 42) u45 45) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u15 Z1565 15),(R (R Z6995 u30 30) u94 94),(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u117 Z2834 117),(R Z4368 u91 91)⟩,⟨⟨Z645,(R Z5792 u45 45),Z645,Z645⟩,⟨(R u68 Z1862 68),Z7294,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z3087,(R Z4596 u48 48)⟩,⟨⟨(R u4 Z976 4),Z6286,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2268 u42 42) u48 48),(R (R Z7736 u30 30) u94 94),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,Z3591,Z5178⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R (R Z5465 u42 42) u45 45) u91 91) u106 106),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6885,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2699,(R (R (R Z4216 u42 42) u87 87) u106 106)⟩,⟨⟨(R u65 Z418 65),(R Z5693 u38 38),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z7076,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,(R Z2907 u128 128),Z4420⟩,⟨⟨(R u15 Z706 15),Z5867,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1972 u110 110),Z7364,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R Z3237 u47 47) u61 61),(R Z4656 u48 48)⟩,⟨⟨(R u68 Z1013 68),Z6402,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u111 Z2428 111),Z3691,(R (R Z5221 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5494 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1355,Z6912,Z1355,Z1355⟩,(R u53 Z2735 53),(R Z4254 u91 91)⟩,⟨⟨Z493,(R (R Z5733 u48 48) u103 103),Z493,Z493⟩,⟨(R Z1760 u106 106),Z7177,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u121 Z2940 121),(R (R (R Z4513 u42 42) u103 103) u106 106)⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z6038,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z2068,(R (R Z7491 u30 30) u94 94),Z2068,Z2068⟩,Z3382,Z4717⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z6496 u30 30) u94 94),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u57 (R u53 Z2518 53) 57),Z3787,(R (R (R (R Z5270 u42 42) u48 48) u87 87) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5285 u45 45) u48 48) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z6534 u30 30) u94 94),Z1114,Z1114⟩,Z2560,Z3803⟩,⟨⟨(R u65 Z219 65),(R Z5505 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1394,Z6921,Z1394,Z1394⟩,(R u117 Z2740 117),Z4277⟩,⟨⟨(R Z543 u91 91),(R (R (R Z5754 u42 42) u48 48) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1782,Z7183,Z1782,Z1782⟩,(R u121 Z2945 121),(R Z4530 u103 103)⟩,⟨⟨(R u65 Z851 65),Z6058,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2076,Z7510,Z2076,Z2076⟩,Z3422,(R Z5059 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5329 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1154,Z6646,Z1154,Z1154⟩,Z2613,Z3886⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z5555,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R Z1473 u61 61),Z6960,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R u117 Z2789 117),(R (R Z4340 u45 45) u91 91)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5773 u42 42) u48 48) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1834 4),Z7232,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 Z3028 121),(R (R Z4569 u42 42) u106 106)⟩,⟨⟨Z917,Z6174,Z917,Z917⟩,⟨(R u111 Z2216 111),(R (R Z7644 u30 30) u94 94),(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3550,(R (R (R Z5149 u42 42) u45 45) u106 106)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z5424 u48 48) u91 91),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u57 Z1248 57),(R (R Z6808 u30 30) u94 94),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2667,Z4185⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5669 u38 38) u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u15 Z1570 15),Z7007,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u64 Z2877 64),(R Z4392 u45 45)⟩,⟨⟨(R Z651 u79 79),(R Z5828 u45 45),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u117 Z1905 117),Z7300,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z3098,(R (R Z4624 u45 45) u48 48)⟩,⟨⟨(R u4 Z986 4),(R (R Z6310 u30 30) u94 94),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2285,Z3620,Z5189⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5473 u45 45) u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1330,Z6893,Z1330,Z1330⟩,Z2705,(R (R Z4226 u48 48) u87 87)⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5709 u42 42) u45 45) u103 103) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1663 1),Z7112,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R Z4476 u38 38) u42 42) u106 106)⟩,⟨⟨(R u15 Z713 15),Z5970,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1984,Z7414,Z1984,Z1984⟩,(R u64 (R u62 Z3266 62) 64),Z4682⟩,⟨⟨(R u53 Z1032 53),Z6416,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u111 (R (R Z2449 u79 79) u103 103) 111),Z3725,(R Z5231 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5291 u45 45) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1123 u94 94),(R (R Z6542 u30 30) u94 94),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2585 u54 54) u58 58),Z3835⟩,⟨⟨Z270,(R (R Z5525 u38 38) u48 48),Z270,Z270⟩,⟨(R u96 Z1431 96),Z6926,(R u96 Z1431 96),(R u96 Z1431 96)⟩,(R u117 Z2744 117),Z4296⟩,⟨⟨(R u4 Z548 4),(R (R Z5758 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1790,(R (R Z7192 u30 30) u94 94),Z1790,Z1790⟩,Z2999,(R Z4544 u103 103)⟩,⟨⟨Z882,Z6082,Z882,Z882⟩,⟨Z2082,(R (R Z7568 u30 30) u94 94),Z2082,Z2082⟩,Z3462,(R Z5069 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5353 u38 38) u42 42) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1208 u32 32),Z6713,(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2639,(R Z4122 u87 87)⟩,⟨⟨(R u4 Z335 4),(R Z5568 u48 48),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1495 u94 94),Z6964,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u53 Z2817 53),(R Z4348 u91 91)⟩,⟨⟨(R u68 Z589 68),(R (R Z5778 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1848 68),(R (R Z7251 u30 30) u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R Z3050 u91 91),(R (R Z4576 u42 42) u106 106)⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z6206,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u111 Z2222 111),(R (R Z7650 u30 30) u94 94),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3574,Z5159⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R (R Z5444 u38 38) u42 42) u91 91) u106 106),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u121 Z1279 121),Z6834,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2677,(R (R Z4193 u87 87) u91 91)⟩,⟨⟨(R u68 Z373 68),(R Z5674 u38 38),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1583 96),Z7044,(R u96 Z1583 96),(R u96 Z1583 96)⟩,Z2892,Z4400⟩,⟨⟨(R u14 Z657 14),(R Z5847 u48 48),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1919 u103 103),Z7334,(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z3102,(R Z4632 u45 45)⟩,⟨⟨(R u68 Z999 68),Z6330,(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2291 u106 106),Z3641,(R Z5207 u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5483 u45 45) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1337 u94 94),Z6902,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2710,(R Z4234 u87 87)⟩,⟨⟨(R Z464 u42 42),(R (R (R Z5716 u42 42) u103 103) u106 106),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u65 Z1700 65),(R (R Z7131 u30 30) u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2933 121),(R (R Z4486 u38 38) u48 48)⟩,⟨⟨(R u15 Z722 15),Z5986,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R Z2003 u47 47),Z7439,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3339,Z4692⟩,⟨⟨(R u117 Z1059 117),Z6442,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u111 (R (R Z2453 u79 79) u103 103) 111),Z3732,(R (R Z5249 u38 38) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5306 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),(R (R Z6550 u30 30) u94 94),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2601,Z3868⟩,⟨⟨(R Z280 u78 78),(R (R Z5535 u48 48) u103 103),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1436,Z6935,Z1436,Z1436⟩,(R u117 Z2749 117),(R Z4314 u91 91)⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5763 u42 42) u45 45) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1815,Z7200,Z1815,Z1815⟩,(R u57 Z3010 57),(R (R Z4556 u42 42) u106 106)⟩,⟨⟨Z901,Z6110,Z901,Z901⟩,⟨(R u121 Z2126 121),(R (R Z7589 u30 30) u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3498,(R Z5096 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5399 u48 48),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u96 Z1223 96),Z6739,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2649,(R Z4146 u103 103)⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z5653 u38 38) u42 42) u103 103) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1499,Z6983,Z1499,Z1499⟩,(R u53 Z2821 53),(R Z4358 u91 91)⟩,⟨⟨Z599,(R (R Z5783 u42 42) u106 106),Z599,Z599⟩,⟨(R u68 Z1857 68),Z7263,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u64 Z3071 64),(R (R Z4586 u42 42) u106 106)⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z6234,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2239,(R (R Z7692 u30 30) u94 94),Z2239,Z2239⟩,Z3585,(R Z5172 u48 48)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5453 u38 38) u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1302,(R (R Z6846 u30 30) u94 94),Z1302,Z1302⟩,Z2696,(R (R Z4210 u87 87) u103 103)⟩,⟨⟨Z387,(R Z5679 u38 38),Z387,Z387⟩,⟨(R u96 Z1640 96),Z7062,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2901,Z4412⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z5859,(R u46 (R u14 Z665 14) 46),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1966,(R (R Z7353 u30 30) u94 94),Z1966,Z1966⟩,(R u121 (R u117 Z3148 117) 121),(R Z4650 u48 48)⟩,⟨⟨(R u68 Z1008 68),(R (R Z6364 u30 30) u94 94),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u111 Z2334 111),Z3651,(R (R (R Z5214 u45 45) u87 87) u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5488 u48 48) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1346,Z6908,Z1346,Z1346⟩,Z2716,(R Z4249 u87 87)⟩,⟨⟨(R Z490 u106 106),(R (R Z5727 u45 45) u103 103),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1736 u42 42),Z7173,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u121 Z2937 121),(R Z4509 u38 38)⟩,⟨⟨Z758,Z6010,Z758,Z758⟩,⟨(R Z2055 u48 48),(R (R Z7451 u30 30) u94 94),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3355,Z4700⟩,⟨⟨Z1076,Z6470,Z1076,Z1076⟩,Z2498,Z3776,(R (R (R Z5260 u45 45) u87 87) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5317 u42 42) u91 91) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,Z6593,Z1137,Z1137⟩,Z2608,Z3882⟩,⟨⟨(R u15 Z301 15),(R (R (R Z5544 u42 42) u48 48) u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1447,Z6940,Z1447,Z1447⟩,(R u117 Z2782 117),(R (R (R Z4329 u42 42) u91 91) u106 106)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5768 u42 42) u48 48) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1822 4),Z7218,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z3014 57),(R (R (R Z4563 u42 42) u48 48) u106 106)⟩,⟨⟨Z913,Z6142,Z913,Z913⟩,⟨Z2193,Z7599,Z2193,Z2193⟩,Z3538,(R (R (R Z5128 u38 38) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z5414,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1231 u87 87),(R (R Z6769 u30 30) u94 94),(R Z1231 u87 87),(R Z1231 u87 87)⟩,Z2662,Z4170⟩,⟨⟨(R u4 Z352 4),(R (R (R (R Z5665 u38 38) u42 42) u48 48) u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1566,(R (R Z6996 u30 30) u94 94),Z1566,Z1566⟩,(R u117 Z2843 117),(R Z4374 u38 38)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5797 u48 48),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u68 Z1863 68),Z7295,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3088,Z4605⟩,⟨⟨(R u4 Z978 4),Z6294,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2274,(R (R Z7739 u30 30) u94 94),Z2274,Z2274⟩,Z3593,Z5179⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R (R Z5466 u42 42) u48 48) u91 91) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1316,Z6886,Z1316,Z1316⟩,Z2700,(R Z4217 u87 87)⟩,⟨⟨(R u65 Z421 65),(R Z5694 u38 38),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R Z7085 u30 30) u94 94),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,(R Z2909 u128 128),(R (R Z4469 u38 38) u103 103)⟩,⟨⟨(R u15 Z707 15),Z5954,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1973,Z7365,Z1973,Z1973⟩,(R u111 Z3256 111),(R Z4672 u48 48)⟩,⟨⟨(R u68 Z1015 68),Z6406,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u111 Z2430 111),Z3692,(R (R (R Z5225 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5496 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1358,Z6915,Z1358,Z1358⟩,(R (R (R u53 Z2736 53) u54 54) u61 61),Z4258⟩,⟨⟨(R u15 Z512 15),(R (R Z5734 u48 48) u103 103),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1761,(R (R Z7178 u30 30) u94 94),Z1761,Z1761⟩,(R u121 Z2941 121),(R (R (R Z4516 u42 42) u103 103) u106 106)⟩,⟨⟨(R u1 Z814 1),Z6042,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2070,Z7492,Z2070,Z2070⟩,Z3412,Z4718⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6506,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 (R u117 Z2538 117) 121),Z3789,(R (R (R Z5274 u42 42) u87 87) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5287 u45 45) u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1115,(R (R Z6536 u30 30) u94 94),Z1115,Z1115⟩,Z2576,Z3806⟩,⟨⟨Z225,(R Z5507 u91 91),Z225,Z225⟩,⟨Z1398,(R (R Z6922 u30 30) u94 94),Z1398,Z1398⟩,(R u117 Z2741 117),Z4278⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z5755 u42 42) u106 106),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1787,Z7189,Z1787,Z1787⟩,(R u121 Z2974 121),(R Z4536 u103 103)⟩,⟨⟨Z859,(R (R Z6064 u30 30) u94 94),Z859,Z859⟩,⟨(R Z2078 u103 103),(R (R Z7512 u30 30) u94 94),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3424,(R Z5064 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5331,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1155,Z6654,Z1155,Z1155⟩,Z2623,(R Z3930 u103 103)⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z5556,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1485,(R (R Z6961 u30 30) u94 94),Z1485,Z1485⟩,(R Z2805 u126 126),(R (R Z4342 u48 48) u91 91)⟩,⟨⟨(R u68 Z583 68),(R (R Z5774 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1836 4),Z7236,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z3036 121),(R (R Z4570 u42 42) u106 106)⟩,⟨⟨Z926,Z6182,Z926,Z926⟩,⟨Z2219,(R (R Z7645 u30 30) u94 94),Z2219,Z2219⟩,Z3563,(R (R (R Z5150 u42 42) u48 48) u106 106)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z5425 u91 91),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u121 Z1268 121),(R (R Z6819 u30 30) u94 94),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2668,Z4186⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5671 u38 38) u42 42) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1571,Z7037,Z1571,Z1571⟩,Z2878,(R Z4394 u48 48)⟩,⟨⟨(R u14 Z653 14),(R Z5842 u48 48),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u117 Z1907 117),Z7301,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z3099 u128 128),(R Z4625 u45 45)⟩,⟨⟨(R u4 Z987 4),Z6318,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2287,Z3632,(R (R Z5193 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5474 u48 48) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1334,Z6894,Z1334,Z1334⟩,Z2706,(R (R Z4228 u48 48) u87 87)⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5710 u42 42) u48 48) u103 103) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1689 65),Z7116,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2930 121),(R Z4480 u38 38)⟩,⟨⟨(R u15 Z716 15),Z5974,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1990,(R (R Z7424 u30 30) u94 94),Z1990,Z1990⟩,(R u64 (R u62 Z3275 62) 64),Z4684⟩,⟨⟨(R u53 Z1038 53),Z6422,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u111 (R Z2450 u79 79) 111),Z3726,(R Z5232 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5294 u48 48) u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1124 u94 94),(R (R Z6544 u30 30) u94 94),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2597,Z3854⟩,⟨⟨(R Z275 u78 78),(R Z5528 u38 38),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1432 96),Z6927,(R u96 Z1432 96),(R u96 Z1432 96)⟩,(R u117 Z2745 117),Z4297⟩,⟨⟨(R u4 Z554 4),(R (R Z5760 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1799,Z7193,Z1799,Z1799⟩,(R u57 Z3000 57),(R Z4549 u103 103)⟩,⟨⟨Z885,Z6094,Z885,Z885⟩,⟨(R u121 Z2121 121),(R (R Z7578 u30 30) u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3465,(R Z5093 u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5374 u42 42) u45 45) u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1219 96),Z6716,(R u96 Z1219 96),(R u96 Z1219 96)⟩,Z2645,(R Z4130 u91 91)⟩,⟨⟨(R u4 Z339 4),(R Z5571 u48 48),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1496 u94 94),(R (R Z6972 u30 30) u94 94),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u53 Z2818 53),(R Z4352 u91 91)⟩,⟨⟨(R u68 Z590 68),(R (R Z5779 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1851 68),(R (R Z7252 u30 30) u94 94),(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z3052,(R (R Z4577 u42 42) u106 106)⟩,⟨⟨(R Z966 u87 87),Z6210,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u111 Z2228 111),(R (R Z7688 u30 30) u94 94),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3575,Z5160⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z5445 u38 38) u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u121 Z1280 121),(R (R Z6839 u30 30) u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2692,(R (R Z4194 u87 87) u91 91)⟩,⟨⟨(R u68 Z377 68),(R Z5675 u38 38),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),Z7053,(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,Z2895,Z4402⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z5849 u48 48),(R u46 (R u14 Z659 14) 46),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1954,Z7337,Z1954,Z1954⟩,(R Z3103 u128 128),(R Z4633 u45 45)⟩,⟨⟨(R u68 Z1002 68),Z6342,(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R Z2292 u106 106),Z3642,(R (R Z5208 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5484 u45 45) u91 91),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1338,Z6905,Z1338,Z1338⟩,Z2713,(R Z4237 u87 87)⟩,⟨⟨Z469,(R (R Z5717 u45 45) u103 103),Z469,Z469⟩,⟨Z1706,(R (R Z7132 u30 30) u94 94),Z1706,Z1706⟩,(R u121 Z2934 121),(R Z4490 u38 38)⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R (R Z5990 u30 30) u94 94),(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z2030,(R (R Z7444 u30 30) u94 94),Z2030,Z2030⟩,Z3351,Z4694⟩,⟨⟨(R u117 Z1067 117),Z6450,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u111 Z2485 111),Z3756,(R (R (R Z5250 u38 38) u45 45) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5309 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),(R (R Z6552 u30 30) u94 94),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2602,Z3875⟩,⟨⟨Z281,(R Z5538 u103 103),Z281,Z281⟩,⟨(R u96 Z1438 96),(R (R Z6936 u30 30) u94 94),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R u117 Z2751 117),(R (R Z4322 u38 38) u91 91)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5764 u42 42) u45 45) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1816 u103 103),(R (R Z7205 u30 30) u94 94),(R Z1816 u103 103),(R Z1816 u103 103)⟩,(R u57 Z3011 57),(R (R (R Z4557 u42 42) u45 45) u106 106)⟩,⟨⟨Z903,Z6122,Z903,Z903⟩,⟨(R u121 Z2128 121),(R (R Z7591 u30 30) u94 94),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3527,(R Z5101 u91 91)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5402 u48 48),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1224,Z6749,Z1224,Z1224⟩,Z2659,(R (R Z4150 u42 42) u106 106)⟩,⟨⟨(R u4 Z346 4),(R (R Z5654 u38 38) u103 103),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1553,(R (R Z6992 u30 30) u94 94),Z1553,Z1553⟩,(R u53 Z2822 53),(R Z4365 u91 91)⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R (R Z5785 u42 42) u106 106),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u68 Z1859 68),Z7276,(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z3072,(R (R Z4588 u42 42) u106 106)⟩,⟨⟨Z970,Z6246,Z970,Z970⟩,⟨(R (R Z2264 u42 42) u48 48),(R (R Z7733 u30 30) u94 94),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3586,(R Z5174 u48 48)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5456 u45 45) u91 91) u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6872,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2697,(R (R (R Z4213 u42 42) u87 87) u106 106)⟩,⟨⟨(R u1 Z389 1),(R (R Z5684 u38 38) u45 45),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1649 96),(R (R Z7072 u30 30) u94 94),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2904,Z4417⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z5861,(R u46 (R u14 Z667 14) 46),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1969,(R (R Z7356 u30 30) u94 94),Z1969,Z1969⟩,(R u121 (R u117 Z3149 117) 121),(R Z4652 u48 48)⟩,⟨⟨(R u68 Z1010 68),Z6370,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u111 Z2336 111),Z3684,(R (R (R Z5215 u48 48) u87 87) u91 91)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5490 u48 48) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1347,Z6910,Z1347,Z1347⟩,Z2717,(R Z4250 u87 87)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5728 u45 45) u103 103),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1738 u38 38) u42 42),Z7175,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,(R u121 Z2938 121),(R Z4510 u38 38)⟩,⟨⟨(R u96 Z803 96),Z6022,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z2056 u38 38) u48 48),Z7455,(R (R Z2056 u38 38) u48 48),(R (R Z2056 u38 38) u48 48)⟩,Z3357,Z4706⟩,⟨⟨Z1088,Z6486,Z1088,Z1088⟩,(R (R Z2506 u110 110) u128 128),Z3780,(R (R (R Z5261 u48 48) u87 87) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5318 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1146,Z6594,Z1146,Z1146⟩,Z2609,Z3883⟩,⟨⟨Z304,(R (R Z5546 u42 42) u106 106),Z304,Z304⟩,⟨(R (R Z1469 u30 30) u61 61),Z6944,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u117 Z2783 117),(R (R (R Z4330 u42 42) u91 91) u106 106)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5769 u42 42) u48 48) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1825 4),Z7220,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u57 Z3015 57),(R (R (R Z4564 u42 42) u48 48) u106 106)⟩,⟨⟨Z914,Z6150,Z914,Z914⟩,⟨Z2198,Z7600,Z2198,Z2198⟩,Z3539,(R Z5129 u38 38)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5416,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,(R (R Z6783 u30 30) u94 94),Z1235,Z1235⟩,Z2663,Z4172⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5666 u38 38) u42 42) u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u15 Z1567 15),(R (R Z6999 u30 30) u94 94),(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R (R Z2857 u87 87) u103 103),(R (R Z4382 u42 42) u106 106)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5798 u48 48),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u68 Z1864 68),Z7296,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3092,Z4608⟩,⟨⟨(R u4 Z980 4),Z6298,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2275,(R (R Z7757 u30 30) u94 94),Z2275,Z2275⟩,Z3594,Z5180⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5469 u42 42) u91 91) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1322,Z6888,Z1322,Z1322⟩,Z2701,(R Z4218 u87 87)⟩,⟨⟨(R u65 Z422 65),(R Z5695 u38 38),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z7098,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R Z2910 u128 128),(R (R Z4470 u38 38) u103 103)⟩,⟨⟨(R u15 Z708 15),Z5958,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1974 u110 110),Z7386,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u111 Z3257 111),Z4674⟩,⟨⟨(R u68 Z1016 68),(R (R Z6410 u30 30) u94 94),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u111 Z2433 111),Z3696,(R (R Z5227 u45 45) u87 87)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5498 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1363,Z6917,Z1363,Z1363⟩,(R u117 Z2737 117),(R Z4266 u38 38)⟩,⟨⟨Z517,(R Z5739 u103 103),Z517,Z517⟩,⟨(R Z1762 u106 106),Z7179,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u121 Z2942 121),(R (R Z4524 u45 45) u103 103)⟩,⟨⟨(R u65 Z840 65),Z6046,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2071,Z7494,Z2071,Z2071⟩,Z3413,Z4726⟩,⟨⟨Z1103,Z6510,Z1103,Z1103⟩,(R u121 (R u117 Z2544 117) 121),Z3792,(R (R (R Z5276 u42 42) u87 87) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19880 ok19880)
