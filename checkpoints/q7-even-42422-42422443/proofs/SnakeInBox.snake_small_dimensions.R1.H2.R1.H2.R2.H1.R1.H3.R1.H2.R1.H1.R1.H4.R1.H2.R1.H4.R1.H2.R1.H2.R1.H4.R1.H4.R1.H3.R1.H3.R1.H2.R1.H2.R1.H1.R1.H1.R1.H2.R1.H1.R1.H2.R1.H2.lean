import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s28264 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473791) (lf 155655) (lf 155655)) (node (lf 819747502366670982) (lf 1080958476891324460) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 6107521035) (lf 1080976068808933452) (lf 6107521035) (lf 6107521035)) (node (lf 17114718415) (lf 140752253468686) (lf 17114718415) (lf 17114718415))) (node (node (lf 11476787339) (lf 837769595174993974) (lf 11476787339) (lf 11476787339)) (node (lf 34637770711055) (lf 1144039658134208558) (lf 34637770711055) (lf 34637770711055)) (node (lf 7583965261) (lf 8486529214475047567450) (lf 7583965261) (lf 7583965261)) (node (lf 8121147495) (lf 1153018272367902752) (lf 8121147495) (lf 8121147495))) (node (node (lf 810731505810817156) (lf 119855827861590) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 1080962874937835572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6376054863) (lf 1022431474689376278) (lf 6376054863) (lf 6376054863)) (node (lf 3260685) (lf 140751985311792) (lf 3260685) (lf 3260685))) (node (node (lf 10805797007) (lf 8412526040109193527340) (lf 10805797007) (lf 10805797007)) (node (lf 139650796044470) (lf 8855355991966666555450) (lf 139650796044470) (lf 139650796044470)) (node (lf 1080992019110461640) (lf 124809066872900) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473749))) (node (node (node (lf 7158066364012550996100) (lf 1080958477629521964) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879653543) (lf 981884780365135918) (lf 11879653543) (lf 11879653543)) (node (lf 121509793849541) (lf 981897976518230094) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789224625) (lf 990879889018322966) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 13758734477) (lf 1144014369836744758) (lf 13758734477) (lf 13758734477)) (node (lf 7583703057) (lf 8855256909476329340980) (lf 7583703057) (lf 7583703057)) (node (lf 5839167571) (lf 9372026978707803340900) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988130267192) (lf 140752253616160) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 10268893333) (lf 119855693922394) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 918834385179476022) (lf 1515577) (lf 1515577)) (node (lf 23622975520) (lf 124809335013408) (lf 23622975520) (lf 23622975520)) (node (lf 3195163) (lf 140751985377336) (lf 3195163) (lf 3195163))) (node (node (lf 14966841495) (lf 9371765739143089799212) (lf 14966841495) (lf 14966841495)) (node (lf 13624729795) (lf 1080966172667183162) (lf 13624729795) (lf 13624729795)) (node (lf 614443) (lf 1022439175163199568) (lf 614443) (lf 614443)) (lf 3440993))) (node (node (node (lf 1368199) (lf 119855827861550) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 102262903357486) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 8322203732) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 972885281718435862) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 102263507877946) (lf 5435957261) (lf 5435957261)) (node (lf 12282405043) (lf 918833285802065972) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248672326) (lf 1022405085738827788) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304358953151) (lf 7305739406784581795878) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10404369013426299748362) (lf 1144040758115811430) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 3959775259) (lf 1035927976699134006) (lf 3959775259) (lf 3959775259)) (node (lf 134705812644005) (lf 1022418281623388198) (lf 134705812644005) (lf 134705812644005)) (node (lf 3457327) (lf 1153043563148984382) (lf 3457327) (lf 3457327))) (node (node (lf 11476967587) (lf 918828890037256236) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9371927876426256826426) (lf 1630279) (lf 1630279)) (node (lf 7584194661) (lf 1153002877862707212) (lf 7584194661) (lf 7584194661)) (lf 3506539))) (node (node (node (lf 1384601) (lf 927840488210939956) (lf 1384601) (lf 1384601)) (node (lf 130304007577765) (lf 8322187310) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609573945487) (lf 139646433427540) (lf 122609573945487) (lf 122609573945487)) (node (lf 1728691) (lf 972891879056736282) (lf 1728691) (lf 1728691))) (node (node (lf 3422724115) (lf 1080977169327194190) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 1080962874132299828) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825607806998102042) (lf 1022431474152505358) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3187075) (lf 1153049059096592422) (lf 3187075) (lf 3187075))) (node (node (lf 10805797013) (lf 837764092583591980) (lf 10805797013) (lf 10805797013)) (node (lf 8389042221) (lf 8855464076158700388406) (lf 8389042221) (lf 8389042221)) (node (lf 8781695141208057757862) (lf 140752723509296) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227973) (lf 1044953874765250640) (lf 3227973) (lf 3227973))) (node (node (lf 125905692598437) (lf 94566322192428) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047094345) (lf 8486430127586663841868) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 1153009475066789902) (lf 1957999) (lf 1957999)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567060062252) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 1144008871808827436) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980235) (lf 1144026463994839116) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510992432) (lf 1153006176934510612) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7453250302387237781643) (lf 100064618528822) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 131949449314350) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858316945) (lf 9371981937213971415130) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800663) (lf 8191183119025716002848) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777027746147745798) (lf 131950321729622) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015777091751) (lf 1144013269855338548) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451415) (lf 1022424877887946778) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211535) (lf 1153049059767681072) (lf 3211535) (lf 3211535))) (node (node (lf 12819112087) (lf 9371756731943835041836) (lf 12819112087) (lf 12819112087)) (node (lf 4228325425) (lf 927843783457488954) (lf 4228325425) (lf 4228325425)) (node (lf 1080992019110232232) (lf 1044959921273897028) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3424599))) (node (node (node (lf 565253) (lf 98964972404782) (lf 565253) (lf 565253)) (node (lf 12416524453) (lf 100063611633710) (lf 12416524453) (lf 12416524453)) (node (lf 114912724033677) (lf 1026933973060452430) (lf 114912724033677) (lf 114912724033677)) (node (lf 8892402629997261095088) (lf 6789149499130388987926) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9961593089371192508422) (lf 102263641784378) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 97318323159184) (lf 7527109350565335220276) (lf 97318323159184) (lf 97318323159184)) (node (lf 6107586627) (lf 1080990362728530022) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 6789194542823244169252) (lf 1007675) (lf 1007675))) (node (node (lf 10805780629) (lf 1080989263820882020) (lf 10805780629) (lf 10805780629)) (node (lf 8120639541) (lf 8486421108292781178934) (lf 8120639541) (lf 8120639541)) (node (lf 811075) (lf 140754333990944) (lf 811075) (lf 811075)) (node (lf 3195173) (lf 1153049060304551992) (lf 3195173) (lf 3195173))) (node (node (lf 999903581619568790) (lf 837764094462738476) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1613893) (lf 981886979388653626) (lf 1613893) (lf 1613893)) (node (lf 1941707) (lf 15235514584) (lf 1941707) (lf 1941707)) (lf 3424613))) (node (node (node (lf 79791760605869320014184452) (lf 131950455947310) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1026932871938015278) (lf 12550758539) (lf 12550758539)) (node (lf 52232238784527) (lf 119855089664084) (lf 52232238784527) (lf 52232238784527)) (node (lf 2056437) (lf 1153035863883120662) (lf 2056437) (lf 2056437))) (node (node (lf 9731956877) (lf 927853682484691020) (lf 9731956877) (lf 9731956877)) (node (lf 12550856883) (lf 918833288083767348) (lf 12550856883) (lf 12550856883)) (node (lf 1777864) (lf 1022424876948422668) (lf 1777864) (lf 1777864)) (node (lf 140203773386943) (lf 1153022670817132582) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1794203) (lf 131950321827952) (lf 1794203) (lf 1794203)) (node (lf 1126004372998078618) (lf 981884780365398070) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8707908163813707907236) (lf 1022425978204897318) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408183) (lf 120960776175684) (lf 3408183) (lf 3408183))) (node (node (lf 8338730055520019054755) (lf 8486430109994477797420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 9371972912422530613306) (lf 127007486173379) (lf 127007486173379)) (node (lf 8389501029) (lf 972867688861040652) (lf 8389501029) (lf 8389501029)) (lf 3408241))) (node (node (node (lf 1138699) (lf 981883683739484212) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 131948912230446) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609439662223) (lf 1144034160575987798) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121131109) (lf 140751985131546) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013707411) (lf 113258019799047) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 98964100268084) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510733439179) (lf 1022407285298987028) (lf 121510733439179) (lf 121510733439179)) (node (lf 3482023) (lf 990893084902883376) (lf 3482023) (lf 3482023))) (node (node (lf 14832328853) (lf 981879282806931500) (lf 14832328853) (lf 14832328853)) (node (lf 8523341883) (lf 1035927977907241014) (lf 8523341883) (lf 8523341883)) (node (lf 62129454243941) (lf 1022431476971077688) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490125) (lf 1153043564356943952) (lf 3490125) (lf 3490125))) (node (node (lf 8412526037914533249156) (lf 981879284820557868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 981896874993287244) (lf 15638012103) (lf 15638012103)) (node (lf 7584210991) (lf 1153018271159943182) (lf 7584210991) (lf 7584210991)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 837764097616855084) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 981883680853491758) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 113258019848270) (lf 14698504387) (lf 14698504387)) (node (lf 141303419363537) (lf 990893083023835156) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 81000834017446539126980612) (lf 1080963975053443126) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 139646433460270) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 119855089909850) (lf 132505178579089) (lf 132505178579089)) (node (lf 7986667575) (lf 972885282389524512) (lf 7986667575) (lf 7986667575))) (node (node (lf 819738705199775878) (lf 8926494806) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802102669479) (lf 837769592020877366) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070927) (lf 1022408385615937568) (lf 14967070927) (lf 14967070927)) (node (lf 3195157) (lf 990896383974686776) (lf 3195157) (lf 3195157))) (node (node (lf 14966841505) (lf 819749695819005996) (lf 14966841505) (lf 14966841505)) (node (lf 466977) (lf 8486430117691059191866) (lf 466977) (lf 466977)) (node (lf 893003) (lf 124809066889286) (lf 893003) (lf 893003)) (lf 3391835))) (node (node (node (lf 1613957) (lf 102263507337262) (lf 1613957) (lf 1613957)) (node (lf 15637881001) (lf 927843783054671918) (lf 15637881001) (lf 15637881001)) (node (lf 130305886822541) (lf 1080977168320561230) (lf 130305886822541) (lf 130305886822541)) (node (lf 974965) (lf 7674674279463350894614) (lf 974965) (lf 974965))) (node (node (lf 927820697673220230) (lf 1026922978682372154) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 131953274978448) (lf 8043618184630142189620) (lf 131953274978448) (lf 131953274978448)) (node (lf 119860928987282) (lf 1144040757646032998) (lf 119860928987282) (lf 119860928987282)) (node (lf 1711436586065756268) (lf 7674701308757696561188) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14563942553) (lf 1144039658604183652) (lf 14563942553) (lf 14563942553)) (node (lf 101717107974297) (lf 927841584568451126) (lf 101717107974297) (lf 101717107974297)) (node (lf 1859779) (lf 1022424878559035428) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 972891881472655422) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 8855274919476792344620) (lf 1318945) (lf 1318945)) (node (lf 112713432342723) (lf 102262635151418) (lf 112713432342723) (lf 112713432342723)) (node (lf 1958091) (lf 17181638755) (lf 1958091) (lf 1958091)) (lf 3408231))) (node (node (node (lf 1646727) (lf 9060712494) (lf 1646727) (lf 1646727)) (node (lf 3288703013) (lf 113255469662254) (lf 3288703013) (lf 3288703013)) (node (lf 100949364644900102929465358) (lf 1144039658134208596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023651) (lf 140751985098774) (lf 2023651) (lf 2023651))) (node (node (lf 14026940557) (lf 112159112495180) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 927840485056823348) (lf 1482805) (lf 1482805)) (node (lf 14564262040) (lf 124809334849548) (lf 14564262040) (lf 14564262040)) (node (lf 9445881521099197104318) (lf 972891879862042662) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14698111115) (lf 8926494840) (lf 14698111115) (lf 14698111115)) (node (lf 483381) (lf 100063611895862) (lf 483381) (lf 483381)) (node (lf 57731273252903) (lf 1044959919260631078) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178809) (lf 120960776192070) (lf 3178809) (lf 3178809))) (node (node (lf 88255274378863047984037892) (lf 1080958476085788716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177416278150) (lf 9371981919621785370682) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8389500973) (lf 990896381021896716) (lf 8389500973) (lf 8389500973)) (lf 3359091))) (node (node (node (lf 2885804043) (lf 1080962875541815348) (lf 2885804043) (lf 2885804043)) (node (lf 1062946280693858444) (lf 1026940568519524398) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781587041621250719886) (lf 126452159529046) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389566549) (lf 990883188224344096) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161207443) (lf 9060401236) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 981883683135504436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224362949183415074970) (lf 124809066479636) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 990896383437815856) (lf 3178761) (lf 3178761))) (node (node (lf 14832377997) (lf 1144008871808188460) (lf 14832377997) (lf 14832377997)) (node (lf 34638576148527) (lf 1144014369366933558) (lf 34638576148527) (lf 34638576148527)) (node (lf 62129454227529) (lf 1044959920468590648) (lf 62129454227529) (lf 62129454227529)) (node (lf 3457359) (lf 17181671640) (lf 3457359) (lf 3457359))) (node (node (lf 88858040197222780681601030) (lf 8855464070661142249516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564335817) (lf 112158508236876) (lf 14564335817) (lf 14564335817)) (node (lf 8523735119) (lf 990896381156114446) (lf 8523735119) (lf 8523735119)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 981879285827190828) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 98964368425006) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386380) (lf 1035941170838683726) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507057856689) (lf 120960775782420) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 13758472331) (lf 100063880069125) (lf 13758472331) (lf 13758472331)) (node (lf 3288719377) (lf 819754093865517108) (lf 3288719377) (lf 3288719377)) (node (lf 1080978823360118928) (lf 1035953266943115364) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 139654554501302) (lf 1153035864554209312) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 3825410071) (lf 1026940570734198874) (lf 3825410071) (lf 3825410071)) (node (lf 9076653869361651925142) (lf 8855274924974350483510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376005665) (lf 1022424878290599968) (lf 6376005665) (lf 6376005665)) (node (lf 3211543) (lf 972891881070002232) (lf 3211543) (lf 3211543))) (node (node (lf 12819062927) (lf 8486322023603420708908) (lf 12819062927) (lf 12819062927)) (node (lf 4765294659) (lf 102260353433658) (lf 4765294659) (lf 4765294659)) (node (lf 909387) (lf 118761215254608) (lf 909387) (lf 909387)) (lf 3539291))) (node (node (node (lf 319495) (lf 8926167086) (lf 319495) (lf 319495)) (node (lf 3154468899) (lf 1026922976333217838) (lf 3154468899) (lf 3154468899)) (node (lf 8707800064226900869260) (lf 1144027563506466894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 7674701301061115166742) (lf 974931) (lf 974931))) (node (node (lf 3288473615) (lf 102263507845178) (lf 3288473615) (lf 3288473615)) (node (lf 3959857203) (lf 837768495059386420) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 139646433460344) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902398014) (lf 999917875538673700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 50031738707987) (lf 126452159528965) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717040758936) (lf 927841587118587958) (lf 101717040758936) (lf 101717040758936)) (node (lf 57731139018789) (lf 124809066610724) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309863) (lf 999917877283504190) (lf 3309863) (lf 3309863))) (node (node (lf 1319057) (lf 918828887621337132) (lf 1319057) (lf 1319057)) (node (lf 8412634141899923931268) (lf 8486484160886587736122) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056395) (lf 140754334498910) (lf 2056395) (lf 2056395)) (lf 3359083))) (node (node (node (lf 1646725) (lf 819754097288069172) (lf 1646725) (lf 1646725)) (node (lf 97318390292645) (lf 113258019799086) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858300559) (lf 131949449314388) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056403) (lf 1153009475872096282) (lf 2056403) (lf 2056403))) (node (node (lf 7674638256168252850316) (lf 113258758062158) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638464533) (lf 927840487606960180) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765696389844703002698) (lf 1022421578547707918) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105598) (lf 140751985229862) (lf 2105598) (lf 2105598))) (node (node (lf 12550627467) (lf 139646903238780) (lf 12550627467) (lf 12550627467)) (node (lf 8389091373) (lf 981884782378696758) (lf 8389091373) (lf 8389091373)) (node (lf 135805324288199) (lf 1022424879364341808) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 1153043563685855302) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499043) (lf 981879282807259180) (lf 99517413499043) (lf 99517413499043)) (node (lf 5436416071) (lf 102262903865402) (lf 5436416071) (lf 5436416071)) (node (lf 16175177901) (lf 140751985016844) (lf 16175177901) (lf 16175177901)) (lf 3252619))) (node (node (node (lf 10403029131) (lf 98964972994612) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 1144034160575987758) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 1144046255204073558) (lf 1712209) (lf 1712209)) (node (lf 16443547829) (lf 7674638256163890004000) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 131950321729620) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 8855473082258443518004) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 1022407285433204758) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 990906279042613296) (lf 3293449) (lf 3293449))) (node (node (lf 120957017735316) (lf 7600869300864496861228) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819325111) (lf 918836584336949306) (lf 12819325111) (lf 12819325111)) (node (lf 132506789404873) (lf 118760007295038) (lf 132506789404873) (lf 132506789404873)) (node (lf 3342673) (lf 140752388325470) (lf 3342673) (lf 3342673))) (node (node (lf 100616656707747) (lf 8855473077860397006892) (lf 100616656707747) (lf 100616656707747)) (node (lf 5302231115) (lf 1026932873548824652) (lf 5302231115) (lf 5302231115)) (node (lf 17114734831) (lf 120960775733262) (lf 17114734831) (lf 17114734831)) (lf 3359103))))) (node (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 1035920284480454790) (lf 9372026947921477763116) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 1080976069077368908) (lf 13893214411) (lf 13893214411)) (node (lf 1974385) (lf 1153043559927758862) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 837769595309211702) (lf 13624270987) (lf 13624270987)) (node (lf 61027123585063) (lf 1080990361923141678) (lf 61027123585063) (lf 61027123585063)) (node (lf 101553901283135817486237712) (lf 8855464095949909688410) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147479) (lf 7010591498306157215776) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 125353386082390) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 9372026952319524274228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8523604055) (lf 124809066496022) (lf 8523604055) (lf 8523604055)) (node (lf 3293453) (lf 999920075367235632) (lf 3293453) (lf 3293453))) (node (node (lf 12819112091) (lf 8855247897879028072492) (lf 12819112091) (lf 12819112091)) (node (lf 516153) (lf 918836586618650682) (lf 516153) (lf 516153)) (node (lf 1080992019110461608) (lf 118760410144836) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3490133))) (node (node (node (lf 106501) (lf 94566926450732) (lf 106501) (lf 106501)) (node (lf 12416524455) (lf 1026920777309929518) (lf 12416524455) (lf 12416524455)) (node (lf 112713566560397) (lf 981897976786665550) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419117745) (lf 1153009475603660822) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7527046280383705464964) (lf 1144014369970962486) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 819754096281436212) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 125352648048740) (lf 6107603027) (lf 6107603027)) (node (lf 1024123) (lf 1153043561135718432) (lf 1024123) (lf 1024123))) (node (node (lf 10805780631) (lf 119855828140122) (lf 10805780631) (lf 10805780631)) (node (lf 3825655861) (lf 918834385313693750) (lf 3825655861) (lf 3825655861)) (node (lf 1859683) (lf 1022439171941974048) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 999920075904106552) (lf 3244315) (lf 3244315))) (node (node (lf 14966841487) (lf 7527109346167288709164) (lf 14966841487) (lf 14966841487)) (node (lf 14161600707) (lf 102262635135034) (lf 14161600707) (lf 14161600707)) (node (lf 109412288176133264657432618) (lf 1044959922079203408) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490145))) (node (node (node (lf 1630343) (lf 125353386082350) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 1144016568389681198) (lf 12550774955) (lf 12550774955)) (node (lf 44535523139599) (lf 139646433149012) (lf 44535523139599) (lf 44535523139599)) (node (lf 679987) (lf 1153029266813255702) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 102262903357447) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 8043699249423435006004) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248672278) (lf 1022407284762116108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304358887647) (lf 7674674288259443916838) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269907) (lf 1144040758250029158) (lf 1269907) (lf 1269907)) (node (lf 94905178124557991190806554) (lf 100063611879478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 128108474179749) (lf 828753599156125734) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522863) (lf 1153049060707205182) (lf 3522863) (lf 3522863))) (node (node (lf 11476983971) (lf 918828890305691692) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 8855464078357723643962) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389533805) (lf 972859992279531532) (lf 8389533805) (lf 8389533805)) (lf 3539307))) (node (node (node (lf 1646745) (lf 927840488345157684) (lf 1646745) (lf 1646745)) (node (lf 130304007577741) (lf 119852807929902) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967695) (lf 139646433460308) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056518695862450) (lf 1153035864151556122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 113258758340686) (lf 1812127763) (lf 1812127763)) (node (lf 101716973625493) (lf 98964100251700) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350227) (lf 124809334865934) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195139) (lf 7010591507102250238000) (lf 3195139) (lf 3195139))) (node (node (lf 10805797005) (lf 927836086473179180) (lf 10805797005) (lf 10805797005)) (node (lf 1564735) (lf 1026920778920919094) (lf 1564735) (lf 1564735)) (node (lf 9076843046387410583718) (lf 1022421581366280248) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260743) (lf 140751985573968) (lf 3260743) (lf 3260743))) (node (node (lf 125906229502117) (lf 1144008871808516140) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 927853681478058060) (lf 13490512069) (lf 13490512069)) (node (lf 7584211047) (lf 7674584203072756809742) (lf 7584211047) (lf 7584211047)) (lf 3473785)))) (node (node (node (node (lf 1138821) (lf 810742499852582956) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 819754091852234798) (lf 1384489) (lf 1384489)) (node (lf 13893198019) (lf 1144026463994871884) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488510795824) (lf 1153009475469443092) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1155085) (lf 981884783385329718) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 131949717749806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132505178595529) (lf 1080983765390327898) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523800631) (lf 1153022670414479392) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044238822162438) (lf 131950455947350) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015777091735) (lf 7527109351664846848054) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451407) (lf 1022425977399590938) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 7305766438277950718008) (lf 3244303) (lf 3244303))) (node (node (lf 14966595735) (lf 6863008545114027376684) (lf 14966595735) (lf 14966595735)) (node (lf 4228325409) (lf 927843783591706682) (lf 4228325409) (lf 4228325409)) (node (lf 1080992018976014504) (lf 140752723673156) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3473751))) (node (node (node (lf 1155205) (lf 98965106622510) (lf 1155205) (lf 1155205)) (node (lf 15637749925) (lf 100063880069166) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 1035941172046774350) (lf 121510062301325) (lf 121510062301325)) (node (lf 9445818464107209818288) (lf 7674593214670058078230) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 9961593105863866925062) (lf 981886982274367546) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131953275011240) (lf 7600896326860307644468) (lf 131953275011240) (lf 131953275011240)) (node (lf 6107586579) (lf 9372026979807314968678) (lf 6107586579) (lf 6107586579)) (node (lf 2089211) (lf 7674638258362913259556) (lf 2089211) (lf 2089211))) (node (node (lf 12416393365) (lf 1080989263955099748) (lf 12416393365) (lf 12416393365)) (node (lf 8120639513) (lf 918834387595395126) (lf 8120639513) (lf 8120639513)) (node (lf 811043) (lf 1022408385884373028) (lf 811043) (lf 811043)) (node (lf 3227941) (lf 1153029269497610302) (lf 3227941) (lf 3227941))) (node (node (lf 999903581619568782) (lf 8043618180232095678508) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 55531042054213) (lf 1026922976333447226) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941675) (lf 122060287008862) (lf 1941675) (lf 1941675)) (lf 3457381))) (node (node (node (lf 1187975) (lf 8926461998) (lf 1187975) (lf 1187975)) (node (lf 837764100167843978) (lf 112158508154926) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232104501263) (lf 1144034160575987796) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007267) (lf 120960775798806) (lf 2007267) (lf 2007267))) (node (node (lf 11879456911) (lf 112159112200268) (lf 11879456911) (lf 11879456911)) (node (lf 12282388643) (lf 918833288352202804) (lf 12282388643) (lf 12282388643)) (node (lf 14564262040) (lf 1022425976460066828) (lf 14564262040) (lf 14564262040)) (node (lf 9445881521099734106334) (lf 7674701309857208188966) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12550627475) (lf 131950456045680) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998013082) (lf 1026920777310191670) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9003056068993060733092) (lf 936839988602601510) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424567) (lf 999917877686157380) (lf 3424567) (lf 3424567))) (node (node (lf 1351717) (lf 927836089560449068) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 8855473085556978401338) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315693645) (lf 972874285930905612) (lf 7315693645) (lf 7315693645)) (lf 3441009))) (node (node (node (lf 1006739467) (lf 1026919680013271092) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 8053768238) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532684431) (lf 1035953265466703958) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131093) (lf 140752253567002) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161191059) (lf 113258758373454) (lf 14161191059) (lf 14161191059)) (node (lf 828761849185206420) (lf 98964368703540) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029675210) (lf 1022418280415428628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 8191183127821809025072) (lf 3514795) (lf 3514795))) (node (node (lf 14832328845) (lf 1026915279751725100) (lf 14832328845) (lf 14832328845)) (node (lf 4228309039) (lf 1035927978175676470) (lf 4228309039) (lf 4228309039)) (node (lf 66527500755045) (lf 118759604641848) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359055) (lf 1153049061915164752) (lf 3359055) (lf 3359055))) (node (node (lf 8412526040113556504708) (lf 981879285088993324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 112158508220492) (lf 14027399365) (lf 14027399365)) (node (lf 8523735143) (lf 7010591488410552565774) (lf 8523735143) (lf 8523735143)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 927836090298646572) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 1026919677798285358) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 1144027563506171982) (lf 14698504331) (lf 14698504331)) (node (lf 141303419363505) (lf 1153022669609173012) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9887797121270128132100) (lf 1080963975187660854) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288719405) (lf 6863008549512073887796) (lf 3288719405) (lf 3288719405)) (node (lf 1080978823360118984) (lf 1144034160576233562) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114783975) (lf 972886381901168672) (lf 17114783975) (lf 17114783975))) (node (node (lf 1253401) (lf 8322203655) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 8043618185729653817398) (lf 135802102669463) (lf 135802102669463)) (node (lf 17114587355) (lf 1022413883174158368) (lf 17114587355) (lf 17114587355)) (node (lf 3227925) (lf 1153025970560024632) (lf 3227925) (lf 3227925))) (node (node (lf 10403111055) (lf 819749695953223724) (lf 10403111055) (lf 10403111055)) (node (lf 401441) (lf 8855364999165921312826) (lf 401441) (lf 401441)) (node (lf 892971) (lf 1022439174492110918) (lf 892971) (lf 892971)) (lf 3440987))) (node (node (node (lf 1105927) (lf 102263641554990) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 102260219002926) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 1080977168588996686) (lf 130306960629901) (lf 130306960629901)) (node (lf 958547) (lf 972878684648570902) (lf 958547) (lf 958547))) (node (node (lf 1187857) (lf 1080966174076698682) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 8412553066105004310580) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1531287650685304900) (lf 131949717815408) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2089087) (lf 972891879727824932) (lf 2089087) (lf 2089087))) (node (node (lf 14564139161) (lf 1144039658738401380) (lf 14564139161) (lf 14564139161)) (node (lf 833265998702641304) (lf 8043708257722201391158) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1859747) (lf 936838889090973732) (lf 1859747) (lf 1859747)) (node (lf 3211559) (lf 990906279982137406) (lf 3211559) (lf 3211559))) (node (node (lf 270361) (lf 837764096744439852) (lf 270361) (lf 270361)) (node (lf 125907840311491) (lf 102262903586874) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958059) (lf 17181728984) (lf 1958059) (lf 1958059)) (lf 3424615))) (node (node (node (lf 1187973) (lf 139646903238702) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 981897974504865838) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644899552838074382) (lf 1080990361923141716) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023635) (lf 140752253534230) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 112159246712908) (lf 11879587985) (lf 11879587985)) (node (lf 31339638579221) (lf 8412643138097551884340) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564262040) (lf 1022439170599796748) (lf 14564262040) (lf 14564262040)) (node (lf 9408965512754617893054) (lf 1153035864956862502) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14698373275) (lf 9060712568) (lf 14698373275) (lf 14698373275)) (node (lf 483373) (lf 100063880331318) (lf 483373) (lf 483373)) (node (lf 108203214782563847118798918) (lf 140752723427366) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391803) (lf 999917877820375110) (lf 3391803) (lf 3391803))) (node (node (lf 88255274414891845003001860) (lf 94566053740588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035941177349128326) (lf 1080966173204283450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315497005) (lf 972891878117212172) (lf 7315497005) (lf 7315497005)) (lf 3391859))) (node (node (node (lf 2885902347) (lf 1080962875676033076) (lf 2885902347) (lf 2885902347)) (node (lf 26941189349415) (lf 1080983764853276718) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297806) (lf 1144040757645852758) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389566517) (lf 1153012774809681952) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013756563) (lf 119855827861588) (lf 12013756563) (lf 12013756563)) (node (lf 1098977826827436180) (lf 9371927873127721943092) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224371956382669815962) (lf 124809334915092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 1153025970023153712) (lf 3211529) (lf 3211529))) (node (node (lf 14832279693) (lf 6715425585324827770924) (lf 14832279693) (lf 14832279693)) (node (lf 69823216705591) (lf 1144014369366966326) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500738633) (lf 140752723574840) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178833) (lf 1044957173837004894) (lf 3178833) (lf 3178833))) (node (node (lf 88859811084653856798556166) (lf 1026915281094344748) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638077641) (lf 8412697194487219961932) (lf 15638077641) (lf 15638077641)) (node (lf 8523735087) (lf 1153025967741452302) (lf 8523735087) (lf 8523735087)) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 1026915282100977708) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 837769590141796398) (lf 7046832169) (lf 7046832169)) (node (lf 12249124496039062568972) (lf 113258019864654) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419347153) (lf 999917874464931860) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 112711552835723) (lf 100064484622390) (lf 112711552835723) (lf 112711552835723)) (node (lf 7583703087) (lf 819754093999734836) (lf 7583703087) (lf 7583703087)) (node (lf 1080978823360086160) (lf 9371981942711529554020) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1693419988264583272) (lf 120960775880736) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214797333) (lf 1026940570868416602) (lf 2214797333) (lf 2214797333)) (node (lf 9076626847213796245654) (lf 837769594302578742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 23623090256) (lf 1022425977802244128) (lf 23623090256) (lf 23623090256)) (node (lf 3227927) (lf 1153035866164822072) (lf 3227927) (lf 3227927))) (node (node (lf 14966841499) (lf 8855256905078282829868) (lf 14966841499) (lf 14966841499)) (node (lf 13356277955) (lf 981886979388637242) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 124809066971216) (lf 909355) (lf 909355)) (lf 3318163))) (node (node (node (lf 581639) (lf 8926183470) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 1035930175722176558) (lf 3959808043) (lf 3959808043)) (node (lf 8707854109071898132620) (lf 1144027563506499662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 972881983183503382) (lf 974899) (lf 974899))) (node (node (lf 5435957263) (lf 102262634921991) (lf 5435957263) (lf 5435957263)) (node (lf 3959873587) (lf 9371783757939645825076) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650685190164) (lf 1022395190134030348) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 14093884496544365527102) (lf 140751985213476) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738707979) (lf 126452763689062) (lf 50031738707979) (lf 50031738707979)) (node (lf 101716906541208) (lf 9371873831031705026614) (lf 101716906541208) (lf 101716906541208)) (node (lf 107598678076773038304280644) (lf 124809335046180) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3244331) (lf 140751985426494) (lf 3244331) (lf 3244331))) (node (node (lf 2617548835) (lf 918828887755554860) (lf 2617548835) (lf 2617548835)) (node (lf 1026930679425286276) (lf 8855419042361449857082) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1663147) (lf 140753059471464) (lf 1663147) (lf 1663147)) (lf 3391851))) (node (node (node (lf 1253521) (lf 837768495663366196) (lf 1253521) (lf 1253521)) (node (lf 97318390292621) (lf 5772050478) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609573945543) (lf 131949717749844) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056371) (lf 8191183115727181119514) (lf 2056371) (lf 2056371))) (node (node (lf 1204243) (lf 981897977524863054) (lf 1204243) (lf 1204243)) (node (lf 3557072917) (lf 98961818550324) (lf 3557072917) (lf 3557072917)) (node (lf 12765696389844703002650) (lf 1022424877082640398) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249059056) (lf 999920074696146982) (lf 17249059056) (lf 17249059056))) (node (node (lf 14698111115) (lf 139647037456508) (lf 14698111115) (lf 14698111115)) (node (lf 434221) (lf 981884782647132214) (lf 434221) (lf 434221)) (node (lf 131407143297191) (lf 1022431476434206768) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440961) (lf 1153049061244076102) (lf 3440961) (lf 3440961))) (node (node (lf 125905692565667) (lf 1026915279752052780) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028807) (lf 1144016568390189114) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 1153002877996924942) (lf 15906676941) (lf 15906676941)) (lf 3375481))) (node (node (node (lf 11476770955) (lf 98965107212340) (lf 11476770955) (lf 11476770955)) (node (lf 34637904994319) (lf 1035953265466703918) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465229) (lf 8322482262) (lf 5436465229) (lf 5436465229)) (node (lf 16443539636) (lf 972874287273082912) (lf 16443539636) (lf 16443539636))) (node (node (lf 10182836929063844724740) (lf 9060679764) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638441930775) (lf 1035926878664048692) (lf 34638441930775) (lf 34638441930775)) (node (lf 6376087639) (lf 1022408384944848918) (lf 6376087639) (lf 6376087639)) (node (lf 3178765) (lf 1153035865627951152) (lf 3178765) (lf 3178765))) (node (node (lf 120957017735308) (lf 810742496564248620) (lf 120957017735308) (lf 120957017735308)) (node (lf 140200551866551) (lf 8043699252721969889338) (lf 140200551866551) (lf 140200551866551)) (node (lf 132506789404841) (lf 124809066823742) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375445) (lf 140753059414120) (lf 3375445) (lf 3375445))) (node (node (lf 127004935774371) (lf 1035922480617537580) (lf 127004935774371) (lf 127004935774371)) (node (lf 6107537483) (lf 8855473095452583051340) (lf 6107537483) (lf 6107537483)) (node (lf 16175194319) (lf 999917874062278670) (lf 16175194319) (lf 16175194319)) (lf 3383707))))) (node (node (node (node (node (lf 286731) (lf 3539327) (lf 286731) (lf 286731)) (node (lf 8486322021408760414342) (lf 94566322470956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980291) (lf 9372026965513663807564) (lf 13758980291) (lf 13758980291)) (node (lf 62129454063665) (lf 1153049057485979662) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11476885643) (lf 927841587856785462) (lf 11476885643) (lf 11476885643)) (node (lf 61027123585039) (lf 126452159529006) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912858317001) (lf 1026940570130219098) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 972878685319659552) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832446984211) (lf 126452763508822) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015777091763) (lf 98964368982068) (lf 105015777091763) (lf 105015777091763)) (node (lf 8523604047) (lf 124809334931478) (lf 8523604047) (lf 8523604047)) (node (lf 3326221) (lf 140752253747248) (lf 3326221) (lf 3326221))) (node (node (lf 14966595739) (lf 810742498980167724) (lf 14966595739) (lf 14966595739)) (node (lf 516145) (lf 918836586887086138) (lf 516145) (lf 516145)) (node (lf 8855486620552901755048) (lf 124809335308356) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3359063))) (node (node (node (lf 172037) (lf 94566926483500) (lf 172037) (lf 172037)) (node (lf 15637749927) (lf 1035927976698888238) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849485) (lf 9371927887421373104206) (lf 121509793849485) (lf 121509793849485)) (node (lf 9445818464107210014928) (lf 972867689532129302) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1171471) (lf 927843786880041018) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 819754096549871668) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704933395) (lf 1144039658134372452) (lf 5704933395) (lf 5704933395)) (node (lf 1040507) (lf 1153049058693939232) (lf 1040507) (lf 1040507))) (node (node (lf 12416393367) (lf 1144034161180262490) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136309) (lf 8043699250522946633782) (lf 66524279136309) (lf 66524279136309)) (node (lf 827491) (lf 1044959918857977888) (lf 827491) (lf 827491)) (node (lf 3277083) (lf 140752253812792) (lf 3277083) (lf 3277083))) (node (node (lf 855771900466610318) (lf 7600896322462261133356) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14161633475) (lf 102262903570490) (lf 14161633475) (lf 14161633475)) (node (lf 1958125) (lf 140751447810128) (lf 1958125) (lf 1958125)) (lf 3514795))) (node (node (node (lf 204817) (lf 126452897726510) (lf 204817) (lf 204817)) (node (lf 11611234443) (lf 927853678659469358) (lf 11611234443) (lf 11611234443)) (node (lf 52232238784583) (lf 1026940568519524436) (lf 52232238784583) (lf 52232238784583)) (node (lf 111830139851395718072385586) (lf 1153030366324899862) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436088337) (lf 102263642095674) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 8412634130898297126964) (lf 12148170915) (lf 12148170915)) (node (lf 12618104419007622332438) (lf 1022413881831981068) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304358756543) (lf 990893084231794726) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1269899) (lf 131950321795184) (lf 1269899) (lf 1269899)) (node (lf 105015911276715) (lf 100063880314934) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003074085041039229124) (lf 1022421580158320678) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309873) (lf 972891881875308612) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 9371864818334892130348) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1026922977675739194) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584194637) (lf 1153003977374351372) (lf 7584194637) (lf 7584194637)) (lf 3285391))) (node (node (node (lf 1646761) (lf 98964972666932) (lf 1646761) (lf 1646761)) (node (lf 130303739076749) (lf 125351037157422) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609439695047) (lf 119854821228630) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 120960775831578) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 113258019799045) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 98964368687156) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610379350219) (lf 1022439170734014478) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260675) (lf 7674674293757002055728) (lf 3260675) (lf 3260675))) (node (node (lf 14832378011) (lf 94563637510188) (lf 14832378011) (lf 14832378011)) (node (lf 4228341815) (lf 9371972910223507357750) (lf 4228341815) (lf 4228341815)) (node (lf 9076870067985174806694) (lf 1022424879901212728) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391821) (lf 999920077514719312) (lf 3391821) (lf 3391821))) (node (node (lf 6641602578041397330052) (lf 8412697176895033917484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 927853681746493516) (lf 14027399367) (lf 14027399367)) (node (lf 8523751535) (lf 7674593210272011567118) (lf 8523751535) (lf 8523751535)) (lf 3506553)))) (node (node (node (node (lf 1335429) (lf 810742499986800684) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 837768490630152238) (lf 2751782949) (lf 2751782949)) (node (lf 14698537163) (lf 113255469711438) (lf 14698537163) (lf 14698537163)) (node (lf 141303419363561) (lf 1153012774004375572) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9887652990688889487364) (lf 1026920779524898870) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 91277957943850287122137102) (lf 1144046255204073518) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595473) (lf 1080983765658763354) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986798679) (lf 972881983854592032) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282175639) (lf 8926462038) (lf 12282175639) (lf 12282175639)) (node (lf 135802505339063) (lf 7600896327959819272246) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364418639) (lf 124809066528794) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260687) (lf 7674701319752812838968) (lf 3260687) (lf 3260687))) (node (node (lf 12819112079) (lf 7527091331768779194412) (lf 12819112079) (lf 12819112079)) (node (lf 4228259873) (lf 8043708259921224646714) (lf 4228259873) (lf 4228259873)) (node (lf 909421) (lf 1022431477910601798) (lf 909421) (lf 909421)) (lf 3490135))) (node (node (node (lf 1220741) (lf 100064484048942) (lf 1220741) (lf 1220741)) (node (lf 12416589993) (lf 1144014369366392878) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 1035941172315209806) (lf 130306155323533) (lf 130306155323533)) (node (lf 9445818464106941382832) (lf 1153012774138593302) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13892722831) (lf 981886982408585274) (lf 13892722831) (lf 13892722831)) (node (lf 1080961228892078224) (lf 837768492375031860) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14698569923) (lf 126452159676518) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 972874287541518372) (lf 2056411) (lf 2056411))) (node (node (lf 14563877013) (lf 125353252061284) (lf 14563877013) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 918834387863830582) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1876195) (lf 1022413883442593828) (lf 1876195) (lf 1876195)) (node (lf 3260709) (lf 990900782423916606) (lf 3260709) (lf 3260709))) (node (node (lf 999903581619536014) (lf 8412553061706957799468) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 55531042086981) (lf 1035930175722405946) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958115) (lf 124809469689950) (lf 1958115) (lf 1958115)) (lf 3506533))) (node (node (node (lf 1253511) (lf 9060679726) (lf 1253511) (lf 1253511)) (node (lf 1417261) (lf 1144026463994478638) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 125352379449428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007251) (lf 999917874599149590) (lf 2007251) (lf 2007251))) (node (node (lf 14026940559) (lf 112159112216652) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 9371864822732938641460) (lf 12550824099) (lf 12550824099)) (node (lf 1777816) (lf 1022431474018287628) (lf 1777816) (lf 1777816)) (node (lf 9445881521099734106302) (lf 1153025969352065062) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14698111123) (lf 1144046255673950320) (lf 14698111123) (lf 14698111123)) (node (lf 1126002723126591642) (lf 1035927976699150390) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074083391570215076) (lf 1022431475763118118) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473719) (lf 140751985475652) (lf 3473719) (lf 3473719))) (node (node (lf 55528894341157) (lf 981879282807242796) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 1035930176930496570) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 8191183108030599725068) (lf 7315693613) (lf 7315693613)) (lf 3457393))) (node (node (node (lf 1812045835) (lf 1026919680147488820) (lf 1812045835) (lf 1812045835)) (node (lf 1062946280693907596) (lf 8322203694) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297862) (lf 125352647884886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121131061) (lf 1153043560733065242) (lf 8121131061) (lf 8121131061))) (node (node (lf 10403111059) (lf 1144027564110495822) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319140) (lf 1144013269855027252) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029675162) (lf 1022424877485293588) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 1153022671488221232) (lf 3547567) (lf 3547567))) (node (node (lf 10805747853) (lf 94566053429292) (lf 10805747853) (lf 10805747853)) (node (lf 8523341879) (lf 1080963974449463350) (lf 8523341879) (lf 8523341879)) (node (lf 66528037642343) (lf 124809066774584) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408207) (lf 122060556402782) (lf 3408207) (lf 3408207))) (node (node (lf 1368103) (lf 9371927868729675431980) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 1144026463994544204) (lf 14564270277) (lf 14564270277)) (node (lf 7449927759) (lf 990893082621181966) (lf 7449927759) (lf 7449927759)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 94566926155820) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 1080962874132037678) (lf 3825541157) (lf 3825541157)) (node (lf 1679437) (lf 981897974504931406) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 990896381558767636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9887797121270329483268) (lf 100064484589622) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 62125695688749) (lf 7527091336166825705524) (lf 62125695688749) (lf 62125695688749)) (node (lf 941365585509941392) (lf 1144034160576266330) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783927) (lf 1153030366995988512) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910037) (lf 9060712534) (lf 1677910037) (lf 1677910037)) (node (lf 7010591510958326464662) (lf 8412553067204515938358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587343) (lf 1022418281220735008) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 972886383511781432) (lf 3277077) (lf 3277077))) (node (node (lf 12819062935) (lf 8043600165833586163756) (lf 12819062935) (lf 12819062935)) (node (lf 3825606689) (lf 927843785873408058) (lf 3825606689) (lf 3825606689)) (node (lf 909411) (lf 1044959921408114758) (lf 909411) (lf 909411)) (lf 3473755))) (node (node (node (lf 122887) (lf 112159246352430) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 102260353220654) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 9372026966613175435342) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 990893083158052886) (lf 958515) (lf 958515))) (node (node (lf 1140973581) (lf 1080966174210916410) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 8855274923874838855732) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 1144046255204139120) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093884496544902529118) (lf 1153035864822644772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7969822190145161576596) (lf 1080990363466727526) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101717040857256) (lf 8412643139197063512118) (lf 101717040857256) (lf 101717040857256)) (node (lf 1876069) (lf 1022431475628900388) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 1153035866567475262) (lf 3227943) (lf 3227943))) (node (node (lf 270353) (lf 837764097012875308) (lf 270353) (lf 270353)) (node (lf 125907840344261) (lf 1144016568389910586) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859787) (lf 17181925592) (lf 1859787) (lf 1859787)) (lf 3457383))) (node (node (node (lf 1253509) (lf 139647037456430) (lf 1253509) (lf 1253509)) (node (lf 3288702989) (lf 1035941170838618158) (lf 3288702989) (lf 3288702989)) (node (lf 114912858300615) (lf 126452159529044) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023603) (lf 1153043560464629782) (lf 2023603) (lf 2023603))) (node (node (lf 14027071633) (lf 1144026464598868044) (lf 14027071633) (lf 14027071633)) (node (lf 3825639461) (lf 8855364995867386429492) (lf 3825639461) (lf 3825639461)) (node (lf 1794139) (lf 1022401787338113038) (lf 1794139) (lf 1794139)) (node (lf 17249059056) (lf 120960775929894) (lf 17249059056) (lf 17249059056))) (node (node (lf 12550627475) (lf 139646903238776) (lf 12550627475) (lf 12550627475)) (node (lf 1024059) (lf 8412697182392592056374) (lf 1024059) (lf 1024059)) (node (lf 108203214782563847118798886) (lf 1022418282294476848) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506491) (lf 140751985492038) (lf 3506491) (lf 3506491))) (node (node (lf 95119098552483) (lf 94566322176044) (lf 95119098552483) (lf 95119098552483)) (node (lf 1646665) (lf 1080966173472718906) (lf 1646665) (lf 1646665)) (node (lf 16175177957) (lf 1153035863212032012) (lf 16175177957) (lf 16175177957)) (lf 3424627))) (node (node (node (lf 5033385995) (lf 98964972961844) (lf 5033385995) (lf 5033385995)) (node (lf 26941189349391) (lf 119854821228590) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125265038) (lf 131949449314390) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852564565) (lf 6789194540624220913696) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161240211) (lf 125353251864660) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476296204436) (lf 1026919679409291316) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853197) (lf 1044959918052671508) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 1153030368069730352) (lf 3227913) (lf 3227913))) (node (node (lf 87971266199692) (lf 6862999537914772619308) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823216705583) (lf 7600977394952135344186) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500738601) (lf 1022424880303865918) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244369) (lf 140752388292702) (lf 3244369) (lf 3244369))) (node (node (lf 88859811120682653817520134) (lf 1026915281362780204) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638143177) (lf 981896877275037772) (lf 15638143177) (lf 15638143177)) (node (lf 7449731119) (lf 1153030365788028942) (lf 7449731119) (lf 7449731119)) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 1035922481355735084) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 100061195714606) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301387) (lf 1144027563506188366) (lf 121510062301387) (lf 121510062301387)) (node (lf 141303419314385) (lf 1153006177068728342) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 11611021453) (lf 100063880069127) (lf 11611021453) (lf 11611021453)) (node (lf 3288702993) (lf 8043600170231632674868) (lf 3288702993) (lf 3288702993)) (node (lf 1080978823225868432) (lf 1080989262948466788) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13872496543863466164280) (lf 999917875270238240) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3825410069) (lf 1035947770123173978) (lf 3825410069) (lf 3825410069)) (node (lf 9076653869361651826838) (lf 837769594571014198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 23623090208) (lf 1022431475360464928) (lf 23623090208) (lf 23623090208)) (node (lf 3277079) (lf 120960776077368) (lf 3277079) (lf 3277079))) (node (node (lf 12819030159) (lf 819749698234925100) (lf 12819030159) (lf 12819030159)) (node (lf 13624713411) (lf 1026922976333430842) (lf 13624713411) (lf 13624713411)) (node (lf 811083) (lf 124809335406672) (lf 811083) (lf 811083)) (lf 3375457))) (node (node (node (lf 1171591) (lf 9060401198) (lf 1171591) (lf 1171591)) (node (lf 3154468875) (lf 1080966172666970158) (lf 3154468875) (lf 3154468875)) (node (lf 8707854107422429315212) (lf 119852807929940) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007667) (lf 990896381692985366) (lf 1007667) (lf 1007667))) (node (node (lf 2214731789) (lf 102263642062906) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 7600977391653600460852) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 1022398488668962828) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457101795695841518534718) (lf 7010555472807673069606) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1270046982567772170) (lf 126452159528967) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1531963) (lf 981884780365381686) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 1044959919126413348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408175) (lf 999920076306759742) (lf 3408175) (lf 3408175))) (node (node (lf 2886000675) (lf 8043699245025388494892) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 981886981401952314) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9224444023323630321834) (lf 972855594232954892) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3441003))) (node (node (node (lf 1384593) (lf 837768495797583924) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 125351037141038) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 1144046255204073556) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859795) (lf 1153022670011826202) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 1026933973798649934) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 981883680853753908) (lf 101716973740197) (lf 101716973740197)) (node (lf 12765696389844702937114) (lf 1022425976594284558) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249059056) (lf 140752253665318) (lf 17249059056) (lf 17249059056))) (node (node (lf 14698373275) (lf 810742494416715820) (lf 14698373275) (lf 14698373275)) (node (lf 1024053) (lf 9371927874227233570870) (lf 1024053) (lf 1024053)) (node (lf 9076870068535266394310) (lf 124809066709040) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522881) (lf 120960776274000) (lf 3522881) (lf 3522881))) (node (node (lf 125906229436579) (lf 1080958476085805100) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 1144016568390221882) (lf 5436416069) (lf 5436416069)) (node (lf 15906676909) (lf 1153003977508569102) (lf 15906676909) (lf 15906676909)) (lf 3408249))) (node (node (node (lf 13624254603) (lf 1144013270325116980) (lf 13624254603) (lf 13624254603)) (node (lf 34637770743847) (lf 1080989262411497518) (lf 34637770743847) (lf 34637770743847)) (node (lf 62127843434573) (lf 139646433427542) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023543) (lf 990888685782564896) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 9060712532) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 9371981916323250487348) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376087631) (lf 1022424877619511318) (lf 6376087631) (lf 6376087631)) (node (lf 3195149) (lf 120960776011824) (lf 3195149) (lf 3195149))) (node (node (lf 120956615032972) (lf 810742496698466348) (lf 120956615032972) (lf 120956615032972)) (node (lf 17114325179) (lf 8412634134196832010298) (lf 17114325179) (lf 17114325179)) (node (lf 132506789388489) (lf 1022425980218163268) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391829) (lf 1153049062854688862) (lf 3391829) (lf 3391829))) (node (node (lf 127005875314855) (lf 9371981911925203976236) (lf 127005875314855) (lf 127005875314855)) (node (lf 6107553867) (lf 1035940072803582028) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 140751985033230) (lf 17114718439) (lf 17114718439)) (lf 3408255))))) (node (node (node (node (node (lf 286739) (lf 94566925844524) (lf 286739) (lf 286739)) (node (lf 1035927981128999046) (lf 1144008871808794668) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14698520779) (lf 112158508515404) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992464) (lf 1153003977911222292) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13624369291) (lf 100064618512438) (lf 13624369291) (lf 13624369291)) (node (lf 91276186993368266130636814) (lf 1144040757645852718) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 132505178595533) (lf 1035947769384976474) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800679) (lf 990893083829141536) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632912558071889926) (lf 126452897726550) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107957911) (lf 1144013269855305780) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909938767) (lf 1044959918186889238) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162383) (lf 1153043562209460272) (lf 3162383) (lf 3162383))) (node (node (lf 10805764239) (lf 810742499248603180) (lf 10805764239) (lf 10805764239)) (node (lf 516129) (lf 9371864826031473524794) (lf 516129) (lf 516129)) (node (lf 1049465172316979368) (lf 1022439174357893188) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3408215))) (node (node (node (lf 303109) (lf 94567060701228) (lf 303109) (lf 303109)) (node (lf 11879653541) (lf 1080963973643681838) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301381) (lf 8855464089352839921742) (lf 121510062301381) (lf 121510062301381)) (node (lf 9445818464107210014896) (lf 1153011674626949142) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 9961448974183116652550) (lf 102263507550266) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030833297) (lf 9371765743541136310324) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 1144039658134405220) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 7674593222366639472676) (lf 1007707) (lf 1007707))) (node (node (lf 14563877015) (lf 1035953267681312868) (lf 14563877015) (lf 14563877015)) (node (lf 8120639543) (lf 8412634131997808754742) (lf 8120639543) (lf 8120639543)) (node (lf 843875) (lf 140752723378208) (lf 843875) (lf 843875)) (node (lf 3178789) (lf 1153043562746331192) (lf 3178789) (lf 3178789))) (node (node (lf 999887088542466190) (lf 837764094328520748) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8338874188302428700867) (lf 1144016568389894202) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941731) (lf 140754334384208) (lf 1941731) (lf 1941731)) (lf 3391845))) (node (node (node (lf 598033) (lf 131950321729582) (lf 598033) (lf 598033)) (node (lf 12550758563) (lf 981896874993221678) (lf 12550758563) (lf 12550758563)) (node (lf 44535523106831) (lf 119854821228628) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023669) (lf 972891878788300822) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 1144016568994218042) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 8855355988668131672116) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038389123694614) (lf 1022418279878557708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204310257855) (lf 8191183122324250886182) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1532059) (lf 131950456012912) (lf 1532059) (lf 1532059)) (node (lf 1126004372998078634) (lf 1144014369366638646) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9003074085041039229092) (lf 1022424878693253158) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359031) (lf 1153035866970128452) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 8412643133699505373228) (lf 12013887651) (lf 12013887651)) (node (lf 127007486189767) (lf 1026922977944174650) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584194605) (lf 1153009474932572172) (lf 7584194605) (lf 7584194605)) (lf 3375473))) (node (node (node (lf 7379454317793767374980) (lf 98964972683316) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 792728653582860428) (lf 126450683002926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 113813078204559) (lf 119855089664086) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 999917874867585050) (lf 8389599349) (lf 8389599349))) (node (node (lf 10403094675) (lf 113258624155726) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025301) (lf 1144013269855010868) (lf 134702591025301) (lf 134702591025301)) (node (lf 122610379350171) (lf 1022405086275698708) (lf 122610379350171) (lf 122610379350171)) (node (lf 3416479) (lf 972878686393401392) (lf 3416479) (lf 3416479))) (node (node (lf 10403094669) (lf 94563771727916) (lf 10403094669) (lf 10403094669)) (node (lf 4228341807) (lf 8855473083357955145782) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 936849884207251512) (lf 1908841) (lf 1908841)) (node (lf 3457357) (lf 140752254009424) (lf 3457357) (lf 3457357))) (node (node (lf 8412490009117514285188) (lf 8855419034664868462636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 112155958083660) (lf 14564270279) (lf 14564270279)) (node (lf 7584211023) (lf 1153012773601722382) (lf 7584211023) (lf 7584211023)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 819749699107340332) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 927840484519739438) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 113257751412814) (lf 13893197963) (lf 13893197963)) (node (lf 132507192074417) (lf 7674638249566820237332) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 9887797105876965343236) (lf 1035927978913873974) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 91277957943849737030778894) (lf 8322482222) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 132505178579145) (lf 9372026973210245202010) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986798647) (lf 990896382364074016) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 9060679766) (lf 12282159251) (lf 12282159251)) (node (lf 101717107859607) (lf 837769591886659638) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202699612367) (lf 1022407286104293408) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178773) (lf 972881985465204792) (lf 3178773) (lf 3178773))) (node (node (lf 14966595727) (lf 7600878308063751618604) (lf 14966595727) (lf 14966595727)) (node (lf 466993) (lf 8412643141396086767674) (lf 466993) (lf 466993)) (node (lf 893027) (lf 118760544165958) (lf 893027) (lf 893027)) (lf 3359067))) (node (node (node (lf 1351813) (lf 100064618266670) (lf 1351813) (lf 1351813)) (node (lf 15637815465) (lf 918836583665713198) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 9371981930616901648462) (lf 121509793800333) (lf 121509793800333)) (node (lf 9445818463007429755056) (lf 7010555464011580047382) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 13892706443) (lf 1026922978548154426) (lf 13892706443) (lf 13892706443)) (node (lf 131953275011216) (lf 837768492509249588) (lf 131953275011216) (lf 131953275011216)) (node (lf 14698569875) (lf 1144040757646000230) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 8191183121224739258404) (lf 2056379) (lf 2056379))) (node (node (lf 12416458905) (lf 125353386279012) (lf 12416458905) (lf 12416458905)) (node (lf 101717107974313) (lf 9371864823832450269238) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892579) (lf 1022418281489170468) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 1153030369009254462) (lf 3309861) (lf 3309861))) (node (node (lf 999903581216882830) (lf 8486340038001930223660) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 97926681079912863791333380) (lf 1080966172667199546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056431) (lf 127558584303720) (lf 2056431) (lf 2056431)) (lf 3359079))) (node (node (node (lf 1384583) (lf 8926494766) (lf 1384583) (lf 1384583)) (node (lf 26941055131661) (lf 113255335444526) (lf 26941055131661) (lf 26941055131661)) (node (lf 100949364581849158054887438) (lf 125352647884884) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2007219) (lf 1044953870872936470) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 1080976069681348684) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 927840484922605620) (lf 12550824083) (lf 12550824083)) (node (lf 14564262040) (lf 124809066414092) (lf 14564262040) (lf 14564262040)) (node (lf 9445881521099733975230) (lf 1153030367398641702) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12550627467) (lf 1144046255808168048) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 1080963973643943990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 124809066627110) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 1153035867104346182) (lf 3522871) (lf 3522871))) (node (node (lf 88253503491431971867082756) (lf 1026915279752036396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035937878814244998) (lf 1035930177198932026) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389501005) (lf 1153022669072302092) (lf 8389501005) (lf 8389501005)) (lf 3482023))) (node (node (node (lf 1812062219) (lf 1035926879402246196) (lf 1812062219) (lf 1812062219)) (node (lf 1062944631225090188) (lf 139646433148974) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191291231262545068174) (lf 1080990361923141718) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389566565) (lf 1153011675298037792) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013723795) (lf 8926183508) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296319124) (lf 981883682867068980) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029609626) (lf 936830092997951508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 972881984928333872) (lf 3383707) (lf 3383707))) (node (node (lf 14832378005) (lf 94566321864748) (lf 14832378005) (lf 14832378005)) (node (lf 8523341871) (lf 100063880609846) (lf 8523341871) (lf 8523341871)) (node (lf 66528037642341) (lf 118759604838456) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440975) (lf 127558114541672) (lf 3440975) (lf 3440975))) (node (node (lf 56628540203047) (lf 8486529189186280128556) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 981896874993303628) (lf 15638012101) (lf 15638012101)) (node (lf 7449927727) (lf 1153022669206519822) (lf 7449927727) (lf 7449927727)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 94567060373548) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 98964099989550) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386436) (lf 1026933971449725006) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419347177) (lf 1153025968144105492) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11610988683) (lf 100064618807350) (lf 11610988683) (lf 11610988683)) (node (lf 3288719401) (lf 7600878312461798129716) (lf 3288719401) (lf 3288719401)) (node (lf 8855378520966094717072) (lf 8855473108646722584676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16577781943) (lf 972891879459389472) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214797335) (lf 139647037456470) (lf 2214797335) (lf 2214797335)) (node (lf 9076653869361651925158) (lf 8486340043499488362550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139652943790286) (lf 1022421579755667488) (lf 139652943790286) (lf 139652943790286)) (node (lf 3293461) (lf 1153030368606601272) (lf 3293461) (lf 3293461))) (node (node (lf 14966546583) (lf 8412535047308448284716) (lf 14966546583) (lf 14966546583)) (node (lf 1441185969377509408) (lf 927843786141843514) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1007727) (lf 140752723689542) (lf 1007727) (lf 1007727)) (lf 3490139))) (node (node (node (lf 188423) (lf 113258757996590) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 981886979388424238) (lf 3959791659) (lf 3959791659)) (node (lf 8117504253868195217548) (lf 113258020143182) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 1153022669743390742) (lf 974947) (lf 974947))) (node (node (lf 2214731791) (lf 102262634921989) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 837768494790950964) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685304852) (lf 1144046255204171888) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 14093884496544902529086) (lf 120960775913508) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 126452897874022) (lf 1269787) (lf 1269787)) (node (lf 101717040857240) (lf 927841586850152502) (lf 101717040857240) (lf 101717040857240)) (node (lf 59930430971973) (lf 936838890701586468) (lf 59930430971973) (lf 59930430971973)) (node (lf 3260711) (lf 120960776126526) (lf 3260711) (lf 3260711))) (node (node (lf 1319065) (lf 9371783753541599313964) (lf 1319065) (lf 1319065)) (node (lf 918844288368394372) (lf 8412697184591615311930) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859755) (lf 17181671523) (lf 1859755) (lf 1859755)) (lf 3539303))) (node (node (node (lf 1384581) (lf 819754097153851444) (lf 1384581) (lf 1384581)) (node (lf 3020201997) (lf 113257751363630) (lf 3020201997) (lf 3020201997)) (node (lf 122609573945547) (lf 1144040757645852756) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056419) (lf 972865490777276442) (lf 2056419) (lf 2056419))) (node (node (lf 14027202705) (lf 113258758045774) (lf 14027202705) (lf 14027202705)) (node (lf 3825639445) (lf 927840487338524724) (lf 3825639445) (lf 3825639445)) (node (lf 52232909840411) (lf 1022405085873045518) (lf 52232909840411) (lf 52232909840411)) (node (lf 17249059056) (lf 999917875672891430) (lf 17249059056) (lf 17249059056))) (node (node (lf 14698111123) (lf 139647037456504) (lf 14698111123) (lf 14698111123)) (node (lf 8389091381) (lf 8486484158687564480566) (lf 8389091381) (lf 8389091381)) (node (lf 108203214782563297027211302) (lf 1022421580829409328) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522875) (lf 140752253927494) (lf 3522875) (lf 3522875))) (node (node (lf 99517145063587) (lf 1144008871808499756) (lf 99517145063587) (lf 99517145063587)) (node (lf 4899528773) (lf 9372026955618059157562) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 999917873928060940) (lf 16175177933) (lf 16175177933)) (lf 3506547))) (node (node (node (lf 9597722763) (lf 98965107179572) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994343) (lf 119855089664046) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 131949717749846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852433461) (lf 7010555469509138186272) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 126452897726548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 9371972909123995729972) (lf 1499191) (lf 1499191)) (node (lf 14832845004) (lf 1022405086409916438) (lf 14832845004) (lf 14832845004)) (node (lf 3260681) (lf 972891880533131312) (lf 3260681) (lf 3260681))) (node (node (lf 990879889287708812) (lf 7527082324569524437036) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823216672815) (lf 918836584202731578) (lf 69823216672815) (lf 69823216672815)) (node (lf 132506789404901) (lf 936853182742134846) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260753) (lf 140753059381352) (lf 3260753) (lf 3260753))) (node (node (lf 88859811120685952352403462) (lf 9371972904725949218860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 9371927886321861476428) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 1153035863346249742) (lf 16175194343) (lf 16175194343)) (lf 3506557)))) (node (node (node (node (lf 1597603) (lf 1080958477495304236) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 100061329932334) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082829) (lf 8412697195586731589710) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419314353) (lf 972865490508840982) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 13758505101) (lf 100064618840118) (lf 13758505101) (lf 13758505101)) (node (lf 7583703085) (lf 8412535051706494795828) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 1080989263216902244) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583224) (lf 140751985180704) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 3825475609) (lf 119855828107354) (lf 3825475609) (lf 3825475609)) (node (lf 9076653868811560468630) (lf 9371783759039157452854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 193520355377184) (lf 124809066577952) (lf 193520355377184) (lf 193520355377184)) (node (lf 3162395) (lf 999917876880851000) (lf 3162395) (lf 3162395))) (node (node (lf 14966513807) (lf 819749698503360556) (lf 14966513807) (lf 14966513807)) (node (lf 14161584323) (lf 1035930175722389562) (lf 14161584323) (lf 14161584323)) (node (lf 811051) (lf 999913473130086480) (lf 811051) (lf 811051)) (lf 3408225))) (node (node (node (lf 1237127) (lf 119855693643822) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 102262634922030) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 8053768276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811091) (lf 1153025968278323222) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 102262903357445) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 918833285667848244) (lf 3959840787) (lf 3959840787)) (node (lf 52232641372183) (lf 1022399588180606988) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358953183) (lf 1153018272770555942) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1270064574753816586) (lf 126452897906790) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228341787) (lf 1026920777310175286) (lf 4228341787) (lf 4228341787)) (node (lf 107598678076771388835266596) (lf 1022413883576811558) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440943) (lf 140752253861950) (lf 3440943) (lf 3440943))) (node (node (lf 11208532131) (lf 8412634126500250615852) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649892996) (lf 981886981670387770) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1941613) (lf 1152999579327774732) (lf 1941613) (lf 1941613)) (lf 3457387))) (node (node (node (lf 1646737) (lf 918833288956182580) (lf 1646737) (lf 1646737)) (node (lf 97318390243469) (lf 8053751854) (lf 97318390243469) (lf 97318390243469)) (node (lf 131406606508239) (lf 8322482260) (lf 131406606508239) (lf 131406606508239)) (node (lf 1859763) (lf 1153025968546758682) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 1035941173053407310) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 1026919677798547508) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388194831515674) (lf 936826794463068174) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2105584) (lf 1153043561538371622) (lf 2105584) (lf 2105584))) (node (node (lf 120409073868939) (lf 819749693805674540) (lf 120409073868939) (lf 120409073868939)) (node (lf 1024045) (lf 8486529194683838267446) (lf 1024045) (lf 1024045)) (node (lf 9076870068535266394278) (lf 1044959919931719728) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3547567) (lf 999917878491463760) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 94566053756972) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047028805) (lf 927853679196356684) (lf 7047028805) (lf 7047028805)) (node (lf 15906480301) (lf 990879888481452046) (lf 15906480301) (lf 15906480301)) (lf 3424633))) (node (node (node (lf 10403045515) (lf 1144013270459334708) (lf 10403045515) (lf 10403045515)) (node (lf 34637770743823) (lf 125352647884846) (lf 34637770743823) (lf 34637770743823)) (node (lf 7583965263) (lf 139646433460310) (lf 7583965263) (lf 7583965263)) (node (lf 8523817079) (lf 8191147090228696973344) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147957909) (lf 139647037456468) (lf 12147957909) (lf 12147957909)) (node (lf 34638307581975) (lf 1080962874669400116) (lf 34638307581975) (lf 34638307581975)) (node (lf 8523604059) (lf 1022425977131155478) (lf 8523604059) (lf 8523604059)) (node (lf 3244301) (lf 999917876343980080) (lf 3244301) (lf 3244301))) (node (node (lf 120957017686156) (lf 8043591158634331406380) (lf 120957017686156) (lf 120957017686156)) (node (lf 17114325175) (lf 8486421110491804434490) (lf 17114325175) (lf 17114325175)) (node (lf 132506789388457) (lf 1022431477776384068) (lf 132506789388457) (lf 132506789388457)) (lf 3424597)) (node (node (lf 127005875298467) (lf 1080958476622889004) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107521091) (lf 9371981929517390020684) (lf 6107521091) (lf 6107521091)) (node (lf 16040911055) (lf 999920073085534222) (lf 16040911055) (lf 16040911055)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p28264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x100c239509f809e004c0f4509d807e010418f509b8bf6121c315503f8a4e17bc347909a8fdf40fc3f7509b83de155284cc3fd1f15425e38f813ca12b07b41488288a127129c28484da8ee31f3c3b850918a121ad2847c5f5051142368259088a10700ac0179082a11700b40178bcaa0f70a4c83d5089856e0c8c18050878b6618aa842c20d1aa141e602490790129420e121826ea103014c02b82a8a0ff17e4366507d8bee157a83dc23505111e3e3c787fb0f3a146a3d5c7cf0f551b8601a86e08deb1f6437a8048a0cf419c0245069809241a40e75071825e41c23e9c7f10fa61912388c7eb0e2141e637e86f2983b13ec27e84ff183931a660a8c690a02309260ac5030a0a305283bc3cf08ed41d61b78a40a0e70da4839474b8fc21d2a3eac7e10faa191282ed07520ba319a83ac5090a1a308a3a0c68d09821d042a9507386ce2a4237ec7eb0df941c60698066a0df0d641ab880aa0db03540334ab386ba0d54559506b806e1c6408450698e521bca833c6f50fb21dd2832c2a700cd418e11682a88e571f643954931926224cc0335061819a019a82fc13300cd41762858c1aa0b7046426146b19f1619c42c886b0a0b30e8c1e550578d5a180420686d30ca613aa822c6ad09de13b42d89044a0ab40ec27885bd095e12b4122905384820082828c1471f25413e16782cd1ffd413635586930bfa1b32629cc530f1d1aee35384ff0d751e263f087888eaf1d7c3ab504b8e9a1ed63e787b4a09313247ba46bb86d21aea823c79f0a39411632986d2a087129c27d84d8956f0d5455b50418f3a147a3b2c765207f1fc43cf4fe18a4e3f8281ec6870bd61ad281dc5b50cba13c281cc3c30aa540de2b48608a06b08b419d5033890e11c27c3c40308693e161f780668f7711e42b38624869b1abc3dd834d1f0e0b3416790028e3f1fa438f46f78dee01223ddc6af0b76091c1248f848edb1eec3f8876ca063175c312502f8bca1ad23dfc7bf0b4540b62fc86caa05717642069012a0531a8c34486b8a0031abc33082cd059e400427946e78dce1fba813c47d0c153fb635383fb0b9e3fb2812c1470999408e2ef901ea043090c80fc0a104d940763fd878ea0371a9435d415f8d5e09240af834c8ff317c435d47a38bf21b423b5cc530ed51e4634586b88ddf1a8c3fc87fd0dde1b9c3f6879120351bae37587a2a037137426d85910c661ac27efc6af05923f7a266c6af05920de41a444c98992018c26650198d5e0df436950178d5e0d32157c22f05510aae157805d055540563c786ef0f8e182a35bc5f30d4a1a2c1bb86b6a02717ec2de5011881e102c010500f8d4a1ac47e586a50d0e17ac35b45578a4e155a806c4031fdd402e112821f0a8d1ee637787b90b451cf62d182890f761fc439e50098a5e14cc10147978dd61e5a803c5cf1f43142c35290070d621fb4377878f0ff23e82803c50b07fa17c435286310c661ad424c84d8a00b1fc43c850038826400620880209fff10242028020893312643c84ffd8f661ffa7fdc5310a6600827fcc6890a1a1ad27fbc7f50ecf1f3c3b34ff582aa05640104ff38c121c1e3f787f10f911b86370870701513fc67c487c69fdf177c7d84fed8ffa1b9c3c887f90dde1fb4358863309b13fae35286b69fd30a7c3054fe78a5a17747d84fcb9f961fe23a1c35f13091bb637687428dd31a943744fe5871e0c023d9c7e10f653f8e11d8288866f0cdc2d14fe18786155a3a0c7b50f9e1e2a374c23506de1af440086e90e820a4c1444fdf86f20d1a7eec0a104dd3f6e2c985a10c1609d42284fd984760aec1a14fd78b863f5635186b09fa70fb426946b58d4a1ad27e8c13306753f3e23f860a9f9b1e3c7e5c7fb0fd93f263e78740851f1a9411d8375051e1af43a087cf10013f1e07281008403010410046f78f8a1bda7e2c39b07990bd6017821f037e07a2175c2eb0c9e0bd2075c04104420802074c0eb01d2198a7e1c2c3068d3f0616083189f7f00b409580668ab714bc2ad85bc9f7b06fc0f381e50cf20bba7ddc1bf03cd3ee602183a108060f2a7dbc0410482080a7dac221043e09a2232c4651f660f441e7845b073610d27d9c3e307ca10d2232c4651f013ec635782430b793ebe020822300cd3eb620385bc9f57010c1f480669f533a947d3c6051d313e9629786ab0d26198a7d1c16105e53e7e1f9861d0b111ca63f587289f37010411082069f07016c26547c18ed2168c37587c082b71284260415782ae056c0104c979f3a146a629c7fb0f39126637387fc8927124c02f849897f711ec1fc841895f33e0c2794a8388f6147a4fcccab13f21fb437787f9150527e66548cab13f21a947cd8c5315f21ac42e78bfa97970b0c1794af98142177c33886b10b92325c1ae8af903c609bc1218355179527e64fc835f1951151629685449f231c6c3ec870a95073e7c3528f910d760dbc5414fa18d4a17c41fe86b50c7213627cfc50318dd1d76376875c9f3b3e243ce4f9b8ce2314a7ccc3b300411d4e3f887529f2f11ec28d4f958d4a1e3c3c886ef0dce1fb43fe86b10b1a1ad27c9c24306953e462f98a82866f1fc43dd4335866e018419a4f8f8d063e3633683290d3d3e2e35384a309b13e263fd87f89f0f13c4330834c9f0b13c47c1c4ad095e00827c0c3a107a53dfe34a86d28b0714041fc83c3089916062c080650b05) (ReplayFast.packedGroup 6 0x1dc010515783c6151a8aac1ef0511412e34781ef207e412c180515385860d2257cc5f515f14546124834aa29f1dfc34f514d8dea1c2a8a5c06522930184269514783de3b328a2c4a10985450e33390c0a28316ec136513f8446081a89ec6470c9e44ee36685b3068d44e60978338a26f1bac3f2513587920082899c2c305dd44c60f185dd0a9944be33890c11f9a1f82896c5911fa944ae0a9834ca253101c886512782a613c2892c3210d3d448e25084b2a2431a2435c8f9d0a39447e121834689e3101c27a84f0a23b0b0c33142d38ef21dfc3ea84b705a61a7a88dc3e1043a419e8338482a2331ff43738fd4a22f17243378fd49f87090c7e1511583b209a2882c4a32209444e33886892223442c28e510f8d2617f4365510d8bbe028421d4f959f2a13642c885991faa3f2c35a51058ce21ac47ca84d90ffa4412885c79f0f3a1b9c7c491099faa163435a51079f121364882c5990d69440e1d685cb0f0319d425084b30f021dec3d587770a761304880c56721ff0f042ae50fd8f2e136a87cc153202d402e2ae85630b4a402c87c8200a1f71e0c3fb50f9837e151a87bd0c108f643d685d87f6a1cb172c33a84a1075a12cc20b87670f01434e333868321a63e2c1e0879321ca1572879c669094e410a74ace991d2a111c6f050f1844a0802877d00509b143b633890c0a1d71f14874c69b21cf1e143ed50e58efe159c34d43b58bb60ed42a250e38f2e1912821c3ad2085438637387dca1bf04cc26950dd8462161286dc6690ad61a7286cc243202d411e3589046a1af1dfc3c950d58cce1ac43ee869e8e73012439c81f0a1a7129c7c590d189821e243c950cf8ad63f762e58fdca087410c3f050cd83c60bb2865c7fd200a1f82864c4f508691ac680286e70d61431e1d684a10cea12ca862c3fb0f79314e629851ca18714ec25987830f5943062e78fd48b0711ec2c150bf8cce424e2e790931f9a3f5285ec7710f2942ee375851aa127129c83cc3fb09b141de1dd8438a0e308bc2c2505587fa1362821c4b30ef21e4a81cc66b0d35403e2e7900e9fbb0eb429d4fdb845e16227ecc6010d953ef63b7878909812be611a87a888df16c423747fb9db215447aa47f187360f3a3f5c79709b11fa62b5869a8fc30fec7c547df804641e23ecc6ad20a91f5e2fa8fda8fa3003c83b47418a4e1d02358c6a30d611f3e3568af88f9b00bc7de47c58d1a40e2374c5f30dd10a3e2f9828e88cb010c23245838bda160a3e1c22d20e11efe35290928f7b1a9c82147af8bbe3f723d3c3711fb11e4635287908a77149429d40fb804a03ea2a9c5270aa5074601381d083a7009c0e941cf804e073a1d7c029075d024601180908127008c049408d80460232047c023011d02560118094821300dc084410b806e042a083c037020d029e01a80a6815300d405440ab806a02aa0f9c03903e507d601c81f483e300e40f841f7807207da1e2c03b07891ae635286b88aab149c2aa477d8fe21df23d2c7f10f4d1be63fd86f88f0b1fec3d747778ff61e123a3c7fb0e8d00263e280088e6f1f1439b472d8f8a1cb2380c7c50e011c363e2870c8ec71f143bb47618f8a1d8a3afc7d90ec11cd63ec87348e371f6438d47138fb21c4a3a7c75f0e9d1e363d2878c8f071e943c147698f4a1da23d4c7cf0f7d1e6e3e787cc8eff1f843ef47798fc21dfa3acc7e10f511d163ac87788e771e6c3a247398f361ce2397c79b0e5d1b8e3f586e28e431fac39047318fd21cc2322c7d70c891be63e886448b471f0c2d146f38f7a168a11fc73b047d012637c80488de31bcc02446e58de20122004c6e500111b8e371800888370eb42e586750836022c13781cb0a7d1fe635287f886871aa41a146bd8d4a1af226ec6a709b9138635384e089b31a9c26c44db8d4e136a26fc6a709bd14f6292853c8a7f149429f507f8d5641fa83ec52f20f9428624390a0a137175c84d50218bbe408282cc04320b13e4e3578f92a0a31abc82847a38d561e8a816c6ab2059415e2879056a173087c100500b8a5a402a7e3c02d1f8d3f160218fc49ff317c47fc4fc38d5e3f0a7ddc21f1f753e7e1188f9e84070104101420580820812104c04104110f3e02183ce87a7010c1e943cd80860f321e5c04307950f4602183d09f03010c7c046cf8d561b3a366c6ab0d991b4635586d08d971aac36546d38d561b4a7bfc6ab1efd081e020820683cf00bc0f344ef8d5a13ba276c6ad09d90d3e357834e89e71ab427944eb8d5a13aa278c6ad09e1072629981c8874f14c41d340b1807a02c22b2c52f0ac9044601f8110814700ac0514101805a04022a3c52d0a8d152e296854a8ac714bc2b145618a5e15822afc52f0abd1576297855c83cb00bc0f241e9805e07a20f5c02f03d50ee601883b8876f00c41db43bd80620ef21ddc03107750efe01883be868f1abc1a343498d5e0d221a5c6af0695152629685488a9b14b42a650a78d46429a84fc02f213d40ee356903aa0130104804476d8eda168a85bc0830b7942d62b683271e5142ce859829b053e25ba859ca8b05262802858ca8f053632ca857c3cf0a620e8c33150ad8cc603dc855c5b70b6a02247fd50a9862e068418d50a78d4e1aa45df445187f211ec2284df39be609e476650a58a0a140c60d45eb8be617ac54250778036103c83b50a3881e02bc04450a18bf6)) (q (ReplayFast.packedGroup 6 0x1940d9851903a247b42b8c4cb1ec5074601180cb221e180c7ec86951f360aac158824d00ca0184105822f044e02542688ebb0dfe3b647bb81bb0e5600e40e885710de9294e2648f0085431324150910f0c06294c02f805d01a616247808f770c0a3d8a529c4c923660a848878603216a46648fe8a5305623f6c1108f771ec611fc24087fb17c1466688783d1079e18041d09198a16b13247b891b30c060194158816514a63f6432991d909ed294e15084c91e020a6c9008f7102ca05c452990b509e616a42dd826d23f147f630091fd08e9480615086031eea47d402f806507ea3df48f9c2b11e0d46ce15091f324020a6c2648f751e02034c30182b1044208bc03285df221e48142d9825b0da246cc1e88f770312480c7b152059e02034c15882270f5d48068f985df0542443c264920101423dd48d98a52a40711fc7aa8e510ff612fc60c51b38c02100c8d9846ca4030a84894c4f5225147fe1f483d0a16b443c32984ad0d9e0f4c0c48f751ec611fc52890b51ea947ce26491f2a3fb063436851f78ada3dda8f9c2a10c0647cc8fb51fb8a023dd28fcc2a10c0647de1558f0105360a7c7b1847f12c547ce150860108064666368818d08e50a8688791990c023f6436886530d2a035430191f705360a8414f91f907e647ca8fcc0d50c0647e48f9c49d23ea3dd420a8441030606348ec8e691bfa47cc03791c701421c246ec86fd012547e6031806507ca0fc419c8f551eea062453390b5897e3942533ca1f14ce42d453551f781aa47e48fb849ca3f301941f882b11e0147de06a8415090a100c8fa91f705560ac47cd8fdb049a0284105822d031a062423b87f11db23ddc7288dfd1bb23c847a6803907be02d408c87dea3ef3c048fac13109a1466606a860323e2126c03183f123ea1b3c34a833923da46628fac0d50c06126c1f88493030647b4780829b23ea1b2c32984f11eea294e8fb84fb0a02294a8fbca6309fa29428fac6030926035424d83eb23da407c2d883f123ea10ac2778f7523e60a7c78251f5a03e16c42d2843d09ea3dd48f9829f1e0147ce4b384fb12d1407e2d985a5203d3df67b486051ef947c6032805d09351b8603786e083eb07440e78569064607d27f9c5c31fe547be1ed86f4a3db035c24d842d80ca0ac220fc5a90b7609a218ec41f085a16f218ac31d0caa0c522acc0c90ab103ce07986628a8315040f4472f81f6000c046431386260c1c33147038e5e1c0a8f5c427076d47a604080b0a3cf116c1e551e589923a3238bc72f0e2d477e03591dea3c71bf4384518d81f6463408451df8152477c38451e181c604fc084871b0e45477e37e808ea3bb197c328831aa3b3103428884f2a3ab089c0f44ff39fe63f52808d0112315474e17782f323a308a40f351bb8e161c6c0844f8580623e128d2cab906a6261a8d1c35b06a226d22acc07701450d168e685fb090e100c8da84730bae468c2de846d234a18a411883e90ab2161c1a280810fe20f3c21c801f0142092a8b8c4b30efa1f7283bc77f0d390d160218379068a0cd436c86790d8242ba2acc5fb090e100c8da84730bae468c2de846d234a18a41f482310ace010c1e083c90ab215dc83b80c91f7e0eec21a84f523a645c28dbc78d0fc945c68b880812376199436c91b70142092c00e82c50962198a8ddd1bb178a0d5465151bba3760c84341869d0fb61ddc05091d1173a12848ea51d186aa0d4c4fa51bb97560d54636517181020c848e886d9236e0dfc050824b058a0704179866522e246f28dcd1b9237545c685385250d061a743ee87db0dce1ddc8b891db23b21f4a8edc4a7094231228ecd1d505760d541a9899ea3ab47548ebc68309f613028eac9ab06be2efa8e9c37d0db1474605091d1233f0d548cf51d19766473e1af89a8a39716347f551b18d0a1a0c5a951ab8df21f6a8d2c5fb090e100c8da847308da468c2eb861f045a032c8d091cd0b7a46941208439239646ac07586c10abe46c28e5c5fb090e100c23691cb0fe1473635586d8a3970c34184907ca393038c08351c780de02a28d1c403090e17ec297852d234608c42c383e908e247160d1846ca34714bc24385d7080617ec314822d238a46840d1846d0fe2468a8e2c5fb090e100c8da8472a38704ac17951c19b22353c2a88daea34b08b48d251bf8616049419c51bda37228148ddc355136546e61af835317b146de1bf8334a36b1b1436c51b38fe210e28d8c22d08061aac362847323421fc421c825b0b7a466c1bf91af80c60ce23f8c3e30fe146b63bf87fea3570e047d882a8a35306ec0e751a784be079a8d2c25b2341468e0508438a343032c154519f86a627828cec35f06aa0d744ba519b8a620f3a8cccf3b1e420e247805197a0363e7428f519589421be28c9c3f915f1464625084b6a31f03ec8c6c7110e31462e2ff85bca3130e9c010517fa2fe45128c3c2c906f60d228c2c7010e29460e02d82b0a30319fc35c517f8a3a1ddc3ce517d8c72166426c517b90061fdc80d86b90b1a18c47ea51798d2a0dec36651778b660d3a8bac67f22c145ce2d08342a2e317247ea516f8be6406a8b6c6790cc544ee1bd82c90d2a44ea8b5c4a309b545a61d6853ea2cf078c1794ad5958e11ec56a5165864e1a7a8b1d0110b79433633c90cca2c33f547e586b8a2bf176c8aec6790a89456e2ce84d8a2b3) (ReplayFast.packedGroup 6 0x1ec03e85bca5530a04053523b843e48ea231c45908c616f2953c6010da51c0e1bf820088d70e7c1de446788ce11ac2de409381261c0c8d452a581be0b6407d52a3803e0f2410152a187a20f4c02f801b0161074e10681bb03a54a7e11882290a8d4a7602d805f099d47ae1f591eaa53701bc0534fb59f6a080a6aac391072635526b1c391070e358a907c07f1ff534be01f804123b933ae251920e99d333a469782db19d54a667c486b8a52f181468e529580a20134269529385ae047407d5291822a0374083528f8ca2197c18f909d021e42aa946c6510cbe06340c3831ea5170e446b246f58dfe06cc37a5277826642161f884d29a7b49dc6c483dd1b45085e10b90851a794a2616d91a8a50f187c2c05285823633c2941c02f005609ba940c0bd24ff01b4046527d8a5a14cc8ea527b825a134a674c2d705aa33a28e1c33523860ce210bc217042634aa93cc029004e34c293bc3e107be35fa834c1bb20d11cbe388872ea4eb10bc1de5273804a00a4676527181960ac26a8c2e3249d34fe03b80b080931814024421b8436357c1078d508437086c1098d3ea4df0f9c8cd526d9a3e366c28c8daca4d7017402d833aa4d3018c032833aa4cf14b429782310b0e018c19d524f8a5a14cc92752658a723462931c03b006e33fa930c3f50b0d497e0568472a4bb14b4299822b03d1430e2e583ad2185496e29685310775466e297919a809309e4024508d8d1e0dac81f81ef2119496621383eb0771495e15282310c4d49561f583baa4a734bc29c8d649b8f03446e3525181a21252927c22903d135866938d73072a3582926c2210405492e06b849aa493180428a8f7ea48f179433f8fea9d4719e475152458a062ea2921c39b0775490609383e7099d48fe2068472a47b088c1024fc782423f1a91dc1bf03c9475e25391d6a4730b341238346a46f1594878855c948b120423f8a44a46b176c1d9854ca467177c13751498cd24522918c0cf01ae10e2917c5d7091e0ec421c434d82a613d41a64f078cfe3c1c28e522d807e00f40d7522b82ba40040ae9229069d40063309000a45316ec12382490f9d489e25384e0a44b0db43c88327229e1ffa911c37b1efd48863458fea9ef73dec3ed521f880e13aa90ec70d0e49486e3ed869ea433147434183910d3d3e5634484a71f29485e270879710063fe290ac4a71f9918be1c5869e8c5b18bc2d2862c8f8b149c3e25213864a3c827e6cfd51f9a4152908c6010a2a4062907c78f20a94836341920b9faa438434d52098f96181a875c5e70a4e15b487547858f0a1fb2800c4f308264002848c6892121481e2b7869aa40b0ea429d52038ffe1dfc34d520182ba47628fec36d1fd547e611382a88aa71a6c8738552a3ef1a743e5c77f0f9547ce2bb85f70c4947b68d68feaa3670ca415c87d30fba1a728d7c2b70df146661e18740a3171aac34a91838582198a8abc3651e253df67be88008f4b1e943e45077a0ee1ffa8a4c56f0a7542d63d287dc9f733e247f54fa9858e03f41774f8384e209b40ec824500413df63cd86089ef73e2435a4f079f3a1ad2780cff10d693bd60a390d89d6b15447bd4ea5826e0d0a751c5dd22ad39ce3388fd49bab0a040f8443f879e0f2c7dc918a81df044407880ef0cc510de2d285b1087110ce21f85a9086d109621984250b792f861668247202d1cee2a881f288eb17542c3446f8cf21532151c46f08e90a862fe86d28093012439d82a281230dbc1b3836b163d01a615080691d4602441c98f0681230244512c06500be07d630182b0812301a4887860303ea3dd404884d11efa018402d91f283eb01a430181f51e0e035c158806109a23dd20fac2a100d20e4c7514091a2921622034c06905362f840fa80910542443c3018e9f09a201840998127040e16247458e231ce63a9417e8a290ada28925f0c69506fe1b3a0fac39300d1024603482a1012207d428c8a6789923d8a0facfa907ea3a7a048c09107e20194031806905360a840fa869506723a7c1ca8f2083eb0fcc1f8910f1fb229548fb8a5683a301948d7409187e6019403180690536443c28081d10d9e0dfc04841d180ca018c34a80918672299a034c603012211fc78080910882443c30183d100d2126c06b80cd1dea112c6f44069812211fc22082a10c063a6477d8f4f036a112c6fb80cb01620ac41558be100d2082c1178227044208b41268dd5011a3dac75a8ed31e3607d437f40918c06024420a84811e02074477d8f631fb6132a0e8cde103a13c0602f806505623bec1f88f009bc3035c24e41d19df612747c18f0081230a84301809103a214645f047fb8ff63dda5f0cbe11bc2017c03283f105623bea6f0c4cb00c2016c1588f051df6371e215849c97c33c047b18db317c1074674080cf03a12f8606786ab05560ac48f6825b00ca180418e849c81230a843018091016606d474081d18562019403084d11d3d0246150860314a607445f08dc7012237827edc061230539be083800703e1024603580a90e121bf4048824d05552f860e886030a320e445f0822d1fb6477c7378dd49fb708b46fb8e6f81ae0ac25f0cdef23be373a0e8c2a10c06032c158822d03a2373c1c88dc683a3032c30182b1045a0884113822f04160aac12682a1012a1bfc0e88ea51cde39cc74581f58e561cd40dd81f483a3032c30182b100c2))) (q (q (ReplayFast.packedGroup 6 0x159239bc1f10e6e1c729d4c37d20a14e9e91a8c00a74b01941014a738e322856390813c93072854149898293cf279c1498a72a6f7128c9bd539782a64c4a778d3971de14e8e09b9312a74306fc101539f86f63f0a9cec8ab156248d45db52238bba15221c4c389072a3a3a8c7d18f020d1d7e06f80fa8973009401484b8875f1dd43af83aea2ef0b241bd917724454dbe9b78288a73711f420b539981f212da9cbc38b1cf94e5633c83b4a53f1a5c84a47cd8bee4baa322c4b30f0619120f1c7cd05d5027633c91311d46078c8b390cd253e0fbc133809d1f7d4e4e335938ca7231a5c2b1538f8cd63c529c4c5e7271145261d69148a71b1a0c34d538b875211e421a538988fa181a3d2c5e70ade17041d6847d22921e9430353878ace1a829c2c5671d454c661629318a70717f4349855ea70308cc3d4537f81ce04029bec66b229d4dee1fe84dea633090498c53798b5216ec1375377873e4dc29bac02f0056099a9b7c1ed0abd151e237936f0a8d45b68988ea322da0e7c9b753738d06130a9b8d1311d464dbe1f783b6a6db0d4c4f551678cf2459a0b3c26702ce0baa9b5c5a90c513eb62eb8faca6d34ae42a45367819e028a9b2c5d30f514d8e0ec826ea04f179c813533d864e07bc99e536180ba016c19c5339a6722c141918b6ea6730c9c99c535fa452400480b4f998cf23e629aeccb3193e15ac654535b8ade32b29acc34f0b6616ec36993578ca613ca218c423086216f23a4c5270d1e07bc3a44e839dc60e4c741439d873a0ef29aac22d06714d4e2f486089f33176c2a28f990a8d4d460ee8020a68f151c2a583e30736176c1db4f158d061a7a4b8cf1512e2280a5b8d347160e0c8c5b8534f8b6213ca9a6c29f12e14d2e11782b29e2b0a7c1498a8c9dcf3b9c1c4838b1cf538ce78f8e33097e3c529a4c56d19353b9e773838d1d094d1e1948327154d4d1625184de835b00fc01e81ac874b0e942584971853625c29a1c14706954d060a38348a67f0e1c73d533d8d02178c2b6855521ce1a7299dc6a709461f4a99cc32915494abe19c82f0a1d719ac875478d8d22149c1e192af0c8a0bfc3c684c69f3307747cc533785920de41a753358cfe1a2461f533386da4882877d091094e142487787fca6631ee43e3532f84760aec0f7874d86020a247e4874ca12b17dc314909520f944561209114a65b159c190869ca657159c3044f7d85363df2994c66f25a61f2c99452d38ade4b4a29ec5c90cde14f2994c56f20a54c9e20384eea0071984163900309e54b4e2f492d2a64b13ac0ab84ed09de12bc209802089d712b420884eaa647101c05085df0879414e3429052a643101c7f7531f805e015c016805506720baa98ed1c305d94c6e010804325f54c660ec81c8a62f0e0498ac14726270b0c86c5311a6221984275531189de13ac32684ad05da07640ab530f9efa19fc1c7930d8ade41de83b9246a61719a43378c5e9efb17942e092470ade3df2984c56b207d4c1e1f483caa06f0a6c81b53058bde15a496951d58bbe48cc8ea826ca607172c2e689b8a3ef47dc3045301864a1a1434e52af8a4e4aba808c52f202144662e191188127083404952ab82564aaa912c67f244944862819120a15f010c85752ff8ce2448a969c5c325a5491627f9244a5fb13ec82350438cea410a3e6c21f0f994bee2fe92faa44317949104123807e048a952c11d254945b6296916ca513083494452578bb2495a8efc0b523bd1cee109873aa1b71a0486d454184561502921c1312109026e204809aa35308348d4522f880a48ba8a4c5c122911f162f687c4a3e717548f951a7844e469a3d3c6a90f4d34fe1f192428193032469f524986fe49221f6c3ed24b50a8634982a0a26319e489850b9837e42e27e2c3e31f893eee0178fbaa5f71a4c91b5119a2324882971c2c725c5413e7ff904f0296405a829c3270d390536050852d080e1f6421e85bd029a05441d99052a5f306e40db8066876b15f41da52358cf2078c3d79235048a090401082c701fa0bca97bc40709ea13ba97ad2b90ab94bce24c86bca5e31a5c2b2505f845a417a977c3f30c424bb6117858aa5872f8410047498fa61d2418051e9861e04428aec3b725860eea0f2c1e522ba079a85bc0cb016247a485b52eb8bb218a2974c5b30b7611da973c27925354b9606680b0810f1b843874085810e02142de52e3858a0082970c01f03cd4b7e0668494a0db17ec20185d70b79048e091906ca23b1abc88e52dda1b23ec496dc14f25b3052c7fd441787f2105a96bc69f0c7212ca96ac7070c154b4e14d8608a5a30f941e64f91a38e038c7c852cf8bd20a2a966c37922a543ae34690ea8137026c12280889ea737ec7af84471ea54b2e2fb855c8e830f0c2b58740a593144c36752c7827e1c7c38740f583060644277407d879601f41e740f381ea03ca962c06509a54b0e2ed854684bb09742de44cf825a133a960c30f06714afe20a808e84e3180c249426784ce16ac1384f919f22041a8f3c3e523cd4ac609992b0a57b0fbc1dd52bb8266133e1fa84cea2db0b048b652b987360f8c1db52b780da023a95ac23100cd4ace03580b501510c360998338860b0c341828662a56308c419d51ef807647ba16ec2e505ba198a397c6fd0e5d4abe3e987b10aad4ab61188586a557040416f82e70cc501f62ff855e80f7) (ReplayFast.packedGroup 6 0x14942938c8525b2321a8cac66b29361a1415d86a929261f6c1aa86d923295286801943b01fa03da8cac4c918fe36c48ca518d81ba4632275c66b0d0a0aeca5084eb0dbe524c09c87db0fca0d5437594a30a261aa4034910f1952149c8ca8c76a9470d5436f8c23191a11fc034902789f2146a275d4a12936528ca4987e30fca0d541a9879b0dd632dc61d8a0908fe146c27c84eb09ea148460583930f4b171481344eb86a22c244ad895909d64c9412081d90f5e302c9b887a5194d528ea4d813906aa3252a50c66b0d0a0aec35486df292604e43ee8355294213246d887d30942319c63b850f00d15286193836505761a14a4987db0e8e0c040f687e30f360d4c1aa83510272526c64a8b09196e282498c94a109ea302c2e2848127c62a42a50c95b12b21444992545f866a50a209cd4930fba4014193866b0d0a0aec99d945f0b3a04e2a4fc4ff189152763bf866522c90ee6120820087370e6c1dc51738ea640148b9549b8d660cf417b83810d661b641b9949989923ceaa4bc685189e0c9ca4ac66b0d3d524e3359164a92317ec238548f8c7e41e2a46c63320f1522e24085c50c154d962f89364a91311fc6014a838a0a2a0a902c5672409472e3ee87db0dce3e248e5548788f2146a8b1c5fb22c5521627f9160a2e745cc27054838a4a172ca3f548198aa4c24530547f8d5217cc11d87a8a60319b4980547d8d0a1a7a903c669240d2af62408abca8f714143fc546f8be21414783541fa8de142ca0f547982060c9c18148058eae20143aa8797094e142435e94778b321382a3ac4ff20f151ce192869e9f2f14147cb54718a0a11fc28d546f8be2142c35e546d8be2143435e42618be651b212cc25904c216f2a36c5f114b119162fb85608a5714941d68644857b14ac15e86f8a8d70264204843a8243048408853cf8cd64f3a988c40709ea4c42a34c2430551151e2ea86790a8d514e251858ea8273f2c88b53578a1e10349ab9412a89317643134fb98bee51222c7d4530b1e16547dc8fd4a8cf05cc133501fa03e0532a0cc4f5283151962fb9100a8c719ac8c85461845a3efaa2fd0050946137c2ce933a8763123c1d88434a8bb15dc2fb85d5246e41f49b4d0b926d115162a292b920151e362f6878ca8b743047e58ff8a8b3049408854498baa512288cc5e52231515e11d87b8a8ab0b3c1a4536587f24d92867c66b219d514e35187d30faa1ff43f991caa8a3144c915544f8cfe40ba24cc7bf093242427f4c6a70d6a1ffc7f487fca1cf439c86d53bf8d2e4efa9e7c4a1279d51362fb86972201512e3ea879309b151262bb86268f7317d41fc87b8a75b0ff49d654478b6609b290fc4f5243d472e8e58fd4a88b0ecc1d3415182a2104c279512da00a1b9c8969344a88744043c954418fe6440634184a10f121dfc260910127254c8e27a9322a87f1a548b4543d82a64362973c0b925cd11ae1ce846b09e54f4e9e987fe8eb3172c3ac543b8b7610442099283004150e6206851109dd50de7738f0e8a8f4d442a3543587d611b2a19c6df0d9545a636791690da5455611a829322a94df69be87fea86300bc01682f2a2d317e436f475986420eb433587590ef245a40e582eb01f212ea9c0c36f2849432e86586b8a5eb17dc97a473d8a4e17bc0f7873c88371d9c3d585250b964e0420d542f848a16f297ac57725ea1512a16c7970fc150ae1169138a8531324790515b8a1642627f4c7d5200a456a2e3c5c71fd14a6694c87daa84f142488254258be63faaa11c69720f950860a992f69f733ee43f6541f89324152966c14725990fbe1f7925aa83b06440cd8174a83709bc0df8fb4a83302840bd541782a6454aa0ac51327fd10b602f842ca827143c7ec52c98d2a0dfc9645411803e092aa07c37f281b1a54366540b8d2a0dfc83f53598a260df40ae9358a813144ca03c14925ed45c6335917122c95016243840308713f060818fc0a807121c201910ca8030b0c12192dd0f5e076482753ff86fe3dfa9fec3eb077d4fee87091649f830c847e053f9834a1b140d34c5389fa314c9ee518f81ba04548c753f78a2a4a9a9fac0dd231d46be8d79164a7e711fc675c4fd19d54fc686b93dca7df1f2c3e051af8fb612e634291ae82731ef409c813b097146ae35482bb0d0a46ac8b253ed858203fc19882eea6a717f42ae506b8d520d9415d868522ca35e48d547c185364d4a371c37f062d14a63e084168973128c335836505761a148b287dd0fb61df499d8747097212dc294852b06020c0c01c86e3022a41aa9f5c51505414f8e14d93e2a7cf11ec27e93e6a7d349245c753e78f1e1f829f2c3910a414f8e2f4860aa6a300c4017854c8a8f4d442a353e186fa4f0a9efc0f9036205d29eec4fd213145963429164a087128c82153dba4d2437a9ecce83070a0e1c73a5015853617a480a537389424dca9ebc2c121994f562b39392a7a71de425953d183da41f29e7d393275f4ebc25953cd8ef219c49e5c3ad09654b662bb8ea282b319441648379266e056484e92d8a79303ec3898774a78f049481a53c59d46187c04e53c3828e454a9e0c5b50cc5400e1629002a77f17fc2ae53bda5c6198a9ddc40d09dd4ee608181ed063d4ede7788ee8a76b176c21c53b38586405a9d8c15d266d4ebe2b383a90a891dce09b937a8dc31b843b953ad8bea1ea29d5c0410086)) (q (ReplayFast.packedGroup 6 0x24645f989e507225004a3785fb183d1f9e327864d0fcd27be3278c9b0cfe52ec1aa835f190226bca1e89eea1c30e3c3044929804a00a425d47e7a87a449c4df475d85223f8a1ffcc812416320a1d7c4a30fe61fb43bc901d096641547c583dd09060ffc1d7458d908629fc33c86650c8e24a436f85f921c20d543ae80870d621f741c8869f271e1a046354087836606d42518a7f0cf20b44332864709f213f48b493e906c6524c3f187dd1f921df4373912d096e39cc06f85930b1a0e4c07d808705151d7636f85f9208e314c27c916906c60d7c9f49493064e1f8c3ee87e50fce1ed437386eb0eba43b42908397297e11e414886290ace40fc80c89aea7d340649f48b14a1c329fc1aa90e112554e1e327864d02a6405c2dd84f2a1c324a436f85f914fe19e43238c27205b144c80c4c27a82a502458a8b7d29264384876492b8cf24f845db492994fe19e43328647184e425c495892920fe40b41be8bb6a05b191c289902c9257482c0348513190124a6641892b125251445e1509786aa29fa613ca7f0cf20b443239097184e0d549c34c2789f213f40348fd9184d4e1e53f867905a2199435890470fba06cc8b28a811ce6170c5b08bc306fe44f284bc6650c8e17e481684f90d62411c3cf87dd0366146c23c8355150239cc2df8391270e1892540c4a30fe61fb43bc901d096e45ac7c580df01f601d453dd0970e1d288e793913f1dbd210e53f86790cca210c53d8a810d02525c1aa8a23259a28e2a5fc5d70bb226faa4bd49306da472a421c67914f629fc33c86470d02210ca4b837f22d1525e27c837f292e0c8486a94bea92f193c32383190206525ca5fc51314e1525e27c86b10f0e4dcc53248438cf2210c3f9877f2926288a421c66514fe482c33c90ed1faa0d7c2df931f06aa29f44218a4912d628e42fc9400a4171a042e1856d24153c26a2193dc94ff19e4a608ca71946313c323949714fe52fc651904d0d9a41fc64c8601193e1604614829b0ada11fc7bb8f6b1e120fc492554978cf2530465386df0bf2328c62794bf0cf2328c62794c1194e191c36985130a2a530c6428c2916c64f7486b9496a98719e4a608ca70c8e1b4ca618ca3189e144c28a8c8518da30a4251868327ba3f043c954c389f219e4a608ca71946313c3239169297f0dfc1be94bea98319e4a60850318d9530633c8ca30cca19fc53f93810ffe1dfc34f85f307223c1a7e0c6650c8e1e243bf84c31f821a7a3dfc50925e61efaa5fcb6302722f1aa5ec56d0ad2328aa3acbbf174a2f1c8218b84a1cb11ec1fc90e4a56b513c2408c96a22319c433f911097a30f9c1e74bcf85361e925dccfed22f61ae43cb863928e91c1e38393e2975b111c7244b9f87e64ad25bfc3290cda1a7258bc47b0a02146a51dc5030d1240ba200c401001126be5d68bcf162e2f442818689173e12843389105177228ec3bd87ed09660d7c86083a9135e4c8c5bf4a3b962e2f445d686890a063e2451d86b4979b05248ec4b918a0211fc2e1851b0fde3f5258bcbcf17222f3458b943f86fe50fa5e6cbcd0cce45943ee86e71faa2f343338bad22ca1f7480285910b9e2dfca0487bd17712e465e68667175a1a0c27c85150a262e445dc946d0f2640743bf879d0d3e0e4428e54bb89fe441233bc2b70cee1f4aa5cc4ff20361ac43fe54b79f124e028fec68b23f928ee2f98a3aa96b1b6431654b3844252c60e18200a0d308348344e6f8e361cd473754af80d6029aa56c5d729571b6431354a9894612caa53c7f30efe524aa14c2f7066a0c9c36c9428a1c71a9c86284a721c5002600487250279528624385fb206151b6253850720a91eee280851b0f761a6aa2ec6d91e250ec620283b0a8a30df4a284fad8d5a3eb27bec36f1ef93e5627f8f94a85f1a24a3654058bae50120acc5b702b13f7633a8fdca61719d498542d38cda0b4a9e7c5670ad6157465853af8ace15ac2ae8caaa6a701742c553478bae189a96cc69326a548261fb83c10a2a4786243846ca32b1e4c9ee50b5a1724d1a835d0b90abd407e23c84870a36140461d4db1a00a1ef20eec66b0fa607726d5c7790efe4f3a3c2c785222d1db62b7876c9b1f0eb420b49fba6ea1ab427a901e922315dc2a447cb8ad6433c85a90388f0b15ac2cf452987f214a220bc47b082d178e2b792070f961db2181c5e30ada0c0a3b6c5e708fe181a3a9c5e30c0d1d1e1fc876c8df301bc8f0459fa1c240e2291d1170f0a4c22275c0a104cd0c0e904903883bb1be43ee877b275e40e209cc32706ca0aec34294930fb61d1c18081ed06060d4c1aa83510fba04e427591950bf21aac33586a909924b642cf81dd1b6246ac2508523233d07762cf86a905761a1433584eb0272524c3ee835106aa0d4c96c84c9064e0d943ed8747060207b418191950bf21aac0ee85238a26148a0eec59f0d520aec342866b09d604e4a4987dd06a20d541a992d90992465417b89e1094250243e9906b0a4a149c360917113ea27ec1d485d508de0774a2e45238bb2148a2cfc4c906aa0d44193866b05ee0cd45758d6b094246aa291c7530d524c6448884a10fa614942cf85231b560d0c28084bf026e363c97b8043257244c4614892d081a50bc3e749118206245448894a7093e0524a5084f2a94f1df425b94a5822a463296ccc6715e227ac8ed92d90fa5528e0a481a6a5b3) (ReplayFast.packedGroup 6 0x38ec0cb81748a53106c65c8a8f06ce137e9f08bd888372a3c20d837706ea2dbc9668bd88837303c64884ff17c62f640438c5f08362a3c2f98c0f1922137c61b86d50c961924294906d048e092420184a312a2254c332864f0c9a31ec34486bd0f7e1ffc09b87790f12448c25b914509820ea407c8103078203dc8c444df89461a94292850b07fa30fc3d485cd140a090c9898fdf026e137c5b74c3f8a16200435e868b259a2dba607c52917c6303c5ec4c2b875250125f1ca8f0be61acc62f86d5010e19943268353140a14a436c8be3090e30dc28287f90ffa40149ee8c91183f05242784be3814217648948c9109461aec27f88010ffa1eac802915b09b230dc2c885fb280a48143124529810e301c2e58c5f075a106c292864d0a52324427f904294eb1324728492b8a161fe2294cc070d4a2f3461b85f108f614a220dc41b140a08d454744df89c21a2c979441b951e29d45b7868b04762f6498981371f860d8c36a85d918be24ac64884a30b42166c11986a5010e192c32484df283e106c3ca4a7584760ffc5ec441b883630dc8368c06925724ac5ec864f046643e2495c23b151d1b5649586d518b2179453a9335010e317ca098fea94eb24ac36a8c2b188e0db45a18a7506d22e8a53ac15d09991b5636a8c2b14ea24ac64585e5010e30fc88b87ed1f123fac3448c6494eb29d436acc1f09f2193490f8c1f1256140c63a808712561acc36a8c1f188a13e433c8c5117c6124c1d684811e8e05242354c518c9a10340a484f2988b24ac2828c1e987f307c495850318f5307e49580870cca31446228c1f180e0eb463d8a3b09424f4a60fcc4519023144495864d187e30dc60f88030dd6320c90f4c3f990224ac35986d5187d320e2889471186d31160438c510b8239cc4958c510bca1fb47c4901b0d6a1a246224c81925631442f280870b8230ac6488e730fda3e2480d8a75985624ac1b78a7494fb17041d68a7d21d931460438cb30b9224ac73987ed1f1231446188ff918e9314649586b30daa30ac6458c3f899214447ba4c2b925630ac61f8c59184e31d261fc92b09fe31444958c2b0cca3e5461f4c51985624ac2f286b10ffa406c6138c4586de29aa615c92b0d4a021c2928c5f196617042f284ff185630dc1fe847f27ba1e543b8879b0f521f5c5474c2b925613fc65985e5188a32b481e88010f3630aa622c5ff125613fc65980870b82317c25186471966179454790b106de406c40087fd1f921e6c80287c109b2159c2d0936e9857021c2e09037151d309e3449426983f24ac3fc836f151d305e2f2901a8ee71dcc9894c0f8c9a449a5f9c4a31f9929fe23f90f51ce51c1e38390c094fb3fdc9cd4a718ad21d4a495c92b19720d545ed892b1972193c77a835f140d29969088a5d86aa2e8a4f7c6a30a4a4eb43fa91169257021c33286470dbe24ac4f889ef1862316465984fd14af128c524c5c91f99246e251891a93e314547ec49ef810e17040348515099227bc62f8a8f186e11fc80a93dc93df01a428a84f9010e17043238665222e1fd43f987ed0f361de480e89ef0946426452b93050f8230ac2b384b30bfa41342af853906fe42e475d49ef94be303c23f93e292571b7c4f7892b128a251c645945106aa2f4a495c5c9222e1fd43cd892b14ea01a49f1851508fe30824f7c6df19663244495c51300d1246e27e8fcc923317fc0ff847308da02bc89a4843879248da2c9c50f0fcd021e33c808714fe164c1af931513e5164e33c808714fe0d545e2408794fe19e404388430cf2021c53f835f139e19e4043859318a222be1be8fc28b27021c33c8593167e29fc327949b173a0d7c77a89ce8b2719e40439097173a164c9f08c508b27021c33c8a5d06de021c33c867f115e31142c98a7f0cca5212457c0870cf2425c5ce80870cf229fc327835f287a273a2c9c679010e29fc2c9884386aa2e722c9c679010e29fc2e889cf07ff0de47e140878cf229fc04383ff0b8639cc3f68f891476164c53243ff8b26021c33f8a7f29760ffc33c864b14fa17dc42190ed06be29c4524896b26420d5451c48438cca021c33f8a7f0fe61dfc34f87ed1f12164c33c88430a062992421c67f22220e2c35c459394fe021c2f9867f10863fac3fe86e71ce6170c2df85930cca0d7c40186eb10023f248e5869f207252ec1ff83550ace19e432388af212a11e49f248af93e22f0c9cb8c8290870dbc04347e7881a13ca30cc6650c8e434c88085910fe63f521d7c5c31ce5021e53f8355010e1f9c53f83ff0c3217f433c8c271255021e3f383ff0c3217f453f8679075e021c97e93ff175604e45a540878c320ffc1d787e714fe17f433c8665010e1ac43ee93ff06aa459458a408787fe17f453f867906aa021c51c43af8cf229fc1ff86190fce13e42fe86470a2a0ebc739859121a60d545d543afa08e1ac43cf851b018a44bc33286470fe60ebc880847f182d1f9e9f086198cf21f9c30c8a7f06be4c5c4fb47e78c3229fc33c837906aa2f2230cd3c30cf2425c5e4458d8c3216f21ffc58d14fe19e432783ff06aa2f241af8ef513ed0ffe421867914fe16344f7866507fe0d5434094bb115e22c45db836f201e472c1af8b7d0d3e26b41908391262213e488843ff8cf229fc421858d13de1a04a5d866527021ffc3fe877f0dce1a7c8768e7306be16fc3f383ff1236)))) (q (q (q (ReplayFast.packedGroup 6 0xffe3cd90e086030a640439117083619fc14c87ed1f121ad42f9830106aa28cc9668a1c865715cc28d851d018a120a180c41b0532021c2e4867f0cca0c0435c8e730fe61dfc3174301810e0a642e487fd057f1b9c739429988361994912829914560a6420d867f010e19949c087ff0efe0afc3f48b6a857f106c33f93810ffe0a640438f7d16da0c043238a5485330a64323808708360c04195836923021ffc33f877f07fe17cc4008fc90d661994327869b0d3e159c19082bf03da41f42b190a906361b5c9208f7487ff29b488089130f7d0afe1b4838f1fc50a661ff8c7107fe24e449e841b06560da48c087ff0efe1e244008fc9060219fc35280870a4a1994327864709424e4c9c793730faa416c2b985750642040c15f8a850bd60c6c083823b03da1c7414482990ded0ffe20d832b06d246043ff877f0cfe021c33287e88657106c33f80870cca0cac96689af0ad6480c81e432ba59a106c19591810ffe0c04043864714823df45ea946517650cae1b792cd14810c0620d867f06024e0453043018656298c2eb841b0cfe1acc043864b0c92191c40087ff0ffa3f243a59005167a159c2b58c550bee41f4a5681ed052208841ff8b452966526c1b683271f5a16f45d2830118920fdc32184e1026e4b0a1ffca610be60dbc3748fe313aa0ffc5d24b3d8ffe1dfc590c41b0cfe199434d4a638836021c62d8f7d14c12956a328b5294a340748834a4f8a4a27842e68a6c8bc319345e6432b8bc2311c20d867f0d4a021c32686470656293c0ae931323b2098435a880114a2298c52a92cd1659295633f82610d6a20043d586a50a4a3f748a490cf0ace29545158a59276208cc9b24a6382ba4c4c966899e94ab1a94374823503da4d94616907d186529462928beb14c24c0c4ea91931821293e19585e1188e293c9668b44949f17846238087149e2cb48218b5a949f4b34195c5e10cf20caca3a8a4f0656106c2f0867f010e191c1b486b90ffe1dfc5288a5517fa15ac81c4a558bc2191c043841b0656293c1b4867f14a2292c7be8c030d721ffca328bf094a319fc35c88010f561ffc8a490cf2196323452894652196319a528cbfd2196321a527c32b0836178433f80870a4a2fac5d28c490b960fec3b2c3690d721294400432b8eca106c33f83690d7220042f080870a4a19345e6832b17d630442e583f9094b51fc530432b8c9a2f3420d86650cfe0da435c87ff0efe1a7c1958087207215d42b585730ace244c40186eb10023f242f082d10c8e146c28e81b5072a12946018bfd17ca41f42f881ed1fc6292a252c7ff0ef220043b385cb075a363c89184a48ecb1784043864d170a2e942e58bcd172e1d946c745e1810e178488b4a21a2862dda2f0ca210bc2106c1aa867f0c9a1fb47c486b5179a28c22f0c41b0cfe1934323815d23b2298c3f987ed1f1240f435a93810bc217c452a8a4f22022942531d117010d288620d8c470cfe28845318b3d16423fb49c08a1c967b4b346284a639442314462392cd16792886628841b188e19fc8828a21259a2c92510c41b0cfe441433280870b9243b48b087f306c60dbc5108c0914c53146043841b06aa172433f866518a244148b0836f146d31465cd8b770cfe3fb48b0938106d228ca623c41b0cca4892622c36d22c11d963b28f968b9b173457c4a318be217cc5184c3987f2520a604c41b09423f02494c0cf055d244e33f944f235a481a252c92912261bc48338711075a4f2c25d84a501f52f8e36c94a08f7f17dc545462f8cfe18bc888479186da1e4229dc5f306de406a294c1030351106e20d85290cca0d7c29d87bf262a27a47ca89de8f7f106c29480870b92193ca1e9417270e274c4b6836309f239cc2f98fcb203514ee20d83550a52021c2e48ba31ce61fb47c48a3f27021a245d845298a52106c3278c6117c6281c62287ed203a14ec61c93dd192650f436ac35517b514ee62287f50f561b542948be3140e106c04385c90cca192c32487bf20da1b6424385fb0bb2189484d856704b630ac29d47bf8a52106c63080870cca193460487bf179a324a622c529083631840438c3f8b9239ca5f1c35f08352a067c5879722f5297e2ec93131f6204dc1fb9344898f4ee4263452988360d54294864d14be2a045ca8bcd17792a062948647150248446104a818c8e1b542fc902c94bf297c29480870836172488b87f50ece363c9f08bbd28122e0a52fc5290daa17e43238c47205a2e8a294c0870836172435185250a520ff45408a5f17c62e8c27e91170fea1fb457c901d13a64e8c26e4be38a52106c04385c90cca246a52fc529010e106c2e486651236297a540c3550835299611d93ac8f7f445c3f9877909464f2a294c5290836191c532841b06aa106c04386470a52445c90882d10cca2ec427d92fd03662a02294c41b06aa4f845ca441b883632e426f86d5083632e4547852918be021c29286650c9a1aa43df82bb17c632445e68c3718f6128434887d50f422c5ca048c0697c70aec35486d5083632e462f80870a4a19945f18c7a981f128c25b93df0a392f8e25186910faa1e4c99d8787094617e427d90e327ba1ef42608c07241230da3dfc23b0d5217e462f852505a22dbc1bf924927fe505461b84f9192213241fe93dd0bea128c3ca87930f52410c62987790b9a301c0d881b3096e28149fa80f90142) (ReplayFast.packedGroup 6 0x51b23dfc51303951eee34183c30bda154a3d6d3e1039517ae62a90e729010a6620d9117293a1fca0e5c2990396318c20d80870b9217ac332920d18851e162fb92368b9b14942e647738d52515a321c6810f0914f67ee87ab0fc640e431c90c2882f070412541cb8836199420b85eb010e172473987f30efe1a6c3fa87ab0a7a072c35083210ef218e425b80f905d5105e14c841b0f5a2dcc09c8bdd082e32542f580870cca128c8618c0b0c86192c36c91650fba40143b993dd187617ec84d94a1201a24a23d6c6430532105c64a85eb010e199425190c318161eb43ee877305324b345ee80a106a628223d6c41b053217ac9c98c7e8ee7128c802877d27ba12cc6158c3a882f193404382990bd6106c20b86430cca31fc9c987dd0fca1df437591230752407c20385d721911da636c862a882f302c5e685cb1fba0eb461d87ad0ed2105a2cfc59f1ce5190e04387730c8617ac14c8c790f761fd43cd8a6f0b921f023ddc087187e1dce321829918fd190e043841b053217ac9c987dd0dce190c2e087e30f3639cc3e08a908c8730fc65b45eb8836021c2b782990bd61eec3218c0518ba15d463c45eb8bd61eec321808708360a643df84e1222e1fb480e877307f61ef462147bf8ad62ffc62b8773894643b49e687f28bd7190c04387bb083615ac14c85eb17fe315c2ba8c728bd70a642f58c4b0db21eec14c86790c8e17dc2b3855d1a7e41f4043864f09923d3429c8ebb1f7650f452a45eb8cf2191c2fb85670aba34fc32184e1010e1eec2e4841b05a219941d68e730aea1fcc3bc877f25ae1b642f54643810e1eec2e4841b0ad6159c14c89390f7e1fa43218c4b191217dc50e8e728c87021c20d82990ace1eec3df87e90ee615ac62b85f70db2175ca508625182611e427e86430a3d1dce3f480870f76106c2b58299149a17ec2fb8c2f150e172488b89ef0fda08d411d901d13fa1dcc4d74a4d8ace1efc3f487bb010e445c50ec7f70dd61b642eb862508f214824fcc5d70c961924243906d280a18a40e1807b04b6092a3f4c41b010e15bc14c8c5d0f761efc49c8c8f25fa31e23dfc939010e1eec2e486a3083615ac2b782990a4a191c3df89f918ba323c61f87f50fe61fb43c4901d143a4ebc1e091d718f11efe49c80870f76172420d856b0ace0a6433287bf0db252843f48a4d18ae246c6174a4d88361efc19385670db20bdc2eb81b10c96192432385f720fa52b431294b30b7a0c7420e8f2505ce05fa3f4c57318951efe49c80870f76172420d856b0ace0a643df8c8918ae39cc3f6901d27ba2f8c61747bf8c8e17dc2b3907d0bae24e404387bb0b920a6433286d9295a5284312829108f21efc52687e914ab0d545d347e9810e30fc3fb86eb204e1fa2526c1ed184a312c5e08c3f14f20d9c3fa85f51f923f8a3dfca4d0f7e4b345ae4a4da59a2d1a3dfc91b0f7d28762ff8c35151a0ff49bd8a6515f204dc5eb9313140524f6341815a9273193460f47bb8db21eea489cbdd02722dca3ddc41b0532318c043856f196e15ac65885f70ace1eec64a8913187613f49ee9043203a13843ce85d7290e1892489d4a118fe302c27d90f28f770a6432687bb179a30ea3ddc41b0532191c04387ef0ade32dc2b58cb10782191c2fb829918c6106c043866518fe1a0c25085010982244c3c4877709c21e843ed85d70f75244e34191028fdf15ac2b78cb7196217dc9e747e98db2307482447bfa59a2cea270c2990c3213845c3835518151d7620d868318111866270875d0c320d545bb4619810e1d742e485fd083619943df87e927fe492427c8bf30c322f7a3f4c0870eba445c3f9877f09c2106ca4987e88f7f021c3ae84e1083630fc3f9877f29261efc3f4c35516151efe323808708361d7461f87f30bfa4ffca0a84f922022fba3aec4e108362fac5c28139165a0dfc20d8beb0c8e13845c28139165a17f415084f90eba2fd49248bf11e122f923aec5130541138614c84e127c2302a270d3c3053213845f6841b010e192c1bc8a4d165e4ca488b8c0506be1fb42fb89c5203a4c4c52f815317ed13861be84e08c5f159c1e092d88ae7529c88b44e18ae6505c27045738ae618bc5f446438fde445a317c35f272e26e22b9c08706fa0a8427c91170fda40742b9813722a515ce26d84a717cd1386043841b0c8e17f415084f9222e1fcc3f69101203a48445ef93dd17dd0a6614c85050c8615cc14c84f9270e106c270867f010e30fc3f68f89270218bc1aa8a348c8715cc3268bcd183618be28182988bd70eb425d8f4d023a49048c68e428aeb0eb487690fb25fd15ce2ba83550ae515d614c84ff0ae90436086831a8aa715ac2a9457594ee15d45fa857306d2106c33f86b3010e191c2f98f7d2702323440087ff1f921dfc59085670ad6321c2fb907d295a07b43ae45758ae60da420d84e10cfe021c3238a770be63df49c08c8d10021ffc3d58fc90efe3f748678567190e41f40f68c671fc60e3c9c745738ae615d42f58a768aeb15d42f5c4ff053115d62b98a37259a106c27082990cfe19942819497169115ce27082990836021c27f85030ae630fc63345738cfe52dc3f645639f121ada270c4e1053219342828503179a3032270c299293e0d7c1aa841b0cfe021c270941327011386519931512c90c062fd846c8533106c14c80870b9219fc3328c450601)) (q (ReplayFast.packedGroup 6 0x2efc09c8b5a836713ec7b684f721420d140c68f1f07223a72087c453083603840438665021e06cc64387bb184506ce08780e10126072c20d80870cca06cc09c93e1135e1eec5cb41b38366043c07084530a46024c250841b0d06072c04386650f764f745b5879306fe3f020d9c10f01c2114c29180930942106c34181cb010e0b443328c2d167215ac1bf938d0eba1f743ed87a10efa1ddc28e9463098606cc9fa410f81c2114c29181cb09c217e404984a108361a0c043864728ca1e4c3d0810f27ba43cc26c851b17ca16441fb84790bae1e049f083a9172e10e405083531395043e20d80e10126114c29184a10d06072c1688c23021e1f743ed877d0eee130ca31811527ea04e49f08bbe821f13840e580930c8e106c07094650f422c5c30c85d708a6248439f85f927561994327864927264e3c8b2856706422d6c96c855f06fe0c640ff8a77021e3ffc2fa855b0466146c28e847907164252291c4fb0a02308a270c4530836038434180930396021c33286470dbe27c429b8c3309c2323429184fd0bfa510a29bc5c10ade178c90393ef14b1148e61993dd1919114e0e5864f26b2114a270cca90f7630ca229c1cb0a26138430084530a461b7c964452388360384049808709921b7c8fd852289c3114c0e585130c8e50ca229c1cb0a26191c20d809301c2021c33c86650c9a17e49ff84c9179a148c28087bb09c24394049841b0c9a114c4d78139243e2ca2229c1cb0bf2192c32387850aca114c30c44e1878234fc27045238a4604e42b98b968a472c341aa8b3889c31a0c7a5815b0f0e1ddc37387db187e4e4c2b3853929263ae48358b6a88a7070c7d6439788064782195d3f129250a66340868516d50386229808705320e5c0e5832b0bf2114c0708093010e191c88b87ed203a40b49088b4927ba2cc21cbc08708a6024c20d80e10ae60d54588432b81c2024c20d84e106560e5c5a7432b810e106c229832b0bd215bc332829b1fe513860e5837d03961b7c89e445388a61b7c20d809301c204ec5a9832b039613241b584e106fa3f0c777829313c113860708b530656106c04384530396024ca4987e30f6a4c24638813b0c9e191c30f907d29660df41a344538836024c070813b03960df489e439782722eba195c08714da024c61f87f30efe038420d866522ca287a173c4e1165104ee09d8b5285cb2db409c8bd4827704e45d940e18276038420d80930396021c92482e50b9230fc32187f50f360b9c28993e106aa2ea2173cf7f054217e460c876d18dd0b9609d80e10396191c633851322d1078e2fc903081c3024c0e5841b010e191c07084f909fa04ec15092a70656190c60c413b86fe072a070c1cb06fe024c043866502761de4070863b03c6295c536809327ba40743ce87990eae1e541fe8665010e295c82186a703962fc452793e101422ecc607836704763a920f1c13b0126106c04382d10cca0cac251877909660eac25b877f2086172488b90470d621fb408d879f0f92407428d916b09b2031406f859901f61c543b184830ade18241ca86a08277024c04387930fe64f7461f832a81c3024c35381cb010e199409d80e114ae4f741fe879517664e7c52740e18c9e191c20d866501261dfc34f8321062e021c81c85670d4e149425187d50ef212dc07080f909660ea4903904303960b441728c1b05ce4e7c0f1432b8396492460d413b8c9e191c20d866501261dfc34f8321062e021c81c85670d4e149425187d50ef212dc07084b30a6e0ea4903904305a20cf409d82e518360b9e0e5860118ee27e45f842e5894612dc08e90430d621e7c9e4832a8277024c35380870a4a199452b93dd0f2a299453640938396021c29287ad01261a8c2e4813b222e1fd43f6901d05ca49241738397181a299452d43978396191c172837f22d213e40498087083604ec88b87f30d06129c7e042e7971251b45cc42e58126021c20d91170fe61dfc3d6866505ce4594587413b85ce0b9409d87ad03962e845cd8b0f0bf25052172c41b01260b9409d80870b921eb40e586650c9a191c17b82e717422e6c5c4851314660d7c4d3940902922ddc51084f30fea1fcc29187670efe26bc5fd90530116159c9bc90b920f90ba69a786d285cb024c1aa82e485cf0d5404942e58f5a19345e68b9a8277024c04391170cca021c20d80930ade1fd43f9877f271a296c3cd92d28127072c0498c110f5a2e9420d80870a4a19943269249168a2f3462091db2355024e3d68ba502760d4c049413b8a023102049c7bf0396021c20d864722d20dfc5a283270bd6443c36f89d50bb21eb45d28a6106ce17d411d86a90a4a199432685a318920ff4049813b0eb61dbc37983970b962fac14885f50396445405092fb04ce0f0417290b908a609e4763413b8efe51f2049c64d010e106c3d68ba50f7e191c0e58a6122d20dfc5a285a318920ff44ea85f5012604dc3d387550f2e1372049c1b10576106c193868506ce08ec1688747082a02840ba82e705d2396c6e68eaf072604ec049874c8e8f13dc79182e702f1168e15d868506ce17d411d86a90a4a1f040d8921f02922fac2e583f90e8e168c052874f28f2069a3e0c525243e2fac2e5877308f641023a3c5250b961d1c22847bf8396145420d80870a4a31043d68ba50cca1efc8ed91ab168a1a0c62484f9039630441bf8fc10f26) (ReplayFast.packedGroup 6 0x2a166d185511a9929e6296853109ea0ef2537cd110aa23492531ca631b75299669881d31a8d296e29785332479056652d815893fb21f41af835513f9296e099812714b5298e6a985511b2d297e0998a5ba58a0ce252ac8a3128607bc42a4a4f928a34924f7c5b70cbe27ba429c19b202d0d3e09385b70cbe14cc2988853145a21541b28a431fea0d3a51ec3f5147914f633a853c949b08c43d64a3d845e18ea510c52d0a661f1250fcd5912530e4c68c47b184aa330a3b4c2571991049e36c8769024e36ea3b4c9290f6214b429782310b0e0fd43b48a1da50e36ca3b4c2310f5a1da2504c35117b927fe1ae835515751da62d685a70ed127f62d685b50cbe169c55d887f25ba2622494c92913fa1b646b049fd9252049c3d889fd1a4a187c69349fd872235c430f8d72925314bc2998929249a24a44a386510cbe27e60c4831692531b643d886510cbe27f44fc892893fb194432f831713f316b429685a70a5e18ac31383f3044a161a4aac929062d25362968533005e089c83281e6926334ac29c8d468f4f093415446d58a5e14cc92641278ace1ec44fe812702b31b646d941278a5a05643d8856713f2251c4a681270f4e255449882a70da925562d685a707e21b6431247a78a5a1ec415286d586be27da0acc9f91a5e25344ff81590daa197c296852f0c960bb41ae87a68dab14bc4aa85ad0b6a197c29685a70a66089c0f3835525ba26ba0acc94d0ad614bc4aa81590da927fe4ff87b092ab25042b5895493ff159c4fec5a70b5a52aa4fcc5670b4e1ec42d694ab129a1b644fe852f13f21ec42b385a70b5a189406b822d13fd280e1f5925a93ff1ec42b385a70b5a189432f852d0a5e192c1ae87a7066250c403383f11b6527f63d885670b4e16b436c8625045a14b42978533193627f46cb85510406354a4fec6510cbe195c297864b07ca42ba4fcc9430ad6255a4f7d2db202d2536296852f194e32c42b58cb8928f14bc299924d23b925169328d0e927305b40b090aa9253062418d492185b234e23d8c6dd0f611fa602c80510ca2197432f86570c9605bc0b290ac8f6314b429785810f621fa46dd490982e210d2423c6510cba197c32b864b0312060c85648058a5a14bc02f805d0b091fa629787e90ade15a465747e98a5a14bc9a48ca48f97355468a838f1a251f1611381e68f83349494b8d128f631b6c296852f0b0214b4650852f0f6232aa3dfc5b50a5a169c29883eb0f6f10ec1de40ed81da483a3d8c28d0ad636ea2aac6810cd215ac87485548f5b0fcc31d47a7960e2bdc2b58afc8f3b16ac2d986268f33034c831478587e241823c0c293053e211a3b7c67f09fe19ac528921a8edb37dc2258f4e8ebb3da47ac84471c051cf6206873c8eb7180420184768e9f17ec021803d080640ca376c5fd0d264eaa22bc5fb0b52115c31246cf87ce0fc423643ff8cce170c2f2867f07fe0e0c1c291f687ff199c2e185e50cfe491c83b83ff1001155e2ab86cf0e9e1bb465b47558d021f2a3a7c6cf0aae1d3c27c894f02ba2534800835f287a280a3a7c6cf0ddb13e4281815d1212242c9af46cf8aae2f5c2818bae8aaf1b3c1be87550d9e13e420686010aae11dc0cc86df26ad155e36784f90dbe443c1e0837d06fe2c645d78691147a0d8c4d787f10bde07bc2ab87b10f6e1b9c376874f20f642244d88ab522622f0c88b8bd48d9f13e41748baf0a021b7c3674755975e14045c942e982ba4d6432a866105d11b3e36786d10ca616c430084f302ba2e4a377c5f505760d9434881ef0a6e1edc376874f0ddd0a3614689ff06be32ca2cdc1531f250a36659859b17a6090c1468c8b02a64ecc3aa452b8cea14aa3a5c4410a0211ec2498f5e8e8f0d9479c46f39f921d2c377cfe51fc50a3614684fb18e90a361468aff06ba32ca146ccb3051a0d7c4ff428d851a04dc9898bd30b370d54659428d99660a341b18fc317a60d9c544428d928a251c1aa8bd3058643640a5814f1ff61d1c37786f3196a0a3426e87970fee39cc62c428d87ee0fec1fe8c01186218047f74287851a166c1434747928e25142e485cf0e8d1d5e1498ef28eab0d7457f4747a74e32723a0c4a70f191cf630084768de7406c2f98a8886871424253880522e60d0c3fe859b0d791a862b387c48a6f1a3429b4679810e1ab42da84132779192635693c109e5103e20780af08ed18ee297852d0b0d158e2b187ec8c330a443d246098aca157c1d093068bd708ac0f345e3810e0bcc17782292271172e11a82930e79168e7c4901d094e1424a3b90908a6f17b47f044e180f20082229c6030db9106e043802f005a0bc218cc48924bd0b9e0a393b28467021c02b802f005a015495741cb8aee402c85a855e836717546d5409d8bba0272087c4a10d06140461f87f30ae61de43c4877f096e451434f811d27e90386826907f1951024e2f68740810f114c20d809301c2072c04386650c8e043c2ba82330632180490893f713e2145426486df187e190c3f987790efe448c9c983a90ace15cc0d982e716ae27e42af43198466043c22980e10126106c04382d1187e1fcc3bc94630efe4e3c08e878909421a0c2b9831927ea130a18cc4fb0a022cca119c1cb0c8e0dfc8b481cb06fe043c0708093010e13e43ae87f3187d043e229841b012603840e5864709921384087921124924fdc4f885150366))) (q (q (ReplayFast.packedGroup 6 0x56437e8d090246332414e85851ab11b96022927f049a1e6214ec0bf053a49fa2c2c4691a320b44097903488d334240918cc90376056437e9281049a0a746ac81f1845a035c15986231b15048e684858503e2356409180df02b21c442344123825e06ec068802b02b21ca408a8d8119fa0fc47d781231a8e08a46988251251107c60dd802b01be0564388822d03e203ec08a8d8119fa0fc409141f18a6614b48d381f08b0b342406f81590e22346408d846981f60b4492781f185b634c20ddc1f11ab224a40f88d5902b21ca40dd8d4704221bf42348cc902e23612234c29d24fe342416ac1651b090a762968533049a094c8e88d3083e3056439481bb1a8e084437e81f119b60b54664806b011a0934510829d1a610b56299852d234e34c40dd8d4702b21ca438882db2512093416a80791a12037c07d811b0f32346216ac5b50b4e4d9c21a816b02e2342468c80df15f107c60ac87290376351c1088711007a0cb469881f11a32046c16a802b00ee3fec06d82db01f50b560dd8d4702b21ca4108832d05aa34c2065c0cb20c50cb601e822d02b21bf42968533005e493c0f391a705a20934664872f24fe045468480ed19f907c60ac87290376351c69881f105ab332414ec257251107c60f88908842335fc2968533018e02ec06080c51ab2336c6648d19234e242469881f1849a4a220ddc2232011056638c81590422296a0acc0251a8e00e40ac81bb19fa045416a81f10de20a741968d7e853b0a741f88d80865b031c0628d592856346214ed0df1b0107c6297853107aa07c45268d8907b608361e78d7c83e314b4297820c837706ec0f88d58837706ec6ba829d01860cb214ecd47041e06ec6ba8d4700720094296852f08d21bc41ea829c88d3046c196c1891a3108369568d3c837704940ac8d47037609dc9aa8d5883770d8c0ac86510b5a169c0f88d59065a35fc23481bb0da60834093862906da289a0ddc38d037511a6296852f0c0618142c08d88865b362c6a381f11ab216b41b181590ca214bc7cf8d89065a1b4c36c441b9a32061c66d432d8e661c2429891e7033e35f466d873b0172001445041f1845a05641868d8082b3351c32885ad03e20c2c0ac86d30db2362a106c52d0a5e4ab41fa8d8082b3056408d81bb831634620acc30b1aea0bdc39980250a5a14cc16a820d1b1227e40ac8585037634c4017924f0452079c7e1841b19b602e405a832c883700fc297853101da342419f89af0aa235f423483d2841b08341858d75024a00fc17b80390e66106c69881bb0b0b37540cf8cda883708c42968533005e019c3d683d51afe1bc406080c7065b33248d38d5885ab083c1098d59065a3622106c125007e14b4297805f05aa083410782131a6235646c4894d21b90b56059805f007214b429786f1053b27e49568d8883e30bdc38c81f084230c3c17b81f1a52233f20acc03904261bc2044ca6501120c840f682d502b207c467e918f19da07ce0b78d8483e306240c38d75069e336a0acc6510cbe2552044c1f30112047c08c8d1919fa00fc072818702b1022614e80890b0a084401c852d0a66106c51091a7049a332401186f10dca1bf439881f1000a023220dc0391a6249e40dd8738811316140f9802d042200e42da85b70a5a14cc17e82f919fa35d401f80e51ff629940ce81950112346466d8d09234e047c20d929b24f245322c2c5851b15106e05b8afc83e70c843938ced1a620b640dd811d24e6084401c829d1b16161437290690e6209340f9841b1b1215446be919b07ce36022c2c52d0a5e0f544fc85851b1127e61ea83db0ea3466c6be47278cbe192c177927c85ab0b4493e82d51a610cb6296852f250e362a14ec211163234c40dd8391053a34643988a5513f207c214ec727053a1d441964a6585fa27e617c8cfd031235d2196c3911a322c64698804504220b541c1832d1aea0bf40c48cfc853b2c6469881ed06520c9c5328aff235233f414e8d5913f234641c580b71aea2bf60ce8cda93f30c84328865f030e336c05d8d7f13f22bf258ccb19071e356258cc52d0a66469c6648391070602d468c8d75031a336a57fc32103da040c8ee8327065234c453291a9049a0a746ac83911a322bf46bf80c11992242405d8cda921316d42d389090ab12bf6296852f25de36242b5856f1b16188c5b34585845e187c2c24af9823603ea57bca5b040a3594546c3951ab1295610882fd03e124e60a28ffa91470db450d434f8a5e14cc140834e914314bc29992a9069f08246a34159805a24e2093c12702b20dac0ac8363069d049e09388a1114629545b9441b8c3e106a0acc12702b22dcc09381591142228c52ac35513de2c7a102c52f0a66088410249fd805a14cc298807f01ce0082402d429160d106e402934a82b30564296841b13fa0044026909f10fe040467449fd883627f44ac8b0906a227bc5ee49fd86ba27f24a0ccfb1a0e154467f441b9282215432f89410b6e106c80b8a5506aa290a52ac9411521106e54881590cbe106c1aa92db14852506093852f0a6608244a083811a8a07bc5468355196125062db865f202e14bc2998127041205644a08d411a8a060c1c88d109283049c2978a5503de250496d4a8d935e07bc52149139226318a347c68f0bde0dc49974a85950a3632537ca6f1a352a266d783e11b352a1e296853124b1) (ReplayFast.packedGroup 6 0x32f406e8095097e13e40008399078206d466086510b5a00e40f98cbb031a1b4c2828126812b334c0da8cc1012a063c65d4095817633340da8cc12486333a047c1b5198205bc66840478082081482f894680730114023803880ff1174297853125a101e61f981f0807300e408440778e6e041a01cc71d0ec20f12011c52d0a5e01fa000c00107da00041f7852f0a66008c1058daf0426080c6a740258a5a14cc10d91a7042d008e000852d1a7e01e4190808f0046333c03b80011b522a1c6cd80c5151200e4073841524b6009468686f5256d00960008da9150e2a240478ccf00f20c84011803901ce105403b8d9b018a14b4299806502d24a1437886fd012a09340f382571a71008e01280270046048c65e40398072073c931408f800236a4296853124e901e60008da900f214b429883bd085e333a03cc07700f200046d48a87151214b46d781bb19e235b40478d3f1b21023e10e8077017a008c000803b23de1bfc01186f10e2214b4299853124b60ef40328415011e1f7c001824d01f6079c49041bb80ee02f40118079000236a42968531077a34fc20a81691a1a01b404786ff037647bc6c841bb843a35b20acc2311f09048e6618d51198d047608b8d02807300ec01c8d4881cf048c0004079823e35b203bc001037601e4073925b00ee05b43df40ed8c461b7a03bc03124b601dc3df40e7837600041f6807902ca05c40b780e7007a00c432885ad0b6e14cc2988159004206340c790a30da603b46d64079837601e400086510b5a16d42db865f19c62a1c670816502e2039c92d811d19aa405c3f48cdd08e206240c58cd919ca1b4c19f8c1d088a2e320ddc00107da347a0c9c2311f7d01de2998531007a01dc010865d0cbe061c0c080f682b300f432e865f041a061c07b40e794f240ea03cc001032606ec000925b07d614bc2208fc500f2039c298852d00a20ef4052800102b200c4328865d0cbe195c325820d031642b407b80991ff507ce665844b19a506ee29784411f8a346c22381f2832700042968193037634fc68d41bb8002280c0dd420d828624e20ddc0010a5a14c495e820d014a16b42da85b70cbe14b4297811d08e236540dd8123082a058c0508d0b202e08541088c2d135e0d644e442159852271c1ac8b8e84230f8405d85690dc2120a0ddc1bb024508362968d3f1b19064e0008193041905660b6816f02b1083650183ed1b3507c6296852f03e107ce5018d1c83e3188483841cf861e296a0c9c00107b2064c69083ef08f202ec296853124b60ef420a842f198201ac04787050e8a120c301842d0f81064e00085b5078216b4052847908e214b42988193077a06ee1f6841523be333a0c9c5b50b6e197c29685330c96058c0b8816d202e33cc091910d23a614b429981eb1a760b6c5558ad906b225e20acc5b50a5a169c29887b6824714b429883bc823b14b469f40ed824e307460a40e79b42111c6c940db9b5a364425f8d0280f311242258d8c806b478c0464007809e014431d4001806a00040c581a11a320e1c6ba400199fa00040038d08800300d40008ced005a194432f80e700f205140cd8ffb19b635d4020909d1a8e0d3c17f882e800f000467681f3000d022601e9158800f34646c2811701c600046768173199201b400392810dfe1bec38d872b0e3e041c09e82f706a20e4457b8d651a8e35448d48d3080ff18742c040359b0a00d40008ced0092360203cc03d13f901260969084806b35fc6c3800119da14640b78d18800f093412b82551a6228846ac4001800201e46b280f9043208546ac87271a61000603f8d7f00f2359408e800119fa037409180fb0e2a001c39680c7042235646a389470409001e01b8d7f00f2359408e80250a5e14c438a86f707aa0f64106400180fe35fc03c8d65023a009401f808902b21c540dd800119b600d43788729009234c416c92a501f6342406d8007039e1da4299853100561382024c07f1afe06ec04480790002336c07c865f0c960bbc03c80f90e4e356401a8d65023a0094296853305ea49740f58d471b120934024400182b21c5401f80791aca04740008d31005e03b468480df05ae03ea000c1590e2a064c6ac807f1afe06ec044803f00f2359408e802505b24a9407d8d090002001c07686f100561ca46648253039d064e03c8d6501f21c9c69892a5032634220ddc0bb018a106a0acc07f1afe1cb40ac80c70422356436a8d4682b301fc6bf808900f2359408e80250dee00e46a3815900ca40220acc02500fe35fc04480791aca047437b803b0ea102261ea83d90ea101fe03c8d6501123464546807f1a12037c03c8d65023a048c07d87150e5a03e43938d310a5e14cc6c58623249a0aac6a3824d2351022603c8d650a5e14cc0ac8089249a351a0accd5900f20e3c6b2413380da02fc046412380f20b5c6b2407f80fe0b5468c407fa51601e603c8a1f05aa048a03cc12302b21c44296853300fe33240158079234e34c416d81631a32046c07d80db01ba3fec01f8cfc80ff06ec0ac86fd053a01fc66d806b03e2023203fc29d0266048c0ac8711007a0cb403f84691a32046c39780fb049a036c8408ffa88d3197c325812f1f4640d214ec123017a02d468c818119b504ce1689035026636020f8c24d03e1048e2c284691a32056437e8d090246332414e8d5901be1c4437280fa8b0b)) (q (ReplayFast.packedGroup 6 0x9ce0e6827300a600b402b82b10536383a139c211039a014c02b82d904e60ac414d8ee484e7015402b833a83e7171410886a30ce63f5423e85c50bea0fe40298059039a07c420a84970166002c0588211001a015c3fa87ed0ee21e6c30586070ace07cc2278cdf07821ee496c8273040637920f9c47d0b8a00b4006802f00ae09ec13a82790f72352c6bb8cef1a66080418482d91acd07c60f980b3816607c410841f384220b540f9829b06ba213a16ac1f305220734015802f0f02099c40f41f383e6084210ec28d042f0ca410b421986ba08420f9c05700aa0cec02981cd05620d440f982178dbe3bb20f9c6010422073419481f311721b7c8bc4211839a02cc017803110fa21e441488710b8617a414d82112492215c43a82d703e61a14994835f23ee21ac4058567244508460e68871105221e42e1886108fe4f8c3e486e7075e21920e6c1cd10f20bd40e6887906be0b5440541cd816607340f8c35d12b107361ae805700aa0cec006802f0062213c0e6892d0baa08442a4854d040624ec2b386470c9e4234371889a839b2544194805700aa0cec0f8884f039a0b5441241cd805e093414981cd21023aa2093c2c9063d02ce05982171292049c14d80b312a208749ba88250cfe02cc10b8949024e17cc7be835b270224b443c8801010e1e6c10c421d842e014c02b82b0843300bc01893510a9616fc99542178166085c1028878842f0d6c05988250bb24a0c102824310f207c61a888c0824f213c059c1f1024e085c0598603065902ce1a780b304320d840f885c30bca086414a8127043a0d3c10b8fd70fea1e6c3058479005600c41ac8869080e10e42d593b086b321946138866843307c43018127042e08641ae880a842f0d3c10b80b306b241bc4084359824e08740f885e50bbe170c015802f0062099c9bc8291087211e496a8fd6842f0d3c0598216869f049c10e834f06e60ef41ac839b11010ef61a7835510610dce1a78127043a00c41de8839106220b440382bb0d160dcca299323107d0ef61a783bd06aa22021dec127043a0e6a1a7c127043a07c43018219069e0d7c1cd880e843b1994338866f043a23d21cdc1f106ee44621a7c1f10c06049c196c21906be201a10cc053005600bc02b85df04860ac4135412783e2179419685c3005e00c440087fd0f361b9c1d788cb0902430410c86070cca049a196c1f1147620ec0f88a3b0b8623bc466867109021c1a187c243266d0a76344829c83e30c3c19681f106be2052196c02d005e0cb40438bcb03e20d54453432d86aa1764941824306ba216a187c1f111f10b5e333867310e90a7628186b48423175414e41f1842219c416b882d06de225433f94250ffe1ff43bf86e7222e07c216bc2d701660d7417ac35510b50b5e05982d706de0bd43f68f89284a19fc344890c85eb00ac01790ed06be0d7442f880b048648ca16bc35d10510b562ec908284231a2c3388211292e212a14ec02f00622442108c29d06aa0b5435b87fd0dce43b417b835f05ae202c108881085af0b5c102885e85af00c499142d58d6e1ff437390ed0d1600c41b082d511a24c8c41142d58ffe1dfc3389472853b0a741aa836d05aa0b5c1ae886885af0db4345867128a60ad415b835f1dea202a16ac68b0ce2216c45582b728a50a763458671010e0d541b6829d1156514c15a9430853b021c8454253a05e08ce7e58fd68443128ca0f421d805e00c42ed854c84373fc499942198cde43020f8c02f0062223444885d50a9211bc2b381f10d39085e1b0835910b508561fd90ee84230b0c119420b8c7240ba102c0b3263d07ce0f88875064622520f8c3270652215a0ddc5c30375074e27a8f6c839f0f0c7aa41bb8a0229fa0dac3c302b504c6340856d2071049e2b3854b11e9048e333920c821301ac05a8035295d03de3348552817f19d486140b3810e0b04a184095808200fc3308653063d02261f1839a80ff02c400d80190102020c2ad93a50799011e1109270807306d401c804719ee05c46824079a9362ab2023c039036a011c0b681731a41011e01c81b5008e058c0b58d20808f022401c802b036a011405980010752197432f852d0a6603dc03f809519ce335c06e80bb0172347468983f1234e01e40238d0f149e344416d80fb0e2e074a04ac65d0cbe03dc0448039026205c404a80bb210a367204ac17100fe338a044c039011205c46d44089836a347a03fc02b0a6614c40444039807202fc03f8d5d012a01fc073c0ed1b65025603f80390182366a03fc6510cbe192c03f86570a5e0f9c857407f812a00e405a80c100fe33840da8d1d0b5a16d40c7846c812b01fc01c80c1017e356c05a8ce10daa06d468e80b30ca2197c04a806507ea0f9c54280e7031a0c7c18640e78072030405f8d5b0daa35346808001075216d42d384390a5a14bc6b4894705fa2d7c59483ad1681025636a8d4d007a04c468080010a5a14bc29883cd012a417c0338d69128e089c11782fd1a6a368c542853916bd025600580b080ff490c03f408f80020ea429c893124a60bf467c407f87e200e405f80b5036a02cc66b8d1300fe118424d86231a4d01fe03f81b500f21b545378d251a3600f467b83f1016600041d4852d0a5e348c25f8c6b120a251482f82270e4e04b43c240398072332c328865f0cae14bc32590af07ce333a01cccbf011e) (ReplayFast.packedGroup 6 0xf3a1d0c3a1079522060a780208f9f146477f43e18f9e3dd21edce8107223bb21ecc3d91ed60f6c7a743d987c20f647ad41d783ae073243ec2fb231d21e614f829b12d121d61c98e9890e30a7c14d896c90d70a7c14d89628c8f0e4c1c78e8a810b1aac2fe80850c8d21a62c486ed00cd219e11482f290cb04948f4486180822182427c27b109d21863108021037e0bca42dc29f053620223dfc6ab0f7e1b6442d47bfa39a36e435686ab0b7216bc3df8db5036e1b3c265485f882a13da42dcda71a5214646dc48578b4e16d421c484f84aa0422425ce89071e39fa423c08705c2198a185c30b28b120fe8a880208933243c24c891e8edf128c3b7444989461c2a001c279000511163ae8449088a37d241dc47b09fa146c3d0879f0efe4014a46869e8f1f13f43c7946c90731aa411d85e926624f8a418c5951fd117b62f69198905b092c00d83ca9053129c868946c904b0a7c4b24823810e14bc34b9182817b04bc06a80bc903f14b42ee85bc90371a9c24083fb0c161f24802948f066d205600e80170495204651d8503192d203e293868d09420f0c3e9878702b5202e40584ff0a062762405c9ed09f6278a403cbb509f62f021dfc4030bfe11c218ac03f00820c52044c089286a0efa3f4c2570a721e923ecc97306ee25723e7c5191ec51efe60e8c688f77006ca0847b78bf648fa3d2c9cf0f7e27dc3d283630f6e279425184ff0e661e5c26c8599297227d23dbc7bb135a206c3db834d137d1ede4fa87bb135a1efc4fb90ed0ce21fb47c487b7132e08144b547c1819206923d2c9f313ea1f043d2835513591e9633387bf13ee1e943db4325864a52523e1c2c503cd1f063df89f7132e1f044c0832306da0cd4a2e47c1a7861efc4fb949b1359181627d938d0c0a146a3dfc9f50f7626b49f0835d130119e620886788f770d544fa47b790360de44ed8f951ff227944e387ad8a221b823d2c7fd0dce199c3d289e51f2a276a3d2d143137e206c1a64155859e05541a44799a26e146a3c2c32528f91e060f9862a835f06ac0d781b7022108ce1198a3a87770e7c1dd476980da04f23b0c22d0452099a3a8c0dd25251d2e33f84ff0d691d1680b8be10cbe0b3c371411f818a1a7c34d811f223516562cc859528951cf6071813e8e7701040df86648e171ccc27f90fc814f1ccc27f942c80ef13fc39986b920361e5c8be400585820bb2001c20f1cde1c2c0538003000a01da39cc22705d919de34587330f2e13fc35284a309b216642ce86bd0cee1ff239bc3e508ba4b7a399c4ff1006460480d86b90d1217cc5354709942a1c22398c0f906420bba397c21f27411cae0b781a6806b4acc03580348e53123492f471780f6028a0fec1fd0af6508a29fc245012e051485143a7880a0e9a013c0270052172429f471186da507a29fc66f0a7d1c1e33882048e0b0d741aa8aa8889b038c09e40fba5120b6c396871501f5083634683c30bda141c1fe84a71f7a1132005c00b04191bfe00588468df7002c4f74679801619e237ac00b25f11bc6005912a8dcb002c48c46e38016458a370c00b245519ee005935e8ceb002c7cc466580164c9232dc00b2005191e005931a8c77002c8274633801648d2310c00b25c50536005814c869b002c1a64609801648a20abc00b02ad181e005928e8bb7002c7c14585801640022b4c00b2021158e00590ac8aa7002c855454b80161f0a2a0c00b0fb114c60058ffe89c3002c3e744bb80163eba25cc00b1f550086005802080cf002c0334273a60209cc3ed42cd8016196c16782cd0486458a25ac5371ffa50ba24bc5f10d12140435a8f9d162d041e08c810688d310543a5446189f64852087c66b021d072e2fb81ca889f173c38343438d120d0a217c67514ad106e33487ba881313fc5dc43f18ce2246a1f7c5b10c110c662018318842319a410843ed8a06444a07dc11501f50f9e06f929287c702dc94d42e986fa0ba21eac50f0e790ec62eb83b0879b021c9f643c5810e44ca1dec08722390e6e0438fa88713021c8c542ed810e0bb2179c08705e50bbe04382ee86e7021c33d4359810e15021a7c66d235d0cb6456939c86071a0418142f58bb627ea178c67128a50b662ea93c485af16a4a1d42d58d4e4eb2156c5d525e909ce33684b8843b0e2477842198cd24c3a10bc67f20ed084633f930c81f7037407d42058ac643020f9c5a50b5211c208fc11f0d3d07c686290bd0b0507a61d78fcb1475073604382f08267021c7e3412d84aa04ca05ec00b173d01660968fd280af0f0c8eb4055817a4ada029c481218a13ec3c7403182323c72017c4bb0c6612d2015c26704da07040f4400d80361024a3592550879002e102805300ae0734158800b0422015400688cf0056207c3c0833b04390036006805300ae0734158821100aa0a6c1ae833b042e2542015c05300ae073415881f1005600bc01880590bbe09ac2dd849b087102ce2238f5a805b38147a182811dc1002e0f8800b0432239a005c00b001b0864427400b80a6073402b800b055a01640f88415092e0844016802f08f600341498e0f05b63aaa006c00b039a207c0f988248017002c0e68949016608441ab93a91165002e0298059039a07c420a84970166002c058800d005e015c23e82731a6634dc6f182d51d621c0c75382b104f23aaa16ac5c504f609fc3d287b90f8d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x894a5844758c5a11d431548a193de302a429c5a5114e11c23e1c8810f851a7e33f91ed0d3d0d1e429834684432dc454688a1044228a2145c5f3051509ee13d8ef31d7e0a046f44b3b80d64aa256bd29d07c125262d590868007394c76e8f251e0a000c70047cda1e21f3410448718cfe1a2c4a440bb90e20a32018c03101763e42514cb3b167a2b8a505ca0b065228a24a4c68716d1228656b894911412d066ef8e711c423a1c0018e7c930b03345a043dd9d2e0f74748497592ea25ec4c2813912e52d0622e8b4088cf02c41258466968f0ecc21b4b43931213fc4bf48a386d2228a107c20f0ded260e5308a2b02722902172c2e518b50996132898296830f9424d4b3d864e2a62574c4c91d3d046608c906695ab2a6c1938ae89123224456a4ad792922b5a21fc3eb087d00ae2ef802a96770c8c1948b42966f13f47b2476b86460ca45a8415d82ba4ec22c1cb170ed6160a3d9c04f009a0cec18a475785561d5a0dac68d0369131e330849f07861a343c487b3098d2cce23f88108b2311fc3c74123a71a048c3ee85911b6118be317938c9663159c1e092d9135d22ce23d94888f0b19b43c242538cfe199c12942d385a61ffa304c379116505760ae8608965f00f402183de9643144457b4b199fe23fe24eec29313b92a762b6832706d64cf431a904a8eaf0dbc3ab4a8d951a2a741938aee950b1a245424aff8cce19cc5744afd86d617bc8aa4af9866a3c4c546c32915192bde0ae867a950b1a2c5424abd969230f409c8c64951b2bbc1918b5895130c9c58543e985460fa42d4413b98f604ec620489b91364d72044c39d01110f1e2bc83c68d37199c34d4a87824a03ba451c36f11452a1633f8b50950319c43338ba294ff3a8c5be4a79a9362a92537c67f28492996148944894b73ecc1e8444386d21e6c7e4823b05364f8ca3f8443259d295e33691b28a6f50143f88396898f131c29b4a2189f20d8c459c15d0dc348b4370484b8bee1a5c2bc92eb07ca4b2a1e3c3c7277d1f56160831e8b7310744aa45b18d220aec3ea40b99442212a001c0b9000516a62d485b10c4916be2d785b908e5115e22b949087170e2c790435983820d6242bc0010752215a38fc8b3108e099a387c661074d016e031805b09350f861f08e9e8283037c1f3833f0e1e1c7c0a0457f8afe15f4033406d80da01bc6df412d9cce3bfc6eb8e1b1e3e0f9c8c2812c94ab16a42d88628949f0b041774a27a86e3b9c74683951ddd28861c983911dd5287e00780130142092c18e47bf88561efc2124a158b5616cc3144a0381be4b1c3af48cd8e7a48748e3426f8d5a1034466826e85f70bec08341d580de01b46de40c3818a030c77b41c983aa07224fec65b05dd076e2ee81da93f73d2c7b985391d71201e922880693f3129c1fe921693ef017c9a949f5810e460a12ac2551b96095c756425584aa09446e44921882e092c0e382ec8ba31744490407b8b7a01ec20b49f382722daa4f7cb8513cb526c59649db8cce45d24ecc67f1ef61a724e7c6690d39272674e83931dfd271e2408810871f0e3c73d49bf87220e1c94c869e935b27544cbc3531749260674d8f6d0a323d724bcc491091e019a4b6d21d0e7925ae120802092d325a41c283831ce925a6741838f1ced259e1c38f3a92cb1ab4815470981c61c224b1d0c50f2e1cca4acc6d91ee12556308895484df176480940d9892203620ebc2c503ad087610e826f1d0d20c627f84a31061255630d85bc92a338d4a528e10929b17dc2bd855c87bf17ec23b43d780020f7c1eb8d94823f047c28d4949864e0ca454b4913922632e24a3c66d0cd62b924a2ca810d6216643fe901a927700f402182a292733d5c75a8edc9263013c02582a8854f0a9415380668e231a2c388446d8bf64dac236492d883a18aa3b1c763090524a628e86eb0e6519de1b68676924317243d2427b9be609dc13d8de6859b197c166400d8132003237fc18d0dfd03de34080f6922344fc48847298bf61ca248dc0d323f110162029444872f17ec1cb42e98a260ba20a6c5dd0299172e1b585ca8c7716ec31d443f81aa126a03ec43f038601f239ec06f0e79246614d829f12cd244685c8209058a0bb2305cf010c1524365cb890986a22b623b6c5590fa2028a3aec42b09251116222876d0eb9076e0ed854c8237046c08b8e06920b1884179456387223c4a1cfc39f096102ce0598f6a8773192c32f865d0ac50bae175809b0c4109ae1dc90b904d50bfe17f82fd1e2523e61c88f2487b7191c1ed48f58d621e7a477c6030dbd239e206840309ed000e08c800291a302c40d344e789ce13da467cee31c5e0bf475e483f85d60bba3e1d23902aa20fa175c7c305d5233612084e08243188417740e581ca0482465c3551559230634186850d022d3245cc4811551000e17e80028fbf0b140e6426fa76e08741c68f10818303043ef42638b4e16dc137425b84b6098c2de48b38b4e16dc13648aba4d60e249b048a78b5245022d2c5a5288d22861918b3687431aac9c192d90742156a21dc5df087509d62408aca84cb0a7c14d895c84bb099412e424f849e09d4084489ba97a4d6c64c4895935e2ecc5cb820d177d224623f8abc911b00041338cc51abe1fa469642f985f23c3471c82fd1d950be64468e3105f238aa446c2fb05fe3b0a205c51501910f2e23982a30816) (ReplayFast.packedGroup 6 0x3ac32782cf07660f5c30a85f7076a184c2c68437054e3f14089833510e20f641108f291e2e3c6c6e78ec9042600ec06043b38c763f6c158810101a648c40ba83b311011b5e35986d70ead08d60f78293046a1d323a2c8eb04bf0d5445240cf819e097a393c4fb03de3b7a38bd2110dff0df432a93408df717149c446f793860d544d144db8d064514353866b094240143be84db09b217ac15c859d0fa5136e25090050efa136c26c946300ea038c53992908dcb1bec5f886e5262a1bda37dcac106ba2fc237bc35f13751b965bc835517e11b8e2f9869e8bd713ec2539145231e12da2dec2c50b79024604885ea8d9f4fac1e745eb914617aa122c24512d516a65408b8321262ec21fac3f50b521b3a36ac5fb08e5198e91f82a30bfe2f421e5c5fb0795197e1e180068cbb0d74465465796b6324409c8bbe8ca3021c98e42e58bb20b92325c5d50afe1892324c35d1529183e1ae83551525181e1af89aa8bd728b41b28a428197032c77a45bd83b20bb22dcc35506ba2ad22dbc87913cd16d614d88248b5b29dc14d8c8c8b4f0a6c52c45978ce219bc626400180022d222c6c0010b19162e000858a8b2b00042dc44678002119a2c0c001150d154e0008a1e84df0004137454b80021efa299c001108d096e000825a8a5f00044aa452d80022592273c00113e901ee000807a80fb000403e40ef800203ba231c00111550216000808488af000438b4431800210c212cc00104b10c4e0008312884b0004371441180023eb21f2c001216d0f5e000906c877b00041de43b98002118a079c00101e50b7600082dc860b0004182438d80024aaa1c4c00107110c76000842485d7000418e40e9800203a2172c0011f610b3600085bc84db00043314269957a2ea2131cfcb182d09462d585b30c4907ae00d801f082213820f2c2e5051907364df8e9c82d748e43e1414d8bb2090c012412b82560b8c81a411d90c24c6207ec76b15a903b607587cc81cf140c7ba40db88ae0a8a068cf8114b5002e356800a806b02d401a40cb8bb20b32047c667128d00e617582ee8067171440d402980821b92011c0231fd1009635787448047165c2ca400b89ea0532003c507105100062648da90016014401191f50016008c00380430082013c2db852d0b4e14bc2998db302e20004076826d03ce223412891c110390006011865d00020ea40b281711b6616d42d3843909ee13cc28986d88047002c026805109a600946d980ed001636cc0f58022804b002c01281691b6600f401f93f90db100962d385ad0016001c0658629007e0474011804307ae00e4026804100660004014865f0a5a14cc2738175004a469c37b82f30e2a40d404740cb8dbe36ca011c007008600fc296852f252a036c4878903120e15ac6d7400b8016008c065804901cd032e00581730195008e005816f0046002c068838c80470344065802301f9032e32f864b0cba032c328800b02d219241dc40fd81a216dc2d3826d0a6614b42f5852f0b021bec32f860f0aa503460b9800b81fa002c06881650df605ac393826282d7152c36a81d10dfe4a3430340fd8b6e197c2d380d104da05ac0f280fc82d716dc2d380d104da197c29685330bd603f617987b081a305c4005c00b0196194432e865f0c9605ac32480d1085613da068c0d1019603f4067926d22960aa207ec65f0c961974065865102d61924068852d0a66469c2db87af09ed03462db852d0b4e03f4068826d03ca24b2068c7cb01fa032c328865d0b6e197c325816b0c9203445a781e481a316dc2d382690b5a03f40e686290856034432f82f3019614bc934876d13dd07362db85a704d2032c2d685b5039a371c215875d07ca156423b41cd8cbe0bcc06593db24d903f60e685330a5a16dc2d3826d0bd603f20e6c0cb0ca219742db865f0a5a14cc325816b0c9203f45a785ea81fb1f2c32f8656819703f406580ed099236ca065c0cb02e205bc0b281cc8017002c0ba40cb81961bec07e875110ae46d45ab42638cbe0bb413189f6819703f437d886d02e605a4065486d8a5a14cc43691a709ce05d2436c75110ae46d411686510cbe192c8e182f3278e1b5418f48578b5a14b42d3852f0a6618946dd889b1b660d54937924d14c626ba3a8c52d0a5e28f450e438d8ea21f2a07ec0fd02de1f2c07e81730df60e343a8c52d1aa224b21c6c5b70b4e05cc136865f0a5a14cc2f5838d149a154e17689f6871b169c296852f0b0216b431581eba36a0e3468b83851a25079632f852d0a6607940f540fd899203f40b2817103990e361c383931aad03f66d991b51a3e35741c68d7a81973544095903504c603f406585528caf0bcc93341e583ca0bba1dcc85709ed07363288657031e062c1dc408f9a5e010c020803f0cbe14b42978727039a33a442c886d10de023c4a08d710ea233d25abcd631a2e0e0c68a47b18df627da128c2510f6124b6446839304c60004296892c89cf139c0b58856969f408c27b41e580020ea42d38533045207924fbd19d2346469208ec11d1a3d24b66878cc10fd2349212ec0510096127203dc25d00f5097e12f91f88c1f16b42d38627149a18aa2c6c60f0b19162e35585f912590efe2c089f70b1612e41f983be925b175c49685bc969b25e44a447df882e1f7c1254b498032003c00b82450dc52cf676682ff1c7d27be2159250914f)) (q (ReplayFast.packedGroup 6 0x3acc29c8f610c3e229c0618ef7041e3b4203ac6930a2a492435584790c3a186c290907d25b206c41e4845508ba14bc0e194b100c203bc0d380f3010900c63098535018217242d28e730fee1bac3f9877f0ef24924264803108f2188c24393fd0a42041c7a48efd075a0e54591938f165500c630980c10b92145473987f70dd61fcc3bc87f52492132435180311302041c28a85a509921c5c03a80ad22d1041e33884f7179a127c25983ad1656190c59440ad93021aac29b83d7068a026405081730fbe27da03ac5150b4a13244c087172492180435586550ca62f3427b84030a6e175c0b9807b05e6183a018c5150b4a06c4290851d006205940b8853709ee47643db8653031a45a2018d2490a2a13242208075030606240c68e651c960f2c6fc81d1006101d628a84c90a4a3cdc03a86d51bf20fdc13f82850f5101d6924851509923cdc49d85250302061c7328e4b00ea1bd4056822f044a3bf413b8ed480eb038c03281d1040e3c7476a810704fa0a0c38c87a90e42135c03a813e815b14542648f6f1e6e415c49d92490dea02b42368efd0d9e09dc00f82091da902b679b8f9b044e08b41528eb71e3a02b429c82d110fa00ba060c9f10ca6145488785a509923dc45e684f70a6e121c0b880c08c2719c438b924906aa2c6c58a88830c262c4c251835f131618843f991430c1e18cc58546218ef21dfc25983a922622a4c7c78b108c27169492487171106145431b835f131516962a08717249207942a087170a2a0d545d785a50dbe41222a0c5150a8116e6043862104d90fa62ef82410599097601e804312761d6c12e40bb81760fa22d2c55709f62eea07ecbcd16b502b619a85b9151a02b427d80fc815b3cf476d85a5050237fc05682a922963db22dccec51e220a0413b8ded1dd202b4154914b1e39169679e8edb04ee3c0a287c4fb217d0bd67c7866d0d061f743e9834f05722c72044c04303d60f4a005c43701120bd430a800b0a261502005c08906a210dc4fb82f510f61d3456586150a1e002c1b485e508f22bac2818a3b10021e6ca458393232d0d061a0833685eb10dc044835110f627dc3a8890d02920bd457585a50a022c242fc851327fe0cd499c827589923c7a137c5f9082100062ec86ad000209ba005c9f7086e0224894800b0b7209d430986148eaf10340a4851109c109d61a882748c2b0d44580400b886e143c4fb808922522434282800b0292185436d8e631ed20cfc79a81a1034606447248df71d32198e05b83808c2b02241a886148b732f3433185b88ea30224309c3510c25198e21b850f13ee022489486630b4a2432331c4af13ee12b494a8245086e022429686db0cc641cc79a466393ee12bc2569295048a14b494e914b0a22198c158818d10ea3bea2dcc4af095a10dc044850f13ee44a42d2890d0a2224ec122852d0db63d8a2d2c3510b722b2a005c43708f622cc04483510015143e39e8b08811310dc4628ab913ee1ab40a4850f081a14448ec8ba525ee07ac24f84af17662e14122852d17aa12044088bdd0c024924264881f163a02245e382b70d220eb46c1852a8a1f10dc0a488c513ee2e5c17a8b850a1e2f745d285a50bf250545ec8b1d29261f943758b17176516962898bd50a831b7c03442f589ea101c2ef80a122520bd42d285408a1f141423d8c9720ea1fe221bc9f7049a0d741aa850f13fe1d4421b8aab021219c432e443786aa0d743a884150a1e27fc3098437155e22e4408475186aa0d74287885d13ee002c554874d85ea1d0e28894068a1f5024382835d06aa2abc2878aab0a022a0487b450f86aa0d7455686710a1e10dca0487051172113c506450f86aa0d74287885d13ee18de35685d90002052413741098b9e17c4351850521821fd43f687670ee23e245fd84510ff21ad4084827f0c6e1ee239ec9ff14111cde4ff8b088c2b002c309873715722b6458490730be2141430a47378016184c1aa89ff155628341b785cf0a0a276c0ae4615a036200c3758f968b73125c575400b93ee176431d800b159613d420380a1225216942dc400b8c2618ec4fb835513fe1c1455580a1225228341b785050ff21ff437385a500162acc61f865c8b4b18542d246138c2618ee43d835510b9184e4fb86ad0bb200040a4851104dd058e74781631ba116e60a485408b1b13d4a0144378b722c020aec15d16090bd6894932307d602848f8924b05ea00aa0aecab7142e21dc2c68b070be60dbc582815d15de1024564803b0e85057643b815d0ffa1b9c21b834d1591057643b901b23fa13e40ae8aa28b1b2c149d4874289b31de48c8420b89fe1e54400820b09b110de8768ae2853f0a7c1f4c2ab14a50f662b38a64876742cc52942a7a52a37f2099c2b114a50336099817480ff033439b898508ba175c03f40b7822e02dc17b837f059e3e4438c8441054d0b3e08b91c8854f1c8428b84d50e7908862ec80008427122c1f4403b8076051c5f0414b9e3e146478c411387223c82060c4c907c100ee01d82cf0296436201dc0a10486475431d8fe70f5e408411385df01823e4c86c83630c9e0b241d985f90c260ed437a833502ea00ec93d8b711e410306050824323aa18ec7f387af2042089c2ef80c081d7201455340c18296053c1d980210c2a2d1a01dc63b0142090c8ea8fe70f5e4084113834d0bbe105412686af1dea) (ReplayFast.packedGroup 6 0x17c401e82a7009a012c02189d904b6159c31690351d46418a117c13f007a0a9c021822f04ee096c026804f067209fe1bc827d86aa22f213bc13f007a010c222819107223a5211ac04b009e0aa4316422f86c61fe43ff877f027e08d4117425b9e36111c78b4235808601042b392950ff508be343869a835f0d8c47188eb0cce460433f88010ffe1ff43da877f0dce445c46e91f311be06bc34e832106be204c41b903f110a2dfc9eb8862835f47cc46f87fd0dce23ac4718667008601042b390c11272232427a88db035e23aa09fc13f0db1083e107835f102d083e358835f1031061e164909c827f04fc28986ed0412061c49b891f121e238c0e5c68d0cbd061e09f81cb04121b1435586bf041e0c5437684f9008200fc333823505f20c9c11793c320a2061c1af8812830f061c1b5825b108220f435184a70f1a211212dc2b7105508be18a8235118208bc15d89af115a22a432f88a4846b23044448885111e197c445422f8cce1a8c020803f064e0be412f818706ca26bc45687411151083e026804f06720cec04a84e68413145409f420791da43dc46a41cb827e254c36c86ed127e1a0428989230a2a245432f88ea838f249445683751081022e2e28043007a1d9c3cd84192916022c1488852835f1ac446b4187808600f478584471bd50606333866b11f904fe01e8043054604fc475818704be004401e837d028e45dc0d7413f830e071c0c08501027e149c480891528120ba447886e5115219c42e790c10fda1dcc41e41c789fa06020c3c1c7030214140c341c7807a010c15188eb11da235c01e803f11b2309c1f688db0362528a0c3c501122d06060268051008600f42698f52827f1bb44834133808601042fb92f08233180c025804f053604ca08bc5e71f9d042e27e9054820f0aac4b88a5281db03b4083836b151d03b6076810786aa2ec45de84fb0b5103b663d8bd9151e32b40768691057617bc0f787950de61e4a07ec717018e145404280552492180436586d10ca60d8c5e680fd020e31ec5ec8a8f195a32441a881ef09f605744888ede820f0d741aa815d176226bc51f8bbd12221c9a07ec0fd06aa26bc08381ef0bde0d5433391650aaa1f8c3ee87b50dce40fc8a1856714fe1c12083ca35146e143c51740fd864e03f45368a7709f63dd452f8f2681fb0c9c07e813918aa0aec34783d9209503f64d78bb3177e07bc27d8a2281db301c63d90c51921031e04280a10a2a0e5ca0286ab010a180420183e92492121c0768d3f0fe203162bb9382810b145430086ab018a0c642d290a10bae0f5c1cb80af0e2e119c0e38085018e27da07bc32706460572042c0c50b4a145485080af0d56180418c83970bae021438b8467003e49240e880f6810b16940628515221e021207bc3450d9d031e20b82ec818b015406280c702720d4c1aa89d4818f1c5c8de40c5818e1c5c0628054818f145438b8055170a26d406392a727d6194c4d78bcd0ba6429c5df83fb0b962902063c717170a26d406383630d8203dc2f08717148201545ec83270d0a03f44d785ef15fa08d439f8635229d03f638b85a517b22e1402a8bcd174a0ab424f9171075a2f1a07bc71714822e144da80c70d8216942e9805517b2429c5df83fb0b9626bc5d98b85218a13ec3c994651749031e2e980550a2a1c5c5ec83270d0a1804365910f0da2194c4d78363148217bc11a863d179a172c1fd8bbe818b46f41af86670dee4fec86040c386a60a4c52040ad93ba29a203ac3351e39015601385a4806f146473d4027804e145492486010d5600dc03a871714562dac2f78b6f163a0e5c1e085d7080614dc3f8807b01ee2d8c2378054810b428420186010d56528484d822f2342096c29b407580ea009c9248a2b010a194c5e684c909ee3dc2042d2490e2e009c58e83670ca61b045e684c909ee3cda03ac0370a2a009c92486010d5640645b7829916d62cb403a8b630eaa2d1203ac527163a17543548b6f168a0154043808503ba0ad4136835300ea267a042cb45093e128c07e4075a6ee44c202ac351154900de92486010d2600dc02a85d50aee15749b4855e80ab4924013803727d60df4349860116de2d8c3348525165a2c743548b450a7a159c2af8b53236242e486384a10f060bd429587e5154a0ad489282ec806f1454924802716de4fac850839703320f045a980370f12475c97b8b5a806f1454887802724924fac1be86930c021aac58e8a2b06a22a9404381cb16c61cfc850818d033a02941cb8487082a227444c83630c0611042648d3f168a0d1401b8e9700aa387c74283dd018e0a5c08c4027a492009c38b8355143500c627d91d70f7a146c1e083f708f20c02013d249004e1c5c1aa8b0e804f16943098535018214541b985c90ce21c5c92486010d56132473987f50fe61fdc3d58fc90ef21bac01380310d260a8403a80370a421474042840d08060e744738f49075a2c9427d8b22810b0d8c29a860308820c042398d3f014a06340cc819d1d220f7470f8e57075a038c02a80c709061dd438d810b2522464202ace7b050e187c9e840378a6a180c22081b11302239c1808473006e34fc0cc819d0a3203147268e671e960b3c1d583ad0ec61c7201bc535060211cc69f8199033a3d147308e4707560eb401b82cf022e1c6438e86fd00aa374c04285d70bb21562042c2cd00f6))) (q (q (ReplayFast.packedGroup 6 0x56027804d067200b400a84f7090e1d1405c80fd8a0213f41344015808200f401f8b4107263bf2008c04f009a025419c86ab0ca20bbc00885330d7e1b049168161035900460088015096102ce016804b008600f402883d52812125204ac041007e1a541bf87d480d34f8404a86ed009a010c020803f009e0ccc059893f113e21ec034885112a64ce415b8e291d820dac3368d430e9212f448a40b3a7520d741af880c8117012c01680510936145412e40718c7601c41a888c480e30d7431d405980e2012c01680510116125402c84f513de1bb423c804d09a602cc07e88f10f1e235a07ec04b005a014424a8415007a0a9c23c8ceb23be3762059c043123a24040e788da81171bb407e8043007a0f54376804d0096013c028825d09f24a54434808b005a11e4059891d11ee23d428d40b3808601043fd408ba52a010c02087fb127d01c602c8119024e21fc4ad8071124a00b423c804b00a212744a784270b8623fc73986710fea022c3cd915f0166159c3a98942824f01c4492895b005a11e4339808b0166250c08c894f0b8623fc1818956823301c4016892508f223fc27b848719d623b2059c043008202cc2bb8644816700b423c894f1fae245c3fb84fb2175022e038892512b600b423c804d0086010401e804f1266172488b87f50fda1e6c80e885f11aa23fc9ee88ed0e9e253c53889430bfe0efc2b0407192b600b40458071090e235405984f908f223fc87a90ec80e300b4025805100e102ce045840d005a012c0288b2f00e301c424e408b805a012c028849500e313d402cd2951ee100b609f8059005a02cc08c8855024e04fc02c80b30bca0464025804f05622104529885b026620d4038848107f620dc045820a82674084419835510a1049e09f805901660464025804f024e0ac441a8a532252216a093c13f00b202cc08c8071106e144449d4071824e093409f80590166171408c803d054e01340218041009e1114141820707f211f427c8da51e9e01c49c485670aa221149c8882f05fa0ce412d40718bca1a943e487c7066e3e2403881bd2666305c81e81f706d21cd411f4127827e0164059804b009e0acc0d740b392960d5445a835f06ba051c410931310e501a60938850805b016409f80b3005a01a410488e080d301a409984c903223cea099c4c907c214540994127927e07bc44f40b3827e0164059802d008600f415382350dda061c49a88b506fe049c485418788fe299a099c119106d049e42486ef112502ce1be80b3012a00b4093804d008200fc02793c320a20854199885b119d049e1be80b3005a1bb40208935228e2122059c0951126046441740958d2a0dec0c3402d808200fc1b1802d016602541b588930d2a049a04ac0b306c61bb402780510b1202541b58132812b02541c487b282671bb4020803d112e04cc44741af90b6294a059c84d1092082441b86ed01662112016c6ed008600f40278051035e16240168849108a15b41538f5b1ed6111c2d28836805b013c3768051035e162401e81c7005a0a9c1408206838f0d9c45a41af909a0d9c45e402d8dda00b42b6820911bd00b61b18041007a00b2099c56d005902ce02780510b12010c01e856d01660a9a02cc13f035e08bc02c813303e6071c83f87a30d2a097c28a8885106e0dc4452425fa0fe195402786ed00a217e423a911f1261071e021803d04e617ec3c081c7042b012c02790510551071e01e804304e6524420681c704be231c41985f3042a22a212fc273127613e41b4827712ad07ce099822f03e6097c139c8ed06de20da12fc74f11aa0dbc41a41f3845e06bc09f804d00a21e8c28a88c903e613d42688f7083e706bc09f907f0d2a1bb402c86a3045e232446f88d911b6238c44281e30a4e129c2b3827310c64f0c452813911ad04ce09f81af01b7013402884d11e75016611781af027e097c475803d008607cc2fd862b01b6012c02782a9050a227c09983151e764ac49309131058201648b3428580823b3401f8e3f009a013c17b833905fd097e428836b06de097c4ad4283807a0a9c021803f175a391213fc85506d220ca11acf35088e3cba0d7c13f035e010c01e84f9088a0a8c0268043007e01442698e511eaa12fc46c41af846a06bc11788ea84bf502c44f4207807a0a9c02180411d9e111c76941af835e08d412f803d027e23b402184450a2e255c333804d00a213447b884f5040d097e11a827f06fa097a13fc13f009e00f4153804d008611140c8940b1d2a0ce41c8825a846b06bc021803d1276524420682350a2a1d3c4ab88d5124a09de85f8916846b24ec28a895a835f04fc0d783630e9e00f402180db0ace5244206823512a623ec48f912f11a508d68c0867f0302480a117c13f00a2013401e82a7008608bc22384d31ea908be02680510ae106be09f81af027e08bc13b83630ff21ff437387ff0efe17c401e82a7009a010c027825b046a254c13f893702660ce213fc04d009e01442a785870c5a09fc9aa4235809a010c020867f046a199c4ec85670c5a19149aa83550506436c1bc88b08507445c49342358086010449789cf21b6159c322893e845f0d8c3fc88010f6a04fc1178953046a06041414235827e47cc49f8321064e0ca444f887b0582433411a86a1122908be09f91f3045e24dc333828306420c9c1af8329111e20749eb886e8507) (ReplayFast.packedGroup 6 0x55c89842d78fe61ffc88442cf8ef61de47c487f32211016e301805a856f051c0bd42b386f242e2153c0f70c924ce2016c6ab00590a8e15583b2853f1594983855e8533138c0274297810e0c1452742878d5216c2061c35f018502b648c80ac812f090404b42858c061502141c6a914ad01f600f807c8503194c263427f8d4e20c212bce2704ae3712039d01d00e613720e7c24d039d09f602893b4825304a4025425984b203b41d242778a0a004431890f6849f0fe42f385c50ece1dc43cd87a908321144127811684e73fac51086b482d712bc010415582aa05aa117c7dd045e1f6a134c73d0e6d097e36e8106829f09240a7834a84bb199c11ec50121ed08e611c8a43146a28fc5198a41042b140c33586832216085211cc23903f2144c51f8a3514661284520943f143645c42b983a9147244c41af8960847307e42898a3f146a28347c787dd280e1b9c5179143148107e651a8a37147e290451981c989f61a0c97e839121a9025e0fc81c8811709049b140678116071c033408b8bfe210a00dc01b002e025c04540e9a2d613741fd8208806703a407981748013171424093e30f92401414d85e907f600cc83c84dd047208f425484ab0011096e3f58732848b375c01a8dfa847f3edca0d4235871e0e5401f414b82963a12117c77709b5001619781df0009087633f937d230108564df851c804b051c12180248227044c74f407380e608ec11c8008841f03a40804207840e0d7455f420984122afc1ae8bea84132fac103c20716ee4c541af89b8840f0d545f541f783ee081c5cd41f783ee082462440bd929202f43ce420986be2732103c355189107de12182e715ba0d7462441f386f24142091c667024507be14d8a5283d7431486b8f8e839f180c14f400f801e16e2000c00f0001073600787568077003c01d41c7801e09120dec00f0c95032e00780ca829b003c0a641af801e07aa0b5c00f02d506b600789fc8327003c5a640bd801e02f20c3c00f15ed06060078b2082db003c2bf4167801e51820b2c00f12f1048600781208073003c01c4163801e24120acc00f0f590096007802482af003c0ac413f801e064a099c00f0cf104b600786f4824f003c3784119801e109207ec00f0a8d03d6007867a81db003c16b40e7801e0b6206ec00f0ce90276007809c81b7003c33240b9801e196a059c00f0c6502a6007834c812b003c0ab408b801e176a038c00f0b0901a60078f8480cf003c2b44051801e14c2027c00f09c101360078fbe8043003c010404b801e019a021c54b05d62602020cefd07263a6a01fc7cf1ded00f62eb8411074a0b3201bce7f006e39e2016c5f9059900562f2860a8027134c78e4011992e1ad2007c0110026003c43d8351118a0de43d9400f8022004c43d800f113e0c8c1b689530cda1b8c42840138022004c3d9837900e1004e007801306da0dbc4174013809e0134008833b001e1acc36c804300820d740ae88590cfe199c07b911923963b2478b869d10e6159c2a8864510dd0046008802d0026003c359804b0db201440269085122a00f47344011801e004433f8689121d004600a800f002200b423c80b90a06325c35c403d807a0a9c007803f01ce064474f8059816e3942028c015001e1acc36c80da802b003c35980110029012e008800f009601441aa888280a3003c00886b30702228c0268041007e013c36c83391679012e02c88c48023004c9d985bb0022454c027804b28d2003c359802d00a2022c24a84f5204a03d4034408b808600f428892e88023004c9d9804f009651a416190d9001e1acc0168043007a022c97484f9012a209c42882930a7640945298801113e1b6c0088fc915fa24fa04ac0130586436404a835f10110256007804300264ecc01e92e909f214ec3fe82c321b2083a045c01305864364007808b20ba0d7c27f88188117003c025801322a64ecc0279469067a1acc812808b03221b64020803d007e0a9c7368a531dbe3954037870925cd022e3598069809a013c36c833907b50166a4d889e8027004c27c800f00b21e4481e8149026e1acc01684790086010428b845f0a361e7c80280690b32137448e92f1111501a635a867f0931016600984f9005a11e464b4013802606c40b0816500b2060c021803d007e058c70a8f3d1c7a3cb46f8806b016a037408a84bf089646ec0544059801e051c359801586de09fa009c1ad06c6052409b800f009a0144269801311e6247c480867f0cd6140c0e6401388921c2c25388f08023010c020861d0c89003e00786d900b1003e02c8069011601c40168011002a02cc04a80850e8a003c0d880fd005a11e428f879f024e083c4a9400f809e013419c804b00a2021424a86230d56003c00980ed0d8a0874125859481db013c02683390096014404284950c461aac0218041001e004c01e803f049616545a08efd072a38cc08c4015809a4212008c02d0c46013c0268095067202cc00880ed0caa184423c9085002a13e409681270a3504b613e8952824f1e843bf87890f3e06048b288871116136c4444015802a45a2076c6610caa1aac01e803f05c21c7c0b3816d27f10056059804f009a025419c82d10dda1aac016804b00a200540c18127092a13dc02a80ed064e010c01f8e3312a1049e027804d067200b424385530e8a0464280812c8233245405cc3551151)) (q (ReplayFast.packedGroup 6 0x1d1c5ec428798be128434893dd18a61e4c0e58007036232b41e086932596187c2bb8a2719460cd4292930b27c20a1c5ec410589920c9c0828c411822140415e81f723b61a9c16a8ba527c20cd45728d6b069d0b56342832710760824264833d06ca3c3c6bc8335235619a462780b3048d0af617485130e8e2e92082d49302721f6c3bb810505d2144c09d8b970542140416a4105a9261f6c3bb87dd0efa401409c866b0d0a13241a588e91836308c472852323b624f49b986a70f7a52a48b58399020a0af4200434ba9261f74802832727ba319c1a491db27c20cd45788d6b1ade0d3a1a4c65703ed0d1e11891388407080c13d42af8dbe44ea128c949055e09421a2c6df01750cee1be90510dbe0a8a19cd3a927c20cde1af835d12f900fe36f803e864b10dc558403197061b940188b87170a085410442d5836a26ba091c031170e1a2c17b8b75024626bc282903d0ffe1dfc1048b8315125252091c031170e2e1411c837702462e0491087fd0dce0ebc104412380622e1c11c837716ea17c43458b851fd61ffc3fe877f0dce082461f835f16fa268c2bb8ea317060c945544031970a00c45bd833706ba2aa2018cb850dca00c45ba8b8300af129c08587930f12048c8eb8057166100c628a82d50bf24ffc5858b83170a199c37284a722ca1f743ed87e5200a1ddc375803102162dd216acb83170216945ba8b850cce0b5411c43378a2605240d78b8304122e14a1f8b0b0ae62df49b8835f13450cce64a82c306aa2f02161c33315e60b0c77a89ed06be3252199c35d19290c8e7258f6d097e3d4218ccc0b06be0d544e29313170d0c5606f8a7b0ebd0c161aa860685af198425892e105e505aea3382f2823b1ab40b5800e8033006400e811c8597370c7128e410fd2393a137c6e515da2b6c56886710211074e8528c7e818b122c36a40978596025a03cc1d300f2057409c8355154901e60e9815d00f203140478ab9152645942b987dd06be4014373897521da0ebc554800b156a0cb406393dd1555074e4658ae480f3074c03c8a9883a705740e98ab9042a2aba0e9c15d14f2526c10a8a9a818b2aec553813915cd004600889931342267c34480c505ae2682062c99529762642008c011060a266a008c0c5132a00444ce40c58bf2264c4cf84fb010a263c4ce83fd1322072c4cc869321a500464c9899f0022263412e80c480230044062c085131d00464c98501002213240e940119326140400884f5062900462fc8993133e1a4c06280111322510461f40c58d2609bc2fc89930aee03144c894b3220228543d09486862b264c4cf899d04ba26342eb899908ca0f0c2648f5085af267c281868902920c544c785110e8626444c6867107da0b5c2e781b10f1245848a283630a510c564c8899f1ff2200c37587fd0dce1ffc3bc85030ce2125c739851b224626342df84790752101c86442d59fae1fd43cd87710b8613f423f8fcd0fae18fc16a43058c0623bc4cd81ef12bd0c0e07b8a0a860332b44f989ae85ff1b6c15140ad81ca069201fc2ab015900de01f803685fb1a0c33594930bd50bee341878b0fc618bc26042f9870a4cfa113c22727b10bd69f1823885d73d943628f32802b0e4c00a413389d204ca169c3cf25d10b3e00b81c684ef11ec2f8827680e3049ca1e815309ca01c2117c4fb045d0ace1be814726860d242d98655203107e61b4836f03f10a6615585b714a507be15581ee84ff1a24286801484fb284c5698bcf1589005e00e801701e6013a136c603055509261f281a6815b02b45294247935a0d541af89a6844f0c841c88968843f0b0c2f140dd873603720f3c0e305f506fe335867f09fe09fc251876f056a294419082ef0ef64e62011c66d0cfe1a9427f84a30e960b4c31f86410045056e0df821f0e5e3ee40f3413f977e13f45cb401196962d8c09f801116c904fe59f8b630ce204fc02a8b3521ee2c9ca048b5508c20d542e893a9162904fe280805516690046008822716aa103409f8b4b167e140c34481e905ae442c28d8b610f1211e40ad83c10a220c02113c4ff044e0d8c4a28b3e844f0d5458a905127861e941b08a9e80230d5458a8b3500222d548038fa1164e17440afd3150075004659a813f02be0044593415fa8b62d2a09fc671167d00460a484070e86501c27a84f1167e2cd427c8b4b093e2ccc33885f10d122d8416784b30022175c9c5412b8dbe413206ac60d0c2e0b3205ec12b0586012406a8949017904ae06a82c3009218b426792bb05dd035626480d51ee104a6161815f010e1abc1a4901717c203d42dd82990d8e09b206ac0d50586089c089812b0ca205a426640d585860bcc0a380cf02e902f61a383e08093092416192cd05ce091c3ce83f30092035405e85e302520bb2024c2e7048e09243ce82430b6616ac96693e1009225641f986af028e4f0c0019361027e05d4215845684934f8436c4129845604a2123c2c301ae089ca34422d8d5e0464124802080930b0c024927705dd089e116873880070b0c1768ef5000606341ed80ff844e4682001c14705ce091c2d985ab078a03fc161837d06f23bd41cd82ed010e1abc00182ab0f8a033c48d82e123e605ec312854304fa04440d384f709c61a64136400387360f1407f837902220b0c17682b3078a0f6c0b7800285c3035c8fc42d9865e0cc402541579d46) (ReplayFast.packedGroup 6 0xec1af802502ba40944ae8011066a0c9c1b5807306fa1324787407382ba26245a1821d12f5015e1758f66804b009c054835d004a01e40458057011601e4012802706ba01cc9d48ae680e7009c0a9808b21b20b2403c802506ba03ac87687f50f3619c4013808b0b3601e4012812702a603d427284e301520d742c986c905ca3f9c039889104fa113c53e8a0e811701e4012802706ba0d7c174898880f30094013812702a602a41af8087262604a418c825f13ae278c0858a06804b009c0a980a906be00949898079040e1b9410a89c080f3049c0a980f509f2454c1b184e3077a19f435c87fd0dce4c4c2e790ed13b6274a012c02702a602a41ae835f099a00944bb897b12ba1c1c4b94073a7522c0a02bd3a915990096013815321b20b2415a859b06c64c4c07a84f901520d741af86b322f61bac3c1807300ae1a2c3c887fd0dce01e41048ac5075e19c42ee8ac70b1e0094250826e80f3009c1ae90ed15be177428d827709022b3c0128ae080af4c4c54c8a950ce2015c0848aa1029a2a5a039c5c90cde458431c868b15324f2c54a405784c60eba013c057004e0d54403808b00e601e41aa80db01a610244a28031174602cc0d989da81b70d54013805706662e9c5ed81c91769034e1aa808b00ae07dc5de821d07224442048c8f91d41022e013838700ae0d540fc8333174e4bf45da405780e6009c03c835500ae0e1c1c283830db2294c11c809106de0f340028ba717b62ed42648ae9271e3c847b8812d01a61f8c0ab84f5085a1eac5e4803101da3f7202bc02706aa015c5ed81c700ae01cc087807906aa022c01890ed0fda3e2410285032051022e2ec80b3014213d42c6808b1462036c27c901b0ffa1b9c61f8bc4838f297402bc073021e009c03c835f06aa015c5d3867f0cce1ab40e38b89044214b412081cc838f0424282803122c202cc0d9c5c9173903b62ec86ad0ace15ac4d785f710461a5ca1184ad095e15740ff81c701da156a02bc0270366043c039807906aa07a45e491170fe61de43bf857300ad07a675180b30ace15dc01889af0b9e1a042cf41b38cce043c039807906aa06cc75180b30aee00c480789ae8367043c0d98355042a2eaa0d9c67f0cce01cc03c83550b9239cc10a89db23961fcc282949517161d642c68030821f01cc013807906aa043c0d98bd71742155c8c087fd0dce43b401880b3187e2f0a0d9c10f00e6009c03c835503662e9c10c83ff270a2e720d9c5c3021e199c1aa802700f23f543f987ed0ef21dfc7c492472926015e5da8057163d043e1aa802717b60a345d181e9040901ce1aa824700e6473a085d0ed0aea1fcc0d987a480e7009c1aa835f136e08548dc405785820d2a013c26900f20d7c1aa80271362015c01885a517260a3412e8bae80af16945c9940901662eec5e184fd057d009e02b91b900ae0d5401380312812031c03c80b304721a8c5de88bb116e2e545e284fd07fa17d429285c90cde445c7e687f50fda12a425580730f51015e11e8355004e00c4a04835f021e1f74085830500ae26a2085c6e700f20d54059810b05ea015c88b8baa85eb01e41c4835506ba2c4c196857303ed042e059849f0dce401488b810b176d043e11e866706aa009c01894090d5601e41ae835f22ca043c5d491cf162213f4059869509ce2eac24f8a48821f502402b89ab065a043c0fb423d8cce0d5401380312812031c03c835f171a26940598b8f222e1fcc3fb877f0dd62e2c27d9218804f0d54192823d0cce009c8a187f30efe0d3c17a8b8c869f09745d440278cce17e4a0a91430fe61dfc8b2802716220974586423d86be0c941aa834f150208f4102434f93662ef45ca81490a260002192c355064a081427d912f17450c9633390c10fda40743f9877f07f60d542e787bd05ea2e2c1f88b9885eb459402a42bf885e2e82134c2bf04d20d7c1aa847f010a269215fc2690c060d5415f847f0b4a2e2215fc269075e1fd43cd847f00f20d5415f80310166180c2d28b8f04724b4c5ca42bf890209a613482470b860d5415f426986aa170c13482bf84724f8c15f87c884d30d542e182690fea1e6c17a426980f20d5413480310166445c5ce42698b860d5411c93e30f921b9c54090c080f30d541ae8325001601e4134823903f217cca5c865c80f30d541ae834f1556492403c434f86aa0d74192815d00ae2aba1a6c175085605e2167c5d90d560b3c016434ba8c61cc49c7434589fe140c633433986720574301835d21610ce698a82d58c060d12102c20517620d5463d4205840a319463d814705aa0d3419c42d598f64ea41a5420585d2054c63d8c7d069a2bfc16a84f9284218243728a6b040a2d4216ac34f0fda3e2416a8c7c869f31ec1a6815d15fe0d8486089df00761b921a6cc7b26260d2e1af89de86732bfc0ae83390fda0d8486089df0dca0d5c01d8bb0867331f427f8f8905ab14ec535428786720bdc15e93e1066a0a1c63d83271e260bdc15e871702090af617b813a850f0dac53642758d4e3e3c25387dd069e40142ce87bc83d72d4c59c94091f1e2d6c3ee900527ba2d12091c2d1066a0ca40918b53165a2ce40f5850116b6144c13a412385a20cd414381050d9a1bfc15e8bb303d6048a15ec32922ad0a1e16881050da21b3428986ff177e0d9457c41058992041463d8c370a020a1c64882e90a26)))) (q (q (q (ReplayFast.packedGroup 6 0x189404d4101a6fe51540804159a62a0b9c05e81b904a102ee001815914da02ec54793c327c24b341b18a91145601b4193812714ee1424101918082b32a3c0f58a7705d22a4450c8a6d0a063e3c0ff87db06c63e240ac820683d72a3c50c8a6d03d62a4438b8a591f1e1f7480293dd14c107ae50c8a8f065207aa103cff914b1080e3ff877f271e29820ffc6830d721ffc3bf8f8e83d71dbc53040bb800602ec828896f01361b7c0e740bb828e026c05d85e500220de41b1800314560bfc910815f21b220044018a4b0cc21e6c375848129160e4c0f49201150629620f4ca7709fe147a05dc01100062a42054ca7714da014c525401180224ea415540118152004404d871705d24ea42498a45017607a477c8f670b6e21ac3618b3683d30ba405484f681770df437f81e8815302a436f80bb115e00ea05dc09b05560a6415180bb01d6199c7eb87f30fee1dfc3758605007d07a636f86cc80231b7c9d481e90136132416a82ab14a60a54132913b066a484c00841e9813622bc0f7415780064ce200bc6ad002d04a610980c4818f031c2d2411d8cb2096201ec659007903b628e917f0f42463c26c409b8006026a070c5df087610fc21e409b813603840a48c8c81c303840768c770a120472070c0ed01c204762d28cb681c3026c09b811d17aa0da463b80e1191a0d4c500834305722c04076828d2302168c3ff87fd0fb61e24802922707f607a4601411d828e026a076c09b026e31dc619811d196e143407689f9191903b60768153013504760ab8b6d055e03b6619809b026e31dc5ea80e1191a141c1fe92270f261e5c40180ed196e18540ab8b6d06fe31dc1c48281025632a2076c6890be20da435e40e18292026e0ab8b6d013632dc34a8c7706fe169461986df01c22a2c26483c302523d5204dcc770d12140c07686b90ffe1de4359809b02ae2db408e8bd503d632343568bcd0e86316c3298c0306a2431c17f8b0122da327a0f5c15716da1acc08e8bd518ee1a2428180ed0d721ffc3bf87890136258c60186b305fe0d4458081e98166327c0ab8b6d18ee0a348eb8669271a0f042b393bf113504761bc905105fd026e54586b31866055c5b680ed023a07ac5ea81ff18ee14341a88b010db24c6404d800503d206e41588a53293209e40c8818d1c0507a661985f118ee143434480ed0d7a07fc40186eb03d2506458b8c0283d303b40f48c3283ff1acc17f41eb82ae2db41bc93371516090c36b8a00823b07b463b850d0d12055c5b684b5195207fc54586e91402026c1878bd4813731dc28686890dd228040ab8b6d096a32a434b85f10d7a20041a8828f160202940f486ad104612b408e809b180645b461c8c9e83d331dc3448c8d094e507a0f2c66d094e1a9c34187d305061e1c2b390ff23ad06ae27d84a70d060c7c18b81030642130c8db8f1482af055c0d5833b196d06ae0ab8c770d6606ac6468a8b06ee258c601815f05fd06ae0ab833d0aae31dc348836d0d72200c37581ab0d661b6c151803b1806060458b8c3283571acc9cb82fe82af0bdc0f24025804a06ac0d485a5287e03240ab4025835217e47bf86d301ca1954329802503930494231833503a2219c0254025899206a42fc8f7f0da6195407282ef0f46000c99c80250295037606e883e838f05a405641b385722c220b0c30118a9055e07281748253413495083d307a2007c032842d040501ae03587a70119048e8e2949080db04a403686d90e2e4f841be812306be0412091c5f906be2a945b781eb024504a603686d905d24ea49f080110252055c00189ea82af055c001898682af09d41ae8a0481ef4ce41af80f7002101b60a3833d029a055c1b181b3032206340b8818902de087c07a833502c239746f78dcf1c6e01b405a80e3027a1c9438092bf09ed06ce0ab8363029a02f40b080bd28bd05865b883030be628a499c8b7129722a3427a81610ffa1b9c87682a682c32dc4542827282af05349e184c9066a3c8479d8b7106de0c0a0a6c6ff06fa41fa087c10f14d904a61be8286821f2d4c1028c7f0d6e1ffc3bf94931881042e240847f17c904262fd848b07ea0f8206bc0d715ad041e839823906de2f72076c36f151503ae36f8a5281b7000c00883531639034e09282232581024630e86de811701e426482f880f301e42648eee80f30e4c8f2407789ee3db2039c6030db63da2013c2d906350096311822680070d74012807300f2000c013815d15862b343338f950dc9009e013835f06ba0094039807900064c544bb89bd138227140df8208800701e436c8073004a009c03b808b0122000c8a9408b86be0094069802700ee01e49e1836301b61b64204902505ce097c9b0808a81b7173c16189e91016276a069c027262a01da048c3c509ee0584048407780f20d740ae866721821fb47c480d306ba057433390c10fda3e24012802700ee0b0c33f9381142101de1ae815d0cce43043f68f890fe61dfc013902520a20d8c03b9165154d034e1ae802500f2009c1af897f131201dc81287d880f300941ae835f00f2034c06d815d12fe450c3f6901d218a0cda06dd3e1004d034e03c802700e60d741af93e112ed01e69d4802680e7009c0399315004e01cc9f086d900e60094013835f204a4f0c173800326c2022c05d829900f2041a045c04904a101e627f81bf04a62742039c35d004e) (ReplayFast.packedGroup 6 0x4c0a389f6802727dc8c3808f00220df40db806d029e055403389f7002201b40dc81b702ae0cd405182c30025023e4fb8011204a0df4159814700da05e404782b681e7096420e82cc8033007c00c40f18db207aa06ad40900160a14005848108fe2f9400882d4819708246208c1116321bea02bc4f704e2015a062c35115d502260658355011203140788c1102720352078d3f308fe31041068c5481ab30446168c1b045e04c2062c5fd018a0d540658089002204ec2c88c1102722ce2065c355011200440fb8c670692308c87580cb190d0316477940e8113022414280d51842031410240d5811203c4142801101a903c62e183f10022297206ac3551729032e1bf812a818b06ec0fb408999220a1461b93f318bd020e36c88ef0017144c005408193062a3a012c3ad18d9002e0448149004a098ca0a82b30292020c040800b01ca06b2040c0830292022426480810ca61b0406580d707b502060d380d504c60acc0d786ab0d96013c4c0814b0016021c05c82ed02660b3c07f8234809f013c97280810631020e0a48263282a0cd405c80d5018a020a06ac0010109020e1318149011250549b080cb0ca61b2c0d38335010e074415981af09921aac46890590192020c0408175005a0c6406a82cf02ce0b8c12a825322ba00dc3d282cb018227ec25f83931d25032e2c9815111a10316072830b01e20722044c1490992098c06580c5277613bc9938189287e0df4044812f26c207441a39355092a0c6a044c00b09da194c33093bb035e0bb439d829f01120c8c06040c5829203d406580c50cc205bc005837f0bc503160a481af0d5613cc209816f018a003c00540c58caa1a5406240cb8292098c3698f7f0dc2411432a816f018b178c00540c1800604ea056c6670b2d02460ba804d8ec20132047c40b0159019e080817c80a713dc4ac404f81061164972403b80220532011d31527520056011801500ce00ec00180151922317c25181f316de1c440658c36807700ec011808f002a07cc0ab80cb04c2013c34f403b8046023c01d90c10fda3e240278a6f017500ee00a80670076014c1044067a87a049c164806c80a7090c7ef803b0046013c33f81571dea0ad41788a4726fa4e02011c003197207cc011401580ce0d7400a4023a8522dca00ac067002200ec00a8023192a302c0298c7e804700ec0338015012217940608bf500460822060d0510bca00ec0338015012219fc1b18feb10021e6ca4588030dd6120414d839303d102460088cb91922301c2f283fb04161e6c19c948a802b0044a1e81530b3603d4164836309f2024465c8c0716de17942e284810d1600548cb40918122302c5b984810f321e12048d2470ffe1dfc95a87851659019e001815d011e090c7ef8aa500222c2401d905106c602ec0ab8ef504222a740338af515f6159c2ee864f0caa0b242a24067842e013e1b19050808316ec06282d28043008410f8265043a085402082d906f227dc14c8fd1009e13dc0a48000809f03044ac40418082012419a4041804203041c040218db250fc47786d90d560874137823d042a013c89c830d010a088401084590772066402040218db223bc3608335010e1aac89c81a701e60214110911504020464010806725d20e8c16e80fa809f23bc36c826f0d5608f4134821514be024422e8459031a0ee42078199010a0106120804f09ee0102048c8ef04d2087436c86c10122088c14387d1045208f410a80fb94be0cd404386ab010a093498c81cd083e0c5c85782df09ee392c76a8eb701f63862075ce991bee3924731896d07c500fe01f88ef054500fe01f80eb269a16d43388233123103ae13680ea85ab0d54018403f84da0a1416a88ef14a60a8c4358667172200fa107c2c1003e00742de81d926320bcc18884b107190566107817681ef0df482880f68137056404d40118c060042070c60301c10bfe30182fe8247048c04d41098212026a0a6c14d013503ae30180ea80db01b404d425184a2026a1a1d29f01350b3e167809a817b02f404d403f8c0600fa082c10501350a8e30182a2818b031404d41ef8c0607ba023c603008d0126024809a81ab035404d422d845a026a016c02d0135056e0ad809a8257180c09542e585ca026a01ec03d01350006000809a825304a404d433ba89a026a0dec1bd0135032e065809a866f180c2d642218442026a0c9c19301350cce2c5809a865b0f1c04d4329a596026a192c84b013505b60b6809a863f1edc04d431b94aa026a06cc0d901350c66297809a82cb059404d431787be026a187c94d01350c0e30192ec86031ca404d42f9872e026a0fec1fd01350bd6a11809a85df180c23442eba68e026a0f1c1e301350ba6a50809a85cf52d404d41198232026a07ec0fd01350b0e1d8809a855b0ab404d40e781ce026a15fd40501350ac69ca809a855f425404d42ab876a026a153d2eb01350a96917809a8533495c04d4295a3e6026a147c6031bc10a363018fda850f41f404d42838aee026a140c57d013509f62bd809a84ef15e404d42758c3e026a139c61d013509be30d809a84d3184404d42658bf6026a131c5f90135097e2fb809a84bb176404d42598bae026a129c5d5013508f6311809a844f124404d421f891a026a10ec48b01350856243809a84270a9404d4207891e026a101c629013507fe313809a83d7)) (q (ReplayFast.packedGroup 6 0x4400480308023005400c800306d20094008905d182e1ff48028035007e4f7402385c50b820d440038c8501662bc2023c019002a0da401280030022417460b87fd200a200401f93dd0f360cdc08b403f98460d4456c81bf186d00d61b4905d182e1ff48028353005f272c9ee89ea8023002400182ff004a00541b485e5000600440d89121068a3c1c1024011806a02842ef8403002210e4012801506d20cf400484530032000c1a88345182e1ffc3bc802f02ea04dc0a19499033211241cf8381033616bc14b8af0805f0ea407c802e8023009400a83690032000c23c8811002204dc2248c668023006423c8811006a121424480a1049a1104012801506d2002422980030122191c1ed828d18ce29b40088072806b009400a83690032000c00380a7138e319a012c01506d20cf400484530032000c0a480350a2250e45e68743035e1934003848106a6271c4f0853f039a009453683810536025c52981f50372035a012cf3523d63cac0ed8024806b00fc001803500a6001c4e38c1a806b00541b485e50d520024229800308fe14143fc88010f36171c2828b33006a014c4f0403588fe001c1388da5049d0056004800305fe00d404d8014806b002422980830536294c1468a25039e000c17f801917ba041c0238073006a2efa039c4a309fe096a023c035177e0ff4008403580a6001c4e38bb2802316841fd84ff000e45bc05088011f920a2c01a84cb1bb1002600c8003002200241429409008e2e5c9f98bbe80b706d46434047800600440049409050a022200cc01900062b9402383511749011e00180471822004402d801118c6057c0f98a61000e2d1410d8bce808f000c00c804715c9016e00182fe808f31041428c630bca0a743ff877f1f1e317a00cc00300b63044039853f013a07dc0a4851128722f340e680b9095e076498c85bd003205ac02388650e550276039800301362e9402d8c11050a135463183690bca1aa427f86bb0e66114c3fe8797013a001c27b80e90b8a0fec6db8340813b02cc627821918bd01ce04d824680b7000c02d89d50136265a02dc00301362e9404e805b03ee0ff403980090166313c23f85250b8220e4530407383ee0ff45d28b4518c64ccc285868b10021e6c03980b3189e14942e0876480e7001c5e78a6080b7000c04d8ba5013a2d141b2844100a6042c13880070012015c282947b00e6171422980a310023694221805a813b1104001809b174a02740fb8053021609c4003800900ae310485280730b8a1b641b4827f0146032c0c883931f4d027616084410006026c5d284d507fa02246318369125620043cd80af0642317c1088c4f0166027430c8006815f0b0404d8ba5219a313c29285c1094902a607a81f881374c5401f4083817608e202dc14909aa068c0d0819101d5014e894932307d6028420384f50d5a052460f87430c9a194c1dd80e100b602cc0ac404198fe32e4341807900a61034356805704ca2f743548149179a1444326849f0ca612b42578c630106094c15682cd1962010429380af03ba03f40d9408398c6001c653846b075a020c7a6408f81060a5203ccc7f18761404003805718c62c5c2c187a1196232e419d891280af0024264800709022a44229829b1ec6294c512828e80630d445844009800e015c142810b04e201e428980a9000e015c142810b04e201e42898009006213e42e28367013501e61bf8285099201e45cb8a5906ce3cc203cc2a1099201e45d989af011e07c45df407987f20a8426485c505de29b463885271071015e02b84c9000e01e45d9808f850a144c1778b9680f3015c06a84c9050a144c0a48271035e001c2e28d9900f2306c53683f9107101e6354800705de2ce460885a705761a442508ef7121214ac13693711851015e03c8c67011e001c2408b5b00ae2efa04dc8391b4a35dc3628d9e811f0a14291407980f213ec27e8285183501e603c8bb316a6001c240805786ca0a1402b407980f228ac03c823906ca023a03cc079000d023e142810b00ad01e62e28481202a4312004c285001208e2018c3f907f6308a004c8c3117e2efc09f8008800f1b94001808f1816001c1428be50062144c5fa93f3041100c6001808f1816001c1428be50a0209c408584c91ebd001e001808f1816002c5fa800700621c5c9f08c0717ca2b2c3418f8d0fba4014a3640078006023c605800700aa03ec60340078006023c605800b17ea2f9400381cb17f9001e001808f1816301c3418be500162fd403c8bf905064b641e0800680f3023c0018c0b0d26301c0058bf517ca0ff425384fb0d4e098c2928669013646ac17d8acb165a3f24160837f03fa06ac52581ed06ce08ec2fa85cd0512270c1488325025a01e207dc1390411026e15c81e48093012404d40f586de02ea047c003011e1acc450808f165a03d43c884f909fe061c5fa40f5811e2cb43ff877f180e524c10440a384e2042c79a408f811e2b2c051803103e60d6c4e140a3811e0d44565408f811e4b34018408f980e1b9428186b30db20da48c087ff0efe0d4c4e18005011e097410484c9271e0cec0518ed906423edc2de8fb4811f023c10440a38efe1e2449e9393067615445fe408f86d2000c60389e50cfe19ac923821905821ffc5fc877f1d464cb4866406780261b644fb9025066a055c79280bb204a1b640f7806c8027) (ReplayFast.packedGroup 6 0x1a0c00c88e511d2308c117801d1f1a1e4c3d080ed20f2047a00cc00904c6003400a837f281a3dfc27c80030016004c0f990a723b6097400f8bbf00321cfc3d08b17000e008c64381fd14ee0d9c11d85f506a22bc41e68165068609dc13a812d0115008e33585ed101e024c2b382b9190a3a8c57840198012098c006801506fe3dfc27c80030d2a002c3c4910100b5003600a8013000600240058023069200940068b39168a007c5b7400d805a00ac20a80250026000c01180150012002c1a484fb0992097413186ab003200bc006816f02d2039412489c8805f00ac00c8191005d006600c800306ca009400484c9020a3cea017c01301421054264800d0d8a044c9b081d1009900b6009802b01420064001802306ca0054004800b069213ec2648f371eda06440cd817a80570064009800300460d9400a800900160d2427d84c909ee3cdc7b686c51ee1009600a80030012002c0098023069213ec26480248033004c0018023002a0024005834909f6132458e8ba50032009628a80c700ed00560018c41040a00543c980030012002c01280130046000c15e402580aa319c9ee8c1a802b005400180130046006e0628bb2802b004c043877f2926002400180550ef219ac131800b0d5613245a98c671836083c34a837f07120b042518c5327ce12dc0d883870726001c07c8eef01420bcc019811c8027000c00d8013233e2eca009c02b0036002400992490006002c00a8bd9172e2efc00fc01d23290056004800b00360054015800904c6004c9ff84f90006492417b801f11ca23a461b866b0d0600741178f8d0f261e8407687e1023d007e015801b0012004c00193dd27ce072c3ca8793000e3f2400e8259140a32b411b801f03da0094547401f8012492400f402b8036091a012c3670526423a00ec77f0f121de400e401997b20cac5cb401380060094042802b00260b4400c89ac8057000c004837d020a00ea00cc025010a000c01580190f261dfca498a0502ba0d4c26f401980064f7461b8139003100ae001800900160d249f08af08033000c26493dd00322e5a012c085000600240058b5b168a2ce49ee87930ef21e243bf8b6f16a600767c782fc80374f840094019a7c2002407b806d00e9004698580ad189d003e28887c0801b13240038011001e0064050800d003a507400d401d8142002412c801d047d006e004801b270609d4887401b818e002413182590d560f941be837f0016028412680c1000600bc1a481610396091200cc00f000e004405084c9001a031c1be800904b20dfc13580250056006c016936103a244e404880b1033600240058019005f03040018522803300bc00c8efe805f000c040402d82420a940968175032a066409a80d9009500ae050837f0012098c0ab8335005e1b1401681b7025a0594811802b054e0d64155402d8142052c0168164805f02840048333032606dc016c135032a05d2012c01109d6001a007c0070022028426480c706fa002412c8213004a099c03283d10012084c030837f04c61aac11581e103be08a40ff837302ae1b1436080ef001d0096004821306fe1a4c13e8287217213aa008c00709920034063837d00120964008801f003a0894032802503f620b41d0401d86fe42e40048259001652c438181c5005a007421083a51f4a0dcc1418548803f1a4c13183ef053e1eec0164011800e1324004826306fa031c018837f002206540c491bf0342007c0ba839b013200d200fc157069a052a008c031000e132400680c706fa0dfc004826300161aac0088143028a060c0cd802f01e6059420b8135003e0cd2017c00913ee46f40608247006a0c849b09063271e00dc3ee80c3200a000c017403581ba20fc490812123fe00f420240118062001c264800d06fa0dfc0088035000e132400681750023031c00482630d5605c406493f9002100d64fb8009025a063489c82a5056200e2018c37f06fa001c2648031237a0c9c06d40318012098c01891b51e420174004906304620baa018c0c700ba00341be800904b20dfc131800b0d5600c48318231040611e48de82470006036c09c8894803f0514125801f02c500c603283d100c2002400781890222052c40a80f2801f38cc060400d86fa002413186ab001a003c0c18031001209640be8099084610c4125807b003e058c4fb4031814205f2012c693061d003e006800f085205fa00ccdfb04f23b5a007c00f13010036006800fa36a3dc2006c0250032031c1be800904b20dfc13186ab13023dc402786c104e600c44fb808722be0034007817727f2010c2c087de801f031c1be800904b20dfc00586ab0286065401a800f01a201f43818286806b09648af800d044e018401f803501a212ec143403f806a08a4179870f02c500d612c81d70fbe0144016400f8012089c02581a7026a050c0a2833522be0b5c1d3800e806302840bf402586fa0dfc0c1817d00120964050809913ee178c16382c500a2092c0164019801209641bf805f00ca07441038019086610d405082a906360a0441f80668033017c0048259040e0194031826300d2078c10186c505522604050818302f90056182936c802302840b9800902ea05e41a6809f04a20c72004c00300120bfc0018015067a004402b800908a62a4414d8a53144a0a3400c80b3194e32e426983030ade3dda00cc003002a))) (q (q (ReplayFast.packedGroup 5 0x6dc0c784f704b2004c132821508060afc2388d3f02da0012010c009043a087c01082d9035205c4096876100cd001600280f0807f0014020403d800a01e201dc005020d00e6002810e806f00144894035800a1fba019c005285100c600282e6805f001436c402d800a329a015c00518c500960028b728047001465c401f800a31fa00cc005196100560028c3a801f001464a400d800a003c0064011800a0e02007c0050022000c0e9400d801a003a008c0050a02140c0018c3a801f1b64824400d800a003400786d9099205a400880151d3e39a400c8966801f001400f84c9001a004408180150db2145c0a481751cd2003c00cc0050db200240d18dfd003202dc0364019800a198a008c0050db2004400c81971c0e05a47294019800a004436c8a75002a00640bd801f0032001436c819f002a06842648175019a145c0e386ad09c60c4c1c58562803f001436c801515d1006600286d9002a132400c8e0b02e6007200cc4c9003a001436c81a102e60e1c70b40118032007c00286d9033e004200fc0050db229d200cc005002a1b6400c819b032e388c1c38e3e803b00144ac4019800a03e400a86d902ea00640d08e231c3a046c03783911c6e0e4c529801d0ebe0c5438a833d06a61cb406783811c4e0c249448e2c803b0b6c0678e268033001407c801502ea029436c81a5003239641c38e5e8033001436c9499000a037c03780a501f2005436c833f027a1c8c38983e700320e1c7454019800a1b64069801904f6020a00cc12526aa40d418380cf05e5005600286d9037206440c78185031600340b78171002a38fc6ee8e071c3a3714037833f01be02d4427876914a61c8c39287130e020f9c046806b1c6e08a412b4015800a00340b8816f030a063c0c881b90db200546ed8e171c12370419f80e3016a213c3b48a530e461c9438d870d0e02079c59d806b1c26088c7064015800a063c36c8011000a04540068171030a063c0c881b70db2004c26a84c91e7639a46ec81d50282213c5018f2114a60b4481a4013800a145a008c4c91bf9003600284c912b100060a485110001002e03882e4800b003400981f3000600645d2800506a22b92002c003001a492400c8c110012002c00981f3174a005462f81f704c60dfca068f7f09f2132434a91db058200140738c4f0022106c0d58c5503da0bec7e48a6106ce08ec2fa828905220e4c192812d1d19006600692490012098c00a837f281a000c005801303e61a5412e801919222f6461b93dd19d6314c0e5879508f206c46568fc9151e0d9c11d85f5055e09d40454019801a49240048263002a0dfc7bf84f900060bdc00591db0cd6) (ReplayFast.packedGroup 4 0x3e004840d0a220c045e686530cc20004007819d01fe06340ad8109004d003e004840d0a220c045e686530cc2193400082650d5a04a423b831f05b242bc17081fd02b60434025400b81520016002803700460094017803300120122002c02b001e002c2f0800f000a12b400b40058012003c0058013002a00b426480050d5a09942068253059a0edc2a68017038212bc116803e800b00241298265043a0a040024017801e2f340054015802a006401180130eaa001a00ac009001e002c0118013081a099400386ad03fa1a5c196801f09421a0c00a802d06e6440c86380bf09f21dec2b38035002e1ddc17a83c1025a1314014807f0206528a00ac0090d2e07f420682650d5a094c04782ad05060b3432682f50652070c22d92a3012a1f9a005c0090026001c0078015003e00742c1801904be002c01e401d8012007c00a8013000e003c35690e5005a094c2c180190d2e0ab4141864d05ea0ca495c8549104648ea009c00f0e860032007c01f001e19ac011400f8992003c27b801c801f002400784fb04b2010c7b68013042a09947c383a922461e0c3f2802327aa0012021c041001e0bdc0218321004608bc9c74043805e044a020c4f70012010410a800c808301040b88009037206dc017800d04ca0be415f81bd1a7d01060b880090372)) (q (ReplayFast.packedGroup 3 0xba42b38af116fe3242008c001000a002c4b1800f15e2140c34486b90ffe1dfc7c78c9080170004005400f8012003c05e803b000200141a2800f0022132479d8e9f1eea004e0cd81a3034239a402c8dfc8023002400780bd0992004479d400f801a000402080050882003c0098f3f030606440c4818d1cd63de47298e010a061be402288cc802700141b1836927862efa007c4ff1ef2063c0c2818b032238047358e531e7e01bc1b4836f089a48740554001801a0024000818113ee003c264803b1e75003e0048181081a14441808bcd095e19840a4943900020994008800f05da0c2c0108331065e418c09184b90061) (ReplayFast.packedGroup 2 0x1780030012001c005800f000200141a28aeb18ce3d040068b530cee3102006c37900350026003800b0002001427c8c670072132449480131e75001e000800501520024000800d0022001c201821504ca00142818689001e1ae43ff87890efe005425384c10782048ca4c40158012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28264 : (runProg 6 (evenMask 217) (s28264,get4 s28264 0) p28264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h44 h46 h48 h64 h78 h79 h87 h96 h106 h107 h112 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u94 := (R u30 Z1500 30)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28264 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3884,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z964 u87 87),(R Z5188 u126 126),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u53 Z1891 53),(R Z5702 u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2846 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4314,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1146,(R Z5302 u87 87),Z1146,Z1146⟩,⟨(R u48 Z2044 48),Z5823,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u57 Z3001 57),(R Z7433 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4592 u107 107),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1363,(R Z5413 u126 126),Z1363,Z1363⟩,⟨(R u48 Z2406 48),Z6210,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3376,(R (R Z7681 u44 44) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z733 79),Z5082,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5528,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2713 u124 124),(R Z6610 u44 44),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4176,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1002 68),(R Z5214 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1955,(R Z5729 u124 124),Z1955,Z1955⟩,⟨Z2904,(R Z7198 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u78 Z274 78),Z4366,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u32 Z1202 32),Z5323,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2086 57),Z5859,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7485 u46 46) u64 64),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4642 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,(R Z5444 u106 106),Z1394,Z1394⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z6334 u46 46),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3443,(R (R Z7726 u44 44) u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u79 Z750 79),Z5101,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u65 Z1698 65),(R Z5547 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2735 53),Z6662,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4224 u87 87),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5233 u87 87) u126 126),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,(R (R (R Z5759 u106 106) u107 107) u126 126),Z1977,Z1977⟩,⟨(R u57 Z2927 57),(R Z7267 u44 44),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4414 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1265 121),(R Z5354 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2210 u44 44),Z5970,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3244,Z7581,Z3244,Z3244⟩⟩,⟨⟨(R Z624 u14 14),Z4706,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u30 Z1455 30),(R Z5468 u106 106),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2601,Z6406,Z2601,Z2601⟩,⟨Z3540,(R Z7795 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u65 Z843 65),(R Z5135 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5565,Z1765,Z1765⟩,⟨(R u53 Z2754 53),(R Z6747 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4270,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1115,(R (R (R Z5275 u87 87) u106 106) u126 126),Z1115,Z1115⟩,⟨Z2012,(R (R Z5787 u106 106) u124 124),Z2012,Z2012⟩,⟨(R u121 Z2944 121),(R Z7383 u44 44),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4540,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1322,(R Z5378 u106 106),Z1322,Z1322⟩,⟨Z2321,Z6078,Z2321,Z2321⟩,⟨Z3318,(R Z7632 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z679 78),(R Z5059 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u30 Z1518 30),Z5495,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2662,(R Z6490 u64 64),Z2662,Z2662⟩,⟨Z3635,(R Z7835 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z903,(R (R Z5163 u107 107) u126 126),Z903,Z903⟩,⟨(R u4 Z1837 4),Z5658,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,(R Z6945 u64 64),Z2806,Z2806⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4124 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u87 87),(R Z5192 u126 126),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1907 117),(R Z5706 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2881 u64 64),(R Z7067 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z225,(R Z4336 u107 107),Z225,Z225⟩,⟨Z1151,(R (R Z5307 u87 87) u124 124),Z1151,Z1151⟩,⟨Z2060,Z5831,Z2060,Z2060⟩,⟨(R u57 Z3011 57),Z7441,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4606 u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1372,(R Z5417 u126 126),Z1372,Z1372⟩,⟨Z2413,Z6262,Z2413,Z2413⟩,⟨Z3384,(R Z7687 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z737 79),Z5087,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1611 32),(R Z5532 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2717 u124 124),Z6622,(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4190 u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5219 u87 87) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1963,(R Z5741 u126 126),Z1963,Z1963⟩,⟨Z2908,Z7216,Z2908,Z2908⟩⟩,⟨⟨(R Z303 u15 15),(R Z4388 u107 107),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5328,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u57 Z2100 57),(R Z5864 u126 126),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7501,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4678,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1407 32),Z5449,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6348 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3489,(R Z7732 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z754 79),(R Z5106 u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,(R Z5551 u107 107),Z1712,Z1712⟩,⟨(R u117 Z2740 117),(R (R Z6674 u44 44) u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4240 u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z5252 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1986,(R (R Z5766 u106 106) u126 126),Z1986,Z1986⟩,⟨(R u121 Z2931 121),(R Z7282 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4472,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1274 121),(R Z5360 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),Z5998,(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨Z3257,(R Z7587 u64 64),Z3257,Z3257⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4714 u126 126),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R Z1496 u94 94),(R Z5473 u107 107),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2609,Z6422,Z2609,Z2609⟩,⟨Z3574,(R (R Z7808 u44 44) u46 46),Z3574,Z3574⟩⟩,⟨⟨Z859,Z5143,Z859,Z859⟩,⟨Z1803,Z5576,Z1803,Z1803⟩,⟨(R u53 Z2758 53),(R Z6801 u44 44),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3827⟩⟩,⟨⟨⟨Z175,Z4282,Z175,Z175⟩,⟨(R Z1124 u94 94),(R (R Z5281 u87 87) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2021,(R Z5795 u107 107),Z2021,Z2021⟩,⟨(R u57 Z2948 57),(R (R Z7391 u44 44) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4547 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1334,(R (R Z5387 u107 107) u124 124),Z1334,Z1334⟩,⟨Z2326,Z6114,Z2326,Z2326⟩,⟨Z3335,(R Z7639 u46 46),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z685 78),(R Z5065 u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1557 32),(R Z5500 u124 124),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2667,Z6510,Z2667,Z2667⟩,⟨Z3677,(R Z7841 u64 64),Z3677,Z3677⟩⟩,⟨⟨Z914,(R Z5169 u124 124),Z914,Z914⟩,⟨(R u68 Z1854 68),(R Z5664 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2810 53),(R Z6981 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R Z5200 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),(R (R Z5715 u106 106) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2893,(R Z7124 u46 46),Z2893,Z2893⟩⟩,⟨⟨Z251,Z4354,Z251,Z251⟩,⟨Z1182,(R (R Z5312 u87 87) u126 126),Z1182,Z1182⟩,⟨Z2072,(R (R Z5835 u124 124) u126 126),Z2072,Z2072⟩,⟨(R u57 Z3015 57),(R Z7463 u44 44),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4614 u107 107) u126 126),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1376,(R Z5422 u107 107),Z1376,Z1376⟩,⟨(R u79 Z2442 79),Z6298,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3413,(R Z7701 u46 46),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z741 79),(R Z5092 u106 106),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u32 (R u30 Z1618 30) 32),Z5537,(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R u53 Z2724 53),(R Z6634 u44 44),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4198 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1016 68),(R Z5224 u87 87),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1969,(R Z5747 u124 124),Z1969,Z1969⟩,⟨(R u57 Z2914 57),Z7242,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z330 u87 87),Z4400,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5332,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5868 u126 126),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7533,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4690,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1423,(R Z5455 u107 107),Z1423,Z1423⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6370,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,(R Z7782 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z758,Z5111,Z758,Z758⟩,⟨Z1739,(R (R Z5556 u107 107) u124 124),Z1739,Z1739⟩,⟨(R u117 Z2744 117),(R (R Z6685 u44 44) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4248 u87 87) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u30 Z1087 30),(R (R Z5259 u87 87) u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2001,(R Z5778 u106 106),Z2001,Z2001⟩,⟨(R u121 Z2936 121),(R (R Z7286 u44 44) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4502 u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,(R Z5364 u107 107),Z1288,Z1288⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z6014 u46 46),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3261,(R Z7618 u44 44),Z3261,Z3261⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4722 u124 124) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R (R Z5478 u107 107) u124 124),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2623,Z6442,Z2623,Z2623⟩,⟨Z3581,(R (R Z7823 u44 44) u46 46),Z3581,Z3581⟩⟩,⟨⟨Z887,(R Z5153 u106 106),Z887,Z887⟩,⟨(R Z1816 u107 107),Z5580,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u53 Z2762 53),(R Z6852 u46 46),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z187 1),Z4298,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1128 u94 94),(R Z5286 u87 87),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2026,(R (R Z5809 u107 107) u126 126),Z2026,Z2026⟩,⟨(R u57 Z2952 57),(R Z7419 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4556 u106 106) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R Z5395 u126 126),Z1338,Z1338⟩,⟨Z2346,(R Z6150 u44 44),Z2346,Z2346⟩,⟨Z3351,(R Z7656 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z693 78),(R Z5072 u87 87),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1564,(R Z5507 u124 124),Z1564,Z1564⟩,⟨Z2678,Z6526,Z2678,Z2678⟩,⟨Z3684,(R (R (R Z7845 u44 44) u46 46) u64 64),Z3684,Z3684⟩⟩,⟨⟨Z938,Z5179,Z938,Z938⟩,⟨(R u68 Z1862 68),(R (R Z5678 u107 107) u126 126),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2820 53),(R Z7005 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4160,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z5206 u87 87) u126 126),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1948 u46 46),(R Z5720 u107 107),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2898,(R (R Z7163 u44 44) u46 46),Z2898,Z2898⟩⟩,⟨⟨(R u78 Z263 78),(R Z4361 u126 126),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1190 32),(R Z5317 u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2080 u112 112),(R Z5855 u126 126),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R (R Z3050 u107 107) u124 124),(R Z7478 u64 64),(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4626,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1390,Z5427,Z1390,Z1390⟩,⟨(R u48 Z2463 48),Z6318,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3424,(R Z7718 u44 44),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z745 79),Z5097,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u1 Z1663 1),(R (R Z5542 u106 106) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2728 53),(R Z6653 u44 44),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4214 u87 87) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1036 53),(R Z5229 u87 87),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1973,(R Z5751 u124 124),Z1973,Z1973⟩,⟨(R u57 Z2921 57),Z7259,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4410 u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1242 57),(R Z5338 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),(R (R Z5872 u124 124) u126 126),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3234 u64 64),(R Z7558 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z618,(R Z4701 u126 126),Z618,Z618⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5462 u126 126),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2576,(R Z6382 u44 44),Z2576,Z2576⟩,⟨Z3505,(R Z7788 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5128 u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1761,Z5561,Z1761,Z1761⟩,⟨(R u117 Z2749 117),(R Z6708 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4256,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1103,(R (R Z5266 u87 87) u126 126),Z1103,Z1103⟩,⟨Z2007,(R (R Z5783 u106 106) u124 124),Z2007,Z2007⟩,⟨(R u121 Z2940 121),(R Z7306 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z384,(R Z4520 u107 107),Z384,Z384⟩,⟨Z1302,(R Z5371 u126 126),Z1302,Z1302⟩,⟨(R Z2316 u46 46),Z6066,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R (R Z7626 u44 44) u64 64),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4730 u126 126),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u30 Z1509 30),(R Z5485 u124 124),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2647,Z6462,Z2647,Z2647⟩,⟨Z3613,(R Z7831 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z895,(R Z5157 u107 107),Z895,Z895⟩,⟨(R u4 Z1825 4),(R (R Z5584 u124 124) u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2783 117),(R (R Z6877 u44 44) u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4306 u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1135,(R Z5291 u87 87),Z1135,Z1135⟩,⟨Z2030,(R Z5813 u107 107),Z2030,Z2030⟩,⟨(R u121 Z2981 121),Z7428,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z440,(R Z4574 u106 106),Z440,Z440⟩,⟨Z1346,Z5408,Z1346,Z1346⟩,⟨Z2401,Z6178,Z2401,Z2401⟩,⟨Z3357,(R Z7674 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5077,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u79 Z1591 79),(R Z5523 u107 107),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2698,(R Z6581 u44 44),Z2698,Z2698⟩,⟨Z3696,(R (R Z7850 u46 46) u64 64),Z3696,Z3696⟩⟩,⟨⟨Z945,Z5183,Z945,Z945⟩,⟨(R u53 Z1874 53),(R Z5696 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2834 117),(R (R Z7027 u44 44) u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u87 87),Z5189,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u117 Z1900 117),(R Z5703 u126 126),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2859,(R Z7035 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z214 65),Z4316,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1147,(R Z5303 u87 87),Z1147,Z1147⟩,⟨Z2053,Z5824,Z2053,Z2053⟩,⟨(R u57 Z3002 57),Z7435,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,(R Z4600 u107 107),Z493,Z493⟩,⟨Z1364,Z5414,Z1364,Z1364⟩,⟨(R u48 Z2407 48),(R Z6214 u44 44),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3378,(R Z7682 u46 46),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z734 79),Z5084,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z5529 u124 124),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨(R Z2714 u124 124),(R Z6611 u44 44),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4178 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5216 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1957,(R Z5730 u126 126),Z1957,Z1957⟩,⟨Z2905,(R Z7201 u64 64),Z2905,Z2905⟩⟩,⟨⟨Z277,Z4368,Z277,Z277⟩,⟨Z1205,(R Z5324 u124 124),Z1205,Z1205⟩,⟨(R u57 Z2089 57),(R (R Z5860 u124 124) u126 126),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7487 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4644 u126 126),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1395 32),(R Z5445 u107 107),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2507,Z6338,Z2507,Z2507⟩,⟨Z3445,(R Z7727 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z751 79),Z5103,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u65 Z1700 65),(R (R Z5548 u106 106) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2736 53),Z6666,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4232 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),(R Z5234 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1981,(R (R Z5760 u106 106) u107 107),Z1981,Z1981⟩,⟨(R u57 Z2928 57),(R Z7271 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4415 u126 126),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1268 121),Z5355,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2212 u44 44),Z5974,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3245,Z7582,Z3245,Z3245⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4708,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1473,(R (R Z5470 u106 106) u124 124),Z1473,Z1473⟩,⟨Z2602,Z6407,Z2602,Z2602⟩,⟨Z3543,(R Z7796 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R u65 Z849 65),(R Z5136 u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,Z5573,Z1782,Z1782⟩,⟨(R u53 Z2755 53),(R Z6759 u44 44),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4272,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1118,(R (R Z5277 u87 87) u107 107),Z1118,Z1118⟩,⟨Z2013,(R (R Z5788 u106 106) u126 126),Z2013,Z2013⟩,⟨(R u121 Z2945 121),(R Z7387 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4544 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1328,(R (R Z5379 u106 106) u124 124),Z1328,Z1328⟩,⟨Z2322,(R Z6086 u46 46),Z2322,Z2322⟩,⟨Z3319,Z7634,Z3319,Z3319⟩⟩,⟨⟨(R u78 Z680 78),(R Z5062 u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1553,(R Z5497 u126 126),Z1553,Z1553⟩,⟨Z2663,Z6498,Z2663,Z2663⟩,⟨Z3647,(R (R Z7836 u44 44) u64 64),Z3647,Z3647⟩⟩,⟨⟨Z908,(R Z5164 u107 107),Z908,Z908⟩,⟨(R u68 Z1848 68),(R Z5660 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2807 53),Z6953,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4126,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5193 u87 87),Z970,Z970⟩,⟨(R u117 Z1909 117),(R Z5707 u126 126),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2883 u64 64),(R Z7081 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z228,Z4340,Z228,Z228⟩,⟨Z1153,(R (R Z5308 u87 87) u126 126),Z1153,Z1153⟩,⟨Z2062,(R Z5832 u124 124),Z2062,Z2062⟩,⟨(R u57 Z3012 57),(R Z7443 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4608 u107 107),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1373,Z5419,Z1373,Z1373⟩,⟨Z2415,Z6266,Z2415,Z2415⟩,⟨Z3385,Z7698,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z738 79),Z5088,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1612 32),(R Z5533 u107 107),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2718 u124 124),(R Z6626 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4192 u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5220 u87 87) u126 126),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,(R Z5744 u124 124),Z1965,Z1965⟩,⟨Z2909,Z7221,Z2909,Z2909⟩⟩,⟨⟨(R Z307 u15 15),Z4390,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R (R Z1230 u87 87) u96 96),Z5329,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u57 Z2102 57),Z5865,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7506,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4680,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1413 32),(R Z5451 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6350,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3491,(R Z7775 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z755 79),Z5107,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1726,(R Z5553 u107 107),Z1726,Z1726⟩,⟨(R u117 Z2741 117),(R Z6677 u44 44),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4242 u87 87) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1070 u87 87),(R (R Z5256 u87 87) u126 126),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1995,(R Z5767 u106 106),Z1995,Z1995⟩,⟨(R u121 Z2932 121),(R (R Z7283 u44 44) u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4474 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),(R Z5361 u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),Z6002,(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨Z3258,Z7599,Z3258,Z3258⟩⟩,⟨⟨(R u78 Z631 78),(R Z4716 u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1497 u94 94),(R Z5475 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2610,Z6425,Z2610,Z2610⟩,⟨Z3575,(R Z7809 u44 44),Z3575,Z3575⟩⟩,⟨⟨Z864,(R Z5146 u126 126),Z864,Z864⟩,⟨(R Z1813 u107 107),Z5577,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2759 53),(R Z6824 u44 44),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4290,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,(R (R (R Z5282 u87 87) u107 107) u124 124),Z1125,Z1125⟩,⟨Z2022,(R Z5802 u107 107),Z2022,Z2022⟩,⟨(R u57 Z2949 57),(R (R Z7394 u46 46) u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4548 u126 126),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1335 u94 94),(R (R Z5388 u107 107) u126 126),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2342,Z6126,Z2342,Z2342⟩,⟨Z3337,Z7640,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z687 78),(R Z5067 u87 87),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u32 Z1558 32),(R Z5501 u126 126),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2668,(R Z6513 u44 44),Z2668,Z2668⟩,⟨Z3680,(R Z7842 u64 64),Z3680,Z3680⟩⟩,⟨⟨Z915,(R Z5170 u126 126),Z915,Z915⟩,⟨(R u68 Z1857 68),(R (R Z5670 u106 106) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2817 53),Z6983,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R Z5202 u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),(R Z5716 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2894,(R Z7127 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R Z253 u14 14),Z4356,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1184 32),Z5313,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2077 u112 112),(R Z5836 u124 124),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u121 Z3036 121),(R Z7469 u44 44),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z546,(R (R Z4615 u107 107) u126 126),Z546,Z546⟩,⟨Z1377,Z5423,Z1377,Z1377⟩,⟨(R u79 Z2443 79),Z6302,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3415,(R Z7704 u64 64),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z742 79),(R Z5093 u107 107),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R u30 Z1620 30) 32),Z5538,(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R u53 Z2725 53),Z6642,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3737⟩⟩,⟨⟨⟨Z88,(R Z4200 u87 87),Z88,Z88⟩,⟨Z1023,(R (R Z5225 u87 87) u106 106),Z1023,Z1023⟩,⟨Z1970,(R Z5748 u126 126),Z1970,Z1970⟩,⟨(R u57 Z2917 57),(R Z7243 u44 44),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z334,Z4406,Z334,Z334⟩,⟨(R Z1234 u96 96),Z5334,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5869 u124 124) u126 126),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3211,(R Z7552 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z592 68),Z4692,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1441 u96 96),Z5456,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6377,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3500,(R Z7783 u46 46),Z3500,Z3500⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5112 u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨Z1744,(R (R Z5557 u107 107) u126 126),Z1744,Z1744⟩,⟨(R u117 Z2745 117),(R (R Z6686 u44 44) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4250 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1088,(R Z5260 u87 87),Z1088,Z1088⟩,⟨Z2003,(R Z5779 u106 106),Z2003,Z2003⟩,⟨(R u121 Z2937 121),(R (R Z7289 u46 46) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4504 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1291,Z5367,Z1291,Z1291⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6018,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3263,(R Z7622 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4724 u124 124) u126 126),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R (R Z5479 u107 107) u126 126),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2634,(R Z6446 u64 64),Z2634,Z2634⟩,⟨Z3591,(R Z7824 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z888,(R (R Z5154 u106 106) u124 124),Z888,Z888⟩,⟨(R Z1817 u107 107),(R Z5581 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u53 Z2763 53),(R Z6869 u44 44),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z192 1),Z4300,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1130,(R Z5288 u87 87),Z1130,Z1130⟩,⟨Z2027,(R Z5810 u107 107),Z2027,Z2027⟩,⟨(R u57 Z2953 57),(R Z7422 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4560 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1339 u94 94),Z5396,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2347,(R Z6154 u46 46),Z2347,Z2347⟩,⟨Z3352,(R Z7659 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z696 78),Z5073,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1566,(R Z5508 u126 126),Z1566,Z1566⟩,⟨Z2680,(R Z6530 u64 64),Z2680,Z2680⟩,⟨Z3689,(R Z7846 u44 44),Z3689,Z3689⟩⟩,⟨⟨Z940,(R Z5180 u124 124),Z940,Z940⟩,⟨(R u68 Z1863 68),Z5681,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2821 53),(R Z7008 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4168,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z5208 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1949 u46 46),(R (R Z5723 u107 107) u126 126),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2899,(R Z7164 u44 44),Z2899,Z2899⟩⟩,⟨⟨Z264,(R Z4362 u126 126),Z264,Z264⟩,⟨(R u32 Z1191 32),(R Z5318 u107 107),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2081 u112 112),Z5856,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7479 u44 44) u46 46),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z4628,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1391,(R Z5428 u124 124),Z1391,Z1391⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),Z6322,(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3425,(R Z7722 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z747 79),Z5098,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1689 65),(R Z5543 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R Z6654 u44 44),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4218 u87 87) u107 107),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5230 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1974,(R Z5752 u126 126),Z1974,Z1974⟩,⟨(R u57 Z2922 57),(R Z7260 u44 44),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4411 u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1248 57),Z5339,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5954,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R Z3235 u64 64),(R (R Z7560 u44 44) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z619,(R Z4702 u126 126),Z619,Z619⟩,⟨(R (R Z1446 u96 96) u124 124),Z5463,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2581,(R Z6386 u46 46),Z2581,Z2581⟩,⟨Z3521,(R (R Z7790 u44 44) u64 64),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z814 1),(R Z5129 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u106 106),Z5562,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2751 117),(R Z6710 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4258,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1105,(R (R (R Z5268 u87 87) u106 106) u107 107),Z1105,Z1105⟩,⟨Z2008,(R (R Z5784 u106 106) u126 126),Z2008,Z2008⟩,⟨(R u121 Z2941 121),Z7350,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z387,Z4524,Z387,Z387⟩,⟨(R u30 Z1305 30),(R (R Z5373 u106 106) u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2318 u46 46),Z6070,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z7627 u46 46),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4732 u126 126),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z5486 u126 126),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2658,Z6470,Z2658,Z2658⟩,⟨Z3616,(R Z7832 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z897,(R Z5159 u107 107),Z897,Z897⟩,⟨(R u4 Z1828 4),(R Z5585 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),(R Z6900 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4308 u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1137,(R Z5298 u87 87),Z1137,Z1137⟩,⟨(R u48 Z2032 48),(R (R (R Z5814 u107 107) u124 124) u126 126),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7429 u44 44),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4580 u106 106) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1347,(R Z5410 u126 126),Z1347,Z1347⟩,⟨(R u48 Z2402 48),Z6182,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3372,(R Z7677 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5078 u106 106),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1592,Z5524,Z1592,Z1592⟩,⟨Z2699,(R Z6582 u44 44),Z2699,Z2699⟩,⟨Z3707,(R (R Z7851 u46 46) u64 64),Z3707,Z3707⟩⟩,⟨⟨Z947,(R Z5185 u126 126),Z947,Z947⟩,⟨(R u53 Z1879 53),Z5698,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2835 117),(R Z7028 u44 44),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3886,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z967,(R (R Z5190 u124 124) u126 126),Z967,Z967⟩,⟨(R u117 Z1903 117),Z5704,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2878,(R Z7036 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z218 65),Z4328,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1149,(R (R Z5305 u87 87) u126 126),Z1149,Z1149⟩,⟨Z2057,(R Z5826 u126 126),Z2057,Z2057⟩,⟨(R u57 Z3003 57),(R Z7439 u44 44),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z509,(R Z4602 u107 107),Z509,Z509⟩,⟨Z1368,(R (R Z5415 u124 124) u126 126),Z1368,Z1368⟩,⟨(R u48 Z2409 48),(R Z6218 u46 46),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3380,(R (R Z7684 u46 46) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z735 79),(R Z5085 u124 124),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z5530 u126 126),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2715,(R Z6614 u46 46),Z2715,Z2715⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4182 u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1006 68),(R Z5217 u87 87),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1959,Z5731,Z1959,Z1959⟩,⟨Z2906,(R Z7210 u44 44),Z2906,Z2906⟩⟩,⟨⟨Z281,Z4380,Z281,Z281⟩,⟨Z1221,(R Z5325 u126 126),Z1221,Z1221⟩,⟨(R u57 Z2093 57),(R Z5861 u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7488 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4648,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1398,Z5446,Z1398,Z1398⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6342,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3446,(R (R Z7729 u46 46) u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u79 Z752 79),Z5104,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u65 Z1703 65),(R (R Z5549 u106 106) u126 126),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2737 117),(R Z6669 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4236 u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1059 117),(R Z5247 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1982,(R Z5762 u106 106),Z1982,Z1982⟩,⟨(R u57 Z2929 57),(R Z7277 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4416 u126 126),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1270 121),Z5357,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2213 u44 44),Z5982,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3247,(R Z7584 u46 46),Z3247,Z3247⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4710 u124 124),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1484,(R (R Z5471 u106 106) u126 126),Z1484,Z1484⟩,⟨Z2607,Z6414,Z2607,Z2607⟩,⟨Z3550,(R Z7803 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),Z5137,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z5574 u124 124),Z1787,Z1787⟩,⟨(R u53 Z2756 53),(R Z6763 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4274 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1121,(R (R Z5279 u87 87) u107 107),Z1121,Z1121⟩,⟨Z2014,(R (R Z5793 u107 107) u124 124),Z2014,Z2014⟩,⟨Z2946,(R (R Z7388 u44 44) u46 46),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z415 65),(R Z4545 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1329,(R (R Z5380 u106 106) u126 126),Z1329,Z1329⟩,⟨Z2323,Z6090,Z2323,Z2323⟩,⟨Z3323,Z7637,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z5063 u87 87) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1554 32),Z5498,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2665,Z6502,Z2665,Z2665⟩,⟨Z3672,(R Z7837 u46 46),Z3672,Z3672⟩⟩,⟨⟨Z911,Z5166,Z911,Z911⟩,⟨(R u68 Z1851 68),(R Z5661 u126 126),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2808 53),Z6965,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4128,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z5194 u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1911 117),(R (R Z5708 u106 106) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2890,(R Z7106 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R Z249 u14 14),Z4346,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1154,(R Z5309 u87 87),Z1154,Z1154⟩,⟨Z2066,(R Z5833 u126 126),Z2066,Z2066⟩,⟨(R u57 Z3013 57),(R Z7456 u44 44),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z4610 u107 107) u124 124),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1374,Z5420,Z1374,Z1374⟩,⟨Z2418,(R Z6274 u44 44),Z2418,Z2418⟩,⟨Z3386,Z7699,Z3386,Z3386⟩⟩,⟨⟨(R u79 Z739 79),Z5090,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u32 Z1614 32),Z5534,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2721 53),Z6630,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4194 u87 87),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5221 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,(R Z5745 u126 126),Z1966,Z1966⟩,⟨Z2910,(R Z7226 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u79 Z316 79),Z4392,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1231 u87 87),(R Z5330 u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u121 Z2126 121),(R (R Z5866 u124 124) u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7507 u44 44),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4686 u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1418,(R Z5452 u126 126),Z1418,Z1418⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6354,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3493,(R Z7778 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z756 79),Z5109,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1729,(R Z5554 u107 107),Z1729,Z1729⟩,⟨(R u117 Z2742 117),(R Z6678 u44 44),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4244 u87 87) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1076,(R Z5257 u87 87),Z1076,Z1076⟩,⟨Z1998,(R (R Z5776 u106 106) u124 124),Z1998,Z1998⟩,⟨(R u121 Z2933 121),(R Z7284 u44 44),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4478 u107 107),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),Z5362,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),Z6006,(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨Z3259,(R Z7604 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u78 Z632 78),Z4718,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1498 u94 94),(R Z5476 u107 107),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2611,Z6426,Z2611,Z2611⟩,⟨Z3577,(R (R Z7811 u44 44) u64 64),Z3577,Z3577⟩⟩,⟨⟨Z882,(R Z5149 u106 106),Z882,Z882⟩,⟨Z1814,(R Z5578 u124 124),Z1814,Z1814⟩,⟨(R u53 Z2760 53),Z6836,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4292,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1126 u94 94),(R (R (R Z5283 u87 87) u107 107) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2024,(R (R Z5805 u107 107) u126 126),Z2024,Z2024⟩,⟨(R u57 Z2950 57),(R Z7396 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4552,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u94 94),(R Z5389 u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2344,Z6138,Z2344,Z2344⟩,⟨Z3339,(R Z7642 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z5070 u87 87) u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1560 32),(R Z5504 u126 126),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2671,(R Z6514 u44 44),Z2671,Z2671⟩,⟨Z3682,(R (R Z7843 u44 44) u46 46),Z3682,Z3682⟩⟩,⟨⟨Z917,Z5171,Z917,Z917⟩,⟨(R u68 Z1859 68),(R Z5671 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2818 53),(R Z6988 u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4150 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z5204 u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1924,(R Z5717 u107 107),Z1924,Z1924⟩,⟨Z2895,(R Z7141 u46 46),Z2895,Z2895⟩⟩,⟨⟨(R Z254 u14 14),(R Z4358 u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1186,Z5315,Z1186,Z1186⟩,⟨(R Z2078 u112 112),(R Z5837 u126 126),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z3038 121),(R Z7473 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4616 u107 107) u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1388,Z5425,Z1388,Z1388⟩,⟨(R u79 Z2447 79),Z6306,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3417,(R Z7713 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z743 79),Z5094,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1623 32),(R Z5539 u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2726 53),Z6646,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4208 u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5226 u87 87) u107 107),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1971,Z5749,Z1971,Z1971⟩,⟨(R u57 Z2918 57),(R Z7244 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4408,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,Z5336,Z1235,Z1235⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5870 u124 124),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R Z3232 u64 64),(R Z7556 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z595,Z4696,Z595,Z595⟩,⟨(R (R Z1442 u96 96) u124 124),Z5458,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2560,Z6378,Z2560,Z2560⟩,⟨Z3501,(R Z7786 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5113 u126 126),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨Z1750,(R Z5558 u107 107),Z1750,Z1750⟩,⟨(R u117 Z2747 117),(R (R Z6688 u44 44) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4252 u87 87),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u30 Z1090 30),(R Z5263 u87 87),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2004,(R (R Z5781 u106 106) u126 126),Z2004,Z2004⟩,⟨(R u121 Z2938 121),(R Z7291 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4512,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u30 Z1299 30),Z5369,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R Z7623 u44 44) u46 46),(R (R (R Z3311 u112 112) u124 124) u126 126),(R (R (R Z3311 u112 112) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4726 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 (R u30 Z1504 30) 32),Z5482,(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2635,Z6450,Z2635,Z2635⟩,⟨Z3595,(R (R Z7826 u44 44) u64 64),Z3595,Z3595⟩⟩,⟨⟨Z891,(R (R Z5155 u106 106) u126 126),Z891,Z891⟩,⟨Z1818,(R Z5582 u126 126),Z1818,Z1818⟩,⟨(R u117 Z2780 117),(R Z6873 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z193 1),(R Z4302 u124 124),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1132,(R (R Z5289 u87 87) u124 124),Z1132,Z1132⟩,⟨Z2028,(R (R Z5811 u107 107) u124 124),Z2028,Z2028⟩,⟨(R u57 Z2954 57),Z7423,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4566 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1340 u94 94),(R Z5406 u126 126),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u78 Z2383 78),Z6162,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3353,(R Z7672 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5074,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1568,Z5521,Z1568,Z1568⟩,⟨Z2681,Z6570,Z2681,Z2681⟩,⟨Z3691,(R (R Z7847 u44 44) u64 64),Z3691,Z3691⟩⟩,⟨⟨Z941,(R Z5181 u126 126),Z941,Z941⟩,⟨(R u68 Z1864 68),(R Z5685 u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2822 53),(R Z7021 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R (R Z5212 u87 87) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1952,(R Z5724 u107 107),Z1952,Z1952⟩,⟨Z2902,(R Z7187 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z268 78),(R Z4363 u126 126),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u32 Z1196 32),Z5319,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2082 u112 112),(R Z5857 u124 124),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R Z3074 u64 64),(R Z7480 u44 44),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4632,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1392,(R Z5429 u126 126),Z1392,Z1392⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),Z6326,(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3427,(R (R Z7723 u44 44) u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z748 79),(R Z5099 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1692 65),(R Z5545 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2731 53),(R Z6658 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4220 u87 87) u107 107),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1039 53),(R Z5231 u87 87),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1975,(R (R Z5753 u106 106) u107 107),Z1975,Z1975⟩,⟨(R u57 Z2925 57),(R Z7261 u46 46),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4412 u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),Z5352,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z5958,Z2204,Z2204⟩,⟨Z3237,Z7569,Z3237,Z3237⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4703 u126 126),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1447,(R Z5465 u106 106),Z1447,Z1447⟩,⟨Z2582,Z6394,Z2582,Z2582⟩,⟨Z3538,(R Z7791 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u1 Z823 1),Z5130,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1763 u106 106),(R Z5563 u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2752 117),(R Z6726 u44 44),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4260,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,(R (R Z5271 u87 87) u106 106),Z1108,Z1108⟩,⟨Z2010,(R Z5785 u106 106),Z2010,Z2010⟩,⟨(R u121 Z2942 121),(R Z7352 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4532,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,(R Z5374 u106 106),Z1316,Z1316⟩,⟨(R Z2319 u46 46),Z6074,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R Z7629 u46 46) u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z641 79),(R Z5057 u87 87),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 (R u30 Z1513 30) 32),Z5487,(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2660,(R Z6474 u44 44),Z2660,Z2660⟩,⟨Z3619,(R (R Z7833 u44 44) u46 46),Z3619,Z3619⟩⟩,⟨⟨Z899,(R Z5161 u107 107),Z899,Z899⟩,⟨(R u4 Z1831 4),(R Z5586 u126 126),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2786 117),(R Z6916 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4310,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1140,(R Z5299 u87 87),Z1140,Z1140⟩,⟨Z2033,(R (R Z5815 u107 107) u124 124),Z2033,Z2033⟩,⟨Z2999,(R Z7430 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4584 u106 106) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1349,Z5411,Z1349,Z1349⟩,⟨(R u48 Z2403 48),Z6202,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3373,(R (R Z7678 u44 44) u46 46),Z3373,Z3373⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5079 u107 107),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u79 Z1595 79),Z5526,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2704,Z6602,Z2704,Z2704⟩,⟨Z3708,(R Z7852 u64 64),Z3708,Z3708⟩⟩,⟨⟨Z952,Z5186,Z952,Z952⟩,⟨(R u53 Z1885 53),(R Z5700 u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2843 117),(R (R Z7030 u44 44) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4122 u87 87),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u87 87),(R Z5191 u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u117 Z1905 117),(R (R Z5705 u124 124) u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2880 u64 64),(R Z7052 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4332 u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1150,(R Z5306 u87 87),Z1150,Z1150⟩,⟨Z2059,(R Z5830 u126 126),Z2059,Z2059⟩,⟨(R u57 Z3010 57),(R Z7440 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4604 u107 107),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1370,(R Z5416 u124 124),Z1370,Z1370⟩,⟨Z2412,Z6226,Z2412,Z2412⟩,⟨Z3382,(R Z7686 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z736 79),(R Z5086 u126 126),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5531,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R Z2716 u124 124),Z6618,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4184 u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5218 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1961,Z5739,Z1961,Z1961⟩,⟨Z2907,(R Z7214 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R Z302 u15 15),(R Z4382 u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1224,Z5326,Z1224,Z1224⟩,⟨(R u57 Z2095 57),(R Z5862 u126 126),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7495,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4676,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1401 32),Z5448,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6346 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3488,(R Z7731 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z753 79),(R Z5105 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1706,(R Z5550 u106 106),Z1706,Z1706⟩,⟨(R u117 Z2738 117),(R Z6672 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4238 u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1067 117),(R Z5250 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1984,(R (R Z5765 u106 106) u124 124),Z1984,Z1984⟩,⟨(R u121 Z2930 121),(R Z7278 u44 44),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4420,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1271 121),Z5359,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2215,Z5986,Z2215,Z2215⟩,⟨Z3256,Z7585,Z3256,Z3256⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4712 u124 124),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R Z1495 u94 94),(R Z5472 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2608,Z6418,Z2608,Z2608⟩,⟨Z3572,(R Z7807 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),Z5142,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1797,(R Z5575 u126 126),Z1797,Z1797⟩,⟨(R u53 Z2757 53),(R Z6792 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4278 u107 107),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1123 u94 94),(R (R Z5280 u87 87) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2016,(R (R Z5794 u107 107) u126 126),Z2016,Z2016⟩,⟨(R u57 Z2947 57),(R Z7389 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4546 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1330,(R Z5381 u106 106),Z1330,Z1330⟩,⟨Z2325,Z6110,Z2325,Z2325⟩,⟨Z3331,(R Z7638 u44 44),Z3331,Z3331⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5064 u87 87) u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1555 32),Z5499,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2666,Z6509,Z2666,Z2666⟩,⟨Z3675,(R (R Z7839 u46 46) u64 64),Z3675,Z3675⟩⟩,⟨⟨Z913,Z5168,Z913,Z913⟩,⟨(R u68 Z1853 68),(R (R Z5663 u106 106) u107 107),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2809 53),(R Z6970 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R Z5197 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),(R (R Z5714 u106 106) u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2892,Z7112,Z2892,Z2892⟩⟩,⟨⟨(R Z250 u14 14),Z4352,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1155,(R (R (R Z5310 u87 87) u124 124) u126 126),Z1155,Z1155⟩,⟨Z2068,Z5834,Z2068,Z2068⟩,⟨(R u57 Z3014 57),(R Z7457 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4612 u107 107) u124 124),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1375,(R Z5421 u106 106),Z1375,Z1375⟩,⟨Z2441,Z6294,Z2441,Z2441⟩,⟨Z3412,(R Z7700 u44 44),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z740 79),Z5091,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u32 (R u30 Z1617 30) 32),Z5536,(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨(R u53 Z2722 53),(R Z6633 u44 44),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4196 u87 87),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5223 u87 87),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1968,Z5746,Z1968,Z1968⟩,⟨Z2911,Z7229,Z2911,Z2911⟩⟩,⟨⟨(R u79 Z322 79),Z4398,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5331 u107 107),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u121 Z2128 121),(R Z5867 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7519,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4688 u126 126),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1422,Z5453,Z1422,Z1422⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6358,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,(R Z7781 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z757 79),Z5110,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1735,(R Z5555 u107 107),Z1735,Z1735⟩,⟨(R u117 Z2743 117),(R Z6682 u44 44),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4246 u87 87) u126 126),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1079,(R (R Z5258 u87 87) u106 106),Z1079,Z1079⟩,⟨Z2000,(R (R Z5777 u106 106) u126 126),Z2000,Z2000⟩,⟨(R u121 Z2934 121),(R Z7285 u44 44),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4498,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z5363 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z6010 u44 44),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z3260,(R Z7617 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z633 78),Z4720,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1499,(R Z5477 u107 107),Z1499,Z1499⟩,⟨Z2613,(R Z6430 u44 44),Z2613,Z2613⟩,⟨Z3579,(R Z7822 u64 64),Z3579,Z3579⟩⟩,⟨⟨Z885,(R Z5151 u106 106),Z885,Z885⟩,⟨(R Z1815 u107 107),(R Z5579 u126 126),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u53 Z2761 53),(R Z6838 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4296,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1127 u94 94),(R (R Z5284 u87 87) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2025,(R Z5807 u107 107),Z2025,Z2025⟩,⟨(R u57 Z2951 57),(R Z7410 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4554 u106 106) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1337 u94 94),(R Z5394 u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2345,Z6145,Z2345,Z2345⟩,⟨Z3341,(R Z7655 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z5071 u87 87) u126 126),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1562 32),(R (R Z5506 u124 124) u126 126),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2677,(R Z6515 u44 44),Z2677,Z2677⟩,⟨Z3683,(R (R Z7844 u44 44) u46 46),Z3683,Z3683⟩⟩,⟨⟨Z935,Z5178,Z935,Z935⟩,⟨(R u68 Z1860 68),(R Z5672 u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2819 53),(R Z6991 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4152 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R (R Z5205 u87 87) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1945 u46 46),(R Z5719 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2896,(R Z7144 u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u78 Z262 78),(R Z4360 u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u32 Z1187 32),Z5316,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2079,Z5853,Z2079,Z2079⟩,⟨(R u121 Z3040 121),(R Z7474 u44 44),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4620 u107 107),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1389,Z5426,Z1389,Z1389⟩,⟨(R (R Z2448 u107 107) u112 112),Z6314,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3418,(R Z7717 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z744 79),Z5096,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5540 u126 126),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2727 53),(R Z6650 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4212 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5227 u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1972,(R (R Z5750 u124 124) u126 126),Z1972,Z1972⟩,⟨(R u57 Z2920 57),(R Z7247 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4409 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R Z5337 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5871 u126 126),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3233 u64 64),(R (R Z7557 u44 44) u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,(R Z4700 u124 124),Z599,Z599⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5461 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2572,Z6379,Z2572,Z2572⟩,⟨Z3503,(R (R Z7787 u44 44) u46 46),Z3503,Z3503⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5114,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R Z1760 u106 106),Z5560,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2748 117),(R (R Z6697 u46 46) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4254,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u30 Z1093 30),(R (R Z5265 u87 87) u124 124),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2005,(R Z5782 u106 106),Z2005,Z2005⟩,⟨(R u121 Z2939 121),(R Z7302 u44 44),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4516 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u30 Z1300 30),(R Z5370 u124 124),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2310,Z6042,Z2310,Z2310⟩,⟨(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z7624 u44 44),(R (R (R Z3312 u96 96) u124 124) u126 126),(R (R (R Z3312 u96 96) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4728 u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u30 Z1507 30),Z5483,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2639,Z6458,Z2639,Z2639⟩,⟨Z3596,(R (R Z7829 u46 46) u64 64),Z3596,Z3596⟩⟩,⟨⟨Z892,(R Z5156 u106 106),Z892,Z892⟩,⟨(R u4 Z1822 4),Z5583,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),(R Z6875 u44 44),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4304 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1134,(R (R Z5290 u87 87) u126 126),Z1134,Z1134⟩,⟨Z2029,(R (R Z5812 u107 107) u126 126),Z2029,Z2029⟩,⟨(R u57 Z2956 57),Z7425,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z436,(R Z4572 u106 106),Z436,Z436⟩,⟨Z1341,Z5407,Z1341,Z1341⟩,⟨(R (R (R Z2395 u106 106) u112 112) u126 126),Z6174,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R (R Z2395 u106 106) u112 112) u126 126)⟩,⟨Z3355,(R Z7673 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z700 78),Z5076,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1571,(R Z5522 u106 106),Z1571,Z1571⟩,⟨Z2693,Z6577,Z2693,Z2693⟩,⟨Z3692,(R (R Z7848 u44 44) u64 64),Z3692,Z3692⟩⟩,⟨⟨Z943,Z5182,Z943,Z943⟩,⟨Z1871,Z5686,Z1871,Z1871⟩,⟨(R u117 Z2833 117),(R Z7026 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4174,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R (R Z5213 u87 87) u107 107),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1954,Z5726,Z1954,Z1954⟩,⟨Z2903,(R Z7197 u44 44),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z269 78),(R Z4364 u126 126),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u32 Z1197 32),Z5321,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2083,(R Z5858 u126 126),Z2083,Z2083⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7482 u44 44) u64 64),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4640 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1393,Z5430,Z1393,Z1393⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z6330 u44 44),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3441,(R Z7724 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u79 Z749 79),(R Z5100 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1694 65),(R Z5546 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2732 53),Z6661,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4222 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1044,(R (R Z5232 u87 87) u124 124),Z1044,Z1044⟩,⟨Z1976,(R (R (R Z5758 u106 106) u107 107) u124 124),Z1976,Z1976⟩,⟨(R u57 Z2926 57),(R Z7264 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4413 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1254 57),(R Z5353 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2207,Z5962,Z2207,Z2207⟩,⟨Z3243,(R Z7577 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4704 u126 126),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u30 Z1450 30),(R Z5467 u106 106),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2585,Z6402,Z2585,Z2585⟩,⟨Z3539,(R (R Z7793 u46 46) u64 64),Z3539,Z3539⟩⟩,⟨⟨(R u65 Z840 65),Z5132,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),(R Z5564 u126 126),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2753,(R Z6730 u64 64),Z2753,Z2753⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4266,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1114,(R (R (R Z5274 u87 87) u106 106) u124 124),Z1114,Z1114⟩,⟨Z2011,(R (R (R Z5786 u106 106) u124 124) u126 126),Z2011,Z2011⟩,⟨(R u121 Z2943 121),(R Z7369 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4536,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,(R Z5376 u106 106),Z1317,Z1317⟩,⟨(R Z2320 u46 46),Z6077,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R Z7631 u64 64),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126)⟩⟩,⟨⟨Z645,(R Z5058 u87 87),Z645,Z645⟩,⟨(R u32 (R u30 Z1515 30) 32),Z5494,(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨Z2661,Z6486,Z2661,Z2661⟩,⟨Z3620,(R Z7834 u44 44),Z3620,Z3620⟩⟩,⟨⟨Z901,(R (R Z5162 u107 107) u124 124),Z901,Z901⟩,⟨(R u4 Z1834 4),(R Z5654 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2789 117),(R Z6942 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4312,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1143,(R (R Z5301 u87 87) u126 126),Z1143,Z1143⟩,⟨(R u48 Z2038 48),(R (R Z5816 u107 107) u126 126),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z3000 57),Z7431,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4588 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1358,(R Z5412 u124 124),Z1358,Z1358⟩,⟨(R u48 Z2404 48),Z6206,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3375,(R Z7679 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5080,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u79 Z1598 79),Z5527,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2705,Z6606,Z2705,Z2705⟩,Z3710⟩,⟨⟨Z958,(R Z5187 u124 124),Z958,Z958⟩,⟨(R u53 Z1888 53),Z5701,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2844 117),(R Z7031 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28264 ok28264)
