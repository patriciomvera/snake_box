import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s28661 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 3825541157) (lf 1135033565236215908) (lf 3825541157) (lf 3825541157)) (node (lf 1728707) (lf 108861181181966) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510795824) (lf 120959567364166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1384593) (lf 138552827502678) (lf 1384593) (lf 1384593)) (node (lf 16174686377) (lf 1022413883174158368) (lf 16174686377) (lf 16174686377)) (node (lf 16711884953) (lf 8191075027137100775446) (lf 16711884953) (lf 16711884953)) (lf 7986798647)) (node (node (lf 14161240211) (lf 9150422829054728552500) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998013082) (lf 16845946950) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12986944728738332016672) (lf 8560036935707285307424) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211529)) (node (node (lf 6375612431) (lf 9150611983537613340730) (lf 6375612431) (lf 6375612431)) (node (lf 7047028805) (lf 107761535320076) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899561) (lf 114360350015526) (lf 136904835899561) (lf 136904835899561)) (lf 3260741))) (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 3959791659) (lf 1022425976460066828) (lf 3959791659) (lf 3959791659)) (node (lf 134154915823812) (lf 10066509844) (lf 134154915823812) (lf 134154915823812)) (node (lf 958547) (lf 127558113624156) (lf 958547) (lf 958547))) (node (node (lf 13624369291) (lf 1144039658738401380) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 16845668388) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956382669815962) (lf 96767089967126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 13872496543862660726840)) (node (node (lf 117657945956486) (lf 1144013269855109172) (lf 117657945956486) (lf 117657945956486)) (node (lf 8523341879) (lf 16846094424) (lf 8523341879) (lf 8523341879)) (node (lf 130307497435301) (lf 7674737335355692335136) (lf 130307497435301) (lf 130307497435301)) (lf 3211543)) (node (node (lf 1318945) (lf 1144034160575987790) (lf 1318945) (lf 1318945)) (node (lf 745547) (lf 7010438366023221690382) (lf 745547) (lf 745547)) (node (lf 109412288176133264657432618) (lf 114361021104176) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424599))) (node (node (node (lf 1351813) (lf 138550545784884) (lf 1351813) (lf 1351813)) (node (lf 97318390292645) (lf 124805575901204) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804653084887) (lf 11811553300) (lf 135804653084887) (lf 135804653084887)) (lf 2023635)) (node (node (lf 9597698182) (lf 139654889267326) (lf 9597698182) (lf 9597698182)) (node (lf 93696104730989123407855638) (lf 11811971120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338127) (lf 8560262110191096102934) (lf 6510338127) (lf 6510338127)) (lf 1007707)) (node (node (lf 12416458905) (lf 138550947823670) (lf 12416458905) (lf 12416458905)) (node (lf 5570601027) (lf 882782497342128140) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394278) (lf 6789194542823244169252) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440943)) (node (node (lf 29140078338083) (lf 1135026967226826838) (lf 29140078338083) (lf 29140078338083)) (node (lf 52232238784583) (lf 7010483402019495477262) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941613) (lf 8191291218610912624696) (lf 1941613) (lf 1941613)) (lf 3473761))) (node (node (node (lf 335889) (lf 1080966174210916410) (lf 335889) (lf 335889)) (node (lf 4228177935) (lf 1022431474689376278) (lf 4228177935) (lf 4228177935)) (node (lf 9076798002144061472918) (lf 14764703764) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712114357)) (node (node (lf 10805715085) (lf 138550008610860) (lf 10805715085) (lf 10805715085)) (node (lf 136901614280873) (lf 127558583386172) (lf 136901614280873) (lf 136901614280873)) (node (lf 17047478490) (lf 101165404979226) (lf 17047478490) (lf 17047478490)) (lf 115457101795695841518534718)) (node (node (lf 14832378011) (lf 138553900974134) (lf 14832378011) (lf 14832378011)) (node (lf 98531217821732469624815622) (lf 7010501415318493364236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 122056797306916) (lf 66528037642281) (lf 66528037642281)) (lf 3227961)) (node (node (lf 8412526040113556504708) (lf 8855473103149164445786) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7583965257) (lf 7674638246268285353998) (lf 7583965257) (lf 7583965257)) (node (lf 925807) (lf 118760007204926) (lf 925807) (lf 925807)) (lf 3309929)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 7046897705) (lf 9150666050922397696102) (lf 7046897705) (lf 7046897705)) (node (lf 14430134419) (lf 114358739402766) (lf 14430134419) (lf 14430134419)) (node (lf 132507057856721) (lf 8560262142076933308496) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1646761) (lf 1144034161180262490) (lf 1646761) (lf 1646761)) (node (lf 3691421747) (lf 1022438072430329888) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357961290) (lf 90170020102166) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 16712130775)) (node (node (lf 10182836929063844724740) (lf 1080962874132250676) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1423171021246464044) (lf 1022439175163199568) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1892579) (lf 828750296393383968) (lf 1892579) (lf 1892579)) (lf 3326217)) (node (node (lf 6375563287) (lf 1135039059975864378) (lf 6375563287) (lf 6375563287)) (node (lf 13490512069) (lf 118756651761676) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063144) (lf 828759092486406192) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342663))) (node (node (node (lf 1335435) (lf 9060139013) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 1044959917515800588) (lf 11611234443) (lf 11611234443)) (node (lf 48934106587207) (lf 882793492458504212) (lf 48934106587207) (lf 48934106587207)) (lf 974899)) (node (node (lf 9731940491) (lf 138554572316784) (lf 9731940491) (lf 9731940491)) (node (lf 93091568025196665124454420) (lf 1022424878693253158) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810651) (lf 855766396733718550) (lf 1810651) (lf 1810651)) (lf 136905641238745)) (node (node (lf 2214797335) (lf 1135032462503346228) (lf 2214797335) (lf 2214797335)) (node (lf 17047216314) (lf 15571116136) (lf 17047216314) (lf 17047216314)) (node (lf 9003056068993060733092) (lf 8560226086891635212320) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211553)) (node (node (lf 1319065) (lf 16912220238) (lf 1319065) (lf 1319065)) (node (lf 119860392116362) (lf 8191029986742780477454) (lf 119860392116362) (lf 119860392116362)) (node (lf 1941707) (lf 122057602613296) (lf 1941707) (lf 1941707)) (lf 3277145))) (node (node (node (lf 319495) (lf 9060335670) (lf 319495) (lf 319495)) (node (lf 130304007577765) (lf 124807320944660) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804250415255) (lf 990893079265738772) (lf 135804250415255) (lf 135804250415255)) (lf 2056371)) (node (node (lf 3288473615) (lf 810742497369554988) (lf 3288473615) (lf 3288473615)) (node (lf 31339772813337) (lf 124806918275128) (lf 31339772813337) (lf 31339772813337)) (node (lf 6376087639) (lf 122055857782806) (lf 6376087639) (lf 6376087639)) (lf 2056411)) (node (node (lf 1269787) (lf 16912072758) (lf 1269787) (lf 1269787)) (node (lf 14161600707) (lf 6124994649384040972300) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 7674674287159932289060) (lf 1908841) (lf 1908841)) (lf 3211569)) (node (node (lf 88255274414891845003001860) (lf 1144031961552781398) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 52232104501263) (lf 8560009904213916385294) (lf 52232104501263) (lf 52232104501263)) (node (lf 893029) (lf 122058139484216) (lf 893029) (lf 893029)) (lf 3391845))) (node (node (node (lf 598057) (lf 138550948454458) (lf 598057) (lf 598057)) (node (lf 11142328850567259275278) (lf 1022405086678351898) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 66526963769417) (lf 7010456384819777716246) (lf 66526963769417) (lf 66526963769417)) (lf 2007269)) (node (node (lf 14027071633) (lf 1135033561478119468) (lf 14027071633) (lf 14027071633)) (node (lf 1116994424494424216) (lf 15235268670) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332690051153) (lf 108861986488346) (lf 53332690051153) (lf 53332690051153)) (lf 1148555360443678910)) (node (node (lf 14765260954) (lf 138555109081142) (lf 14765260954) (lf 14765260954)) (node (lf 963880284776317062) (lf 91268860657676) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 132506789404901) (lf 8560081975002093977638) (lf 132506789404901) (lf 132506789404901)) (lf 3391803)) (node (node (lf 6912663591) (lf 1144052858447970394) (lf 6912663591) (lf 6912663591)) (node (lf 16107839688) (lf 8191183109130111352846) (lf 16107839688) (lf 16107839688)) (node (lf 8523735119) (lf 7969930296323065118788) (lf 8523735119) (lf 8523735119)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (node (lf 15637749927) (lf 1144052859253276774) (lf 15637749927) (lf 15637749927)) (node (lf 14564352197) (lf 120955809267726) (lf 14564352197) (lf 14564352197)) (node (lf 1085498367919587536) (lf 120960238452816) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9597722763) (lf 131950455947360) (lf 9597722763) (lf 9597722763)) (node (lf 12148170915) (lf 1022408385884373028) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350227) (lf 7305658333195195957270) (lf 122610379350227) (lf 122610379350227)) (lf 1144050661371723990)) (node (node (lf 3691192343) (lf 963869282746941492) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 15235416144) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 8560118000500578123808) (lf 57731139018789) (lf 57731139018789)) (lf 3293453)) (node (node (lf 4228046863) (lf 981902372551442510) (lf 4228046863) (lf 4228046863)) (node (lf 14027399365) (lf 675618010907705358) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052578913616040) (lf 101166881374256) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490125))) (node (node (node (lf 1597603) (lf 98964972421172) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1022401787338113038) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 882795691481792532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 111830139851395718072385586)) (node (node (lf 1171471) (lf 138555109187704) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319140) (lf 1022435873809694758) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332690034775) (lf 8191210135125922136086) (lf 53332690034775) (lf 53332690034775)) (lf 1121531563521933528)) (node (node (lf 3825410069) (lf 9150666023434607001652) (lf 3825410069) (lf 3825410069)) (node (lf 12416589985) (lf 6493893502061884063756) (lf 12416589985) (lf 12416589985)) (node (lf 108203214782563847118798918) (lf 120957017227296) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227941)) (node (node (lf 11208532131) (lf 1080990361923141710) (lf 11208532131) (lf 11208532131)) (node (lf 6241787973) (lf 6493947546356924235790) (lf 6241787973) (lf 6241787973)) (node (lf 1958091) (lf 972878680487854136) (lf 1958091) (lf 1958091)) (lf 3391835))) (node (node (node (lf 1368199) (lf 16912523318) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 138003608223764) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135804653068487) (lf 120952453562388) (lf 135804653068487) (lf 135804653068487)) (lf 9224480056518695862450)) (node (node (lf 5435957261) (lf 1080958476085542956) (lf 5435957261) (lf 5435957261)) (node (lf 11511025036863824265240) (lf 1130525564609478712) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825364418639) (lf 8117288053041151606810) (lf 69825364418639) (lf 69825364418639)) (lf 139105000128732)) (node (node (lf 12550627475) (lf 138553095569462) (lf 12550627475) (lf 12550627475)) (node (lf 13490495683) (lf 84671790792716) (lf 13490495683) (lf 13490495683)) (node (lf 62129454243881) (lf 972867685371576356) (lf 62129454243881) (lf 62129454243881)) (lf 3424565)) (node (node (lf 125906229436579) (lf 1135039061854912598) (lf 125906229436579) (lf 125906229436579)) (node (lf 100949364644899552838074382) (lf 738668408241160206) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980517101) (lf 13288128572) (lf 16980517101) (lf 16980517101)) (lf 3359079))) (node (node (node (lf 1253511) (lf 9060483150) (lf 1253511) (lf 1253511)) (node (lf 7583703057) (lf 1022425977399590938) (lf 7583703057) (lf 7583703057)) (node (lf 12691900403601495359512) (lf 8559982887014198624278) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8523817079)) (node (node (lf 1543675923) (lf 981883680853508148) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665770) (lf 15235317828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332689952801) (lf 118757591285786) (lf 53332689952801) (lf 53332689952801)) (lf 3162371)) (node (node (lf 2214813719) (lf 1080966172667134010) (lf 2214813719) (lf 2214813719)) (node (lf 1035945575395639430) (lf 96766418878476) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132506789404873) (lf 8560118003799113007142) (lf 132506789404873) (lf 132506789404873)) (lf 3522875)) (node (node (lf 126455112851590) (lf 1080990361923141728) (lf 126455112851590) (lf 126455112851590)) (node (lf 131955422724240) (lf 999877188910546958) (lf 131955422724240) (lf 131955422724240)) (node (lf 17114734831) (lf 120959433146436) (lf 17114734831) (lf 17114734831)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 1204357) (lf 1204357)) (node (lf 12416589993) (lf 1022395190134030348) (lf 12416589993) (lf 12416589993)) (node (lf 16443482309) (lf 720658405899026452) (lf 16443482309) (lf 16443482309)) (node (lf 1085498367650955440) (lf 120960775323736) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403045515) (lf 139647037456480) (lf 10403045515) (lf 10403045515)) (node (lf 837768498751226002) (lf 1022425978070679588) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9224371956933029675210) (lf 7674638250666331865110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 13872496543863466164312)) (node (node (lf 118207768879251) (lf 9150566944242804670516) (lf 118207768879251) (lf 118207768879251)) (node (lf 516155) (lf 1022439175700070488) (lf 516155) (lf 516155)) (node (lf 130307766132933) (lf 8191210140623480274976) (lf 130307766132933) (lf 130307766132933)) (lf 3277077)) (node (node (lf 10551960982613844508694) (lf 1144031961552699470) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 15638077641) (lf 9529622542) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 104465416306736) (lf 909355) (lf 909355)) (lf 3457359))) (node (node (node (lf 172037) (lf 1026919677798285319) (lf 172037) (lf 172037)) (node (lf 33538393350157) (lf 1022431474152505358) (lf 33538393350157) (lf 33538393350157)) (node (lf 122610110882003) (lf 999890383049900052) (lf 122610110882003) (lf 122610110882003)) (lf 2007251)) (node (node (lf 79174434898054) (lf 1144050653854679160) (lf 79174434898054) (lf 79174434898054)) (node (lf 34638441930791) (lf 16845684774) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690001999) (lf 108861718052886) (lf 53332690001999) (lf 53332690001999)) (lf 1121531562716496056)) (node (node (lf 5973155865) (lf 1144052855897833524) (lf 5973155865) (lf 5973155865)) (node (lf 12752126112) (lf 78074720927756) (lf 12752126112) (lf 12752126112)) (node (lf 131407277777063) (lf 747687702123823140) (lf 131407277777063) (lf 131407277777063)) (lf 3440941)) (node (node (lf 12013854883) (lf 138555109081166) (lf 12013854883) (lf 12013854883)) (node (lf 12249124504285802479684) (lf 8191048001141289992206) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 2056395) (lf 107764488110136) (lf 2056395) (lf 2056395)) (lf 3539291))) (node (node (node (lf 335879) (lf 963872583899070522) (lf 335879) (lf 335879)) (node (lf 3288686631) (lf 1022401787874983958) (lf 3288686631) (lf 3288686631)) (node (lf 9076798002144061571270) (lf 13153894420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 7852564533)) (node (node (lf 9731956877) (lf 138550008463404) (lf 9731956877) (lf 9731956877)) (node (lf 11511308765289616048152) (lf 124808529051708) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 140202699612375) (lf 90170288537626) (lf 140202699612375) (lf 140202699612375)) (lf 14093884496544902529118)) (node (node (lf 14698373275) (lf 139646433230902) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 7674566187574735667212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454227497) (lf 104464611000356) (lf 62129454227497) (lf 62129454227497)) (lf 3424567)) (node (node (lf 125906229502117) (lf 138553095618650) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465169) (lf 7305658328797149446158) (lf 5436465169) (lf 5436465169)) (node (lf 16980484269) (lf 14898937916) (lf 16980484269) (lf 16980484269)) (lf 3506535))) (node (node (node (lf 1253509) (lf 136347495546887) (lf 1253509) (lf 1253509)) (node (lf 132503030833321) (lf 1044959918455324698) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564384921) (lf 7231844335302459260950) (lf 14564384921) (lf 14564384921)) (lf 8523800679)) (node (node (lf 10403111059) (lf 138550545137716) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 1022439174492110918) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287299617) (lf 90170691190816) (lf 53332287299617) (lf 53332287299617)) (lf 3449251)) (node (node (lf 2214780943) (lf 1135026965347778618) (lf 2214780943) (lf 2214780943)) (node (lf 5973286983) (lf 999876089398919180) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803301) (lf 7674701309857208188966) (lf 136905372803301) (lf 136905372803301)) (lf 3309885)) (node (node (lf 3288670247) (lf 138555109081184) (lf 3288670247) (lf 3288670247)) (node (lf 5839151123) (lf 104463134605326) (lf 5839151123) (lf 5839151123)) (node (lf 62129454063665) (lf 114362497499206) (lf 62129454063665) (lf 62129454063665)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3473779) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 1135039062794436708) (lf 7046766629) (lf 7046766629)) (node (lf 1728659) (lf 7969930266636251168782) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 122059079008326) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1646737) (lf 1080983766396960858) (lf 1646737) (lf 1646737)) (node (lf 16174686353) (lf 1022425977802244128) (lf 16174686353) (lf 16174686353)) (node (lf 1117012018962432152) (lf 8560009908611962896406) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 7986667575)) (node (node (lf 945853788618670227) (lf 1135009372758818868) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1126002723126591642) (lf 1022435876628267088) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 827491) (lf 91270202834976) (lf 827491) (lf 827491)) (lf 3227913)) (node (node (lf 6375858209) (lf 1135032462905999418) (lf 6375858209) (lf 6375858209)) (node (lf 5973352521) (lf 108861046964236) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803273) (lf 118758396592166) (lf 136905372803273) (lf 136905372803273)) (lf 3342661))) (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 483371) (lf 1022431474018287628) (lf 483371) (lf 483371)) (node (lf 134155184259268) (lf 10334978068) (lf 134155184259268) (lf 134155184259268)) (node (lf 958515) (lf 127558247841886) (lf 958515) (lf 958515))) (node (node (lf 7453250302387237781643) (lf 1080990363466727526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538661720085) (lf 1022413883576811558) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 828744798835245078) (lf 1810525) (lf 1810525)) (lf 136905775456473)) (node (node (lf 117657878806662) (lf 8486529193584326639668) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523341879) (lf 16846127196) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041039229124) (lf 108862389141536) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408159)) (node (node (lf 6509830169) (lf 125351037239374) (lf 6509830169) (lf 6509830169)) (node (lf 6107553867) (lf 7305586271203111387150) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 8560262124484747264048) (lf 1958125) (lf 1958125)) (lf 3473751))) (node (node (node (lf 1613957) (lf 138550545121287) (lf 1613957) (lf 1613957)) (node (lf 97318390292621) (lf 124805710135316) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610110881943) (lf 101159096746004) (lf 122610110881943) (lf 122610110881943)) (lf 2023603)) (node (node (lf 1187857) (lf 810742494550982700) (lf 1187857) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 15235153968) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523620447) (lf 118757322850326) (lf 8523620447) (lf 8523620447)) (lf 1007675)) (node (node (lf 14563942553) (lf 1144016568389681206) (lf 14563942553) (lf 14563942553)) (node (lf 13356277955) (lf 936825693675880460) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 8191147092427720228900) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457327)) (node (node (lf 55528894341157) (lf 9371927891819419615318) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535523106831) (lf 7674566188674247294990) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 114361557975096) (lf 7584194661) (lf 7584194661)) (lf 3490145))) (node (node (node (lf 598033) (lf 1116994971229945914) (lf 598033) (lf 598033)) (node (lf 11142328850567661961254) (lf 1022435872735952918) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 9076798001593970114710) (lf 14898937876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980549861)) (node (node (lf 11879456909) (lf 1144008871808598060) (lf 11879456909) (lf 11879456909)) (node (lf 136901614280857) (lf 1859644) (lf 136901614280857) (lf 136901614280857)) (node (lf 17047478486) (lf 10335256602) (lf 17047478486) (lf 17047478486)) (lf 140204310257855)) (node (node (lf 14832328845) (lf 1117024657037197366) (lf 14832328845) (lf 14832328845)) (node (lf 118210990497987) (lf 8191093036038052151308) (lf 118210990497987) (lf 118210990497987)) (node (lf 108807456308923179341512744) (lf 127554355527716) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3277113)) (node (node (lf 8412526040113757855876) (lf 1135033564565127258) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7584096337) (lf 96766553096206) (lf 7584096337) (lf 7584096337)) (node (lf 8523735143) (lf 120959030493246) (lf 8523735143) (lf 8523735143)) (lf 3359083)))) (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (node (lf 11342766245) (lf 1135039062928654438) (lf 11342766245) (lf 11342766245)) (node (lf 14698569923) (lf 8191327224318187470862) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856689) (lf 118761215164496) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7379454317793767374980) (lf 125353386082400) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959857203) (lf 1044959918857977888) (lf 3959857203) (lf 3959857203)) (node (lf 104576584825608357357961242) (lf 6494001593950499291158) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17114783975)) (node (node (lf 1243022085866012676) (lf 1116991671688085556) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 173726931304500) (lf 1130525566220091472) (lf 173726931304500) (lf 173726931304500)) (node (lf 1859779) (lf 7231952427191074488352) (lf 1859779) (lf 1859779)) (lf 3195149)) (node (node (lf 4228079631) (lf 9372026955618059157562) (lf 4228079631) (lf 4228079631)) (node (lf 14027399367) (lf 120955675049996) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 7969822198936891752496) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375437))) (node (node (node (lf 1597579) (lf 94567060324396) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 15234859020) (lf 12550758563) (lf 12550758563)) (node (lf 48934106587159) (lf 936836688792256532) (lf 48934106587159) (lf 48934106587159)) (lf 811091)) (node (node (lf 11610988683) (lf 138554572333168) (lf 11610988683) (lf 11610988683)) (node (lf 101716973740197) (lf 1022425978204897318) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980353243) (lf 936831191234347030) (lf 16980353243) (lf 16980353243)) (lf 136905641238713)) (node (node (lf 3825410071) (lf 8855473082258443518004) (lf 3825410071) (lf 3825410071)) (node (lf 12819308721) (lf 16846225512) (lf 12819308721) (lf 12819308721)) (node (lf 9003074083391570215076) (lf 114359947362336) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244321)) (node (node (lf 1319057) (lf 139646433230926) (lf 1319057) (lf 1319057)) (node (lf 5436432453) (lf 8559964868217642598414) (lf 5436432453) (lf 5436432453)) (node (lf 1941675) (lf 127555160834096) (lf 1941675) (lf 1941675)) (lf 3293529))) (node (node (node (lf 581639) (lf 9060483126) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 124807857881108) (lf 130304007577741) (lf 130304007577741)) (node (lf 122609976631495) (lf 12348489748) (lf 122609976631495) (lf 122609976631495)) (lf 1859795)) (node (node (lf 5435957263) (lf 9150395803058917769260) (lf 5435957263) (lf 5435957263)) (node (lf 66524279136309) (lf 1022425979412856888) (lf 66524279136309) (lf 66524279136309)) (node (lf 69825364451407) (lf 127553416003606) (lf 69825364451407) (lf 69825364451407)) (lf 2056379)) (node (node (lf 6107127827) (lf 1080981565829988406) (lf 6107127827) (lf 6107127827)) (node (lf 8338874188302428700867) (lf 7674521151578461880332) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 8117396144929766834212) (lf 62129454243941) (lf 62129454243941)) (lf 3309873)) (node (node (lf 88255274414894044227608580) (lf 8855464093750886432854) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 100949364644900102929465414) (lf 87970459942926) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7315693613) (lf 127555697705016) (lf 7315693613) (lf 7315693613)) (lf 3424613))) (node (node (node (lf 79791760605869320014184452) (lf 1144016568994218042) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1450033) (lf 1022418280818081818) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987498056) (lf 7674539171474529533974) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 16443547829)) (node (node (lf 14027202705) (lf 1135043457082916908) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 16845881406) (lf 1531963) (lf 1531963)) (node (lf 53332690051105) (lf 7969930273233320935450) (lf 53332690051105) (lf 53332690051105)) (lf 1148555360443547838)) (node (node (lf 120957017735308) (lf 139654889193526) (lf 120957017735308) (lf 120957017735308)) (node (lf 1035937878814244998) (lf 6789194529629104635916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136904835916005) (lf 96768163708966) (lf 136904835916005) (lf 136904835916005)) (lf 3440955)) (node (node (lf 92370185240710) (lf 1035953265466703968) (lf 92370185240710) (lf 92370185240710)) (node (lf 14027391120) (lf 101164599672846) (lf 14027391120) (lf 14027391120)) (node (lf 1040495) (lf 8560226106682844512324) (lf 1040495) (lf 1040495)) (lf 3506539)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (node (lf 11879653541) (lf 1135043461646319728) (lf 11879653541) (lf 11879653541)) (node (lf 14832787653) (lf 8560289127390813863950) (lf 14832787653) (lf 14832787653)) (node (lf 1085498367919587504) (lf 122059750096976) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10403029131) (lf 16912220165) (lf 10403029131) (lf 10403029131)) (node (lf 12148170899) (lf 1022418281489170468) (lf 12148170899) (lf 12148170899)) (node (lf 122610379350171) (lf 7674593214670058078230) (lf 122610379350171) (lf 122610379350171)) (lf 2039929)) (node (node (lf 3691175955) (lf 8855401024664405458996) (lf 3691175955) (lf 3691175955)) (node (lf 4228341815) (lf 16846028880) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280644) (lf 101165807632416) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3178773)) (node (node (lf 6375530511) (lf 117654187327566) (lf 6375530511) (lf 6375530511)) (node (lf 14564270277) (lf 855761998686879758) (lf 14564270277) (lf 14564270277)) (node (lf 893027) (lf 855780690384879664) (lf 893027) (lf 893027)) (lf 3359055))) (node (node (node (lf 7158066364012550996100) (lf 98964972617780) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 1022405085873045518) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038939215151126) (lf 936838887815544852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023669)) (node (node (lf 139279) (lf 138555109081095) (lf 139279) (lf 139279)) (node (lf 134152768102578) (lf 1130525563401519142) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332690034767) (lf 104463671476246) (lf 53332690034767) (lf 53332690034767)) (lf 1121531563521933496)) (node (node (lf 5972893717) (lf 1135039059573211188) (lf 5972893717) (lf 5972893717)) (node (lf 104465954111648) (lf 6789041407241773760524) (lf 104465954111648) (lf 104465954111648)) (node (lf 108203214782563847118798886) (lf 8560289137286418513952) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260709)) (node (node (lf 11476967587) (lf 138553900974158) (lf 11476967587) (lf 11476967587)) (node (lf 5436383245) (lf 7010456380421731205134) (lf 5436383245) (lf 5436383245)) (node (lf 1958059) (lf 990893079265771576) (lf 1958059) (lf 1958059)) (lf 3440987))) (node (node (node (lf 1630343) (lf 16911876103) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907596) (lf 127558583386132) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609976533143) (lf 491540) (lf 122609976533143) (lf 122609976533143)) (lf 2007157)) (node (node (lf 3288604689) (lf 138550008266796) (lf 3288604689) (lf 3288604689)) (node (lf 11511308765289750364184) (lf 1044959920468590648) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6376054863) (lf 8191075029336124031002) (lf 6376054863) (lf 6376054863)) (lf 139105000063196)) (node (node (lf 14698111123) (lf 126450683084854) (lf 14698111123) (lf 14698111123)) (node (lf 125907571876035) (lf 6125039685380314759180) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500755017) (lf 990882084149493796) (lf 66527500755017) (lf 66527500755017)) (lf 3473717)) (node (node (lf 99517413531813) (lf 1135043459901489238) (lf 99517413531813) (lf 99517413531813)) (node (lf 1712209) (lf 7674584203072756809742) (lf 1712209) (lf 1712209)) (node (lf 16175177901) (lf 13959299132) (lf 16175177901) (lf 16175177901)) (lf 3408231))) (node (node (node (lf 1384583) (lf 126452897726542) (lf 1384583) (lf 1384583)) (node (lf 62125695672337) (lf 1022431474957811738) (lf 62125695672337) (lf 62125695672337)) (node (lf 12691900407449987383320) (lf 84672461881366) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 8121147495)) (node (node (lf 1812111379) (lf 98962489393204) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 16845930564) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800657) (lf 8560289133987883630618) (lf 53332555800657) (lf 53332555800657)) (lf 3227907)) (node (node (lf 2214813711) (lf 1116994970222968890) (lf 2214813711) (lf 2214813711)) (node (lf 1646665) (lf 828739301277106188) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 101166210285606) (lf 132506789404841) (lf 132506789404841)) (lf 3195197)) (node (node (lf 126455045701766) (lf 138553900974176) (lf 126455045701766) (lf 126455045701766)) (node (lf 131955422724240) (lf 9529950222) (lf 131955422724240) (lf 131955422724240)) (node (lf 17114718439) (lf 122058944790596) (lf 17114718439) (lf 17114718439)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 15637815465) (lf 124803965157388) (lf 15637815465) (lf 15637815465)) (node (lf 1098999269854691524) (lf 855766396733407252) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1085497268139327664) (lf 122060286967896) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11476787339) (lf 1035953267681312868) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 1022435873675477028) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029675162) (lf 7969786155846221561878) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 13872496543863466164280)) (node (node (lf 83573018345606) (lf 1135026964945125428) (lf 83573018345606) (lf 83573018345606)) (node (lf 8523341883) (lf 1130525566756962392) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132901) (lf 104464342564896) (lf 130307766132901) (lf 130307766132901)) (lf 3293461)) (node (node (lf 10551960982613844508686) (lf 119853210615886) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 15638143177) (lf 5682272792713718054926) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 107763951239216) (lf 811083) (lf 811083)) (lf 3490127))) (node (node (node (lf 303109) (lf 1116991672560844852) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 15234875406) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441748167) (lf 11140382740) (lf 119311441748167) (lf 119311441748167)) (lf 2007219)) (node (node (lf 79174434898054) (lf 139654889193477) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339772698647) (lf 138000520937520) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701911) (lf 7969930271034297679894) (lf 69825498701911) (lf 69825498701911)) (lf 1121530463204868280)) (node (node (lf 10805780631) (lf 981886979388424246) (lf 10805780631) (lf 10805780631)) (node (lf 104465954111648) (lf 720652908340871180) (lf 104465954111648) (lf 104465954111648)) (node (lf 128108608413863) (lf 7305658340891777351716) (lf 128108608413863) (lf 128108608413863)) (lf 3457325)) (node (node (lf 12013887651) (lf 139654889193550) (lf 12013887651) (lf 12013887651)) (node (lf 12249052440094292082700) (lf 84671925010446) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 2056363) (lf 7674737348549831868472) (lf 2056363) (lf 2056363)) (lf 3318163))) (node (node (node (lf 598023) (lf 981886982408585274) (lf 598023) (lf 598023)) (node (lf 4228259879) (lf 1022405086409916438) (lf 4228259879) (lf 4228259879)) (node (lf 8191327264458147414166) (lf 13288128532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16980582645)) (node (node (lf 10805715087) (lf 1135024765384966188) (lf 10805715087) (lf 10805715087)) (node (lf 12416622761) (lf 124809065988156) (lf 12416622761) (lf 12416622761)) (node (lf 139652943790294) (lf 91269800181786) (lf 139652943790294) (lf 139652943790294)) (lf 14093884496544902529086)) (node (node (lf 120409073868947) (lf 1080989262411497526) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630279) (lf 87970325725196) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 114360215797796) (lf 66527500738633) (lf 66527500738633)) (lf 3473719)) (node (node (lf 6641602578041397330052) (lf 1144034160576036954) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 53331750412361) (lf 7674593210272011567118) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 15570108476) (lf 1957999) (lf 1957999)) (lf 3539303))) (node (node (node (lf 1384581) (lf 16912523342) (lf 1384581) (lf 1384581)) (node (lf 11879686289) (lf 15234973722) (lf 11879686289) (lf 11879686289)) (node (lf 136903762043081) (lf 7674566193072293806102) (lf 136903762043081) (lf 136903762043081)) (lf 8523800663)) (node (node (lf 12013723795) (lf 837768491972378676) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 1044959921408114758) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600517712) (lf 6789149504627947126816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3514795)) (node (node (lf 4228128791) (lf 1080966172667281466) (lf 4228128791) (lf 4228128791)) (node (lf 7047028807) (lf 9395732492) (lf 7047028807) (lf 7047028807)) (node (lf 132506789388489) (lf 104464745218086) (lf 132506789388489) (lf 132506789388489)) (lf 3350935)) (node (node (lf 3825541159) (lf 139654889193568) (lf 3825541159) (lf 3825541159)) (node (lf 6107586627) (lf 107761669537806) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510992464) (lf 8191327255104513048646) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3539313))))) (node (node (node (node (node (lf 90119) (lf 3506547) (lf 90119) (lf 90119)) (node (lf 3825606697) (lf 1135043460841013348) (lf 3825606697) (lf 3825606697)) (node (lf 14698602707) (lf 8117504219226196017166) (lf 14698602707) (lf 14698602707)) (node (lf 132507192074417) (lf 127556637229126) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1384601) (lf 138553095921754) (lf 1384601) (lf 1384601)) (node (lf 1080961228892078224) (lf 1022431475360464928) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1794139) (lf 87970996813846) (lf 1794139) (lf 1794139)) (lf 17114800375)) (node (node (lf 10182836929063844724740) (lf 9371783757939645825076) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9224227823600260169882) (lf 1022438075651555408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 7674638256163890004000) (lf 843875) (lf 843875)) (lf 3260681)) (node (node (lf 1812127759) (lf 8855473085556978401338) (lf 1812127759) (lf 1812127759)) (node (lf 7047094345) (lf 8560226075896518934540) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803241) (lf 122056931524646) (lf 136905372803241) (lf 136905372803241)) (lf 3162439))) (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 1022435872064864268) (lf 11611234467) (lf 11611234467)) (node (lf 134155184308420) (lf 747685501624123412) (lf 134155184308420) (lf 134155184308420)) (lf 974947)) (node (node (lf 1155085) (lf 138553901228134) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 1022418281623388198) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510321755) (lf 7674674279463350894614) (lf 6510321755) (lf 6510321755)) (lf 136905775456441)) (node (node (lf 1253401) (lf 8855464075059188760628) (lf 1253401) (lf 1253401)) (node (lf 1040447) (lf 15235530846) (lf 1040447) (lf 1040447)) (node (lf 9003074085041039229092) (lf 7969930276531855818784) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490079)) (node (node (lf 6509830161) (lf 126450683084878) (lf 6509830161) (lf 6509830161)) (node (lf 14698504387) (lf 7674521152677973508110) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 118759067680816) (lf 1941731) (lf 1941731)) (lf 3211609))) (node (node (node (lf 122887) (lf 138550545801268) (lf 122887) (lf 122887)) (node (lf 95119232770189) (lf 124806918242324) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804250415303) (lf 936849882931986452) (lf 135804250415303) (lf 135804250415303)) (lf 2056419)) (node (node (lf 1140973581) (lf 6862999537914772619308) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 16845766704) (lf 1515577) (lf 1515577)) (node (lf 52232909938767) (lf 120956346138646) (lf 52232909938767) (lf 52232909938767)) (lf 2072827)) (node (node (lf 14564139161) (lf 125351037091894) (lf 14564139161) (lf 14564139161)) (node (lf 13624713411) (lf 9395404812) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 96768029491236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3506479)) (node (node (lf 88253503491431971867082756) (lf 1080981565830070358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 52232238784527) (lf 8117288046444081840142) (lf 52232238784527) (lf 52232238784527)) (node (lf 925805) (lf 118759604551736) (lf 925805) (lf 925805)) (lf 3514795))) (node (node (node (lf 335897) (lf 138550948438074) (lf 335897) (lf 335897)) (node (lf 11142328850567661961230) (lf 1044959918186889238) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1777753) (lf 15570108436) (lf 1777753) (lf 1777753)) (lf 2072821)) (node (node (lf 14026940557) (lf 1135032461966475308) (lf 14026940557) (lf 14026940557)) (node (lf 16711622825) (lf 2056252) (lf 16711622825) (lf 16711622825)) (node (lf 139652943790294) (lf 8191210137324945391642) (lf 139652943790294) (lf 139652943790294)) (lf 140203773386943)) (node (node (lf 14832377997) (lf 138554572144694) (lf 14832377997) (lf 14832377997)) (node (lf 127008023060679) (lf 90169349013516) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 6789194543922755797030) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309881)) (node (node (lf 1368103) (lf 1135039062123348058) (lf 1368103) (lf 1368103)) (node (lf 7583965201) (lf 828740400788733966) (lf 7583965201) (lf 7583965201)) (node (lf 7449927759) (lf 122058542137406) (lf 7449927759) (lf 7449927759)) (lf 3391851)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 11879653543) (lf 9372026979807314968678) (lf 11879653543) (lf 11879653543)) (node (lf 14698569875) (lf 118756785979406) (lf 14698569875) (lf 14698569875)) (node (lf 132507057660081) (lf 8191345275000580702288) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1006739467) (lf 126452897726560) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 15235022880) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357895706) (lf 747680005542428694) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17114783959)) (node (node (lf 1243022086067363844) (lf 138550545334324) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 173726931304492) (lf 1044959922079203408) (lf 173726931304492) (lf 173726931304492)) (node (lf 1859747) (lf 7674674284960909033504) (lf 1859747) (lf 1859747)) (lf 3244301)) (node (node (lf 6375563279) (lf 1135043458022441018) (lf 6375563279) (lf 6375563279)) (node (lf 14564270279) (lf 122055186694156) (lf 14564270279) (lf 14564270279)) (node (lf 9150634525732254580904) (lf 8191183127821809025072) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391821))) (node (node (node (lf 1335443) (lf 138550008913964) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 16845471756) (lf 12550758539) (lf 12550758539)) (node (lf 52232775720983) (lf 972865486348091412) (lf 52232775720983) (lf 52232775720983)) (lf 811059)) (node (node (lf 11611021453) (lf 1144046255808168048) (lf 11611021453) (lf 11611021453)) (node (lf 134702591025317) (lf 891803993939427366) (lf 134702591025317) (lf 134702591025317)) (node (lf 2072797) (lf 10066821142) (lf 2072797) (lf 2072797)) (lf 136905641107641)) (node (node (lf 5972893719) (lf 9150620987438333214772) (lf 5972893719) (lf 5972893719)) (node (lf 12819308705) (lf 5903597691702104670220) (lf 12819308705) (lf 12819308705)) (node (lf 1892455) (lf 8560262115688654241824) (lf 1892455) (lf 1892455)) (lf 3277089)) (node (node (lf 1335331) (lf 1080989262411497550) (lf 1335331) (lf 1335331)) (node (lf 6241738821) (lf 82472901722126) (lf 6241738821) (lf 6241738821)) (node (lf 1958115) (lf 882806686598266936) (lf 1958115) (lf 1958115)) (lf 3342681))) (node (node (node (lf 1171591) (lf 131950321729590) (lf 1171591) (lf 1171591)) (node (lf 792728653582860428) (lf 124808529051668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976631447) (lf 114354578489364) (lf 122609976631447) (lf 122609976631447)) (lf 1859763)) (node (node (lf 2214731789) (lf 1135006073687015468) (lf 2214731789) (lf 2214731789)) (node (lf 66524279136297) (lf 1022431476971077688) (lf 66524279136297) (lf 66524279136297)) (node (lf 6376087631) (lf 7010483408616565243930) (lf 6376087631) (lf 6376087631)) (lf 1139548161054703836)) (node (node (lf 6107127819) (lf 138552827101238) (lf 6107127819) (lf 6107127819)) (node (lf 1613893) (lf 82472767504396) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 101166076067876) (lf 66527500755045) (lf 66527500755045)) (lf 3375413)) (node (node (lf 99517413499043) (lf 8855473100950141190230) (lf 99517413499043) (lf 99517413499043)) (node (lf 100949364644900102929465358) (lf 6125057700878335901710) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 892973) (lf 12751192124) (lf 892973) (lf 892973)) (lf 3457381))) (node (node (node (lf 1106053) (lf 117656804573262) (lf 1106053) (lf 1106053)) (node (lf 7583703085) (lf 137999044542490) (lf 7583703085) (lf 7583703085)) (node (lf 12691792317210438467608) (lf 8117261029244364079126) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2007221)) (node (node (lf 7674638256168252850316) (lf 1144052855360962604) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638710399003) (lf 1022431477776384068) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690018385) (lf 8191291202118238208026) (lf 53332690018385) (lf 53332690018385)) (lf 1148555359906676926)) (node (node (lf 14765211788) (lf 102261024473146) (lf 14765211788) (lf 14765211788)) (node (lf 8486466154191170060422) (lf 792710504258076684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608659657) (lf 828753594928267302) (lf 128108608659657) (lf 128108608659657)) (lf 3473723)) (node (node (lf 1035920284480454790) (lf 1080989262411497568) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131955422724240) (lf 855761998687207438) (lf 131955422724240) (lf 131955422724240)) (node (lf 909391) (lf 114362363281476) (lf 909391) (lf 909391)) (lf 3539307)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 1144052859924365424) (lf 12416524453) (lf 12416524453)) (node (lf 14832836805) (lf 122055320911886) (lf 14832836805) (lf 14832836805)) (node (lf 8892402629997261095088) (lf 127557308317776) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11476770955) (lf 16912523360) (lf 11476770955) (lf 11476770955)) (node (lf 12550824099) (lf 124805576097828) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066907) (lf 7969741119849947774998) (lf 122610245066907) (lf 122610245066907)) (lf 66528305946681)) (node (node (lf 5838921751) (lf 9150548929844295155764) (lf 5838921751) (lf 5838921751)) (node (lf 4228341815) (lf 1022438076188426328) (lf 4228341815) (lf 4228341815)) (node (lf 107598678076773038304280612) (lf 855771894291857440) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195157)) (node (node (lf 6375858199) (lf 1080981565829988430) (lf 6375858199) (lf 6375858199)) (node (lf 15638012101) (lf 936826793187508238) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 999895880608219184) (lf 893003) (lf 893003)) (lf 3408207))) (node (node (node (lf 1089541) (lf 98965106835508) (lf 1089541) (lf 1089541)) (node (lf 33538393350181) (lf 891790799799894030) (lf 33538393350181) (lf 33538393350181)) (node (lf 103367511432038939215052822) (lf 990882084149297172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056437)) (node (node (lf 5301739535) (lf 138555109204088) (lf 5301739535) (lf 5301739535)) (node (lf 134152566751396) (lf 1044959919260631078) (lf 134152566751396) (lf 134152566751396)) (node (lf 69825498701915) (lf 107762206408726) (lf 69825498701915) (lf 69825498701915)) (lf 1121531563521802424)) (node (node (lf 3825475609) (lf 1135043457619787828) (lf 3825475609) (lf 3825475609)) (node (lf 12752191664) (lf 639588116927201292) (lf 12752191664) (lf 12752191664)) (node (lf 108203214782563297027211302) (lf 122056528871456) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309861)) (node (node (lf 12013838499) (lf 138554572144718) (lf 12013838499) (lf 12013838499)) (node (lf 6241787917) (lf 7674539167076483022862) (lf 6241787917) (lf 6241787917)) (node (lf 1859787) (lf 12348522552) (lf 1859787) (lf 1859787)) (lf 3473755))) (node (node (node (lf 139271) (lf 16912539702) (lf 139271) (lf 139271)) (node (lf 1062944631225090188) (lf 1859604) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653068439) (lf 936853181466918932) (lf 135804653068439) (lf 135804653068439)) (lf 8121131109)) (node (node (lf 5436088337) (lf 1135009372221947948) (lf 5436088337) (lf 5436088337)) (node (lf 94300641405253634983526424) (lf 16845832248) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8523604055) (lf 8560009910810986151962) (lf 8523604055) (lf 8523604055)) (lf 1139548161054703836)) (node (node (lf 12550627467) (lf 131948912312374) (lf 12550627467) (lf 12550627467)) (node (lf 15369543875) (lf 6493974566855176880140) (lf 15369543875) (lf 15369543875)) (node (lf 66528037642341) (lf 999889283538452516) (lf 66528037642341) (lf 66528037642341)) (lf 3359031)) (node (node (lf 125905692598437) (lf 1144052858179534934) (lf 125905692598437) (lf 125905692598437)) (node (lf 6510223439) (lf 90169483231246) (lf 6510223439) (lf 6510223439)) (node (lf 16980484325) (lf 14496235580) (lf 16980484325) (lf 16980484325)) (lf 3424615))) (node (node (node (lf 1646727) (lf 131950321729614) (lf 1646727) (lf 1646727)) (node (lf 11216124826914660876304) (lf 1022435873004388378) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384969) (lf 6789122477532624715798) (lf 14564384969) (lf 14564384969)) (lf 8121147479)) (node (node (lf 5570207763) (lf 1035926877187260468) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 1022431477910601798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800609) (lf 122056126218266) (lf 53332555800609) (lf 53332555800609)) (lf 3260675)) (node (node (lf 4228128795) (lf 138550947987514) (lf 4228128795) (lf 4228128795)) (node (lf 4899528773) (lf 7674674273965792755724) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 999890383050080294) (lf 136904835915977) (lf 136904835915977)) (lf 3244349)) (node (node (lf 1384489) (lf 138554572144736) (lf 1384489) (lf 1384489)) (node (lf 1728595) (lf 7674701296663068655630) (lf 1728595) (lf 1728595)) (node (lf 139654084813030) (lf 127556503011396) (lf 139654084813030) (lf 139654084813030)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 15637881001) (lf 1022408384273760268) (lf 15637881001) (lf 15637881001)) (node (lf 120960776290500) (lf 972859988789870612) (lf 120960776290500) (lf 120960776290500)) (node (lf 974965) (lf 127557845188696) (lf 974965) (lf 974965))) (node (node (lf 13624270987) (lf 138553767010404) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 1044959919126413348) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029609626) (lf 8191147084731138834454) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 13872496543863466033208)) (node (node (lf 963853893275631750) (lf 1080962874132398132) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8523341883) (lf 1044959922616074328) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644005) (lf 7674728328156437577760) (lf 134705812644005) (lf 134705812644005)) (lf 3326229)) (node (node (lf 10551960982613844475918) (lf 1080983764853276750) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 1663051) (lf 5903633721598635327502) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 108863462883376) (lf 811051) (lf 811051)) (lf 3539279))) (node (node (node (lf 565253) (lf 1116991671687872519) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 16845488142) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311441748119) (lf 936845484885409812) (lf 119311441748119) (lf 119311441748119)) (lf 2056439)) (node (node (lf 79174434898054) (lf 139654889250942) (lf 79174434898054) (lf 79174434898054)) (node (lf 34638307581975) (lf 1022431476434206768) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 8191291199919214952470) (lf 6510338135) (lf 6510338135)) (lf 2056315)) (node (node (lf 12416393367) (lf 102261024309302) (lf 12416393367) (lf 12416393367)) (node (lf 12349472928) (lf 738667307118788620) (lf 12349472928) (lf 12349472928)) (node (lf 135805189808295) (lf 8191102056431446442020) (lf 135805189808295) (lf 135805189808295)) (lf 3359023)) (node (node (lf 8338730055520019054755) (lf 981902372954128470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124504285802479628) (lf 6125039686479826386958) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 1663147) (lf 8117459206319666413624) (lf 1663147) (lf 1663147)) (lf 3375457))) (node (node (node (lf 335877) (lf 102263641866298) (lf 335877) (lf 335877)) (node (lf 3288653839) (lf 1022418280549646358) (lf 3288653839) (lf 3288653839)) (node (lf 9076798002144061571222) (lf 13959299092) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712114405)) (node (node (lf 11879456911) (lf 981879283209945132) (lf 11879456911) (lf 11879456911)) (node (lf 12416622745) (lf 138003473989692) (lf 12416622745) (lf 12416622745)) (node (lf 14967062742) (lf 7674638252865355120666) (lf 14967062742) (lf 14967062742)) (lf 14093884496544902398014)) (node (node (lf 981886983751221386) (lf 138553766740022) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 56630687948871) (lf 6789140486433576091660) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 118758262374436) (lf 66527500738601) (lf 66527500738601)) (lf 3522871)) (node (node (lf 8412490009117514285188) (lf 8855464095949909688410) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62128917192783) (lf 91268994875406) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 108864402407486) (lf 8523751535) (lf 8523751535)) (lf 3228009))) (node (node (node (lf 1646725) (lf 16912539726) (lf 1646725) (lf 1646725)) (node (lf 16174686381) (lf 16845586458) (lf 16174686381) (lf 16174686381)) (node (lf 136903762043033) (lf 7969714098252183502870) (lf 136903762043033) (lf 136903762043033)) (lf 8523800631)) (node (node (lf 14161207443) (lf 8043618184630142189620) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078634) (lf 1044943973456347206) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12986944728738600517664) (lf 7231871362397781671968) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3547567)) (node (node (lf 6375612439) (lf 138550948134970) (lf 6375612439) (lf 6375612439)) (node (lf 5436416069) (lf 7674701295563557027852) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388457) (lf 108862791794726) (lf 132506789388457) (lf 132506789388457)) (lf 3547567)) (node (node (lf 7046766631) (lf 8855473108646722584676) (lf 7046766631) (lf 7046766631)) (node (lf 1761491) (lf 7674737325460087685134) (lf 1761491) (lf 1761491)) (node (lf 13577312605488510992432) (lf 118760544075846) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3359091))))) (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 7046832169) (lf 1144052859119059044) (lf 7046832169) (lf 7046832169)) (node (lf 14430134467) (lf 8191291195521168441358) (lf 14430134467) (lf 14430134467)) (node (lf 132507191877809) (lf 8191327260602071187536) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1646745) (lf 138553095938138) (lf 1646745) (lf 1646745)) (node (lf 1466419) (lf 1022435873407041568) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 738672806287671318) (lf 50033349713947) (lf 50033349713947)) (lf 16712130791)) (node (node (lf 1243006692703223812) (lf 98962489589812) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33539064504365) (lf 999913473130086480) (lf 33539064504365) (lf 33539064504365)) (node (lf 1876195) (lf 96767761055776) (lf 1876195) (lf 1876195)) (lf 3293449)) (node (node (lf 4228079639) (lf 1135033562417643578) (lf 4228079639) (lf 4228079639)) (node (lf 7047159881) (lf 114358605185036) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063176) (lf 127554489745446) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260743))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1130525561656688652) (lf 12550774955) (lf 12550774955)) (node (lf 1761367) (lf 828750296124751892) (lf 1761367) (lf 1761367)) (lf 974931)) (node (node (lf 9887652990688889487364) (lf 138553901244518) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 93091568007182266614972436) (lf 1130507971215212582) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16980353243) (lf 101165136543766) (lf 16980353243) (lf 16980353243)) (lf 136905775325369)) (node (node (lf 1677910037) (lf 9150611980239078457396) (lf 1677910037) (lf 1677910037)) (node (lf 17114325179) (lf 16846143582) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 8191291205416773091360) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522847)) (node (node (lf 1297089471455625232) (lf 131948912312398) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14698504331) (lf 8117243010447808053262) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 120958090969136) (lf 2056429) (lf 2056429)) (lf 3227993))) (node (node (node (lf 188423) (lf 102263641554998) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 15234203668) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311441649815) (lf 972878680487821332) (lf 119311441649815) (lf 119311441649815)) (lf 2056403)) (node (node (lf 2214731791) (lf 8043591158634331406380) (lf 2214731791) (lf 2214731791)) (node (lf 31339772813353) (lf 101161714024504) (lf 31339772813353) (lf 31339772813353)) (node (lf 69825364451415) (lf 8560289131788860375062) (lf 69825364451415) (lf 69825364451415)) (lf 2089211)) (node (node (lf 972878685320454294) (lf 131948912164918) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 13624729795) (lf 6051207673089068548108) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 828752495416639524) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522863)) (node (node (lf 88255274378863047984037892) (lf 138552827183190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 43435743043599) (lf 8191075022739054264334) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194605) (lf 120958627840056) (lf 7584194605) (lf 7584194605)) (lf 3375461))) (node (node (node (lf 598041) (lf 138550947823623) (lf 598041) (lf 598041)) (node (lf 11142328850567661928462) (lf 16845553686) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 66526963769431) (lf 5903651740395191353366) (lf 66526963769431) (lf 66526963769431)) (lf 16980549813)) (node (node (lf 11879587985) (lf 8855473077860397006892) (lf 11879587985) (lf 11879587985)) (node (lf 16711622809) (lf 1022431477373730878) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051161) (lf 104463939911706) (lf 53332690051161) (lf 53332690051161)) (lf 1148555360443678942)) (node (node (lf 10738679948) (lf 1144046255204073526) (lf 10738679948) (lf 10738679948)) (node (lf 127008023044291) (lf 747674507984289804) (lf 127008023044291) (lf 127008023044291)) (node (lf 108807751488355205487591464) (lf 8191147093527231856678) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359035)) (node (node (lf 3691307043) (lf 1135043460169924698) (lf 3691307043) (lf 3691307043)) (node (lf 62128917192777) (lf 7674674275065304383502) (lf 62128917192777) (lf 62128917192777)) (node (lf 909415) (lf 127556100358206) (lf 909415) (lf 909415)) (lf 3441003)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 12416524455) (lf 1135043460975231078) (lf 12416524455) (lf 12416524455)) (node (lf 14832836819) (lf 8191345238716696985614) (lf 14832836819) (lf 14832836819)) (node (lf 132506789224625) (lf 8560280156475442823248) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1812045835) (lf 131950321729632) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 16845635616) (lf 12550840499) (lf 12550840499)) (node (lf 104576584825607806998102042) (lf 7231871356900223533078) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 16577781975)) (node (node (lf 1237015) (lf 1144013269854961716) (lf 1237015) (lf 1237015)) (node (lf 1423171021246464044) (lf 13959454800) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1876069) (lf 7969822190140798730272) (lf 1876069) (lf 1876069)) (lf 3260685)) (node (node (lf 6375858203) (lf 1144052856300486714) (lf 6375858203) (lf 6375858203)) (node (lf 15638012103) (lf 127552744914956) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579047833768) (lf 8560118009296671146032) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457357))) (node (node (node (lf 1597587) (lf 138550008930348) (lf 1597587) (lf 1597587)) (node (lf 837764100167843978) (lf 1022399588314824718) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48934106488855) (lf 10737680404) (lf 48934106488855) (lf 48934106488855)) (lf 679987)) (node (node (lf 774698310208405636) (lf 138555109081093) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101167217918116) (lf 1022431475763118118) (lf 101167217918116) (lf 101167217918116)) (node (lf 1826911) (lf 7674701301061115166742) (lf 1826911) (lf 1826911)) (lf 136904835801273)) (node (node (lf 2214797333) (lf 1135033562014990388) (lf 2214797333) (lf 2214797333)) (node (lf 12819243169) (lf 6051171644292049518604) (lf 12819243169) (lf 12819243169)) (node (lf 57731273252903) (lf 118757993938976) (lf 57731273252903) (lf 57731273252903)) (lf 3195173)) (node (node (lf 2617548835) (lf 138553766740046) (lf 2617548835) (lf 2617548835)) (node (lf 5033730061) (lf 5903651735997144842254) (lf 5033730061) (lf 5033730061)) (node (lf 2056431) (lf 936849882932019256) (lf 2056431) (lf 2056431)) (lf 3359067))) (node (node (node (lf 1237127) (lf 131950455947318) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 124809065988116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 118211661586583) (lf 118753161871380) (lf 118211661586583) (lf 118211661586583)) (lf 1728691)) (node (node (lf 3288473613) (lf 9371756731943835041836) (lf 3288473613) (lf 3288473613)) (node (lf 66524279136281) (lf 1022435875017654328) (lf 66524279136281) (lf 66524279136281)) (node (lf 8523604059) (lf 7674566195271317061658) (lf 8523604059) (lf 8523604059)) (lf 139105000128748)) (node (node (lf 6107389979) (lf 1080983764853276726) (lf 6107389979) (lf 6107389979)) (node (lf 11953940559313576148996) (lf 7674539165976971395084) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642343) (lf 936838887815741476) (lf 66528037642343) (lf 66528037642343)) (lf 3391797)) (node (node (lf 125905692565667) (lf 1135033564296691798) (lf 125905692565667) (lf 125905692565667)) (node (lf 100949364644900102929432590) (lf 6493992582353198022670) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 13153894460) (lf 16175177957) (lf 16175177957)) (lf 3506533))) (node (node (node (lf 1187975) (lf 119855827861582) (lf 1187975) (lf 1187975)) (node (lf 7583703081) (lf 1022421579353014298) (lf 7583703081) (lf 7583703081)) (node (lf 12691900407449987498008) (lf 8191048005539336503318) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 2023543)) (node (node (lf 1204243) (lf 837768490630168628) (lf 1204243) (lf 1204243)) (node (lf 33539064487963) (lf 1044959921273897028) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332690018337) (lf 114359544709146) (lf 53332690018337) (lf 53332690018337)) (lf 9408965512754617893054)) (node (node (lf 14765260940) (lf 1026922976333381690) (lf 14765260940) (lf 14765260940)) (node (lf 1035945575462789254) (lf 8191147079233580695564) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136905372803303) (lf 8191183122324250886182) (lf 136905372803303) (lf 136905372803303)) (lf 3506491)) (node (node (lf 1035920284480454790) (lf 138553766740064) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16107839632) (lf 936826793187835918) (lf 16107839632) (lf 16107839632)) (node (lf 16175194343) (lf 8560262135479863541828) (lf 16175194343) (lf 16175194343)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 15637749925) (lf 1144052860461236344) (lf 15637749925) (lf 15637749925)) (node (lf 16443449541) (lf 127552879132686) (lf 16443449541) (lf 16443449541)) (node (lf 1085498367919390896) (lf 8560280160873489334360) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 13624254603) (lf 16912539744) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 137999715631140) (lf 12550824083) (lf 12550824083)) (node (lf 122610245001371) (lf 91269531746326) (lf 122610245001371) (lf 122610245001371)) (lf 66527500640313)) (node (node (lf 84023517546404981246148614) (lf 1135024765921837108) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823216705591) (lf 999917871176597592) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678076771388835266596) (lf 10737909792) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227925)) (node (node (lf 6375858191) (lf 138552827101262) (lf 6375858191) (lf 6375858191)) (node (lf 14564335817) (lf 999877188910219278) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 11811651632) (lf 909387) (lf 909387)) (lf 3440975))) (node (node (node (lf 106501) (lf 98965106982964) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 936826794463068174) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038389123694614) (lf 11006148628) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2007267)) (node (node (lf 647183) (lf 1144050653250650119) (lf 647183) (lf 647183)) (node (lf 134152768102564) (lf 15235072038) (lf 134152768102564) (lf 134152768102564)) (node (lf 6510338139) (lf 8191246163922941165590) (lf 6510338139) (lf 6510338139)) (lf 9187586568371679461560)) (node (node (lf 5972959257) (lf 9372062981116543303732) (lf 5972959257) (lf 5972959257)) (node (lf 12752191648) (lf 7674485122781442850828) (lf 12752191648) (lf 12752191648)) (node (lf 131407277777095) (lf 127554087092256) (lf 131407277777095) (lf 131407277777095)) (lf 3375405)) (node (node (lf 11476983971) (lf 1144046255204073550) (lf 11476983971) (lf 11476983971)) (node (lf 6241689613) (lf 8117261024846317568014) (lf 6241689613) (lf 6241689613)) (node (lf 1859755) (lf 104465953177656) (lf 1859755) (lf 1859755)) (lf 3490139))) (node (node (node (lf 204807) (lf 102263641718842) (lf 204807) (lf 204807)) (node (lf 1062946280693858444) (lf 2056212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804116066455) (lf 12751192084) (lf 135804116066455) (lf 135804116066455)) (lf 8121131061)) (node (node (lf 5436219409) (lf 94564443078700) (lf 5436219409) (lf 5436219409)) (node (lf 11511308765289750265880) (lf 124807857881148) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8523604047) (lf 87971265249306) (lf 8523604047) (lf 8523604047)) (lf 2089087)) (node (node (lf 14698111115) (lf 16912220214) (lf 14698111115) (lf 14698111115)) (node (lf 15369576645) (lf 6789122472035066576908) (lf 15369576645) (lf 15369576645)) (node (lf 62129454227529) (lf 11006345252) (lf 62129454227529) (lf 62129454227529)) (lf 3408183)) (node (node (lf 125906229469349) (lf 1080983764853325914) (lf 125906229469349) (lf 125906229469349)) (node (lf 7583965263) (lf 7010510423617259749390) (lf 7583965263) (lf 7583965263)) (node (lf 15906676909) (lf 14764703804) (lf 15906676909) (lf 15906676909)) (lf 3457383))) (node (node (node (lf 1187973) (lf 131950455947342) (lf 1187973) (lf 1187973)) (node (lf 11879686313) (lf 1130525562596212762) (lf 11879686313) (lf 11879686313)) (node (lf 16711885015) (lf 7010483406417541988374) (lf 16711885015) (lf 16711885015)) (lf 8121147447)) (node (node (lf 1812127763) (lf 1080962874132054068) (lf 1812127763) (lf 1812127763)) (node (lf 94905178124557991190806554) (lf 1022435875957178438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555735073) (lf 127553684439066) (lf 53332555735073) (lf 53332555735073)) (lf 3416479)) (node (node (lf 6375612443) (lf 1135024766324490298) (lf 6375612443) (lf 6375612443)) (node (lf 5436416071) (lf 101164465455116) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 11140562982) (lf 136904835915945) (lf 136904835915945)) (lf 3277117)) (node (node (lf 2751782949) (lf 1144046255204073568) (lf 2751782949) (lf 2751782949)) (node (lf 6107619411) (lf 8191210130727875624974) (lf 6107619411) (lf 6107619411)) (node (lf 1974385) (lf 8191291226307494019142) (lf 1974385) (lf 1974385)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 368683) (lf 1022418279878557708) (lf 368683) (lf 368683)) (node (lf 134155184308434) (lf 999881586956746772) (lf 134155184308434) (lf 134155184308434)) (node (lf 958563) (lf 122060555403356) (lf 958563) (lf 958563))) (node (node (lf 11476885643) (lf 138553767026788) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286613) (lf 15235055652) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224362949183415074970) (lf 8560081966206000955414) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 113643491687329514818043960)) (node (node (lf 963853893275631750) (lf 138550545481780) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516151) (lf 15235481688) (lf 516151) (lf 516151)) (node (lf 128108474179749) (lf 8560172043696106668064) (lf 128108474179749) (lf 128108474179749)) (lf 3162391)) (node (node (lf 10551960982613441822734) (lf 138553095569486) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 647243) (lf 6124994650483552600078) (lf 647243) (lf 647243)) (node (lf 614443) (lf 8191291214212866113584) (lf 614443) (lf 614443)) (lf 3408215))) (node (node (node (lf 1155205) (lf 138550545121285) (lf 1155205) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 124805307432980) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122610110881991) (lf 999895880608120852) (lf 122610110881991) (lf 122610110881991)) (lf 2023651)) (node (node (lf 9664848006) (lf 139654889193479) (lf 9664848006) (lf 9664848006)) (node (lf 93696104730989123407855654) (lf 1044959919931719728) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825498701903) (lf 114359276273686) (lf 69825498701903) (lf 69825498701903)) (lf 1040507)) (node (node (lf 14563877015) (lf 1080966172666970166) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 792710503452540940) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 91270471270436) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408175)) (node (node (lf 1351717) (lf 8855419057754612645974) (lf 1351717) (lf 1351717)) (node (lf 12249124504285802430476) (lf 6493974567954688507918) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 9224444023323630321834) (lf 108863999754296) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408225))) (node (node (node (lf 204817) (lf 1026922978682372154) (lf 204817) (lf 204817)) (node (lf 4228259855) (lf 137998776107030) (lf 4228259855) (lf 4228259855)) (node (lf 9076770979996205891734) (lf 14496235540) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2040053)) (node (node (lf 14026940559) (lf 1135026964408254508) (lf 14026940559) (lf 14026940559)) (node (lf 16711622837) (lf 138003608223804) (lf 16711622837) (lf 16711622837)) (node (lf 139652943790294) (lf 96767358402586) (lf 139652943790294) (lf 139652943790294)) (lf 14093884496544365527102)) (node (node (lf 10805797005) (lf 1080990361923141686) (lf 10805797005) (lf 10805797005)) (node (lf 98530627489893313900199942) (lf 738667308729532428) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 120957285662756) (lf 66528037642313) (lf 66528037642313)) (lf 3211577)) (node (node (lf 8412526037914533249156) (lf 1135032465053483098) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 53331750412305) (lf 792711603769704462) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 114361960628286) (lf 7584211023) (lf 7584211023)) (lf 3260777))) (node (node (node (lf 1253521) (lf 139647037456462) (lf 1253521) (lf 1253521)) (node (lf 132503030833297) (lf 1022408385615937568) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885001) (lf 8117288050842128351254) (lf 16711885001) (lf 16711885001)) (lf 7986798679)) (node (node (lf 12013756563) (lf 837768493180338228) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 15235334214) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12986944728738600452128) (lf 7674593220167616217120) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3383707)) (node (node (lf 4228128783) (lf 8855464078357723643962) (lf 4228128783) (lf 4228128783)) (node (lf 5973286981) (lf 104463000387596) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899593) (lf 8191291208715307974694) (lf 136904835899593) (lf 136904835899593)) (lf 3195205)) (node (node (lf 3288670245) (lf 9150621013826612281444) (lf 3288670245) (lf 3288670245)) (node (lf 1794259) (lf 8191246159524894654478) (lf 1794259) (lf 1794259)) (node (lf 111225344864161882050265136) (lf 8191345269503022563398) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p28661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b662ee84c70cf63b62791c9350ba217542d385a30dce1a2c2c384c91c453c860a282191e3f03ac0454f1d8efa1dc278dc75b1e331fe43eb4ea38d860c5c7514f178d860a3478ac31505e13c4e1cf890a9e230f5c4854f0f87ee12c42444f0d8d86053c25b848c9e17056471e4793903a1e4a754c5051d513c2633c85e30db13c1e2da864b093d3b5e08a82c29d9f0d742984e2b81ba02ea367c5d10d9d1f961ca808a8f631ec43f28ed686071b2c71483031c560a5414b8ece9e0b3a3c0354e298d9616f4115822d1c513c0e395876190121d82780c7e510321e523d5c7ab0ecb1eec3b24eff87ee10ca17ec64305f93bf62ee86d89df71fa42d04ef98be21b9a77bc11519913bd634686e69d9b1b2c3278295052e3b342504ef38d96126c32783049dc33b843d04ef18c76193c20f4eef88ca107a3d7c81d0f5d3bb62f58e588dbf1afc36f4eeb926a1b2c722c6651c893ba62f486de9dcf17c437647c38cfa1b7237dc6fb0f853b9607c81229dc7177472c43018d960c02230c401080600ca22dc4610c82116a36dc5eb0d7e19f419086da9dc320444104edf8d7e19e42f186da8a6b141429a4edd8422082c2924edb8a1214340f64ed99c721b6276bc4890c5616823c5c3bd1d321e2c31586ff8dfe1f8c2d04ed58b42098c3f288190e7d1ede37d87b69da71b2c1814ed190321ec2767c3a71d9b0e940194ecb87de1ec2764ceb310413b1e285850d00653b1633d84d10db11e3e3fc878e9d8738cc3f84eaf8b8e3abc2fe8ec18e7a3afe40e87f09d7b177475dc6bf0db53ae60dc81f28e8f141c2eb8e788def14142d087e50dee1cfc3e9881f04d214d41e486e08dfb1bf43a34eb78a663ad63a08eb390221f52758c22304c53abe10f826d04c53ab62d985a3049d3aae2d985af05f938de71b85a09d530d7429a4ea78fae1fe43d14ea58dc23a541314ea3851a0bc2750c223051a0bda74fc13f02353a7633284a70d993a6e49b86d98d7e1b6274cc489077a1ebc40e878a9d2f037c05f47438ff21d0a74ac7430ff2208a08ec0c1017e009c03f811c9d2701440f54e9185ae01ac3b18e8f8fde1c12746c34306d514e6028853903d93a2e0218097015d0ade020820b0362077a157c2af0c760ada744c051041a07aa743c715102e1ca2742c40509350176030805d011e029a741c28f05f93a06321864f08b134b621c84410ca134a66948d2d070a3492694c387070634a273fc1b103b939ee0298e7a9cfb39e42df86c902b9347e106820b049d347668e8d1f06fa34a273dc34706d134761c283811a3939e636582270b7d39de0a2839b1ce939c60288e709ceb0144107808a8003003c0008201038939ce24b85be8e93205c3a44e7183de00c41b64e6f88a2112c3284e6d87160fc2735c053071e022a734cd370bf234aa733c32b1a0d399628486c70d161942731c32d06623662397c8170e5d39861058051036207ba72fc051041a07c23c2c8150f09067e17b819f0ed22064391419b863202dc0cd4e5d8d8a175433186ce9cb70b94173808a9cb31afc33e83230dc1395e1cc808a9cab2004408876a8ecf20743b34e538d7e0a3433e82f70df21b6a728c9e109f50fbe37b881e87d30fa404183ee9c4f389c2504e4f87aa13fa71ec6cb1c7939362ec825285e7140c32c85cb05e5392e14782b49c5f141c2914a098d7e17a41d186d90c4e1222177c2ef1c5e2822724c65b0da31b1425586d09c8b12b43684e3f87261ac2717ca0b095a239a506c14f05ed278671987bc930b0a3c1594199822a0662473c65b10371b1436846f9903e1b5640c876885df282c177865513fa1754329880a85eb12b436a42ef941a0bbc191895e85df0bbc4c28a0b0d8a0bd4495828f0cce206c2d582fd06061be4473481b9416202e36286ce85eb283426186710d7e1b7440d86ff1016282c17a869d0596257a473c15913c10bd640d86ff0f8e1b142328467139a19941fe84ad0daa106c2e085d50bb20d344fe88e70a060bce0e1851685df283426186710d7e0c7436e881f0dee1da450586c505de38bc0a482f505e6088414588e71256176433386d5094638fa717ca0d098619c435f831d0dba207c37b8769141638bc72282f29c5f1b140a789e10956199436a85a907fe127a177ca0d098619c435f831d0dba207c37b87ff14161b14717814905de053c4f084ab0cca1b542d485d5093e27f41fa85030c61391e1ea84fa9c5f283426186710d7e0c7436e881f0dee1da450586c51c9238fc723892b060e239c2ec8e2e9c7f207c37b87b1095638fc4f04e478cce1b1450686bf1c8d392650684c30ce21afc18e86dd103e1bdc3b48a0b0d8a128c3328e478daa1764473822105ee3916146895e9c871b2c17e4e41872a163a71ec22706011be650684c3094a283435f867106221b7440f86f70f620e84246814f130a1b2c24483f7139a0524317862107ea208437c875910361bfc40584851c7a239c11383030c860a3c4af892b05961a741608465021e138422e4e3f8742123271ec6bf0dba207c37b87b10742173471d862b091138ee35f85eb043e1b6c71cc5a1103e38de40c87e49c6b1b040a782f49c67207440d4e3185be0aca717c6650da926c62f489b09c5b1bec4124e2b893e193c1814e29893e389e205840d0065389625384988b1312e41cf835d0795161e2c380890b11) (ReplayFast.packedGroup 6 0xdac33c821f0bd21afc01f8041064207a41e38ea5046a08dc5b343c78cf217a435f832103d22f3469d83c70ded227e283889e954300fc02082568fab1f544088796913f19742bc852287df0fbc44f8aa100ee0faa55dc47708b12a9e3fc87cc95430fbc01f8043145b2c4c57983b314591c0e404870300d52a5e0358e9d0389299e09e808a8e3f205438f49c382823b5a3ffc8190ffe18c24deca6705762ae2382c70500d51d263d28715902e1c52385c70b0e9209d23d3c7a71012264639581a68f172c9c363878b122b245425884b3096a266248ac915135613144e44915898e132c4c9478b8d921b1c3c589db0faf266c26889bc8f171b2436386bd0ed3270c25c89a08d7b12ec25f899087df2aec2b785850a921e2c44f85af0fae185c1f7863d0c6a1ad435e86c70d921da448a8e970c7a18d435a86bd0d8e1b243b4891503e22ae451e825d1589245628188871182229c2f1867910aa225c0f484b51e5214ca3b4c3110ed2245404581430675245618880e906750fbe1f786c70d9624541898321131d245636386cb105f250418d896a8ed31b1c36588c110d20c5c42a43ef95761abc3eb856f0b0a15243c5850f113e16ec16f83ef0ed2396c01181df049d1da62d786170b76039412943ef8a1e078c1f786cb10d220bc54b884487df143c0f185030d8e1af4323863d122a0dbc55083ef021e2a9c3b489391e2624ba553c8e91e2623b2550c6c90d8e2a843b488df11da132c46c4769952e1da2550c6c90d8e24e448d84cb12192456323863d154e043c1f784af08b224521f7c2c50d8e1af43658f2d0b961da454b8939125e19e41f74a97860e070c54b47698d96240c0e18aa087df3cbc11086c70d7a0fbc16087570eba20643be8769104e0bc418389390bc61b821f7c6c90d8e1af44a8896b12ae178c37084a507420fba797c28b051a23e2796c8d511d2234c476867d051a178c37082c110421d664088758954f1b2436386470c7a2a9a795c6591d7f2044400c8010c612a9e22f89151d7d1d3e40c874e922b1b24363891513d226ec26289d48faf2aec44f863d0c6a1f5c35a82e7154d3c4e33c85e308be3c4c22e4f299d921b82789c4af06b61b847648530954f15bc31e86350d6a3c4c365832b1216397c43488a710aa0c6c5534f279e321db2789c6c711820b9c48547d7957616143eb889f0d8e23044fd8f130d920a0c045847d09b53c96189896a9d4f19fc2188ea70a613c4e36386c913d22c9c25989ba9dd7205c38549159dd6131c48a4eeb938213444cf47d78d921f5c4ec88871dd612fc4cf47d7957615bc44f87d713e63c4c23e89c7098e19e42f186cb12fa09ac35e827d11c2088418d8ea503d2255a789c89712151f5e55d856f0d9612d435e878b0a0615243eb8eeb913e2c9c36486c709b611f44854ed982863b5e073808a8faf12d443488a70bc619e442a887d062e1b8441187f90fae3b3c23b888095771e2c44f86450c7a16bc31a86130c221acc76b821901d63b640458e7500a6150455d88a69db301040218b2b154214445794abb96562ae42978b00954f07a4553478b913e191431e85af0c6a3b643c585790c26184429186b30a4a086407580430116008c10c82df04fa076a3c5c89f0b5e3bac3c582190b0a184a44fc63d0b5e18d42c18611072e1ac23c5ced91e263bac76c85af0c2e184c2b783d30d921b1c35e85bb0d96281c4ef8983113a227c500808b05be178c072892904a627bc4d788e503c612d41d184a50b9a08841838a970f1608dc55d4f2381d2022a789c89d113e242a775cad515ca3bac14f8a569dd7192431a82b312513b6632486351dae15e457282e715aa0acc52b829f12513b5e31e86350d6205143594ebf89b62c9a74ec72f0e013a6e36a87568e0b1c1408387ef0e313a3e0358e8f0f511cc640487309c4b037c0454937828a022a48ac4cb132d242e1418281011510960ff81c4883b107431c84248ee31dc43be87b892031b1c34585f30dd1232e36183170f851fa63418ed68fc71b2474e42f58d8a199417a47b18f623bac48042fd85fa1ba23d0c8110f411ec678987b1123224d42d485a70fc612bc41d47e3926a174449885d5124e242c1eb85df0b82140c2ec88cb04421b0c2d087e3103a1fc42fd854b125a15243f487f9104616942d18f2306b614fc337868b1d3520ee1ff8e248f6320ec48543ef87de1ec241dc937122a20ec25789350742176446582210baa249c28185d112621b0c2e085a50b46177c1eb8f230b420d6c3f1881d0fe217ec2a4854b125a1a3c29f4937926a0e842ec88cb0442175449385030ba224c436185c11db224dc792890b0bbe0f5c2d085fb1d7e1f8a792c83b095e24d41d085d9119608842ea89270a06174449886c30b8216942d185490a9624b4345853f06b6242c791c5df07ae168478083ca9e231f143cd483b926a0e842ec88cb0442175449385030ba224c436185c10b4e168c788854b125a20ec48a8ed9126e1a2c373483b926a174449885d5124e3c442a5892d0a92169c2d285a310763bd434789370a8214fc15b836706ca242c1ac84cb1be614446b04f11926a0e842ec88cb0442175449385030ba224c436185c10b4e168c79189151dea24dc2ee85a10fc620743f88f110bf53c8e49a83a10bb2232c11085d5124e140c2e889310d86170476c8f23126d)) (q (ReplayFast.packedGroup 6 0x257c2f385050b8217542ec858712b6234432a854d043e144c3fb83ad07560e847078e27894e253a668c967064a252c4af89650cfe141432d880b0b8217644688e3b073e251a5e6c6bf1e25283635f8ea494131b0474c419f8d86067a05cc04d0171270e2828ea6903b09b475748198d92389a40bc31f1d29148e283852284cf141413348158cfe3b3a17ec6c705f920462658a08901f1b0c5064809862e394a2c4c5e50b11201e35f8f46900b1b2466848038ba62f323fec2191385122e35f848a8ff31b0478744258076109208ec04f02391fbe1898ea08f871afc3e147e7872e0faa3efc32d1ccd144e28185128a63141429841c78076071a0e4c03b0391071601d81c4869f00f41a740a7806e029a08bc047022d042601c8108821b00e408641cb8076072a085c0390215041e01c810686c3012c1b0435f80960d7a36ec6bf0db91e3640c878c8f9320643e447dd903a1f9a3aac81d0ea900563f780148f031fbc3c047338fde1cca387c7ef0e1d1f163f787de8f0f1fbc3c346f390121bca3bec8090fb91c5e40487168ebb1df43ae47278efa1c9a3c8c7c50f211c963e287248fef1fe477d47e18ff21fda3e5c811101d1d4640887508f0720443e5477b8ef61e0a3d6c77b0f591e263bd87888f771eec3f047798f761de23a5c7bb0e951cd63dd87348eff205c3bf4773902e1dca378c8150de118c640386308fdb201431847eb900618c23f3c7fd0c6116863f685a08e131fac2d047078fce1682035c70900d51c06383806a8deb1c0403540158dea0052379c6f300293ba635f8ee885e31b0c17842f78d860bda370c6bf0dc11236360848c891f1b0424744898d82122228ac5030a29145e28185169eaf014c7ab4f53809a3d4a79cc50b1e713a7e0278e9e9e671b1c79941eb8d8e07aa715c04d1c5502f628480bc87df1b141f74ee78d8e3b9a367c6c50d9d3be63638ef89deb1b1c77a4eb980a23ae229cc20d0a713dde1058e929c8b1b147224edd8a0e3b72746c0531d193b960278ee49d8b17a47624e858d923a12741c6cb1d0539fe1058e7e83df01440f741f380a207ca1b6c05306d90dc6029837086d7014c1b5436980a60da21b7c05306dd1bae36386ea8dd31b1c37446ed8d8e1bb2373c6c70dcd1bbe36386ee83e301440f841dd8082077224ec6c90939126e364849a860b1b2c18244a18d92128224cc6c90931127e364849e90771b2441d41bd8a1a06f21a5c50b0695030602680c08a8f14242a3411f809e047a091c04f024504860278120817f013405f40bb809a02ea057c03f015d046e027811a8a4b141c29245298a0e14a22a2c5090a89150e28485428a8314242a0453f8a1214fa0edc04103b5078e02081e283bf01040ef41e1808207821acc04306b10bfe36582fe8a4f141c293452b8a0e14aa369c6c50da51b3636286cc9eb301347ac4c7f808231fa44fc5cf113d3c1e3648f069db7014476d4f019e0216827bac35d128d3dce11c823516c93dc64a5895f06de251c7b784d306ba02046ce8e0303e21b946be825b1bb902764a5895f06de251c05b835d18022bfc04e80c09edf252c4af836f128e02fc05b835d18011bc637880149edb1a147b5c65f0d653da66838cdf02e62f8a05cc0b9013b026c04e85be820b01ac08287150e013d9e66d8d0302e62f727b2cd870bf236027b1cdab1b4a1a5c6c84f618ca2040c7634f5f8b6e08b41158651080f101c20480329ebb345c6e984f91ba93b1e2db85b501463b1a7adc16f02d2024c0574e2d8d7e17a41e686e10f3738b43cd4f5981be3d4a7abc34706d53d5631b863f0d613d4e04e80ba9ea31b0436189789d2b17ac26b80b71cb23a541344f4f8cba3d362bc86b09e97172c0e1823c9e931b0435f89e89e7f3cfc029845a9e8f179c33c86e09e8b0e7c1ea83cc9e87197c24086b49c7f2fe412e8d7a8a47197471f85228d773cec35d4f418d12197c23b86b49e7f1a2422d845d06920daa79ec3fd08413cee25f84b5133d1aee4d484cb13b11ae635c86330d753ce61c6839306953cde09f813d0d69334632f83ff0ca131fe039802303bd2f166688c7f030a2f1279ac65f08fe1ac2299c5050bce1a040f485329d2304c47484eb59d6a098a69cc1c303d234e2794c5091e513cce34281ea990f351c64382bb1a711cee3fc873a9e63355c62982a11b693cb616282ae9e5315bc34380bc9e2b09ac1314ed78ade17bc309448b87ee131c24547998ff21e6275bc4c70db13a7601f8019002e05bc0b3849302b910ee21d86509d2f0a643284e558d86088c78a4bcd84fa095a3e8c3ff08451f360208bcc8ea70104725406d854a1f343fc8752803b01040368d3b003a15bc45285e70a92010c44f889d0a061964428868103d214cc3e8881d0f8e172428a406d808201b469dc841179b0b7c157406d8086227c44e81c300da20b25b3c5b30c2d2a863a1876c900320441fa88008e7b395431842678bce1a040f48eb704cd1bde40e873c803b00740208a9f003a010c44f889d15e20f1e2888b2883db07dc55a41eb8be21ba200ec65f003902f62f78540803b0fbc00e88bd0d0a17c4359861306561ba200ec87b003a12fc44a401d803a01b613e8aa0803b010c44f889d00da006c03d882d003a229434385ef03d6150200ec5cb002e01b403b80bd003601ec29681ed10a201f400e806d0a5a) (ReplayFast.packedGroup 6 0xa3c17f43ad8bda0eb27e4c66d08413e4e7be8f9308653f1e18a828d029e0bdc2cf8f0c9d7302dc2f682649af31dd438b810895cf27947e484a3013a2b9c3608fc713e92b9e48086c7063e27d44c48a0b1f7207a426e83e9136a0ff434683d515ce35e475c86509f9f0d0c2104fcd83d235ea7e4cfc913c93f2e05b85ed1e893f261938f51094602747e4897b029e0e843f7877109193f26193809d13123f1e0a787ef0ede1edc1d08f0c9f8b19847184fc38b7a094a77fc1150d063bfa7e0c3a3016e17b41e64fbf827e04827dec20f03e13eee2d185ab05f93ee6319863b1d561ba27dbc66d083d3ed620f841d1f6719a41ac4fb187fa107a7d7c66d05653eb61158e429f5701fc1f94fa987aa38327d3c13b02353e9638a86f49f4707647d0c5d70a553e7e21181430726120a7cec2271c853e6e14786509f33026c0604f47844e3a0a753c22b045a11824aac1cd049d20ee0a0808a8cf31a1c753409d813a25547a386788fc720ec2d487e29f2b1a2c2f986e69dc33b842194edd9c6612242cb86d89d4f15ac75343d982b23b4a05ac0b5073e0f641e64ea78a7e15142d18edd1d4e3a4a7c4c54908ca1a627bac3ff08353bee0da81da860705641814ea78362149204ec09d0cca2592737c34306d11b460b88432813b027436889649ccb17cc345838d073614fa6fec5f30d16151c29f82110b21258e1fe841a887305c4659425982c603b204ec09d09c21374363868b0be60964043808906ca14fc2a3839b1d2610e40168639129f046c22f4439813a1424732425992ca19944b2894709c2137404e8dfd12c617cc34586c70a1210e405b82590a8214fc73781b91d26020410780bf127f2fac60b8697181909664a380b70bda25944a784e109ba02744808dfd062217cc34586c7074612bc2848ea70a8e0d6c73783d1050e1e5436a8e5d0b22020410d8327017e2f8c49f8bdd04b2203a753c2111d2616440188029036e17541d485be9ccb3a4c0dc83fd0ca1198e1088e92887317cc345843f087214fc2a382111d2616440dc86631cc937f604e890112aa253c25789650cb637f2729c1b91d2537f61d18327127e206c2f680b7029e128c753848c92bf3b44244409d92aa3d1c04e8678909b175433186cc813b25547ca894b12ca02744af894709c60d747cc896308ce3bec4268f891bfa394c7ba4f99928e255432d868507d20f546fc838d071e1ac27cac9651d2a257c4a38955095e253c270868d094a3e5277dc38d072e3bea7c4c089010e020c735839b1bf93e1e6978d23085e3212291c57f0a453cfe344847b0cbe0ff479a839508411fb63db87ec9d2b19943684e53871217547c44e498cbe11fc35a4ce981f2259e09e811a92b71a2479f813d02363a54017836a813b25547a3809d0cf325544a383e907aa384a04ec4af013a33a44b386791ca6137c72489648cf3257c78488210f9619e416289631f223e1c4ad4f918caa153434d4f8d844e3b4a729c68905ca259432d8e5299d325544af8f91129633a44b18467128e0dbc7c6835d00fe120c6fe4f97843a163a674cf91129602744af894706de0d744a3884f109a0b9c72d8121016e32e460080db1f1e348c0b88ce89f23255426c8947129e25941ea84a507d212b47084e539f22394a7cac3a3016e3e54786848d127e052419386e90b660c027cac5e51d4d3e4e3d087b29f23175423b858b0d613e3e04c80c099a332cc2178de0813b334404e807f1f1b252c4aa895f128e0dbc1f8835d1df70f546fc4cd192aa0274042807f19a2258c2c78efa9f1719a47174f898cc638ba77dcf471f1202fc77d4f89928e257c0f880bf016e2f745f58c170a5e1a5c600843f18193346344808508fa1ae466886b49f0f39744b24f85813238aa7c1c09901753e0607483ec9eff1a143734f7d894a0e843fc4f7b87fe12627bcc4a507553dbe33185d51edd3dd64b1895f12b6161c2a68e1c9ee30a2c17b4f6f89561b322c4c3d50b113d1e26089469e27037c05f4ea18f321ed2733c43f0905027604e83f101d203ac19e43ab8742122204ec95f1cce258c4a38955013a256c2c3854d07aa385204ec09d07561a344b286630baa1b34251850712aa251c73386c707fa19447898e2f1d1a3d1c750845e9e8f10541ea8e109e27251c05b858f010202fc1ea8c089e1f2f2c0bd8bac9df7305405b89469d9f086c2c54eaf87461222753c7b50f323d12752c27b04ee022a750c0fb02350eae4b383ab09ae251a74cc0f902350eae7338967064a257c40388230d7e3a641d589649d330bd44b2474b8742123213ac7010e9609d274ac45b08b2102408d4e679e820272729c65b1015334632e858a813b02744af884f19a20dbc4a38f6f016e03746004cd19eea252a57ec22305ed28d610d858e91a3037405f43ad843e1fda04ec965075a28d44b1895f0bce02742e085d50bb2161c4ad88d10a9a087c4a5895f0a0a0dbc4a3835d102a0e7c57e87d2813b213c4b283ad0d8a334404e4e3b9b0614bc6fe4e2786860db2668c84f1ee128d64a5865b0d0a1ad43598a3509a6251a51ac5491296257c2f3850519a217042ea85d90b162344040821f06de251c05f835d016e20541cf8a350fa738dc3e94cd188ca252c2f386cd19a23dd44e14cd187ee389a1d6c96512be252c4b386bf09aa0c94403882319a20bd41d5c963154e))) (q (q (ReplayFast.packedGroup 6 0x6e429d8c170a7a115c51e8a3b0c76197c3349085056e2fac5ea904d181a416c5fd88391731113e2eb8e2e837301245ee804b180228f451d887903de00b40dc90f5089e39c408f50f5809630040248bdd10f207bc01688b7181a39845ea84570cbe19a48428beb209a305c1c7858ca09b197c41ec697107922de09f904c90f301245ee8e6117aa012c6008089010a21e4606844706da00bc08f487980922f741078beb0422305c22b84650d2e1ae441ec83d05422e6222bc04b180228ec51e88b70cda115c84a811b00922f7451d8a3d0096300433688b7089e06e4223808510f207ba45bc04917ba012c60090f5116e04f409f8e7117d6303429d8697182d43d614d800700ae22dc8758b990f4a1c5408448b7a1ea19b40248bdd0096300451e8a3b116d43ae02b805b027604fc5e58c0d21d611ca87bc04b1802015c02d8427088e11c460650f5809630041c68389010e19b421083fd0806047a876c0e907d520e61508511107122de08f802f212a14f41b6444f889e115c3284879809630042298c15147628f422b9095181a01245ee853b21da3e5460b88790d2e259c5f54879916e135c43c50f3a12a048a878c34906e139c604380851ce143be10781eea1db14ec29e86b0a1d7012c60084f909de302460a838b2086114c017811f00fe0faa874c1b103b5439e106821b0a893eb614a8fac8cc7151c331853ea15f195485750d58d0a43526aac0e901d60ce25bccb791aaa08dc6ca50e581b63e0a871c7bb0e353b363278ecc903316f4115822d103143861938ee6a1bf09f43094f5f8d1e3d7a86ec5ef0ade184286dc5090d1e186a803c5d11fe9186e1fe90068c33186c2d18618902b141440a50d98cb61b3a86bc13b023d12463278491092a38a418250d5864e1ba23eec2890d061f72869c4d90ddd434608a8cbea19f04f409050cd864e3f92766c4a1074e3b32865c40508b13ade33d8eb693231c0c4c850c98bae094a863c39f079543162aa8698a1870a7428a50c190421f2c34c503b844a08a481d50bf9e3a209c75d50bd8f961fd23e7c5690bde18423c8c5f11de9144e28983b90f221f3a85dc21703c5188e1ca83588c3b188c30e86210ca61d643d082c108660b1423286b493870d744e150b98bba17141f185faa16f088417850a18bba19c42aa90a11d7542d61d2835883330c8c0cc50a5a14a208a859c1d90bae093a3e4c7c90fe540c68188820a1630ff424150af8aaa144a856c7c9101942ae14982b2a153095c12981cd045200ca853c3ff09523eda852c7e10bf9428e76186d89fb3175c7ec4f5f8d963d7a850cec30bf50bbe17789f0a13f14cc0f487db0eba0b0a729c5771ca6151a84ec585003a022a351c6a90d46194284dc2a10389426609e86ad0d4e425e08f909581fa03ec328509381e204227f0c58b1fc21642848c29504563b4a847c109211b0b44845c7650e3542260e790878bae1492842c13d041e0ba229bc53706d5420e0668037008e03c438250818282036c3f246098c12180c2df507f80d2019403087a78f4e11b283ec39520b141ee27c8e1aa0f3163c83bc085090541d607583f2a0e701fc2414e3b9c763872838c0e507e141be1c7836ea0db18cc320841e8ef71dec38e506b8286120a834c5f91c45419e357858ea0cb0dec38150638b5216f412746678cce1b32830c2010076011c0958f04a0bf08741cd86af0b21417609980f1085e045a82dc411082e194282cc51906b140ce06c9032a0af147c1ac505581fe1942829c0f1020d4146351858d0d1e120a827c51f0b211cd6033806300d2071439a871b0e22411e084800d014d00460338063001e0044823504d888e047a825c6af05d1412638680a6a08f029c80a8106a08b03cc083504388a60da2820c3f30ad20d6281fc715020d40f639a871a848b175c2df82450a4940ee1498032a073024406c80baa06f084c0ef50358cda0acc15a821503b91f9602187e4a067024405750318f961a6a817c66d08c21082682c0c9018e3412816c0d501962efa618c039007a00ec618502b87062c32814c22304c9389e1c48e26a04f1f2c4105025835e0712811c24703b9278636f89e109fd2b9e2548ae6902f07a440b50218c763b4a80fc13b0241407606d80be8e43042438a872095cf2b9c270501b830a2f02573cfbb15ce124c80cc327202f0bfc18086430b661ba280ac70f0e3140467829010a02719c436e50118f5211c2807c0f9023d403614482c0a017087c75c5009822a0b024b8c3d512e1401e33686508c531ee43db8f1d104a18a2802c5d9101528362f58a0ca0070e6c2c850018386196428a4fff85123afa7fec59f05ed3fee19286dc8c530c7436f86dd0b3218a417b4ff9864a17ac36f4ff78bb20bd27ddc3271f733ee47dd880a9feb199c4054ff38632088c40742a583860a927f8c1d9056924261ea89089ebf0a3c7af8e829fdf07a43f44fed8eba18c27f5c0b7073e09a437e85a09c63197c1478e309fd319ac7174f3f8cbe1b2c1fe86891e8211dc22e82e70236256c14b85090ca119e632e867892b73d0423b8f3f12b53f9e1938eab8dd61bb43218eaa9fcb1a143754fe3816e099a7f0c6870a8d3f7e2f48e589fbb07641574fdb8d0a198633082df0d692b9e57384e09fb307642924fd78d1e15027eac68103d214cc78dcf1b057d3f4e0c282c29fa3) (ReplayFast.packedGroup 6 0x40fe099903e8007012c00150fd8b4a43f2847c131211d394e3218e52a0830e44820505187264142122c507048928261d08a08a17f19f485f419989aa0662841c129210541e61cd9078a13f1a0484f481d8bc2207276fc5f31dbd10f609f843ca33304f48cc5191843646428c3c387230d46160989184a3030e448c04e9b809e3a6a8b3c21922cd445e0989116a20307dc88051b581ba44124c9c5d3132546ce0978106a1030874840509b8402426a833c21d20cd2b9e2578ae6a363130c7764f918ce63e427e5c4c11f95453610b914ca0b30e6482c51af828644ca896c2152259413e10b904ea0970874825514b8422452a812c1f7204942be2e190ae950f16945434537871e14da40ac5e5102946b607d8e9e8f9f173c3e750438716410a811c213204534160658d04a05b035c8164fdf89ae3f7a3f7c6c30fdd016602280589f4719ac7d14f5787163d5a1f7c5a707dd3dde0d88f769d1b0e247464e7f808239fa85fc317217e3a8a76fc68b0cc538e62828e391dbd46ae08080a102b945ce14991729f8313347e051a98d0a3be28d3c22705fb0c9c17e4937843224da8d2c359005602ba8d1c21303b546861cc860f233f086c2c8446f8ffe1d5c15f443d887a047a235c46b00ce11ba8cec6690a51466e1c5836ea29b0e548a6519985d21a2408f51978112020c1239023005202ba2a2c68f0a894656023812d0e053fa60ed8fe903b9464e32e8524a323182c1248284a31f037c7c1518d81e604cc083518b82721c0a8c4c5d30c29461e09c869708e54616150810ca30717dc1f64dfd9bfa161a008c06700c600428c0c04301ca022c8bfc02506b145f60a180e90fc945ee07280ae9caf086c72b51798142027c2df51778cd245828bac0eb0436183c1425173852200ca8b8c03103b93c8e06f83ea82b7056c0194e9b82763c8a178c28d05863a6c178516f8d1a07aa7cdc6cb1f3545b606e80b8a2d718e432086b4a2d30e2c1b55167842a0932839c08320e51c9e2f082648333066439388271cb1459620284d90931381e1ee80b71811202611188089bf7302c70383c31bf5414e0939052a2c7114c08f51618b9e149282ac23103c10406080905496db03145b6515f807a0df4782515d871a022a8adc04b132145662fb83e8a2af1c6c8aac76505b1095e1cd9150849b09342d58256a05f009c0108019005a40ba82bc39520ad454e86d858ca2a3050c88d514f805a3a4a81fc471207e1e928a6c51f0b19412e0a2904aa29714ec0f75149871e0da28a3c37706bd451610e808aa28712a48a0c3ff093d44fe06d80baa27b15e42e78612a2770e341b451398e52069a89bc2171cd544d61ff849aa2670e5c241506580964192898c0190042022a897c017003e022a156c2ad05561942823ceeb208d422e845810c868b0e5c87641c7868a0d62008c069046e00440e387310e661c3438c80a7001a041a896c2ab03bd44ae10e858ca25304bc8224095812a025c2df51278886447a892c039034e1ca439587150e06001c08350e9841643a2891c08502411c1601c8704a24300e409983830e09206e332881aa23f04fc807511d87fa118a88dc03f01c2022a88cc0e5012e02ba88bc0f30542042288ac07f010e0faa827c395209d444e09f8443023d1c06380876505a1444607987498266041c3a4846ca21f03e474f510d86de0dc4041910b805602ea884c1f7035e0722883c21d042a14923c3c3fd08ee197c21040038f0e3c14001835e9cdf0e247374e5781d6395a882c1ef005202ea564c03d06fe3c12532c42f14c929ce53a84f914e52a1e2db8a86952b2a545498ac90546291251cc0c714712a1e12a893104a528fe51f8133150d440e14f8131021143d61cb907495df141c28489239246249c2a7892495db2bb4577837d161907b687a81ed153944061519024a1ff04dc0978a4ea1fb16dc284850d21f7347c0f750f98e32041a87bcf050d2e1d8c16c5037811e029a498c5070a1a40da496c93112592a5654a8a47053a290254ac29f05422a5287ac20303fa2a42576c38507022bb254bc1af152d426684c86f4a1d7033406a8a22a1431c0c37a870d208f1c5482350998e2a043255fcb0d09f22c72551caa3157e07e455a4aa3840e07f45514e8f871a3a3a58ccb19160613bc5844b1989f213c458c4a4d949e13e452650858b864282498c54b126141360628f049fb3141c28687d693db27b44f5855513e127b62a6854f13d92c560698274960b2c1427c84f716292c1658284f516051eee3dd87009d1f1424285843f06d92c7e58f8b1109f22a32738c39106b1264e13c821d0c2522de1c8907090f303941f5483d8b06184241cc4d713251f5e10a81de8f8b1b5c48a87d68f57021c042858a8f530e6430790748acb055c0a980328a7b17743388eba88af19ac7ec4059808e01645d642d79d1e11b20dcc2d70f5611c202cca3d1476012c0248c0117ba06e429d853d1072016435886b3088e426202cca3b147a01245ee804b180206e429e8839212a016445b8c0c80b320f4287845700922f748428beb147628f40258c01037214f441c90950a76305c296805b00b21a5c2b287c50f5243dc875811e907b115c0248bdd210a2fac0258c01037214ec60b82b717aa21e441e8c0c90f301245ee8a3b147a012c60081b90a7a20e484a88b69073012c600804917ba)) (q (ReplayFast.packedGroup 6 0xe7c4cf4e8b894a0f92400c4571f123eda215c4a922690f9672283170cee0a3436192430bee14f441087510eb21f2c95388010596195c8df924923560b0434e85490ac2157c09688e113de175c33485251c5e06fc1ab82a701e21c143a480c307ca10ac1f98b0f1ffd200618b92430a7a207c36a8e45051a2004470925313b23a2c25481ab2529494e7228317248614f440f86d51002494c47048019c8a490c18b853d10462a9c4108677051a1b0c48f92a913b219b43e584a9214e200423289ef08ae07642a486a1855e0b1435052a9851a0c5c921853d103e1b547f952a78092011c1614ffd9ffa123a952c2231012493c0a483a702d205b40d580aea487391492189f4a547140c2e490aea487490c0a78808a4430c5c91052439c8a0c5c33b92a513b223841ff827d248620843e584a925464a9c111924ea54f19a425483ff0cee16f4859891f0596195c77752a39c8a27642548677062e490c41183ff13de140c2e492a2a487490c75d52a59c8a0c5c33b828d0462276425489a90bd23aec40f86d5252a06ac74552a3844642bc950c39d249d20063e58800a4a70a34929529f9da24a761d084a51e194a6e25a88cb103e3b4436a8fc69e5b115c0ec85491e5a1a6a857c6c30bd6088c3fb48018a06195440090aea533195c8d552918c56121c36182210b8e1fda857d0af218a0d34232841aa18b19548624e8b89520ffc4708221216e0bdc48f81490cda127c0b68e8b08454a061c984229d9717a49408ecb2522208a94ac221252a0bda94bc08b05d202b40ec824ca52b05240b44ecba502132c7655293a48e3982948c62b24a14a3e08a89c09feb19542e485148bb317647fa528d8cca1b3a945c46709f54a261c38702a50f3c74413876f0f6e0fdc26386e10b2e123a942c45d0d1e3a32941c4b51ef13bbe777869ca10b0f8c8424e47897e391a940c5e909961b82268c5e909a21b8293fc5a90b62184a93ec08100fe0ba2124c241049216fa93dc329067149e61948334a4ef3a2419e52758bde150a939ce6f0a8514fe2b8868f0bde0d9429f527184d60cf2404c5eb1011402e136900aa193089c864526f816e135c5fb526d8596403240ec54f03d220728f6c68f23d949ae2f7868f0ad214fa934c28d05ed499e07d8122a4cb174c30952478bde491a3e4c5550f91498e1b38546a4c30e441f84feb863e14147f5525f82b2137292ec07f0509496e1909220a493492429e524f862e0a3424c849f095e052492786dca4b312ac3694993842a3ab44c9496d8eb20afa3d1c3d712d914d629a87a29e4f1fbc7938532902f087c40b52478b9e491a92bc1ab24ab0e641f54feb83d23faa865c4d92195494e110880ea4a31b0c11091e7873e479a927c6f905ed1cf610881f08b37167c2cd873d101d493618a828d029e1672925c6711df947ee284858716511f1e18e90b68da3135436846d38ba21b4a3b3c7670f8d45960a786c31fe616743b591fb091d434e86985b122c9492640f86d5216d491e2b48612a40f0e8c903524589ba1baa921c5e9135149062d98252a47f173c71751cba392472c24c523d82ae0e9c250523b8bd2135c36c52398ba6094a4f5c55513d548de079908ea46b05a40b7809302b946d610691b4a46745e40b35231a072059a917c9a907ae27d2916d1650b623bd2915cdd51bb61a5c6da491d923a0f5c483522989b21e42913c68d0ca148962e886cca447010415a50d38d1a434a377c6430ddd3b5628285e703d23b52910c5eb1d75487e719853c9073135441c521d87261162765cecb1d5d266e90e84d7099e266a90ec9db099a26aa471cbf30302345a46ec8e3099e237290dc68d09b21baa77ac4d91de948661b38662a42f17cc29f521590261a62909c043008214aa1dcc78f077148468198166a41f16d4328520da2e61942804c6832011482e343853ea41318ec32186b6a40f17b43fb520580a2014c2a350cb8d1a432a901c0f3021148062a786730d353a5e01780311d2d47fe2028650a3fb170c2aa85fa8f9342bc3e485faa3f7166c75f51dd8a8247742a351f98f061c1a8dcc291237147de2f9868b0a8147d65508eb88b3b1b0c3d987b91d7e3c742ce82f6a3e7175c8f8c1cf049d40a63f886f720512f266998bc90326320a8dcc225237147be020803f049947b60f28540a3d700bc0ae4ff182020572335c66b1fe13ffe33b8ffe817b1a3c05e51e981c602ba8f3c5cd0fed3b362a78266903320647668ed2a3cb284c501854d1415283e2aa8a0e88df141434081e908dd478e2f085fca3c31a1c2a051df82de038c7ad436780a60d9c0194ef3827e047a24ecef30b7a127275bce811d3e118a29acf190a69257e75b83f7098e257c40f51dd871e16428edc27d23b3174c30b51d784460a348eac1e9057e098c8e9c7430eb525561128954a3a315242fe409b81363b4a8e7c17317e5473686782b2881b47242b2849b093a10348e5c3a70065472620583a50931471e01980531dbd46e60e681bc9d6b07a475a91b8a38b08742c850a58bba170c29e85552149470e34286e89e3707a478d91c18a9a14ca8dfc6590aaa46aa8dec55523770c848d590270a7946e62a58532a16f0a2c18390b6a36f09ac1628334a3570b2c33b869a9fd717b47f55125825e44920dcc139037142762c1909c979b14145e64e398d7e38e22dcc5b92355) (ReplayFast.packedGroup 6 0x131c1fb92870d420bdc40f85990dc13ac6189828d1d6246dc15f42f1822a0bc2754c67f1d5138d633686c90b6a0e9c9064aa18d92483c25047d18cca1f4237cc6f909a10efe1118eb9154238d21ddc3bf0b2a0eea969c5090a0e1632384c5030b920e7c38452d18a8e15041a3914884c70c4c58b81e91542098a68ac21703b932a614a822b06092fb65f68d1502f232a2967ccad02f22fca95fc355084527e672289f89d53179475442fd8be20bf2958c4e11bc947fe04980329ebf1b248ff47698cda0a3c9118f5e8de724543b441098a8e4ac42a040578e2e1bcc02b81089cab12c425c899e9a3f347c0f84b1597d6329c0bc8d1287b71b0c1ed448f87ee053c24743db899a053c1d192bf0eda1ed41ed8ff2875b13041d647238bda140c2e48e551e890eb618c814f0746066c1d6876d0f6a4b3a1edc62f091d0eb60d180b70bda0e8c18c82230d86140c3a18799257e0eb475c82691f82170c0fc83db1629066e0a783a303361c8c76886d5259f123c3178afca59b056480c423f822a08fa965c5ef0cc50eb628183aca1bf174c86f52c98c224b1430952c79d260b6c93b449989c61262962c0eb07d5268626089a0847f02dc5d6423d847e033c11e52c392ea0f944a44edd8f5e3b72960c96507ca26221d6c5cb07593c0e09a81a71e060b42862ceb91291409e338924b204e43127fcc4c31ff14afe11192068b3b167424752bd864e07aa95dc67d0dc14ae62c68618a56f174c75686168e4303c409387208a6b14d421b52b58db219f44b452b38bba1b7a0cfc115033d4ac61c782170b2147767bb81d323b9182e30585bea55f07a418f8d7a899717a426586d8a06319c4818924a940b153c2a58a04a55b197c35a45238cba148a955c27d255315e430c45238be21a1429147bb8f76159a953d24b07c63942952c17f182147c611291f09e9f0e341b64f2184fa48e2291c5cf0af244f47a785230c223c843594ff1a2f23fc2951d01520a54a8604c815c930f39144c3529b9a2e05cc94bd03917e545161cc9144a52b30540bc8cc8a52312ec33d8efca4d719c436c45258cd214927a6c6690d1211dc7a6525b83760a62929c3fd08ee1172927c79907a12a5e0fb8a96a493048408d868921291b3632d86cc820b04cc07981048fa71f4c29947ed8d823df41fb87eca48719b415a5221858a26163368984a0770d342114f919f463e443358355207547ee07887048fef0e843fb50018a0e47ea268c67b09a110f62e5900081fb03f421e5081809a4202833c39b20cd44b60da912ca26b0b6c89a4f918bae3e8c0ec82550cd60d540559172877b0e8425283bc919715344658f9080db172c80081c300d9485e3cc8fcaa3fb0cf413e8f5a8183030460351e79f9646fe788876ea3571a2c90b5135842e0aba863c14902cd264e13e8992a17b0c1c4764fab810e3eaa856c5f123b53ffe109833c9ffb0a3418a817105ed3fd62ef89ba9f1315a42934f3b8b86155486290bd1d153b2e0e790629d17177c1ee85fa9cab0e7c78043cf8be6150490b81e506b609a41e78f110e8938e637e8268962f0a3472a4b078bbe0f748fe48cba15a3fd2404c34306b11a8636a8ed11ff9121e334844e87cb39141f286a1237e1b0c1468821160e140c33b86551d7e232c2e58317103e1b5411082f71046202424387f70bd23e22404c8cb04421b0c583850310461a847228809133d2c1e40f88cb04423b4441186a107ca391434986c31c72109c25d84671efa1b5c26d899f10120f5458b8b07072e41cc1f54e3991960a3418b881f0daa08843508e451c72203c4e04e39862e232c35083e51c8a19dc71c89df094a3b2c4d74e39851a0c5c40f86d51196088417b86a107ca39143618f3b1d163e242e6881f1da2208c3cc85e910120f541cf8e390c560f2c7bc835b24d6278a7c4c6a11c8a232c1468317103e1b54110880f133d3a2e79d8221103e3b4441186c307d23a2c4cf89b51ef217749484f2d87ba1802745c80907aa2c3a727c3e30b8a1802350c6770d420ffc25492a491971a8472288230f320f947e588d8910f17742fd48098bd2479a400c4bf1c9d1a867228677110e200432986550cae1a8449490a709520ffc79646a18cee39141f288871002195c91088210f96202422b81d9214e152423286a09013488441187991d15200633b88872442200433b84a907fe232c4048e452442208c7ff90a70cda3cb621183930446071c92748cb8b3e4a82404c6772442088c25483ff249e0e9c4108759062e0a3433b82cb10120b0436b82eb065203040c28bf89003221c46588210f96208c3cc83e51c8a19dc25483ff10023a2e7e5890c9197208433b82cb09520ffc3349134910f0f9472286931d16188432a86571196221444389df1236115c0ec8fa3055e0e5479648cb896a232c40f8ed11ef13cb616d82dd1d4a4a5a745c3e51c8a0c5c33b828d1f12496c41188210f321d643e58e8b0bd63cb448d82cb23560afc34e854903ca07a423389e31382151479d899f06b63f1e1ea90c69d1719dc1f2925b103e1b547688e8b1f8d3e267458e450cee3e2494d83e49fff4a8c4944e8b87ca391433b84a31ffe19a4745925b10421f2c921891b03b2200432782b4a4871f2c334867705961a7423389c107fa44d28dfcf3b119544d63e58eee9fff391433b8e8b1f13277c92d88232546)))) (q (q (q (ReplayFast.packedGroup 6 0x1adc051804b15ee2bd427c8aaa952703cc38242038b6e141c2d285090a1a07d454d8209040607f45498aa521f6077254dc1f50a12143456981fb03de2ad2530ca610146033457892e720562a6c8928a5295372bc49738a9b14c2028c066803714ca40ac584915b15952a6e530863f0c6e1adc54d8aab149d2a6e53080a30c7e18dc35b8a6515e24b9c8158b0915362aae34b89f895372a6c57b4a618146299457892e72056142458c8abf149a2984567820915362bdc71384532106298a54dc2090146033401b85070a1a012c83286f50e1a1c548d9810d230a003414d8a9b20aa029a530c0a315e227b49738abf149a2c64066803714ca40ac27c8acd0d2e0824555849314c22bd4025806b0f5a11c421384dc94c3028c57885091c4e114c8418a609557028c57892e7019a14245398ecf01e6012c3824a99843a1f9254bc42f08d927b657885070a16188c57892e701462c142d685a513d92a0e0258049155527b67aa89f90c2227b45944a65826e04d45674a3981aa28e2525cb1d14ca2bea520c091013205b2496c50915de24b452d85551255028e0518a8d203a28ea496c509125a2bba510c5ad0a0e1694284858725ba185a051caf10146288452047c98b861f22510caf11506142474692fd15f2192c283850b0c6e2a2420f84a902ca0d6404484e11496288406280cb1445292e31f85ad065e1ba2510c50d0a0e16942db825303ba142474681ef14420f0c557825d157928860228a2115ee292c5558a9922422b5c01b838302660a8c11d8a969513141c285839306b12a0e9738af094e303c415d908e948314247468a8307862a22051caf10a12028c5208e8d1505290657885070a1639c45788a47260602c45848a4b2242032c02280430a0e142c510808d06b2383403a808907262bdc09981611d8e29c407784ad208a290438c823123171c3c05351218a123b3e7468af481472bc405192e716213abe09391fa94ff141c2848a7e95b70de48c54a898a0e142c7388a8494ff183c76740a38a0e142c578835b2602028c5448359011212b452385090a1a26cc0f78a7e948f141c285862281472bc42da80b10196011402185b70c9a141c2d2850d0a1618dc9818e0d082a05840518359095a01d40448395006603bc5208a87260a094a520c64d0a0e142428681dd206a29045238a9b224207bc0f64a479d5e2b6c57082032241290650d8a47148208ec46c530586620aca981c1651c194c0657884a31c193abe151890c9c1b141c2858e0d06b12c262848e8c8f8b2ca47578b108d7b1af43e24af996120f0c57c52ff8276403a8ffc04f01f247fa97ec3c507922bd297dc9f913db141c28489eca3ff1434285803f23fd4be604780cf014d144e2e48512a5ef02340534863843a1abc43152f5809207f437a52f38c9a18dc1598930a5b308ec8124edb8b5a169496c8edb0c25296e2a6854b142528be52d817102e628ba84ec5ad0b4a185c074909ca5d74bac31b85a5101625aa6ffc63f0a0e142431b8dff0d654bc6284850d041a07ba977c10d25db012c1bd8fa494b7296c0c28a32a17b263c85e8938a5d71694284863725d607a44058a10a5d7142428681f3156d4ba60f48986a3af1a042f3831323ad2a460f48a9094ff29fc541502ba0560e1c1c28b02a05740ac58e52e78a0e142c7384a7f94fe14bc5454aff95fe2ca2972c5090a1a43ba57fcab70a5e2bfa971cb2915e2144454f4767887a1d9c85b52e187364b7296fc21d10c54b7610d92d2a5b7141c2868e2494b32964518817914d14b66284850d050207ba96bc63f0c6e1ad2554c60f06792a46548851115514b5624984e0a4d712944f452258542423a89bc64d0c6e0aca7f0c03b040226427d4c217226e0e6c7f04f3b826e2642561ca9f158608dc5154edb84223b6a757c5f91585389610981dc9c1b192c31b8393083d37fe35a839b1d9d37de35a8d538736162a607c29f0542354a4e1c289057d21ae1cb83f090c70e64969485f8b5616cc309485d872e389242dcd311c3213e4708485989ee13d4705485788ee1ac2408c4b709191fe62c487d5102916162c1858501151f8e7068c0f078637fa3dfcc09079237e232dce131c060f0c60a44a790ba196c0378075094e21ac3fc881110c2216c42b83f107ba12cc70944a790d2196c25384a50fc6216a253c8690cb61194253885b096a21643df885690b3391c42b44a78cb601bc03a84a710ae0fac25f8fa89023196c037805300ea4a1c3fc898710c2215c1f883dd1022216425c835d1bed2046346840510ed1fe603880752352120c34683fd10ed1efe1d18053009e1efc3de8ed11c663abc3fc881107ea2164435868d08c5196e42b865b1cba21a232dc07500de0fac32d46738bd249aa32dc86910be2174039807525aa21ac94389870ce6196c430858b07ba152c70a465b8cb64a1c4c384af0ba248942f886110a9217942328477094e216442d83f7138519ce232885d10be4a1c4c3807300ea218c2c686731e7621842e885f125914b5636b885f09c6138496a847710c54b562578465204e496443052878be61a2c902520f8ade482a89bc041226d48361078e9290ef013c029846290eb21dc43a80329d6f190c75b515d80a645728e9c7e923a609a20cfc28d033d284e7228a1284c7179c13151b784320a12370c17317ed166680f833a85ef) (ReplayFast.packedGroup 6 0x47dc75a88a4803b1f3400b4019982e379c1308d86802f005c722887a802f006400e801707aa223a00bc019006a01dc03e83ed002e02ec0e080b7172a0a8c5f741c1803201dc03e83ed002e02ec02081c0803b01dc03e801907da005c05d804107ae00740e0c0b717a5007662e80350546374a00cce4500322104722801d0b4600fc020880304ca070445e882d21aa0c1c43241c19c8a214403d801b1d263ca4021889f007e01044018e45105a227469c88a4803339144588019006b391442040199c8a01e403d8657006a0ba453592bd0032219201ace4504ca22f200cc01b007e010440181eb00f2006408d807b1d263914428801700ee02ec72282cb0cee20b414586c3062200fc01a804100860c1c85b8c8716e636b46218ac71ada2f94651876b038208dc75f8049011a03c46c483410de20cbc38991b31a111ce63738737865a3a72131c22304c50a9632c82a48a7b07a475442659c8a0992293cd4515de2dc21d7cd4104762daa132c0410e72210439b83af04ca01dc020807b0a4e0a146a245278fe622c439b8265115217ac020804315b22afc29e889d1046175c3f085270a9217142fe47f3875e01043f98831186d1fce03b826500f61fcc1428a43113a196445485c30e6e0ebc2f5803f0082214436d8823154e1f8428b860107662d7a418c7f3075e010414f8831065621441908d588fe71cdc1d780411a891cde13286ff11510ebe13288a9075e1bfe1358736875f2b3c0208d3b04ca22a456783af105a290c44e85c300861bfc3f88acb0a2231641518dce8dff38cc36d8850875f2b3c13288a90bd61afc03b803f008601ec118821f0b8e070c142889d1b362dc4560865d0dfe1fcc1d78e36959f00fc4588acf16e247bc4168aef8476365a567c26511522b3c44e90a515b30c844284acf80ee099403d82851152010402185d71f4614ac29388410ca615248dd8850957f195c8de88508e6f09b48f7882c8dff010402192130a5217048e8426584ca2b6401f86ff0e6e08dc5bd473795b2099437f80411aad1bfe01f80411ee5099637f82650e6e4364803807900f62afc1748830957f010414e8833853e30da418c0411a9a0a8c62542658e6e401c56c821f0bd620c436d832110461d0c13280b710651ce633682af1c96214416f886507ca22c239bcad9043e0c9444a8ff910461d0c75c887a8dff2b6410f85f715de4a3437f8abf113a2b3c45288b10ce221042f588510e6e0c8414491d48dff4a34577884115b2087c2f586bf0b96070c7a586ff0e721e0c179803f00820ebc5af4aefa00e2b6410f85eb0ea6214485f886495b34a3401f8041100620b256bc5ef241d2b3e2e7804100863e223a9c66d0ea529d61448a74959b208c3f08886959717742fe4a438082010c5214abf8086227444f88a8957b0dd455ac0471d5d2ac63438aaf8ade1ac2555c6271df92a9625f867295370f8c70a4a89876e2e1253fc041008619a42e7852a94eb140c7954a738472350a535c079008601f431986410d1a120c2104a6582ea05cc5fa4a63831a06146404a61978e06245ce4a5d8c9e108a527c6330c82108a526c64f0841292e666901b18ed290e32e8fa0947704d4623473790a2210416588b08dff140c37f87371e9528e626784d710dd20261c48808945300dc022904c944b426c81e911694472a9c86141b98d2e06e250fc013069a18dc3258422943b004c1a6864b0c6e108250dcf8302cd286650d80cd018e286478990ea9437031c81c8a3a94131424285916893db0e6453f435f867e0d7a48cc0d3034d224e077810680272bc4544801284070ddc78240a386f63c12032c10d0e2a44e2009caf1148e080c0098065163a07f49728ab080cb004c10189190026224c0fe820315e24b9c05189ed155e13e403249eda5ca080a032c06500c207d4283850d25ca290c50e81ed1fb2077414d82311411224e009806500c207d41018af125ce028c283850d157e294c4498fd903ba0a6c11889ed14522826823913893db080c00989199126141c286902325ca2a8a449d2e503d9004e449891915ee004c0518af125ce2c0c06a8b1d21fe293c01c90651435004e4498af125ce40ac0518509163227b451280131c4e114c53190831499004e10189ed1412224c5128af125ce40ac4938af701462bc49738b0301aa141c2858359010e43fc526806b21062a4c3c4870514c629cc009900f084e0f548a349ed81462bc44f692e711262c0c06a82032056141c28590ff149a0d641c489271526058c539489395e24b9c05181a1163e27b457892e72056246450f8203014612b444989271e75287e57892e7014628e481c90ea94371cac0d380a2941300e401b8a1a924f4b94541491996122bc2101caf125ce40ac05185070a1629941018a6112322c745868a29157e0354529835900720e2457d804b05ae1bd4525871523fe44a453c491995e2080c53080a314ca4b9c81585070a1624645678acd143e291427c80d500720d641c48acb00960b5c37a842f0e2a297489491ff14d524664f68af10406298431f86370d6e028c53292e72056141c28584a906b20e2454d89191606293c51280d502c61c140798a749233128c32685070c6e1a5c4fc84ef09f229345118af502c629cc56c82b301e60a7c4938919207e17242148a0895372bc4283850b0c6e0d641c492e70c7e)) (q (ReplayFast.packedGroup 6 0x99416285490582043c5e646d3896a209436e84b5104a1b7c2f4867d096a20949598947104a12d436f86d3104a12d42f487c312911b4e3698b1f895a12d44128b1f1dd2252258fc4b5104a1f0a218c68715ae15bc1ad86b108ca10c258ec095015d19ae147866a963309b48f147f78d821fda586c3271e652c260d581a90b090eee01b803d07752c1634286b495ef135408a8ee115ed2c0e071828495f30a247ea44d18642134257bc4d51cb12bd6357833c87770f8c1dd4af1a0723022577c4a906052b6e88082a30e661c644284ad983f20aec42ec29f211d005e00b885c8b0b005c2c24acf802e38d2565c01722b9148e00b8522958f005c8fe4ac1802e3e4255fc01724312aee00b92629033005c40c4a89802e472a1b3c01706cd29fe00b91de881b005c2064a6b802e471a533c0171d35290e00b9172926f005c49b4303802e0c0a2b2c0170ac928e600b8e568923005c2484a25802e3a9a203c017080d242e00b8f5a91cf005c7b048c1802e3a9245ec0171db11ff600b87fc9173005c71448b5802e242a230c01708c122c600b8e749153005c73b48a5802e39aa019c0170065022e00b808a9143005c2e990a889a307a4268489d806e226611c8274912b08e411a8b2e911f2dec11b8d5691171b1c91344d19d523b24268488983e23ef410886b88fff140c32c82890ffd221632586410c8e18e487941ef8be607ba440c017072e3c7a43fcf0f032205fc642419f862a067a02bc03900ad080e025820290f70c7c7f7486f80962b6a17bc67b05ed0efe18c83be90d3193c75b419b8632066a0adc09f02b5098e252826290cb16c4968485789923bfa428c12721252136079910286bf0dd41af48418cda3e6a41dc66d21550f3e34583ce90630c648b246d18cf61b42416c6811e351f8e33691cc80db196403647d1864a49ba2dcc6c1240d16d62da85b88f93005c1cd821b1db1080e06a82028d3b1a7468d8d35032e2f2a34ec69d1bca05fc60a469d830606045fc4667998a30440bc8d308c5305cc5d345d5829e18a478644bf87fa11dc15943c3897e0f0c47388c0878712fc46084bf117221fc44c87e300de007c03980750baa22b41ee85df07863fdc0578f6f114216442aa8a890f91175692c87e2897f199c3e884bf0bd217543f1802500ea0d6434e8f450f32208c7fc469d87aa013c65f83d5078612fc2f4817903223ba441188250f321bec7e3850108ca10bc416869d170e0edc6f6469d80de007c34e482d906222021e1c04d07851f462ea87e3004a01d443e83590fa11a767fb80ae878730140298e11078638022eac5070cce1f8c026869d0cda175443e84bf105a0a3c1ea839f064a02dc6038e2d09c619bc7af482d8cce1a742ea887d097e1f8c029886910aa0f9445a8679114e20b42028840905b21f4029804f09c6220408a835d196d1a7634e884d116a199c416802300e620ec45585790086186413e81da90770134703469d8d3a20b6426887c8d3b199c55288210f961d6425f86710d261f8c0388053009e01cc41688450cae20ec202885108be1a3c42a82e9114e0c8c165929905121a7415f852f1b7613cc6de48518cae119434e82cb10a920ee349807100a6013403a84e31102120c2338dfa905b3dbc3f146678fc621c441684e31076222c42688968bab1754333484180a6013c23b868908bd20ee26b802500ea143c1ac883108ca11dc4fc8655204e224441d8671218248ea41dc05300a215242a69275111920c62028053009e3dd4319845e905b135c029804d0cb51fce0bf817b17511f8e27087f31132222443f84b3094a1f8a3f9c4e100a6013451c87f30cb6387c252886e8fe728e42708053009a196c43847e380a601343f147d59efa3a842c4415b802e08ac0ad47cd835e28923d1c4431f7d1d4e09e811b0242115484a473984724be239bc0171cb51bfe00b91448de32ddc5c78697171114c619f8375069d0fb61fe868915750f2e365828f21b50d0629887d507950ad600b86410d6245ac10e883a8567197c20f42b1807200dc59d42658d12197c42b426387c63df425887af0f7a4a2a0e0c28905960a920dac66d056101f63368293056901ee1f187a280f3005c045893704361aca03bc01701d6395c49b86b28087173c2bc91928083005c0278a66807f19b419582af0566084c0da81dc806b005c8ef8338803b1ba400dc5a30b66095200bc0170cda0104725801d1c8a099445e8017008221944288313003600d413188a50d1617cc15787391b2500d6722801d23de20b4432885100362c5c3b68f1904ca22f413688a914fe227401a868b0d0a22948e088b0806b391413288bd003a47bc416826d11523be47228265117a09b445481eb002e010439b82ae8037391443288510626007413288bd002e19b401f8041049a0abc911882d0c86006c1368239046a22a45b0832d1d3a3be200dce450086005c33692230c9e219402082af05be108c00e803f049a20b425488850742225403c807d0842120c2e6864310a20c4c11186c304ca22f403b801b1daa22942f98663087e21ec1f584b707aa367a00ec01d1c8a099445e80170cda01dc020807b050a0abc911832b0c8607aa00ece45002e010c7d1801d04fa22a200ece450dfe391444e85f700f601f400e85911c8a178413288bd002e006c03d875310ca3a4c42882230626) (ReplayFast.packedGroup 6 0x24ec6494a27944e3482597c6c50bf209ac2fb8faf0c9e19b419e8c5d14ef06ac1f9c3f324c229da591c38721ed2c2e0868ab50e36157c8aa4adf834249c256ec17b17252b46336816f116e108a559d071116e29de1cb8420944f014c5134a6d84d617dc55a837320e2276c0b88e688d8b1b149384a2782de289c0b44a5f88a6048a513c64f0cda058c04984230686290a362c93b0d8926863368165136245447db493b9eee0aba362cdcb0d8a09ac6b2829b18ca1e2c15d8d8690ef04ec3fec83b02351e2e098908d02191b160d4883b0236332a31ec65d1c5d13a609f84828637363c3c58ae5063613a407c8b0b023518d60d5808a8b4f0b6c597431b927618d458586470c7a21dc18d893b1342059431a8b0b0c8e18f443b86c70c921b2c3628faf14be039c460808b217a084c10684c31ac2289c5688a7714a22acc11d87cc863726840b286c70b76169c36586c50662094c0d5832d0636022a31ac6470c7a18d41c4921c8c6b18d470644e992762684274863d0c8e118c22e8b0b02ca1ff452f85bb0b4e26840b282530d8e1b2c36281ab065a2b2c18dc2db063642f252fc5bb0b4e094c36386490d961b147d790bd09862c9a3fec93b13420594274863d0c8e118c22e838d10ee1b1c32485bb0b4e1b2c36287fd117a084c7d78255217a0cbc18d44e99276297c56f84e915b9297e0b08adf14be062453649a193422c8a18dcaeb06362c9a585c6470c7a04ec0a1845c934313a4593493b9616130c58586c90d8e0c8625b89a086371b2436584b506360c8449d4d8f96262a3c2788b269ae3091c8f44d69809201145de4d659ad2359410381f91ae135966b48d6503fa363a6b4c1fb041208146b44d119ae607e46c84cfb83fa082467d4d019a0207ec6884b5783623a225a9cb5303f62d5a73bc29f061139d62df84971fe11dee3bd85309cd704d47f04e5b827e2b2a72bc24723452bde90182ed0e361de4184467b8cf62bda42bc46710ad394614b886898cf07a448a4bcf98d233340bc8bb29497292c0c58175030e2e72525ca4b02e605c45d04a6394c2298c0b88177175129865e78a6314c12f3e5d78c670326334a44ac89517be2cc411d8bce9be34a8c0534b8182621c121dbc3b71be22e2c1d88b809be30ecc1da8df0876f37b45c383b71c210f1632d83c507823002726c201040a3512293c527111f3dcc4474e4b9732308c0c28c209c8f47dc4c3459f83d2134c1ae859e97af07a45eb4e358fea3a2a719c0e3236d175625b84a507421752716c14101d21bfa714c5070bae16fa706c3fd08ea10822cfc0b70bda1fa48e9875b0b3e493a00bc04d002d38061c890749bf718ec327841a9bef04cc09b8139184d36f601c90a09b77147c8b890569b5b036c88583689b3f03941c883ea8a7306c429c83950a3e39fc0e382489b2702741658a1294c705cc5314d6d810a4972643c651190e16fa623c029188d2ede0878bc502e205e45db4d43a2d610826a0c4f919dd235e1f188d6987b13e462e4b4381ba022a59fcb3f1686033c61e4b3f81a2035c59f4d3b99122f540bc8cf89a73168c2a34d099a26371427c8dc2996f147c85d4ca3869a188c0098e96990f06ec1178c47804e0a625bcc549217119e61ad867884230144108808a96df39449594b63844249a2539cb7914e608d411d8b6e94e729cc5b14c43a0f6384a3f6c6830fd9235e1eb88d68a2308ec28888e497a3020c044828492f71a24929497180f625c44bd49db99be33bc2fc8cf6912b22545e882371669266627884ef1c15250e18f8319064a250a48ac67d057d20e626084bd13311bce26188388d7b245435e86f313b523f647e8289127512361d084a50919301636987b725052f4e26192b2963f0a440ee48e59c8a2392567c0811d252abe102899092bf0e94567488782c2341a368c34d0025165e0ee82db1ffd13f61138e4c89973a4c10782110d65131e34281eb120237dc35944bb997e0ecc5a644ad842e08740da43ab89760eac1fe84ad0952131c4f4896b0962137c4428ef6898f0eac25689fa89770eac25683fd13a9122e3278fc4875712a425683fd0c720fd424583ab098e12ec25a89c0898f12a4256863907ea19041fe840f09160eac26384cb1ef21edc4128b1f09fa3b8c948894c89fb0c8c4b244cb9382279c4f2867b0b8a0f8c77e882310421f843ac88870a921adc16282df1236254408a83232019131e25484ad0c720fd41fe8f4909160eac26587b7250627044f384c7103e12b42548413113e277c1fe89c10cf60fd44a887ff1236103c32086608997103c1fe86410c7212b441284c7104a3c244e98aaf139d131e33d8ffa8757128c4fc89c713b219ec26383a107561ecc3db87a1104a257c78485dd13e610c44fa448b895212b41fa83fd0996131c25185971042207c41287a11da21bec1d584671c8e122a263c4bb098e2762245c3ab08ce13f44cf86d109150eae1d589d88b2f3b144d48ec50946267c33884bb0db2165c36e84671dba12243de87b309fa1e840bd8432899719c44e089c725061edc41284cb132d26c6940841e8bc711dc4fc40578bc617744d8400981e64892003c00b0012001c002805720912e9e0da82911d252e16078910296d700dc0678f0496c3141c32e865096bf175c8c94b3b86361b72597c3350f87084c0da46df8cfa1a2423b8f4107fa))) (q (q (ReplayFast.packedGroup 6 0x149c32d882a863708743368fb7084626c482f906706aa41043f28007078500460548061000a19b42fb801102ca29dc921904f08420e6c833906b145a436a054c00500c20874135866d0bee0fcc1cd905f20ce051418d864305260a441558e9304e61054241852b0b460fa43318abb159602a4076809902cd09ce336842302de0d54139431b87e601840028011082a0c6a008c5f7000a19b4008842287e70014030826b0bee3f248279243051e0e548e28355043a3904827833905ba09cc0b38557065109ce32183f300de09ca1f9c3950fca44bc9028ead015d0c6e0a2839b090617dc82f850f20ce0a6c86d8af314ae2a3c097810d0e321e043c58531160210fc1f4831a80c30fcc03048b780de290a030c00515363d0441d89a10902047c34985f7055e085c1cd898504d619b414d833d0c6a2a5c026858b0a3e108c0b2816114ee307c1358061167e0e2445b4c1f809a1a4c725826d04de0e245a54b75988a2dd45f38c1f19492d2e6258ca716ee307c5f54b4982563082595c6bd1be6384c1d98b8c953717dc00289a1055e085c1cd898504d6163c54bc635250e49e2536cca719c206145f54a6b99de29b46954635867a050c31a4a47a09e108a4d0c66d13421ad43218fae93430fcc2fb80051f92413c15748b18d8e17cc8bc8a6a8aaf1b1c10e8a47072a413c72091c524864a1c2f9851906aa45e452143f1825e2d221c4c13121160b62139c0a914850416037890a81fb3edc20e864f0023413c92140078b1e4a1c045400584d60a6c8ac801113b6001400385f918ba03cc08587190e1e0fc2003c29b171e3194079810b0e321c3c39c8dda800b4564008826b13b6001400381410536059407085570bf2081c62e8dd3007203cc08587190e6603f465f8127020a0e2410a8acb1bf209cc05143899ba6317433692431656356a082c5570bf2456462e80fd197e049c0238039000e374c103801104d6276c002829b1c160e1c082827384e62bdc1968dde81fb0a6c2ab85f922b23174008826b13b603cc08587190e66001c0b28005009e0e24458821501fa2682458cdd318ba490c54d8d5a8aaf001c070816522b2004413589db000a050414d8c6501e6042c38c87330aae2a5c70a80d71c42332c5a58215159638141bb83b1156a37d40fc839311612d2e6ed8c650cda490c6b18b2b8c9e08d488089b1116322c47b24a978aae0a6c8ac8c65002209ac4ed80f302161c64399800702ca00140278a971c422cac10a915107260ec46fa4b2b9bb631949218d6315370a4411a9101241a3d9254bd1591c29155e14d915918ca004413589db01e6042c38e87ad000e03840b2800502823edc20e864f248608541a485571c2a388470e8e05199613cc0998383152d155e003816507133edc1fe840321ad0d260298389011500460028007028245640b0815f069217e41038c5d170e374c06782391d3232fc55a8df106e60dec2ab808d1bf2004460480531ab6036c10a808a86932e3c70a83b51c41001e003834902cd29b60b88cbe86934564734826b000e276c00283490bf231745898b11040e034c3368a6d02ee32fc3a98e12869339a413589db165219b40b881771656332c3a98e22800f45647348b4b06922a6c2fc8c5d025e2e1c10380d3053605bc6e98415047237b400383811b792a6e14d8a9a869345647348b4b0cda0a6c0b18c95195617e462e8e111a4213ac6fc8e13071a10fc1a44cab9c2a13dc7104c959cd232542fc878b18b93256734878b18c931ae0bc8c6a9697456414d8c951c1e39a454d85f9040e3174705838716952a6e7348c6515361e2a5a5c12f021a1c6401c80d3156a3c146558b4b0472001a707c005192a363e67481668da319b481786d1212932568ac800504d619b414d8c951cd2276c70b8e0f1b1d385e06985f9040e3174705812f070e2a4c81c80589c1f39a46328b290f1605dc6218b2b0ea5363e0b88cca992b456414d81631f6e10741fe8e6f192a17e47348c5d1bf2348601c820701a604bc9774c95a2b20a6c6328e690f16325427b84f91c2d325670784f51c11306e0288c1a99270434428813319852e0e5a68c8d17052e8e0228ba2991f03240678b2c822f03c408b4c8d86f62ad21a4ce6f06d20d242114adf81a62b7a63ecccb02f2305a60fc08d1be130760c08179198d306e52180330362490a5c9c18102f2307a5a4c133024e31f2599c129026e3072597c17902fe306a56fc0c917952b4661081791731289e8dc80ab08c124ee074886b123303a4930841c8d8b03a40a0886b1f6e107432784010722490c1ac821508ae44bc8bd4005800a1b142fc91591b85028e02580a2916f03240678b328f1704bc0868e8712310fce3278fae80cb04bc03243f18bf209ac5c38dd30e72276a1a7c0c90e09001636282070bf209ac336829b0bee3ebc3278b2f0f16001400580c3067a21dc49d83f3116d002e14d8131021a1c6c3b282d90abe1a5c2aa87190f021c5401c8b0b1e0a4bd4005834f067a21dc49d8c95082a323a002c6c50536081c597878b1f5e193c2fc826b0cda17dc4d8800501860fc419e8877127622de65f82bb1b0100163628adf165e3ebc327866d08460a6c1038131021a1c6c3b282d90abe1c643878715007217e42fb8b0b1e0a4bd40258005144e2b4445b887712762d246468239014d289e7d78a2710ee) (ReplayFast.packedGroup 6 0x6e4f58a97053617dc5658b2f050a08c47d180950036490c362893b06361a742a284de8d8b0a6c48087010d1a120c1b9831b80b231f418d8551025e36f436247018d8e0ab42d686e88037190c14982ab00361ba427088691655163e0148559805a057228dce931eee131e1489242894f017c16e8a9701c60cac0308163066217dc142824700fa0ac40208475023d0ac6525887f179d017e468805e83af1af426f8e130d7a137c0eb8dc91c46332463180d102620824585405f898e0ac443b832f00c205840b281ab152e0a6c2fb82850462146c02f8c2318aa062c5ca405f80be2dd4098810d0e321c3c81b80a7011a2ed202fc05f094e03145fa8af717dd146e5a78b7d03162cda263c2b1152e06ac197806102ca1054254866d0bee146c1cd82851f461644263847709ba2caa28dc2b103522a5c0d58acb10ee0cbc030816102ca10542fb82850462392c14d851b007224ec2ac451b81a2075a158cfaf0522190c324806109522614157883b226e2a5c20a829b24ee0cdc5a881671d3e2cc415887011d3e0e6c1578a970cda17dc0ae83290056007c2c78f43118200fc28d8ff10dca235a380c29b24ee3a7c5aa82b08b1f16442c7851b11610ac64f582b11ad22cb460c8c2b184e30a4612812b05760df40fd8700965b2cb4086871917062d4c67f8c7b16b234325c1cc791a1633f45acc0f1057607ec8474b53a2be0ecc5a94b319d3e49dc14d8b3116b22d1462e83b318b12d6674f8b5593d601941f189a0966327ac1588c2f165a043438a8b3096a317dc5a1c247160522de06a88b6966334746b48af30de92cbe027813f201e11d40454b2d826204bc0938c7495e733ec68049ff88ae36822acc059169604c408687191e0a082457945518ac215642a889fe96032e1c97b8c0895e72e3c1d98df492330ecc053808d17f502565e58b5b011a025224cc04d1685115e5b880fd8766366a06cc039070a2ad497a8c8a80c300142fb806101fa115c06c8fb7165a193c0b78faf0662246457940d98bee12641cb8f8101b1126607e81d300c2115c002866d01b206a40d5849914fe193c32083fd07fe3ebc1f984df0d7a36a224cc1ab0352074c22b866d06620cbc59789851f5e20ec0b686430c9e1acc4d88483225e22f40ae90d30785036607e806108ae05bc05681d316020734597866d09322cc44d880d9167f051419e449981fa018422b816f015a074c5978169000a126419e41d383a60b6c1574b31809a29042304b2f848e2c02596c0ab1f6e1074200840318360d6403a8a26960319b492182af0c9e051453fc423136245fc04542d585760b5249dc93b1c2a0dec6fc493b870a0ddc70241d796fe2d340c38b5081fb03f42fb893b01fa075c00285f7160229fc0028b70960306ac54b828495e729fc5b84add818a03445f04abba0a604340998c9a9537061464c4a97842608641574a7f9b420ed46d346c5970e2ce45c780cb1705129e06280d11769075e07e80610bee057c07081a903ae29fc54b86c5094d2a5e1988005214e3edc83683fd152d129e07e80e10352075c53f833102be001433684a7136211d432083ff152f22141f984df0151129e07e81a901c2075c0af806114fe0cc44ed832d1fa2001404584a70662365c1768e6294ff19b47d7864f1362291e89780ae83af19b4044827305b6193c157842303ae4692082c105177e03145aa49eb93d6291c06880cb1659291e5ac80c5178527ae06680d5018e2cda07ec9eb01f928b666b8bcb030a32124f5c081121503f607e816e934330240bc8cbe91af2e4c5c8817d172d12666748556891741cc48540d9809a036404540fda06603f400284990aae05a4049848b0bee38ca45bc0c7181122a65688c2e905734148168be08f17153c4f54499a21e05a2245c66d055e3ebc3278291084607741aa88b712150c6e5978add172109ce16d8fae820b03340638b3081fb3edc327841d02de05a49218093020a03f4041890a81fb100423081d106b1018633685f700c212fc07e827302de05b418d86af073612044c28fdd055e3ebc41d82170c9e108c2c581ab225e022c0ae9287216a126218dc48b1f6d09ce33680ad04e61abc1cd84811fba0abc7d782170c9e022c21180250c4509ce7db841d0c9e100482b924281fb018433682df1f8a0abc32782910846147c68a40618bee09cc07e806120be05147d18ac1082201bc18d456b8736120a139c56b0bee0b7407e839b216203f4833905f05ba08743368423209e09cc0d5831a84e7490c53f82728ad717dc030455797c6341c0bc8ca08153337c65081891b5101863368faf055e193c523400580c20b7c002409596b630bc6f88c8480230e541a188090ad60daa002c00500c200441fe809507360514241409580220ffc1fe864100c202a41d5809507e70cb49224095802202a41d585f7000a0fcc2c3864f2486146c0308f9700ea0744230809508263e8c1cc826b05360ce437285570c8f09b446b45579a56384c62e89990f150fce1f98010812b192c323809524650fce1d58f9507fe0ff426e40a9800a17dc07e4011800a018410e866d0bee02a40a080110c860aac0d588a506360fcc82f9067082a22a469c852a87e7018400882ab04d602a42fb8005028208740d5831b02ca09343368a7709522294149811b0c863f2422f839521021f9400386bd09be)) (q (ReplayFast.packedGroup 6 0x88c28191f90a292e7e174833482d73efc5ec8b9f02d52f6634284dd1e0e201432f847f228239ec1d385f707fe2e44372848100361b1c197901903560cb43598e530b16160410b841120c602bc5e7c5f707d20eda5e2c4a511bd2f0e722808b07c6225a5dfcbf3195a06146714bb7981233bc0c28cbe80f3038c03c4bb1842a3bea21cc43919ae32140c38d1a971f2dc45c785f9170d10e621c8ce702f631ca21cc17508712eae03a807109052e565ca8c4097470e5c7d58482973f40e45164b9598ca17e462e4b9382e62fe25c8c6e9248a16c48a04b839c22369c2fc8e20945b28b45c18bbb02f231ca5c1c17302e22eb25bec0dd00f12dd663d8bc3030a333a5a0ccbf18ba24ec55a462996822edc3148bc48b17022c898858b00460a645b045778aee022a5acce691a0d2b660788ad8905730744154b55812602ba58fcfaf163e0aba5a9cf8b23263bec82d4b5194863eba5a7cc831a66062466a4a1b808e286a5a0cbb718d907be0d881ee967b05141744b37811241da598d19f23ed2cbe10d849884ab16942db8254965b40a43004b2b8486092c2df49a387c60f5c4d14b238b4a16dc1294b0b8b523f0a57bc5a324812b462308ad095e70e341b74add8cd24afa568c669257e00ca55dc669210d2a6e66e8a9b17c12a4e4ab83dd129129de42583dd1091297623f865f089e2d7c0e781d520b644c414c4411882215141ac4a3b806611841a54a0f941e28ec62682a11a9d283e51d829f053a30ca502ca05141e2802525c12f152528ee6a48c45054636ba022c04b009201145ec4a27807200f401b8b409437012c5d1499989ba3d4c8a0494f8bee0f8c48e4085873616446fe80850e0123d626c815c91af07d40f88d64916300ac1d4483b807200ec01b8b3c805700ac8f5482b982605f45d5478b8f1605c40bb8cc68f1731c40be8cf28e030e3473346d181120ba2362c43f0a8d1a768f48d711f4116be31d8a5c8ab31564117440388060ffc91a455186d615162858e968a432f446b6848287130e5c838405f808e017a06ac03d01aa0e22030c04700c1001e10d80068883011404680370e061c3413680a6885b45e4019438986fa26421a8c20105420e221a4c20505270a7c1c4410b988e0572048c52f11e9018602580491921017e0248045173d002e028820d011500162fb829b000a018400d805f0122002c1f4835107563f24216816501b604ec43b85af203e046c16d908101de0a4c8988349188236ac5b88da5158a368408590db06ae367401c855101a204cc976442d853610b21a8c00b00361b1c1a8813b0242046c34686d0885b36946208da11a0e035403e43518016024403084a906a2363c220435180c2058c290400b80be001462085f707d2001402f8da1000a017c03085f707d20d440b0800b1942337c0c38e6280170014030805f0bee006c1f4835102ca16bc2168faf055e193c7e48f77209e002a216c0d116e10d4602f801b00c212a40028da51a0e31046508da1070613e40788749084e10b426e8da881b30d4466f400b80be359400d800505362aec38a800b070604cc55a80d9193d002e02f801b00c200146c5800b1b4511064c2883b0881148691880918bee0fa40488545027601840b0816500be006c002829b035621dc08d82db005a03bc149902f22620d5c6208b71206a042c56e82310e321c3c29045af9f8a190c330454580c202440b0805f000a14ae5f18cdf030a3282290d037014e02345d840918bee0fa404843519a0e05c4650409180be006c002829b105636946838da1188201f627c806480bf006c2fb805f04320b7419884c700fa037424c8285143601340488a27048e3f241a8924280fb017c195801b00c212a4336807d084219041fe9245075501f602f833106560b7403e81671d32104a263cf77098e4b1a209c87f17f2346c0bc8cb283af2664621407d80c2104c02f832b06620b7410c801b09520a6c2fb816301c638cc1a48231048e490c03e864305223a4c29081d686a30d4452141d78236117c26f86bd03ae34d2290c94f2489146e2fb8971012a33dc6f382ed1bb5075e69d8ad119261c6439990251ecd017e00d8061095219b414d85f700be05940b080e7152e3ebc15786430c9e3f2453b81a9065e21dc1a486b508be413c92281d6849303440628c0880bf261400d8061095219b414d85f7226e2a5c7d7883b055e1924321864f05223f247008b4302ce4a844f586b5209e09245a28c2f006e017c02c8c6518be115c6254249a4ee0cdc157866d0536146c03289990b6a310c29582491fe214842cb452b8dca0ca228dc51b1ad22bcc69484a68a3737dc0988d0e894f00e484c445784122c8a02fcdf71475006e2fb83e9000a006c6d0805f0036018420a800508ad1106950816680bf40e400d80051b42006c0308415000a115c00d8061000a05940b18f68803717dc87a801b00be0cc481c8f8502cd006e02f832b0662006c6958c0902fe377a00dc05f06620cac16e82df152e018420a840f0bee006c1cd905f20ce28842b5868f0636146c34785450a8d0c6e33685a30b5e0ab4295401b952e146c02f8331094e059c19582dd05be018420a840f0952006c839831b0882449c34e44418882151621f869c88831514220869c8a8b1384231431b85be018420a840f12021a34380919d003202561f1878b13f1) (ReplayFast.packedGroup 6 0x2bee3388a0c84ff09fc4fd4add8d1e4b2a4dbc3d5136d2b462f789ff257128862d685a51442184255fd03b05e52aee2f891d8956b32e4665852f192d298e7018e230a5e3612216c58f005603e421646dd8dba207c36a897d123e42dc4704a6187360e5c30a4a43975a097464b4a35872e3c8a4ffc39b072e18624edc01307020dd457d427f87ca255a13cc27904fe022a170c2e1011523c6146828b11e1262e18c898a91372bfc44d49a3809a2df24d0cc470751266623a8479225d24ee0c68bc08d9b0f8c36648979c7e096c12f8bdc8b6b16d444b818703162eb244bcbbb032231ca2dacbf91966061467343898b6a0e2494a48399bc633140c88c10878b3ef41e2482b898620e23dfc5c71631066e266819a822f049c08b440188022b723c5c12f1665160610b8dba8487160412141ef841607ba376c1d923b90f3e2f683ce80ef0e5c03b45e5863e474a1a0c5e506811bae3478abe8d9b0f5c4d546a9930e152c4c146a39a06325c0bc8bdc8cb726646ef464793360c8626183208c5319742c086b28b17318c6e482a11ac1148670990691b511456029803308c20d0c211440f83aa2aea1e2cf7703e60a440da43b7842602521cecc5118920a7461a424383aa2d7a0aec0391d2102a68518600812b2c7c0f1407b80f6335c64281891a6901ee0ae817102ee332203cc2df0679006e7df801b00f2090c0b180a900f623440b5407980f6090c46880790036038c0548f950bee43d483c839d01262d546b88abb01290e76054816880f3090c2fb90f500f10e260c0817d175901e603d8f7f0b461b342d685b100361a1481c8fe5048602a43638079064e0cac7b686a902023dec91a40798c521c0453084f70cbe120423f889700f10a660b18a2c84870a641cb824320e6460a14cc07b0036090c0548f950bee41e481c82988487006c2fb8389003640e412180a9803601ec054832f0dd63f94319864102ca3e7a054c07b1f2a02a48d7801b207217dc0af90790a2902a600d80e1028601ec3428f7f1fca0cb42fb838902be11fc32f86b320722edc05486471786085c756410b878a1efc32d401b9f7e042c00d839d076e17dc87a807b11a23e5483c8521082a162a1dbc16f073b17dc00d90f500f623440858f95065e1bb475585a3076e105483c8f8b02c20e721dbc07b00360cbc37586410c66042c7cf401b876e006c0858b37167d0ede00d807b1f2a2bcc08585f7028646bc80e8483166e41e450d8393172a0edc0b089db03e22cf40798d65081d1a764158bc88b6b321469a81931795162e243809489431e2c5a7440f971e2e5449d840f092b033c0688da0881f2ad45c08ca687e708040fd8d3e820b268c0824243867a1abc14c41cf825e04d4625416b94c2298c0aecc7302fa33d2085c07b1fca057432f8f7f0b5a1a14363816b064e05bc20784a9021619420b5c07b1efe05747f286850cbe16b436381010b6205847bd8b4120b62f3a0aec01b02ce05b432f807b1efe3efc2d8840f094210542fb83e908fe12047ca8fe50d0a1a4c363901d07e60c9c0d5832f0d66162c0b589fe810b4b3c68b407b8d4640e403d86a302c6287c2fb807b02ba073c1cd86a301261b1c04291e9146a090c8cf89010be61a2c7148669092e16d434e82f920b502160ae807b0d46024c0429073015d02160ae81cf00f61a8c2fb8093143e1b1c5d5808520f219a42eb868b020247c456841cf80f61a8c0b181ce8497290c92141cf82ba287c5d5907300f61a8c04991270d8e17dc5d18b5502be268437186e5039e137424b81530496125259fcb3d0679125604a8e65167e120a125c0930486092a04ac49518fa02545a541cf943e19a408081ce93431a8c03d815f1341073e55d81cf15a1297663e8d368d472d4c2fb815d174601ec83581610a330e4c1db44959a6e0254695429996b231f42ab85f9169506ee06380cd167105768ac815c821703fc085415d94ba0c9c372815d0d0a01ec363801b0d520e6c26e84950926287c21181010d46104414c8519037639d25a0c2f90217006c0854a5d82ba1abc19b815d0d5e1204342924500f61b1c24a8901073617dc92f801b03560cd410d858a9343449c209415d8d0a197c35982df1e6a2dd481c807b01262d0489386c70bee2974372832706561f145ac810102c605742018497100a108c14c8411037638a44d086470aad2976342865f0d660b9416f84810d8e49143748495092616b419c80e31c66056452e8a7e96eb2d045a9c07b09ba124c0b7459f863e167a125c24b1cf92d2e4d08d2a96832d04342865f065a1aca5a0c07b0d0a491437485b30b46124c24a86c71e6a197c21186b30662497c00d815f04a6104432f85ad0b46441c5a94a9b9a26321415d8d0294b3049c0988ca6945f28bc52c49a381a6323a4ccc5f91bcd0af615e82bb1b6d1c065ba870102e631aa380cbb502e22e9228dcba517ce0aec5ed451593b62edc29585f91996061460b407b80f612a426e416b976e2efc06b8e4b03ea085c2938293169501ee03d8168800f038c003407b82d641ac1c9807b065e293c5c8439d8a362eda03dd01902d641ac1c98e65166e41cc0a187010ad617dc5d1801b0d8e1f1426e83ff228226642d4839d0b623e2c2e28b9f0f460cb40f88d65076e2c744d890630ca606fc03d8a9b181203245a0407b8bc201ec4d180950d86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a540b089091355142e2db85a504a61abc5428510878f0f1c283850d0a16193441a81b5204616dc6ff8f2125b520d61e389310a1626b454a8835106e0f1c31f86370a161acc4f683d5162126b650e8481078e18fc31b850b0d6628741cd88b51bfd226e009834d0a0e1424971889a924b0954288450b85be142a47bcaff11451f56020832b0825142e1e38a1d0a1603ac3f345118026141c5718b291456144454f450b878e24c450e86af0b4a16b430892e516522c443e2894f0a151f165718a5505462a7a285c013069a141c284892512562a4447b43c795ea287431f86370d660f1c1cb85a50b5a184c2db90710a150f1e50f8af50c7e18dc35985a50b6e0f1c285c253150a29ea1e3ca1d08ee287431f863715ea1acc009834d15da2a04284850b1e9e249c1e38e611546058c52543c78a122bd43e286370b5a169430b880b0a0e12a44fa83c7135a272c4fe87d513b92bd657a8a1c948b04bc09a8a4494f716dc2d2825100260d342838c94878f004c1e38a9e94972a3452a8a4b14f52a0e9788a8299570b7c5d14ca580ea01bc1f54c9f88a60482542c013069a169428682151fd12a0650c8a8501ae2a0251fd0ff147d326e10b8d529933085c0da4c95a5c62b0c47244e98b5a16942744c918b5a16946488612992701d403992d299234b7c30b4a9387fe3e7c5494c8f9bbe13e46f0460b8c0a182a645c12b026a321249ec31f063224f2619c5f11865320e2e7907d1ce21862640c66d0c86425a63ec2830b6616ac45a857b0c220e4491f44e9888613a263dc461083d31e63648e7297872f0c68848fd91fa05fc0ba8bba94c3039c14241df95ee0934585874703bd13a653084e897932f2467842bd9af60af46594c759bae37542798dd28da3021c3684c718f4628ba636cfb5072a1072635c479028d07fe10281ff1a8d316626e916f09c130ae59b8b3c8f0f18cc61543ed87fa4474565845c80231e1c00883ec989f07f40514b4994b22d2261ac2010412358a60cc039007a31625ecd001152a24b25b3c1bb17022d6a48ec3fd07160e4422c86331c19225e1fe843b1f9e116a2a8c8971b3235ac1308be288a316ac5b3444b88a2112c2a848cf8d1211dc61a48c787fa117a3c5c1390262313a222cb8f07d504b63c5812c887718cc31c845c87e3111421d412d87e22f640968c1888fb231c23e8e09070237a2463c38306fa0e146f745758aea478223ec37f070e37aa23dc47d08f6022a2bbc8cf119212d446345758aea15da42dcc6b1b611b36366885a8aa30e3c2a8490992122472635cc4f05423542549c3ff083d24264a7890892cb2a4c4b24c559d66165471a4c5187aa0f8c4ca4c4d851a0afa624c3e910b1311e6c0919b1af9311628285e70fed0db6018836c98871a0c53a4c358cbe1ada619c5cf0c2d30b63368902940b28148f24c2b8c82108209ec13d212d30a647c83e51269309e96189b890cb07943458864984b19743584c1f851a3f52512ce83144a210260ec6430d69304e1aa842086830d741a04ad195a2185a608c683051a3afa4d3c4c5134d2fde2d485b10c212fc63368faf17df190c3594be78e861d64758465b8cb636625f0ce4904223daa5edd20d24ed2f663c583f118592f3e01c8fa510992f0e0fd82051ad526ae4d58dc2970306ec0628bca893f08140648b808923124424f4a69842a076a2acc09f0ab128ce534818b1465075e0eb8bc2976b2ed45be818717512f266a08cd693572e1c6d08c5d1ba62e9467741d783ae26aa5e1c1d71a5d226610b80948afb081444c457b8afa15ec04541b3836638925d5cbab19e92efe306860722d92eae5d58da8976b062c5be4bab971a318c6ec8ba51b911ce611c870b0e712e9642690150e712df65fb8ce5030a32c25aacaf7227a2e7a5a9c39504212cae6ca8bf104ba35d2370cb2b02ea1b82595cce502fe2ee2352c6ab0d4a19424e4caf7231126ae69a84ed1a5523f666b8bcb0316346a41ec60716a51b760718b2b163918566f2817b1991071e72281c702d1139e1138f2088072fdc65881791a31071e0e3840302de138c81c815116aa01fc08f8388880705bc27180ad1dca0bde7c18388838f05a40e3866d0805071e0e384e7029227ec4be891f05160c7417b41c7838e138c27383e90de648bc70941c789c6139c1ff8615214e071c334841e838f3dec37991c9038e1b744fc46f38de6272426989aa838f16c42d48b7d038e39c441e46dd93f61b744be46159ef616c42d491c904fa1034765861491e323c447e46dd863a1b7217bc9d905ee271a5d1c91f11c20c1c4be46dd8ce21b721dbc247076d2d4e306827d16a5106e320841a973f09f42e9880304a6459c11281de8807100c20f408181020faa30ac61508392b361ff82b2936f2b3495946cd8d9a26da4c5c3251315115e09c8456972b03945aa4b9197a241d25c7c39107160d2a5acc27d0679139e27184e68d37195434d49f79b3e107230ac6231ce2185242dc6cd13ed216642c885a89cf139c5ac4b7d8cbe3dd2170c2e305c12dd631c86410d612d7e2c286b096b334c470c84ef1c3d126e1ff84e309352d3e6f084f51a35216642c8d2f09e634aa273c4e7169d2d4e0728b1c969f34d427a8e1a89d73df43db86d289cf139c2758d2e84ff09fc4be4b41978e06446404b3f8b5216c430b4b33a5f6400258ccf25131d) (ReplayFast.packedGroup 6 0x46aa11fc32f064e0cac2968987047e199472e85f30e7e3bd41b2858f12e20fa428843659dbe2f6c1b28b308e7f3e54376897107d21444249881a8ddb13747ca466591a2199448182cb162919962f986650dda0aba332cbd1131225d44be907507ba2d2a11fc32f064e0cac296898711a219fc11f8665145908fe9148977047e25d2332c281050609f4363858f0ab23b7c5ed91f70c1615c44528c6b1cf514b62968e5f065e23441b042c3864e0cbc027804d00a24a1c161898706c2211a161c32b065e0c441618e4510a90b0e94382c300de01cc45386650d9e401414242c384460a3434081e90bce04cc3a0873f0eb21b541618afd00a201347fe818517791ade7a18e491169178e79b88628a5325e446f8307123504ce19b833d06223c52008c6930bc61a2432f813311ce1ce4008846b92ce4822099c6930bc61b243638689084e197c4cd8b1b08d61e9438a801114a21adc099889312cd113e5b0865d0a52113c90482ad1761272e39c8122935b006c7ed49ab89a6067a4d0c0b7063e2f5a473c6890cbe0ff4322467fa4b23e5447384dc85e3088c33f81e905e1239e92c8fbb0d1a0ff447349998a9a01b2473c5f10d8e199480290070ba219142a289a111cd24ee7bb8ba6926f0cc420949319f0a0cf217bc2f700f524b62c78166924f379468d817d196524961138f8d02c648e2491c67724d918de34186368c3b1ecc342861c8fef088c7f9862d0fed247608a8ab491fb487c3f843418cfe0d0247bc32b1c851f4e28282230fa5004e0098c788c13004c304460b8026182a473c013190d22c60098c8087e3004c1f8413d802604f244dc01314491b7600986dc8d4b004c352488b80262efa41ec013107910b6009842c90c7004c84b431b80260c6a29cc0130a7121160098b1c8ea7004c3a948418026222a41bc013249120160098ff08fc7004c8b647c580262102080c01302010ab600982ac8c37004c30d473980264252370c01320b502e600980b88ca3004c402464d802634b2325c0131cf116fe00985be8c8b004c328463f8bba492c95a463984463dc231bc5051fda21ea2dbc2cb15f10d860f486a2867f0cfc1b045ad8b5616cc30841ed8c5e07b22d2cee50825165e2a5895c8a6b306c8dc451191a21c02286c8d11459142e4a4890d059626e2284c5090a16063c0c18197175d142e28486e119a6062c5e345098a12142c49d8ccc8a1705dc0c08bb28a131b8468c45078c763072274c31111f912767a18be0892305245da4411892212721e3d2670fc50b561cb891c856b0b145a44255814a2e020bac12b02e906ce12081b284a70e4c20841e18b2e07820f6c67f0a6905fe31c82b481430284458417583f60b5203bc65f1a8500261008008807b033c39c4013943e004c037807507d601dc649805300a2141c01e800518fe226a01ec07500ee2884649805300a2142447b401382ea004c01e817f066213a20bfc86302eb16dc2d2803d04a605d41e385ad0b4a184c3e241758c9a16dc2d2803d04a614342838d15248601dc2848587002605d431f864b0c6e32440b08aa104a900f60b2801382fe07b443184e910c6004c01e8a8d14aa2ca45158a19025e0e04492893125b60a6c118904725ea4b9455b44e9a5e624920bfc1ed02c605fc27480e3143a40cc8f48027050226647798a2e89d3218c283850d20461f120bfc1ed04fa18dc3258175156605fa0f6c1750b5a192c2d2863703da13a430987c5078e2acc59144e980ee141c28486450b0d09562db85a504a216b431f86e7164a2a54561857683db16b42d2861702ff01dc5998b25162213c4546417589d2142c0ba816506624bcc12a89ed0a2105d60ba84e925e644dc28589ed106e27b49798a95226e28244ed8a8300ee16b40b188e7207224b486f817f23d105d631f84e90b5a0cac374850b106a27b450489db150605d496a816682eb16b44f685070a1a408c0b187c521be3b6c81981ed02ea2a32285c4e9108a218c97991370a15242601391e891cf2b845458ad3153a294c53c8a19148a08045e7486380ee4b8450e484589d20cac574863f0b5a1ba419292ea8f8b2ca403b8013069a1934283850925c6490c3e289228a1701dc2d685a50a1520de5438510906b03ac1cb89369017051400b4645a5be2aa2274ca1d00ee18fc2d6864b0c9a19142d28637101605840b2883509d2239c51a8616906b16dc2d2816504a601dc28385090b0e29ec1e3c64d0a0e14341e381e090170cf440585a50b5a184c50e8e8f13b6249c41a8a85164602b40b1886b21fa2a045518a4a906b16942db824f0a22058c81c8c709017287403b85070a120e6c895833c82ff009c5179115023505d651f8013007a286437a81750e2a29248948a6e82eb28cc0ba817f1461142e3088bd8878f2a147d74077943e01dc32685070b4a18dc40583c71f5e31fc41b43c7878e05942858a1d10c60cc42d2807700e616dc283850d04a60774288450b8b4a18dc4058a1d0c9a142c03b88351f5e4bcc41bca95108901de1e388370c7e18dc4d5814300ee24241e389ab028620dc074863f0b4a18dc40586b3213a21aa4d5d2d712130f1c41b80e912120e5c39b4909878e050441b80e90dfe3d5241bca1f078e287431f86370a161f24359883586620f1a285c3c702ca142c2d685a50c2e14340b285b704a6141c3268faf03c2)) (q (ReplayFast.packedGroup 6 0x1740458dab046244142b6889881b30264683815f16e219fc6d380d9076a368206cc0991a0e03641a28da481b30264683815f16e2023c6508c41024e19fc6d383c901b236741bc842f0e9240fc08384f30e261c646d0871f231e41745f181911452398c1668d90879302641e48d0681b3036433fc099110d036604c8d0701b2369c04c8d07076a36842abc0e907160faa236c29f22ae2e121b6c38f229614ec1b643f3826e4a221e4c08f194203c4620408f82763a640478d9119be0cb42ab408f9882337c079808f1b420b141e48373072e0e646d28f63207e109c80f43c999be0fcc3898785011e3684074813b009e022c2368d9b0cfe448c2138447088636746d4835f07923c8c5f1467f88da366c09d804f011e3684074808b19be0b1462080f31b4a0dfc08d901f004e109c81f8f63042e08446a28d6b0f9a08c4057852688db11b409d804f011e3684074808b03ea0b146208d971f020a4c08d8f63005e15ec1ac466f88b219a4404446d8276013c0478da101d2022c8918449158a46b437043f3988221346cb408f8cde31040d087df1b22365c07e8cdf109a407c33f84431b4a1c743d684531b3a0de4213813108da13cc6d3804b009e04ec08d802f004e2d4438c870f035605945b880d1011e029c5e783b304620fcc6cd467f827603f466f811b004e36a40c6913f17c519be07e8cdf0aaf04ec08d80271b3206ac2ab42e98cda08543eb865d05d1155e0c580bb17c503f609d8e988147082405140d982be2dc204cc1a10cfe03642ab918f1b4202646d386e5076a2dc204cc1a10cfe036404c816316e1026662081a10cfe155c06c8ca1231e368404c86950cde414c38a8729034e13e46d2841501f91b9633f81a12072155a367c38306ee0df46d28d9d1b3610fc73746c581f2259c498467f8cfe0684354c96706791a761c88f228cff03e466f817317c6310407780270cfe369405d807f01be368427c83830242109c3a4467f8f4619fa34ac0c3017519fe09f8da902ee3a6466f466f825e3102332c8450b9e46921f9c665196e2d4c1f9466583f6082461a90e91b0d09261248b0104922462300c29f03f6129a2e8cc3d18bd143614b81511f1910b61cd913501150fb665e8dc1057635fa161c11b07d900fe5ee82bb1759001e01f800705860cac1978311085a1a147a0865f1e861adc0908b050036391413589b50ba2052428645d1844647d43f7442d9c8a10b401f8007062209ac2e88223051a3fcc3b687431d7226a42ffc28d1fe6175e3b787b7253917464cf82231d721d147888fcb13b1165e4fa846714251446350879e88670b0434a8432885b3a54003803f0a221364195832f062212a411183ff051a09ac216850d02922bf43b685970e8600147db8eb9136a41cc56345978eda1dac3a187591d72265c4dc890d0a9f0454491451191a20cbc288452d895248b2288c51107110f3e0918121004e01fc05d83ce8a2312a4216d22d0ba10f3e68b91cf19c63b9404243bf8e723a7a133c17319c500fe0038311079e00fc92c922904d6088c13384af12ae25242f680b71d721d147888f4484cf25342f88f7f1f2a25a44b0895708ce12f44a480b706ba23446058af317fd00fe1e7928d06560b0c00383cf04ce25a44a88957096e00fc321866f0d1a25341fb8faf1e5e23e432b8830807f001c1e7827d11a625442f883270d8e09ac01f88f9060e0efc4a4403f850609f4197866d007e173c402884502cd0f3e003832b04d60c4404e842d1c8a088c2f08685129202dc75c87450dfa3c443fd895712ca13041e685950bfe152435983cf0cba165c4b0442d885a12867228956885b027400383110b8a09ac216809d094239744a285ed016e0f7459644a1813a25244b282230bc23ae47608600885b02741358e4512d2088c2f085550bfa1fc437b90c4800f0c9c00383619c8a2502003ce45064e0d84003898912fa2f4446890751c0e25d2003c00705860cac3428f6b255a0e6c7a188c086cb3e542f986c486c30b0c003832b04cf1a1435b423f9a0636140bb818119b624c45ee420d83d2336a099c20d1275001e193823f0d16261c34686e30cde18cc195832f0622001c13e82830d9e23544c68977043e07a42f3811502661d043ac926d12060f1c17b4007864e08fc34589871cbe1b8c195832f0622001c1338e5d0b0e0d8452d851112fd0d8625089310d39099e135898d13120d842a780b104cd001e11f868d0c660cac193832f0622043c77281211ada4014003423f85860cac193832f04d60c4411f8365085a3e544c3852d1cba26344c48975016e3b32296c327085a3e5437385a306220cbc19582c3047e0d9413582f5130e25d45028fe2885b391421645118a9e152c4c0442d847e1b94188832f064e0cac1618365021e001c4c486c704d63b9474c8ef51ada25d42168511016e175c4c386a904cd001e4c485e1131a19dc135816712fa001c12382af1206393c93687550fe1001e0718989131a2f446b688d5000e002c40e8e4686cb09f41418ef906ca14b22e8cee502d114b6141827d158e14b49148493024624240b3452d91aa173410f826b12f23d441d08ed5130e14440b391e90052009c52f8ede8a233b942c784531dbd0d962f886c70ba2211492c842d02cd08fe193832f0a5a261c11f898d0cfe234450989f907c62d2c83a83990716) (ReplayFast.packedGroup 6 0x46a43638977022a1a0c4ba897d09ba3f2c35b87971ed61d641ff82c505560b02390ce4512ed1bfe7df81230242221420f841d005e021c7d946b78a9215bc3fc89868cc30b7c19e8fc50c861ada225c65f09ba0ff423b82651e822ac43a9845f0cc2112a080c10102cd1bd610e80408dcf437c1cc91da8173037c05c442d850612d2006c00d085901d600680748d6f003435b46e5801a2bba367c00d10691a560068c7c8cff0034716466f801a31ea2bac00d0ae911ee006847a8c6b003444d457b801a15ea208c00d082117560068b5e85c3003417041c7801a071a13cc00d04f1092e006824a8ba3003451d4585801a18d22b6c00d161105fe006817e82b700340ad4565801a2202298c00d114114ae00687c88a47003437f44b5801a1612255c00d12bd12560068768891300342914471801a2b02230c00d103111060068a88881b0034206443b801a45f2203c00d2235095e00682568607003418143e7801a15921efc00d14710f2600687e48787003420343bf801a2302106c00d117905f600688b88217003445a40a9801a1182019c00d0065022e006808a80a7003439b404f809e330a028c5d1185d013e64284f9197d01360c88c6e804b05f45e040238be216fa010c5dd0151007e64b8d7d085e360a006cca507be0834006801f112222b41e18ae710c222ac25585d51105007e0298021003e008c012804d021621d2006c20d009a013c1e1800d07124b54516400d841a0f0c026800d00a2013c0b081650b6a2edc196832f1786392c0478a59016e013400680cb00a221c41f3825d08822da2106c3df00a2013494383c9041a21cc21d8849001a07a40c98d84841b0efc94380510042007c0268873001a10ec0c28849022a21b447a820c88772124943887300a2013c0f48c96877f11c419383bf250e013421d888d10e602dc1ee8bf488770c9c21d83bf00a23f32238c32708760efc94380511f9a228a21dc327109e0efc0268849016e29dc5fa43bf809a0c7c1df8848884b087c622441b800e185a1efd28d10fa0f2602683bf816e003219fc5df1e590bd68368fb10cde1072166c8e31bb10b0e2b491f685570a1c1448c2d0c8909562ef839f07ae0f32008c01112f50926579906f0d61080e3d882f5126907f625a87b510462aac24441f788b610ec1fe928512c5076e09a80d3155d07260a7929d0ee22d8a0ddcd1319c205dc6e441af8106021c04482c2830f323c68d41759a362e4c673412f877e11247df41298a922f3206cc5e70fa502662578f3f0d7901d632f847f136210745ba8a9922d501c6319841a801b2fcc0068bcb00e2057c06c8beb009e0cb42da4071967200345e580d917d601445ee804f175a2e640948bd5013201d463f817500e101d60128075025e0d620bac0cf02e904be5cc804f175a0a6c428871900a22f740948bd501b22fac093800d1796014c60080590a3e305c0fe837b16d605d204cc04f175a01445ee8b39025200345e580d917d6026414d812f047205d6198808e8133013c5d6805117ba04a45ea809918fd04be0298c0117f60dd40278bad024e2ce406c88510e261c6438e87850e1e1e043d68249068a30342178471067e232c298412984762b6a04ccbfb009e2eb409380f100a63004039c50f00df1dec083400d80a22f74006806f17aa31fc0398b3903762e640388bfb013207f40fc8c17011e0ecc3d48c088133014c6008bfb06ea013c8418bac80e301445ee851f182e07f40384073801a01bc5ea8c7f00e6008c0ed805117ba091c04781f901a62e640278bad00a630040388abd17f501c60298c01009e2eb428f8c8d182d01be0288bdd009e2eb40378b3904762b6c5cc406f973201445ee804f175a01c4037807300ea04a2006c05117ba013c5d6807100de01cc03a8b99001a06ec069808f01322f54094cadb0462291a04cc01f1ae1003614d804f175a2e6442887190f021c3c38a80390252068406c8beb00a630040288bdd004a01646278c17025e2f5415581750dea415c5fd809900a22f740fc808f01b22fac0298c01004601cc0ee902304622ce4124800d23421abc606417580a630040388073147a0dd41bc8bfb181a147c82886e0825f0a6c0278bad1732214438c8733007204a40298c0100a22f74038807300b207dc0d792d90392080c7828b390a1e30241ba918117f503de428903d08490366028804f175a00fc07b812f01b22e62097c12f173103de5cc80f7025f0a7c5f940f7809e2eb40298c01085e3034213805117ba01c403a80f7025e1d8c0ba8693090504be0298c0118120ddc028804f007e20a45d68bdd03f604ac02c8f0510960f7c42440f780a2013c5d68053180210bc606842717ba01c4899869302ea1d7c38a8851173103663908116801b07d400681f917d6023c1cc80eb0fa900361bc81fb00b209545e5812f006e1bd43bf8eeb1e0a1c648c28705094e2f54006829b042e029c118858103c62fec04cc50f0a61023e04c8d07011e036429580f720722dc207bcc410132341c04780d91942337c0c38d99065a364407b8d97053e2e1438c83c903520b3484743c98132341c04780d90a56328466f81871b320cb46c881891b520aec6b58f131eee368424a8d450d9e4182166cc410132341c04780d90a56328466f81871b320cb46c88d97170a1c6438780db009a07d45e18e4d0412))) (q (q (ReplayFast.packedGroup 6 0x87c7d3909b196640f45c2406f81720a7c098831f01ce0cbc06880d300de3ddc7448d59005a06b41008fa719662e1438c871b0e661d9484d82d904620f9485e406f853e04c46bd806f03f603f47d38ce7004e213405d871b17f21d9416c83e5016e243a069c9011cbe35ec0f4892e81a30c7c198832f019704cc43b806e81871a14582852b0d6502e6197831f18ad01be0378cb2814718ec526408585fe0a5c7d3406f857635ea035c11b0242102407d884080ab0e6c108404b80aa012c005c055001632b40358bf3018a06140518b7a80d740e402a8ae516f6034406780c280ab01cc048806b18ea3d7402a8bf3001632b40c2873480d70154005808500d6155c6e8406b80aa01cc6ea800b195a314c0788127008e0de4382806b01d202e46e780731baa002c656842f06f2314c0788127207e01bc2ae92551bb502e61c881f504ce05040454055812201cc0058cad203a345c02a8f5c812302440398dd5001632b462980f1024e2b943a4810707060dfc1c383790c5a1c4c6e98dcf1bb6374482c871f0a6e045c0db8d77057636d405c867f010902460398dd5001632b462980f1024e011c213842f1ba2041c38c80cb15920242065c00b195a314c0788127020e1c743d680731baa10bc6e8842700d211cc0658d1701a636d491581fb06da35da069c1f501a6376c103874081a705040058cad0cfe0e3c6e98dad080e2fcc5bd8185076a1cda065c1a1001632b404281711f1e338a039c0cb1ba6038403980e10016034a070c00b195a338c07081711a2d0386671800b195a061480e8bf281a73e3c04240cb872e034c671800b019632b2069c345231e01aa065c1850e71028e0af8ce280ab463c02a40919cde373a035c00b010901560b88ce2809710ec68b400b8016345c02a8dd911c605dc3628ce28017002c0258dd300aa032c0358ce300e7057c0b08b7b076a375a035cdd518a6109c6e983831bb213b4888404b80aa03a406582d507d5002e09d8ae50196111c2248dd100d60e5c0748a6703ea3e9c07780fb0dc2314c6e78c1900e636d4098800b065e041c047837500961c6478280a301924a5a005cdcd00160cd2039c0fd19c601546ec832d01c1002e6e882190a562a5c005820d21ce36d46ed8d771e620ae4048406b80aa376406584471ba2374c1e0837701fa012c224842715ca3a7c07d8c530072034c197808f01ae1b846e7835f0f120cb46da8073026201aa069c0d31bb103860c78dcc81a737340c78ce2819704ec08f92ff19c601546ec8027227e06345f940558f460152039cdb503f608141008d771b2e18ac6ab405595ca01cc02a8b7b018a03440678bf30187374c3128d9680ab01cc06180551ba1030e069813b2072458c5f9802f0196076a02ac0c31b9e034c16b8db50a7201cc0b28ce318a603cc6ea8dd700aa365c09c813b00de0ec42878dd3076e0f7c6ab922b06a1030e06982d71b6a14e4039816519c6314c0798dd500aa365c8c6871d0f5a030c09d8ae501c2374c63a80cb230e2fcc6ed8395165d038641e926080ab314c02a8063093e2fcc520913e80e737541d98b7b0a72338c62980f305ae36d409c80e11ba2012c1bc8705040a08041338d971aae373c03983b681c314e467180f301a6038416b8db5027204ec81c82cd00b21c140fa8209114a376a1d9c2d71b6a375409c80d302760f3c6e88453059a458c01780ef18a6410c6e983b31b9e1cfc1338704879f0b5c6da8dd502720de401b804b079e3c1438c853919c6411462943cf85ae36d4069813b040a08241338d971bb60f3c1ef8dd285af034c1968dcd05ae2fcc29c818b19c51d061988d968a7303f406943cf8766373a16bc0d3227e009c4b340d381a60f3a133cdb5040214e2069cd170876109c22184531baa374409b804b06f2314c01c874104ce2dec069907f05ad14e629c8d5681a737541bc804b1a2e04dc7ae87451a2e37547ae8db518a604dc04780d3040a2dac8c78719208a338a3a2cdb518a600e46ea87a91bb648ac104901084cf110c6ea84531ba2345c21d874509ea40e46eb8bf302c6099a3a2cdd506f2345c09b84270f4d1d063a08ce919c51d0694d8d8e88770334063929716f50b361c1862d03b7410c6e940d397e6345c6da808f02e602141668ce301a609746bb40d381f2444c6ea8d17011e02340528037040a034c74c8a5f1ba221bc0ed870d1eba029c11885271f564a4c73f40a39b6a1ccc5bd803701d2023c067820501463c146ed837506f2373c6ea814308762d4c10b8d771aae149c79890248a7336d457281fb040a08246bb8d970a72376a39fc04b1cde374239ccf2317e51cde6eb873582c2338a316c37906fe37441a18dce8c57084c8a742e1828a0b84241453b8892186a0edc04b06f2076a106c21304190bd61fe82f4836f0d0c29b9059229614ec0db8f570b7d189644583e88c3f2df42cfc59f031a06245d0459f9766064c63444638cbe1d4c7a0445d863e0c944ac436b87fa1174231847506d506be86580f9035e0daa2cec56f04c90f6e2ee8ff483db167c08a84d306ba07b2150c9631d1a231a007c04704020a846de88510e6a1c64007918a87470c641d184cd029e0f6c315861f0c4a18b42ce4015802a43e2247c4c9091d1ade116815506010aae35b82ab12811ade4c491a90d0a1b1c26c844a8557262434281eb0622) (ReplayFast.packedGroup 6 0x42404c8377056e015c0cc8143080e05840d58ed30aea190c64d8f6a83334324126819903b60acc896833305f2059a159c6cb075619120edc6ad0679015e02b816e83331a9c19e4057844e093486484070132050c1bb82b724722bdc02b81ab1f51015e57b824d21920ddc15b8099028604240d881ab0aea089c91c886b0a1a046c0d0836503b63b4c0a486470a4202741f686cd00ae066423b8c51138906c60ac84608133089c864824d056644b41ef822721920934159912d1da60f04084836524722bdc674912d12f602640e382b7036243bc1d583ce81330564365865f12f602640e383ab08421a9440491e10a42298c17742b3867a042411385071da645ac0b082b2880f44b41efc32d1c850f3e34387c48783089c91c83e886ef38c408442bd840a07ec6b34109857a04220e6c91b12a20b2c4f34109844e0424321824d21920adc76981cd06ca0cf407e90e50096023c1e081590c8e318c1bb8cc8878335cc12e8bea8767318c6648dc906ef2b646c242bd839a2612084c227247243241268af7039a261415b81090b0e0af428683771f4e012c665808f1b96361c56c8c6486ef09348648af7044e48e40e68985056e042427e8a04857b0cf40e6c365044e4324126912d1c863b4c674832d039a05bc1d587c524fa0bda0e6c24d21922bdc113923906ca459c8968e431da60ddc1968ce90d220734404845b082a05ba0e6c365049a432457b8b0b044e48e48b3912d1da60ddc34886410c661b2c28681550f0e2cf41f881cd05790dde7bb810906ee1a3c3c381452006150c8398aca86ef413c404854286cb2bdc193836486db03f40b743658dde3e721afcf850ccd0d5e93589fa86971b4400540238d8e008a085c47908ea042a19ac335133a12c44ca4335897212cc4df43319af20c22009c15302b2496c009432f8d221f1218ccaa51d862c1a178ccc9223e386a16bc38b0b06186216ac68518490b4e2a391490a810af61a5803285730ae40648b6c85732f7c0678b3484cf130c72c4141828215b413342ab851a088c2f381e90a663c9c84f87db030a38e2133c1411e660cb40298619068a1ae2129c65f0bc6092465c414185720af472289b305560ae41298267245239141698141132d0b4e15c82d19c8a2522129c2ab00a6391403c833d04a6243418388d885730aac58680531c8a0ae428185c900960cf412982cd19550af613392290be2014c2b7920b1e5218641c5836907d600c456742b98556122472282b905790b361cf86c304463f2c2f68f00857b25744f791e7162d0ae6155848900a6391403c833d04a62394183892885572c3472285f70555094e17385f100a6094a133c6851df22c341f7844a84a72aec93280cb01ca148a108c14f1e4d014e02980071e650836194800a80ef03c442e405385060a040298077085a030c35c41db8c762fba0e4c159039102e6188800a80ef021c05c800905060a0402980c300ee1ae40a3857906b200bc09141c989c611820dbc6c31821067618a81c880eb020c03a4177865624da0a0c31f05e1032e16f80ca80bb19a402e413b8d1a0d92093c5f121bd045e32488b08017002c19a40fb819e15f2069c41704a5032e13e8b54807f00fc5f540c388fe120404540538506014c2c180c30b5a2fdc173832b01963eb472183010c76190c32780ff0baa3ce40aa803281970a0c029847f01720024061827d1c8a071c25484db03ae32ac02540c38506014c2c182e7050215941c887871e6902e61418f4100a6160c132406f82b21382005c33700130cc400580b9001201bc4ab8951094a034a004c3310012002c33680c3065e486c0658a9281a7032c198800b10ee0cbc468883881970cc40058877065e0584073400b81960024005806f06620cbc07d8fad202e3ee496691a302be05844ab8951094a034a07dc0cb001601bc077ce4511a6250418388f88197002c0378331065e3fdc07780cb11f203846db829f18ad032e0d483bf00120cbc7d69017259a032c0a881551f3a469c01986430c9e16c479c924506c6117a077c06f04fa03ea070c31912810026722800881a703445c58d5f0476230a004c009065e034c7ce8e3d0c76193c0d4816113620efa069c32f00123eb4005806f066225ac0d480d3234623e41928db7053a3562004c00900de0cc419780ef01c103ee002809c81df0a6c0058133128636dc6598d7b025607ec168875f0e2a2e1462b40e791a216d2070c06f00160024198832f04d625ac1928db71966315c15a829f01e22e1447988ef211e1c6c261822303f61d9457d82d281a719b4198832f1f5a3d1c741828f0b4e06d453086951c4901761ab857b247d0026004833110ed002602e80fd00163914065806f06620cbc85e832519ce36dc62b800901e60a7c84790e903f635ea02ec0fd00163914065806f06620cbc02e84a302da091c417800880bb08c402e8b19064a01766db8de319ce059462b8b7f109a0a7c91b87190e1e0172068cc61053e371a065c32f0109002662b8db71ab2002467340b9952e39742ec8b1e80df0cc4197831f00de3eb40428e890579021607e808480df391418f8331065e36dc025831f01720cc4197806f01960a7c47f829f01a224144808e5f1f9a261a068c29f034219f48d884c3104a1c940688d7b0576067405b88fa81a309ac0f28f771d1228346ac802d035a)) (q (ReplayFast.packedGroup 6 0x14c89e45258bde173c334923f0a4a3ddc05e927283db07a42f381ec8d5341ac00489fe8d4b32a418082ff0b6608b414b86ea85c70b8c241418599ea33240c28c14866b0cd44eb89a713891a56271842a85b7120c16d84468d1f31cc0c98bba80d301a414f829308d20192012c193004919fe144896c883717c420d439b87360514045466b88720a3404e46678d921d4a29ac029005a14d20e6ce450399076e72281da87b739141ed40e19c8a03822cbce450b2d14a672285288c9f3914613464d9c8a4b02285ce450a1518fe722863e8c93391472a462d9c8a30a213fce4504fd18ae7228bc48c3f391491746159c8a2e8a1abce4506ad178e72290bc8bb3391494745d59c8a3d422e8ce450d7516b67228f488b4f3914797459f9c8a22ba2cdce451165161e722883e8b07391442145819c8a27ba2bece45117d15e67228a068aeb391445d456d9c8a214a2b2ce4512c1157672289508aaf39144a645479c8a25d22a1ce45132d1506722890c8a7b3914475453b9c8a26e229cce4513a514de722898c8a6739144fa45319c8a2762295ce451205148e72288668a1339144f344fd9c8a25e2279ce45138113c672289e289df391449944ed9c8a247a274ce4513e5136e72289fa899739144b544c79c8a25f225cce45138d12d67228968895b391450b449f9c8a26a2248ce451365122672289ce890739144ea44759c8a263a239ce451421114e72289d08897391450144499c8a26d2223ce45137511067228a148877391447644399c8a2622216ce45133d109672289e8882f39144f244119c8a282a205ce4511f110267228938880f391448b43f19c8a246a1f6ce4511990f7e722892e87b3391446f43cf9c8a236a1e5ce4511b10f0e72288e08783391446a43b99c8a23a21d5ce4513bd0e9e72289ae873b39144c143059c8a28020bec17d1952104418283a5074e0e3e14b803286ef1b24205854486db48c428440c5811a031438580a6813302641ce43659c8a234a171ce45022a25aa16dce4512d614f450842d78b9a10944c342b790561bca156c13f10c503a60a085f123b6049c37382b716b20b6c10c80ad10060764074868b0b1903a633686c71df203a426e81010a62102c15642b7835244d417140e98ba619b42f886c72452495443c880501d2059a145c00b00a60b941738ad70ade0ce430c82d7056d05760ae8766847b104c7c7843882bb070c2e5865904420c1c145876d0ed62a9c39d875105e63d2c11e82a505520e04102815c842f171410b43518f062afa197c4690e09094636082508637387c70983b11be50bf62ee88fd0bf50bee1b6816c85f30be430a8d3485f306540c18c8485df3f241d5841c85c70e6415bc0e9011508ae11584f909e2302a128c28d062a0fdc2cd848f07ee49320f7c5b303de46d4128404d8922187c0268bb885671d7c16c4273848e084c41e8b0284b30514357856a8457301c2778c0283bb3e9c35441d1862a153a0adcd4d1aba1a5c6b141479c8a2572076c017045603b40d98451056e0b740a340ed851e005c0d98619095a08ac33080ed051e005c2288ed30c322cfc33585d323b24adc57b89550bde4534049858d205e0e3c2e840ed802e08ac12c828f03661864256866d01da056c1e581c7248616040e8415b802e08ac33081b30c3219b42c6839502b607720e8c3ab084103b6115828f002e06cc2288ed30c32173c2bd86171f1e03b40498faf2486074428f80a90f0e0c6a12cc017036611441938e82845706cc4ff8661051e005c2288ed30c3219b43658faf248612b40a28ce9011641cc32683f1223a436c8a68f8f04b2293a0eec963038d06ce147866d1f5e490c47b82dd0d2a06ca0adc3ab1f91005e00b81dd02b6072210cc2dd05b6022a00bc28f002e3d1c7418fad0016169c6aa85ab05ba148c04583911fd2490a00bcf1303ba056c27283c7002e05ac10ac32d1309005e0ee815b042a005c1478985065a071c0b19243098e139c1d58fc9065e39bc2c0927482b707741478327257a0bf48708fd10016169c6aa86410b7a0b740458b8f02b613720eec1dd0d1a4af20eec1dd051e3b4c10c80e901be0acc74c822b09c20e22115c28f03ba0f6210cc28f04e60acc14781dd1da63a6400b808b071601bc22d41dd85660a3c336822704560b8c10c869503ba490a171c28f0b6616ac15982e305de0be4074832d0116326442f42f9844e0b8c17d822d22f6059a177c3990c250b8e1598fd11d3208ac11683c3002e05640a8803309c2116c1a18fc8856f0a3c7698ce913090ace16e8984842b08541718984842b0b7c10a8017096a1ae210ac0e90cc1005e1478fc5072e0a3c7d781452486085404580e9002e19b436584830c9a14ec1c4421984321f0a0bac4e902e9095e1aa80ab0065085e1d084a507c60ee40fe41df89e62e220edc0b71375063e2cf8195032e063c5cd41999f5a077a084d1c30da102666078d4b054636ca02bc09900ae089c0af81651de23b4a04cc0570132089c286815f015605948488ed30c9e18ec4d8851510d241aa04cc057044e02640af8ed28133015c04c832d02be38f204cc64f052e0a5408484410c76015c32190cd0d2640e435984cb04ae085c3238b2b0332023c12e8098833334f461c83511add026604c8b968213059402b409986922fa202bc227049a432457b923906ca) (ReplayFast.packedGroup 6 0xd744a381e90cbe007c956417b8d0a24040a1825c827b35f40f4809c81bf1cf47de8f6a81b7050c342800b0d5a1b1c156800d047900760a1801d12023ccc00d8410810713fc5e5401d8566050c34289010d8e0074041808f1112154480e833b0d56036c09e825b03b1036e355801f827a222400f40838d0a07bc0a186c70f5200240c3800b0d5604f47c3817b009d007635c86850d6224040f781430dd23ccc17382e51112007404785510106022c06d80df030e096c6c18d8109f2340a041c083017d0076336863b0b66240400488f70096261c167808317a2312415a8261017600a400e42cf80120efc83a80ef0626061a15ac04b00122f44130801d005a047c0bb426187d209840c342b383de050c34286e90b663ccc480919b221a0dc41b7906f049200c404386b90c7643bc2a88bd1001223dc0c38859009600744c3826185da175a0f7c1430d0a240412e890103de0acc1308ddc8567050c4808f3303de27c400d89a5016e09846f08bf9085e04746594261863e254a12fcd7d04b6098404788d1180107be0a186850dd2176c7f284af1e662404299849f00360d741598ddd056a152440a87d91d663c443fa87bf078607bc2fe8595016e0f420f7c5a304b6097c6be8c01207207ba15ace0505aa152c2c042b382863ccc299801b0d0a1ba42d18901221a0dc41b7906f00620d4c35c90ef0b02152c00c425da0de3cd41b7420f87ba0d0462a881483b333446ee4143828608f480e85b502c212fa0a1c6c708c63f9207dd0cf0b31026e04d80ba81ef3e3c1b640ed87e2129427640cf8c220e4496440739a2634bc22b8d3680c3002417c405583b216344e4400d801a00f6023800a801b00f423f806100aa00f434281ab001a03b4023814301163db431484dd0cbe19441bb84a90c4616ba02ac055007a018480f868503560024023901d093a2cac1d9820e80ab00f4030814100360154257842b0669018601e869300aa0024047807300c2138c1a4842b0d7a318a030c055008e097201ec0550012011c1598165095200f426f86bd175500f6835839305660594513803d0d52002402a8143226615ac0678a13071a0dcc59b804701ee407c04e8061059e023c03980fb05790ace01e800900aa050c899856b019e41ac1c683930d522cdc02385af1f5e0acc73280f7203e02746c98913123a24aa159d06b0726050c899805509c610ac35e831a807b2cdc8358055008e00f407b825d89c610ac35e8dc881ef39940f840cf8036035c25480ce807b050c2b59133001203dc01e801b170612a406b403d81ee002402381430ad6359402a8dc702ca01cc0478b77007a338207bd06b0726050c89980471b860ec46dc40cf8036126c06b40558286057c0b080f70d26015497f815f035600240238bc3011e01cc15e80cf047209746108ca714b20a7c82382b284bb023c0398bc3056a35cc12e8f8317d50ad615a846d187609747c18b98857b2da45a28b4d15b22dda149c721079e0c1c203420b930e0f7c18383b880ab06ac0a1805501da011c1948495006244ec8d581f11eda2cda076c1ab0012011c0a18327203e082c23d8055092a42440af82bd01da011c23d81ab0286015424a909102c2057c07bd06b22661462076c495035a119434980c303ea03b46c68c3f05263652076cf7714e603b41788c6301ee358224ace9303e62cdc3438f6a88f70c9c105901f0012011c15e820f076601ca15ec32709c5083e6c68c3f193a36546b382bd053e29c2105c4af03621af2006c047028600345f840ed8096023c2c5820b0765011e1a2804681af137c35e8520808f035c107906b072601cc23d80ed001218641968c2b0cda0014023898b1fa218d40b08a4e841f0b94107447b865a24040048494841f06ac06140d7841e19b400480ed065a01cc06b847b120212567de862a88f7250c02340d7892a3f447de86cc808f0024047861915d6377c6f3865b025e035c1c28207013a32cc0238009011e044423d889d16fd11ee0af90390b69083e004832d035611ec107862ba03a154223dc47b1679114623984cb23ae11d210ac62b078503b610e81ab0735005e00b80ed0012114410a8e828df312a456646f79446208a161c56905863ddc8bb463da15e208c59d426f844209ba17cc2f9124d15fe2f48fc686a715fc1a9863c8baf058c5e444ff981a13e4604433f83f63c0a18bc5e307ca03ba138c27f13f1092e30a804a83b33e8c0ec90b306aa08a4125426f862e1be4751421791a240e412641a38bae203a0ccc19909460c0c4fc84a50a11066637b826b067e12d42f0826f04e20c7c4fc85c50b36167c17583e303321424785815908c20c9c25784ad009626dc2928b6f061a0fcc3ba419987c6171417584b703460c9c71e81490e0a1ed43d7878f0f7a0ef427f80a50342066419941a3896e0f8c2cd84ad009614945b78217061a068c56487768e0b0e8440846f7867e14f22e3c3070a6d0cfe29d826d13f2171c19f87f10dee402c18f84b48dc31b8495e452589862782174c5690a49007631982e9003906667a3916703311bbe69892a51bc507b60f684528b4b3e34769816d045a02ba0f6c09d089207b420841758b4a05d2375c175203e16d2370c68d0c860c9c17f815909ba3f9a366c33921ca1542362c73d1cbe49fa207c1a9035601742bd840f01151aee0568f208d67)))) (q (q (q (ReplayFast.packedGroup 6 0x261414f91a3005200b474f8c0c80772d9c13988b6806f00b48d140298072016422b8c170a3e2fec1bf84a6803f036c0048bcb026a016400e80010426012c118827b048e2d9c59c8f7717ba07ec00f8c011cb630345cc829f00d236f200fc0db00023ddc5ee81fb048e2ce40048b6704fa08c45e5813500962e6414f90470ebe01646de82d906f60dd43498c17209e2fea00ec01f003a05e4004800101b6012c19588d11eee1a8c01f81fb00b50076004801d003e0004123823101b6012c5ad88d116ce2f2c04680a70e1a1c5c5c28c2e803f002406d8c85000200741238b4d019a08c44688bad011a029c38887790096001c19482eb1cee308200ec8d101b600a401d8c9703f601240048c85003a2d3406680371916007c4c8806322ea2e449628ccb0bee0e5c1c58cc3156a1a5c3dd4063990a2d2c02784bb09ee32d420a8cc4803f001c1948009005200745a680010656019400f8063197e330c8ba838719950196004838901d60a0c5a583b507c22b9c6624063803e1f9c65f403b9eee0002014c0011eee036c01481fb00121a8c06d802903f608246c38ab90002084c06e8285232218143f140298012036c0008213009600a46b68bd1093200ec02dc077115100ee15d8f770d4500a600480db00020a0c01482bb1eee02fc35140298012036c025807711520a0c05f401f870a0df452e8cb50a3e226200ec01d0002036c195801f207200a401d8f77007e016c4de827280b7031c0bc80590012322c64b8cbf03f6016c27b82991989016e65f87cf0a1e17dc0d380d50e5632d43be851f19960e142b18e8d156900ee81c8001003e007406d804b005200ec0b1809322f6002445b87cf1cc20d7c4548b4b0d4613dc14f833e8077002451640299c4a00a46b8401d801200041958c85003a000400f80db00960cac0048c2f076e03c442e820903f634dc68185691cc100765ab8a9a8003036c02580070656002407d806519f20a74100807d00c6019c0008b5b185e00740418c8501e2423c54d8e89005247a200ec00900ca0cac00380db01f601f4031806700022d6c071805b009633e414e803b151e34bc039838306f234ac6919119003a1824736408381b60024032832b000e03ec03e806300ce00045ad80e306e62a3c09f808b021a086c69583851a6d000667c820100960a7411d80010ebe0b640a182eb055e0c5a03ec32b055e036c0048065065601f40a182eb01bd01f606d800900ca33e4100804b053a00ec003823b16b6160c81c8bcb06520bac185877501661c0c0988c2e80cb03ec06d804b026a01f401d829d040204cc04180651f0a037c17583ed00b2025c38187750615025e03e81330106019406f82eb01b6012c14e8159040204d4003831104d608cc185840b08120fc43ba87730db619f426787610e621ca44108a0d05b2069c3e5910908d219542ad869881070cac0da828f01bd0196004816700ca03ec8f440658012059c03280e30105019600480070652059c013815b145a1b2c09980db009601f414e80fb0012043474f8c2317920192041c0db00fa002409980070652059c04b822d1da618ec013815b00b21b2c07d8a2d021a046c74f80871ada182c8b091a508fa39ac0b9808282b70024918413391a200245b380fb116e031c51e810d907a2f4483840018e5e3bac14e823b0002029a03ec8d117aa05d4004810d00fa34fc02480db026a012c61b8133221e3574034860082672f540b98cd880fb03ec744802d01be42447c28bd500fa35b408d817480fb3a2406f90911f0a2f54004810d005a0cac09980db0096014c03e8833040501f60bc8c891d3e30dc6ae815b053e183c03e8d5a827b171c101410d818e04f481c8bd481f7036c025832b001208c413b827d01be0bac10b8059028605c409a80c701f630dc14f8e770eea1c5c086417582f2322207dc04b00760a7410083090eea1d84398870305b203ec0e5902506e61a4c2ad81ad0a1e164493b8d8682e3012c5ea829d06121dd439880fb204a06b493b8bdc8287012c67c829d06121dd439880fb204a06b493b8d02827b33e40668b6481f70a7410081c481bf001c19440db8656037c5bb80091a2603ec06d903917d605cc6709127065637140048d1301be2ddc0258f8501262fac0b180c71b8e13d46258065054635c46a640df86562b540048d13000e037c07d80db0f4634246e284f51b8e18945f5817325aa338206dcd131b9206ec0c080da81bf0cac00480df01f7329c6898b1502e23e1467040df8656012c0048d13019a073c0d387291dd6037c11d8d4d042608c43968037000e025419489851eee468c77d8d73005200b47158beb01f606046e440fb82462b5452f844d08aa36fc3228c4f0a3a372a06fd037014e338404680db9f0a2faa00fc213168500762de85b30b561b7200cc9011e661a140a18019003a006c4e6894b01be4aba00ec685003a050c7f2924501f608f480e86eb09262b3200ec009028623440ba401981b600744808889255e007400c835d05a1006606d89011112007c00e81ef02863f9409e801904be377200cc0db0d0a2404444801f003a07bc0a186e90b661b1c8cd910d21e2389c83782490aa2113c35c80190c76002447b854b030e2514189896e827b12bc1ee820f0a92152c16a814703d2311a00fc0db0d0a2404444801d02863ccc363817b027a) (ReplayFast.packedGroup 6 0xb7c33680051f5e073c321800b1e82019a014c0550051033e0678028841f0b0c0144017802e00a2104d16f0051007600e802884031b1401441fb85d200a20fbc40f005107ce35d802880b7016c01441ef883600a2074c0e9005107b614580288047008c01441eba15a00a20ecc59d005105060a0802880b3016401441d78dce00a2093c1270051073e33080288397249401441c5990600a2029c053005106ee62c802883732b4401441b5a47200a20d9cab1005106be7738028835b1acc01440cb819600a20d3c57b0051061e86f802882f72cfc014417989ce00a20bacf21005105c65cf802882b717dc30f4155a4ca00a20a8c2790051050e56e8028827f3be4014413d93fe00a209ad1d9005104ce2fb8d6c825717dc3d5411fa55200a208bd2ab005104362188028821749fc0144043808600a2084c53f005103ee56b802881f33d3401440bd817a00a207bc993005103c6923802881d707ac01440e7a1ba00a2071c7910051037e44f802881bb3b5c01440db900600a206ccf29005103561f78028819b15a401440c78ae600a2060c571005102ce2b78028814f180c014409d8be200a204bc5ef005102562e980288127173c01440918bee17d2046c6170051020e309802880fb18640144077863e0d9203ac65f02c212fc006866e80e70a5c14a83671ca101be14a838e80d30c9c80c800b1f5a33a47c7920d02ee1542033c32d001a1ad2024c2090091019636180d8804b06540124063894a1c12030c31f05550176043807480b7007476b4059810e0172029c01d186500e610e839a802b00e400a400f8256003a024c3870371010626c868d06d6443c0d7403780a60cf2016c2c5255900a60168417005210e4299929d005a105c3dc8f1d005210e40a787ef013900a60148041064e02747d68449006e0c0435281f31f3226842084037889214cc01b802d082e052424692170f6901062208533005a105c02086d31e223f2c22440418646027201bc02d082e1334224402d8a6600b42608448805b00b422084490bd2027472c8533242e208a016c0290a6613642028449016e48f41f483d5018100a604e8453006e110429984bd00520c9c48081ec805314cc21c8029005a284a01bc4530d061b5c26a83231ff6207c36a8041087219ac01b8afc8083010471880488083114c02484ef0646135436b86831ff6010440f83f70daa105c37286950872052431c404994261934191845309aa04543418ffb10421d642a784ef009218bc91082c08093114c2f585970cf5010614484d50d7e04543418ffb10421d643d08c4310f610dc2258679082100de0a7841702921a52016c09d051a114c08a869308ce00b420b8037029211241f483d509521bfc65d800d20e602fc38040378446067c05b8448805b0c5425e83f710ae053c28840298d0a1b1c0168f9500521372016c449013a114c08a841106ba094a014c09d0872088c33584a90052112491681490bda02dc22981ed228621942f24029844612a4224922d016e26ac229401f87ee3e4a00ec02d05020a0c000801d0082002a00ec01d0002039a00ec2831f06000400f916f003a09f401b80290076092a014c00900020a0c140827d003a007c085916f0052014c02c8037009233a40fb404982c612a44f584e100923eb40a8815500660d8c02088968093185404840378012007c0858029000245bc01b803b00910166307860d0c0e0e2c96440498052000400f916f0216007413e8009009212a462c803783ae0e2c01b40538002002a014c001003e45bc01440498096178c1928b4f0ddd00ee37284e0805300ec2708493005100ee00f810b07fa0074140800108b6116407c9199001500d6204862d0a55007e000828100a6007400f8b3d0015007e00e827d05020a0c0008009005212a401a86c703d617c4370801f001618cc3208041084219940b38f850056163c1ac91a322c2183c01d887f030d00ee30a893d17d900de000800901ee0a04141800b008205da01ac02d005212a414082830002002426f833700820182016c01d00a600041a5402984fa0a0c004890a803f17c4084800a803b0a0c000800b0432007436783910051007613e800100160b74141821900ba00740858009005a00d4254801e805b045c08f802d2069007e00084dd00c1007600480010366429c00f818712860024000827d0506002c10c90a705ba01740d981eb0c860072014c78703d60bba00fc053000206cc00f864303d609c200fc001001600240d982dd0506086402e827d003b490c81a91971259001e4c28328800704f429e400191a2000400e8b5701b6012c003832b0012016400f803b00060ca401b812f221e0904810400380120004003832b00060ca44c280292122395c0b3402980920024003832902b2191c69a40038012012c06d800116ae016400f832b026a031c0b981810006016c01481fb1ece012411f405b99e2386c024c00700de0ca2001c0490006317a024c0db00022d5c0fd8c3a8007007c0c08173018e036c09a801d000e308c63180f91dca297c2138c5b06f201240d3872d016e000a024c4f525aa318201dca8f157204d40638173030207ec53e8b27224e2c840148a56806f04fc74f87fd006d00a614f8069094d007e06d8001003a2d5c5ee81fb00122f2c09a801f147a084c0258007065600ec19480951732)) (q (ReplayFast.packedGroup 6 0x14ac33f8796813f157408d82d0802b018c002801480c70c7c07040158092171405f8f95120212bc000801500bb151c24f842d0b4e017200ac5d522b200ec2e280b704aa1e5c3ca879d1e221d443ac8ed10f1a1bf4805809f098e148c27e852b06c20f040318f79077a0a240a6814b0c42189c1fd80a5049a0afc16081bf03ce044400a82a6813f02dc1cf85f30bc21b1c2e285a70446060c3848e3707b20eac51b8f99013e38a205fc49109e20e8c4c3405d8446068a024c52d058a01242ae8f4101f901261628f4101fa017407985df0076109c2e280bf098e3f2c25287990f261f043f884fb009217ea08dc3a306c103f606082cb00ba171400281cd074614aa079c4cd098214c2068c315022a32ba03cc079004103268ac803b1bbd026e0b88036810b328c358407f834200ec2804075811a01f404990ba80e70ebc11c823516b901762a3817b0859013636c8f090cfa1592018c0310a6900ee1f1815a801f004c1f1815b0025001e0128001065a00ec003808f0096013407e90e502be064c02e8c151b922e346648c631ac20324007405d809a05640348646809b00940258001011e001c01d804d00420cb4034846100ba40e403982351ac233640c68bd480e700ec012804b000e0cb4175807319ea3724631858b026203cc1984073807601a4230864680bb0004047888f17560c8446e4007807606c4012832d00d200ec000800702c205943238baa800f0094000808f065a01a40038f770076013401081ab009601740b685a520720a5c7d383b314860624347405d81fa057c1d982bd047215dc10a80d0807701a401d404d809a01740d58025065a01a479f800d00e6141c04d4073856e407c0c2405d804a0cb47a0806909c50136012832d02c206ac7a0805d0cbe00340bf841e804b0094042804d0d6e3eb403a402586720134034815909c201fc00e804d004a443c09980731f3902160268085001633a47c28176810b066402680210672057c5bf808f009608e40ac8161042a378a03fcf85009b01a435b807f227e0214026811b02fa138208dc07f010a1adc89f804d00d212a4270407f860216cc2d582ff052e38f4365816720720ac408d807f108906660348198826733a474c813306650666192831f0995063e2fc808e83073f048df8ff282f70014060849f0a82195c168850b0cee0c5494f8757101a270c94c920103ca15248fb8490819f13240a783f70cea0a341288115062a1a843ab879f0865031e1c48f8f00f5030629d80690a6e142405fc5c50745027e2f9868b1d962c2c33180ab068e0ea2048c0c70182022a038c09d03ae43b40f5403f97ca36245b98d4703fe027a012c025017d004e01f801d00261b8c345868d0d0a190c254840d1ef616f4085817b040206f48a69115226601c201fc0130d1a1a1431984a91526007419c4013807e1b1c1ff86690c8a004c020c4a907fe12ac148914108020f9a009c6c7027e0ffc01f86690c8a024c04e8013228602440209267003a014c041925714590106254803f09b23a148e4820f0081027e11b80c4807f12a401f80cf013e07ac0c0cd9f02dd027e04f803f0952242c075c14124fa00da067c01d027e12a420e84d907fe108c32f803f20e61f9c59b81b9012a242a01fc0eb095204fc26c809d001a10741ff803f228616a41d28c6d019d00fe09f84d925fe057c872849702b2027c19684a9001a10741ff81ab035200fc0b5c4451ce100fe00e841d03d601f465b8b53079207d4025861501de05ac01f809907aa15020b5c51b141e02dc2a0403f803a077c0478527018a00fa095c3eb00f902464688090813f0ffc255914307fe027477a86c70956027c2df8095039d027e36383ff0cda1914148809f0f8a08bc074c01d01d103b678981ee81233d640bd4025830600945d0818118ed01360c7804c80e7008414b846b02363b947d68e810d6e0a5c034803300e60d1c0488747025502fe10e840280430084037c005002d0086034802080af02dc24f402180421b9407684e10d96089c0f980bf02ea02ac00e80570332072c0b1863b0c8601bc051816b068639444e5419985ea071a076c6e5044e00840f9801d0a1a3a7c270805705ed0086372802100d2136c21283e322b2111c25984e11c25008607686e5033219c42ee85c5034a07f41888ebb10421f2c010929909410086338850d0a9215542c08669090e42241aa80330ba2056c055802104d643220fec0690ba2128419192b0834b1b940cc81a51f3a38f435b85d1029201bc31f8823103e1f8476890b900c615242aa83ab06aa121a0d2c3e30b8a1b940cc86710bba14341888ebb210a0bf441185490fc2393c13581a5094a0eac33484872192422412b41a58bba03b437281990ce20c4475d88230f1e17141f182fd00960eec2ee86711d7620843ac85610abe0bac118830d0eea174429281a516de0fcc8ca89230ad9066603484ad0a1227e42ee83a1094a07f43f081991c9d03b6372820300d210242ee83f105d608c420584cf0646396441187e108120fc426785dd0b06161c02580ed09da253c18790b9254e27843ba8561034a0fca10ec7f31681086e25084c716c60f0a10bc66d025d065e1f292e8832708d411c8a73112a064c5a3415580fa05545ca4183804a060c0cb8b9c805b00b4804421384da10ea0e7d0a709520154006848a80ab) (ReplayFast.packedGroup 6 0x3ec07380dd071644540a84003805a000c009814113f1004e0168003002614c40118069098e033c25040238006127c013802309da00b400180130a621a341fe87c5098e053c250831500ce0f0c10d85ed07461db42c99250804f000c25c4023800612e40168003002614c414d849f00d2082426385a7030601741d14003805a004c03480610622000c07685c10126008c1118027051a068c1d58503059a10b2013c02d0026027a011c069005a018400180ed0126025405880130baa13f41e0839d096e087c3918546803f0b2c0174003803e00b401b8069003a05040098027094601140b381490056163c67480a117b6017c00180670ab2008c2e08093038a078481a8c3101460a1c32180bf027e04ec25780390a121d2c3da87b90f323c747e58ff312e500e60168069002600e41d5855d009213c427e854d00c900e6016806900261d2c3da8091013e067416b4003805a018400f8037008a059c674801300d2163c5ed805f0056052400e8105004e128c16283110282027436880eb07d607ac029807d010e01d41ac854900721a2c7ca82d310763cf4096808f1eba013c2578653000614a4077811300a2020c3a5867705121ecc3ac87cb057e1a7c0fc832e808b007c013802d006e00740a08163008a1b44075887900fa1bd45164045803e009c0b180370cda0b740358a2c804f00b401b8069003a050404e80130d8e48d40b7816901fe055401381450ad6412c346861a804f27dc42c401f80c200b403486c7035206ac19680810d1a0ff4046801f034e01c401f80271d1a034c6518395234a231c20c82fa804f00b404081ab003e018403881a9034e0cb401f90bb004e038c0d08069003a004c6188045088610fc50d8073009614a42528099014901ce0b281610111011600f8061005a020403881a90356069c196803f217630c4013808d0e7a038c034801d002610740b28161015e327c022804b0a5203bc04182cb00e60242057c05f011102962a0819b0a550226025852901de29b416580838a82149c47283ad118901c60168070804f06a401681ab003e069c030832d004e00fe89a8b1e804f00b403481410006012a00fc1a903560204046802d07fa1a34030832d00d200740a0801f013a004c09388d7010601f408587e701260fac0b5808906e60e2c7e481f103c601144638fa7004e30c405780a50406000c01f885b05721e2c80840a5a45614a4293809191ca0f2c1d683c0811b00b400e8109012204aa040c02d00261bb4040800d005a007c030832d0356023404a802d028214e4034801d011e012c1498faf078a2c7c0518bc3011244d48d2893f0de208e4062408d805a007c034801d013a004c041854909e61c842ab8211091102060d5802d00a601641f54061805a004c030402f8cee07a44e1401f805a007404e802f0126020c029801f03ee11c40759254803f00b40a08069003e004c040402f805a0504034801f002600bc04a8081896a142429b819d0a7901860dd81ae805f00b40098427005e00b400e809d010602341cc81410d1602042c6401f814a007c016809d0026007403483ab012603c4041854909fa157403084f0814b007c2338693084e00b40098069014a02dc09380bb078e02fc060854d09e1030666085d90ab902fe016801d20e62cdc09e82e10b0902ee34988f10a5213c41ec83f1039a266205bc549084e0294016801309e21fe421640a5805a004c3764087805a0074029912b00f9007e034801f019e3df43da87991f960b4200fc4b108ce19d41b08115003d019e01680e880bb17041e981ee805f137409f402d8dae01a4007401b9f7e006c00c8145005a003417c8001005d006e00c8145005a0054006801b0cbe11fc35386af05ca3efc1c4880b1346035a017c015003615ac89980d6805b005400d84e4802b003400a8259006d005600d81c9041a006c00a865f1f7e11fc24081c9001a1a9c1948943005a268c209402d85ca0034209880b0cb5005600d869502ae003401b911f20e6003412c8145226602ec00a4019801a00da00aca5d169605dc0c7401180421384008400f802a0f8c00784750b8a111c8ac8b0f0599005626d800f8032131c2508015005a003c8ac802f21a212e2017c4a1097204548ac801b00ce407c6958123005e04840438369023a3b9425084b9022a127c269805d19de134c3638a6502e61b8c12a8a3717fa272c3cb84290ca606da02eccbd1dca407c08e8ced1a4e05cc6034019805a003c00a801b00ba1c841b08115003214dc2338067a2b2019a02ed159003200b400a800f00ba12a437f8cbe80cf32ec772901f023a33ac692817318050176007801b1c16043c007805d00ce155c18a8dde80cf034423384b480bb001400d85c50952003c5878859065a370c166850a80331a140168015003600648ac84a90cbe019c42c402d802a006c016853109e619242ae85d90a620f8c8ac84dd197a3b9480f811d19da349c0b9822a805b0054016805d098a12c424f405d897212cc2a1402d802a00b425c85570bfe1c82016c5c5005a0d842508f7d0f6a1ee478e85e10fed00b600a83a1003601742638f7d04c60c7c3d980c10eb21a144d6852b051200b202ec3150d0604540678251018218742474049873e0e8421640158a5a012400a85c5000a027c031805d03d21a042ea85c51fd602dc079822304aa))) (q (q (ReplayFast.packedGroup 6 0xdc07b801d030e075c09a925510f207cc06d809b019616ec8969152800b0014027822300a2015c0408087033e05240a7808d004d00160008003003a05e4286903901220774043808100922ea2001c0030056015c008800500de013c254819d004d0016000802b0006001403380530caa015c33b85cb00123ebc007803f163e0abc2d78465166e06fc73f834d017a145c0228aa70a9a4852004c0530002195402b86770cda005c0278009001f000400b804f0cda015c8538fb1004e094402840098a0619dc32a82c50d860a34004876b008e05a40a4805916c500263e58ebf07ea3bba002c0550007000c028800500120b147a04009800a019c004800100ae008c144802b0a9202cc036804500e206647ea4009800a000c1328050800b000c028805700460a24033802b0b96140c02982cb0cee00140388199043e00240f282bf0eb600b42dc86e5004d0026000802300ae014c165800500e20a240cc882d008a025c33b802b1fae152421e8aa710261a6a002c00100ae014c33b802305960a2401581c100da1d342a4854d0eaa011405e81e500b20afa001c067000a002402b802b0046014c0e0874d0eaa000c0e8804e800b001401386e500e100260338005004e008c015800f00121b0c00ac6e5009d003e02b83f50952197c3728351009e1dac1108f168013015c34184270cb20a2428187eb0fba2a9c3a6843d054a152400c400580ae1a0c0118659051200ac28184850d820fdc3ee86310ffe1d343ae879f000a014c32f800100ae1a0c21380230512020c31b810d008900160e08071000706642a74001800a00540008003004d000600a80230002196400480510a06015c00882890fd9002600883e30002005400280230cb2000c017800908ee009c1d0865f0d121ac42a48513069a3cf2001c0150dca003a000c015001e0054033801500120094000801b0006023a00dc65d048643242868227015602b48f980c30152304c019401580220c945e988230fc22de401d801b002a1ae4004403b801200441928bd310461f8400a90b90a92233a00ac3250022130c064832d22b200ec709809f002a027203cc5470a821f1c1e540598332018a018c035216e4a641b04009802245641f1805901320c0c00784c31c26012404f80311b8602e4004808f040a109c00884c300f20f8c2e28bd3136e208c41287990df601fc09c83870d2e167c2cd853b016a4042018d15900220f8c04c80590606003c2618e13013e2c4c1968ddf063a00c42a38537197e0c643a986690739027e024801110b2110c5a5903902dd027604e8d2a813300441f191590132002480e816502c2023c6048b8719de3174025818b174a377c1968dc2813300441f19159013e026202cc05900e6384a04fcd2b006e33a404eccef02ce05cc5784099818e0054535403180f2065418e81910a8e14dc1cf83d7079a1e6c3394029805219b41ff8423214e0d140c040298062103401484bf009100a633683ff136211c421190b52286055c01881530a2a0014853840d03a600740248479028629fc05680288007000c109409180060b8a01ac0030069023600186948117000c228408980060b6a043c003056d021600182ee8107000c35e40818006076a03cc00307b501d6001927a80e7000c32340718006178a035c0030b5901a6001857c80cf000c2bc4065800615d2030c0030d21017e001832880bb000c26f40598006138202bc0030995014e00184ac80a3000c241404f800611d2022c00308e500b600184468057000c21d402780061092011c0030811005600192d48023000c01184c70942066426d8011004e00ac2678eed104620845538f190eb200544fc80212382005c1e184e909da10f404b82890596153c2a4891523da12e200ac00309b6008c26384a1004e133c77688210eb2207c003867d0332004400a85ad00560154276803705121ffc16283f7122a12e40f481d909d1004601184c70006066400a84db0942191c2ee92bb104200b41e1800309b6128433e80250002001c01380150b5a00ac03c84ed14ea0fdc00884b8804f00542984023802a14c400184db094219f400a802b0a060e842e485d10c7900562508045009e088400a82eb00460a6c30a802b004e0ffc254865f06a21dac78b404f802a0f0a011c003004e0054027804505d6015430a88f312422444464826f120d005600a8005002a013c00e809512aa12a4024840c802b011400a82eb007a009a00ac04f002a27e402580030056155432a85c309b613b401190310dee492a00ac015009f101402282eb0d9200ac28784a9004e1a2447384770cbe37ec85380848093000c27140458dca131a01ec003003a49ec194803d0df100e602c808a805f000c1ab4015802a1be200cc2c500321ae2015c581005611c41e18003005600bc13f805513f100be00b802d8006136c0cc84a10cfa3af4411826d043e1d0c02b87268057000c24f84a109b600ac26b8fdf10461e6402b82548057000c01585b1035a27e413f8021005900ae00184db0bd61174250802b09da00b401780970ba2127c27492bb09a2208425c875901f2007c4fc402f8006024c0d6864b04e100b61e1800309b6128424f881703f613a2015c093003a128401381ad00b6037c274811f093e367c57b83c30006205c26d4027800627e4372827e8047000c3794013812a) (ReplayFast.packedGroup 5 0x79400a80d9130d00562a482c50d721194001867d057614bc21a801480330a24804801584ca1c82009c0010eb21d4414480030cfa0c9400884c304620a6c13388070bb606b400982bf03ca036410582a50609004e00080110006099c2ed81ad09860c944038fdf0cfa1d443c182890d261afc16482c700260e9c32c81c314ea10f417982a9070203d42b390e3020d004e1838546800b003c000801d04620a6c047800502b2001c848804b006e08d411c8a6919b233e45b2817320662f52002c0010022000c261829b064a0014410881f0eb21f2c36a90b70a6e0d84338803105960a242a782bf0a921c840f280bd032d003e00c800f0002000c1b28011002a130c8d883b9104603ec3cc835b0afe0f2a007c0010032000c00880130bd6130c026882310421d640074019803214f4001836507ca1b941e040198042004400184c3064a001441187991f96193a00ac3650512004400184c300ee201c410875910461e641e58365000600442c486df079d003e0008011012a016c3cc800900b2000c7e582d1051221ec36f854280133f2c24840058006404c774853a800700040018009035a0004001800901be010c7bb80d9000a003c713805100561734022850500ae176c044802d043e07a4759839f06ba2ab4383400f800203e2004c0010012005402b80530cee001401580030b9a003c02c801b008a14140f485e70032168401186fd002e09a4027828d0eba3c747e98b62803700040fd40198a0a179c00f875d0b410056002821f0055003e1cf802c80131b0c00a806a800b00040018093000a002400783fd0cd200748f9817503e6093c05581d5007211e479e866f06aa058c01981190206190c746845e801f00040078002801300040018009001f025c06681868013014400180050012000406f801d022e367c0da4009800201142f3805703d2000c238802305121a0c002809300d2014c01086570596013c031801d0116307c62686c30446093c0f982070aa61d6c3ab846f037e075401c87430e9e0fe40928269069e0a9a002c0010006015c2dd85b30b7a089c114822500c600140118669001202a4007804503ee06b402980610b6e15142a48033048a0402007c00103f6000a004c001000607ec0008057008a000c2d98227000a008c334804f00c616f42dd81f701f2014c2db801f0a921d5c12286d5218e1fba002c4710007019c2e485030022000c003804f059a00b2001c0010022000c00e80950462015c0348065005a0f5400285b3012e2bdc68f81f3008a40e40f4800900fa21e43f383730716023c71d8d8715be340c103813704e9002600080a71b0100160008003000a)) (q (ReplayFast.packedGroup 4 0x1403983f10026005200bc00500e6004400b850900060c9480988230f323f2c216401780020044002807300b2002c00b803700061b4c3db848d0292007400c802124fa1b4409586d124fa1bd49088a2c8033000402c8011002e007403a401780061b4c3db929d0df612940d080071002151a00ac00109fa000c2ae867d00be07b42f58ffb09e2208c41081e917cd004e00080030aba0c8c33e8007006e3fec16288210eb2270c0f281e901b213c2005c001002e007400980150356086402f800a802b000400e801700e9004e000813d010a0e441ca807c800b1b2400180110dca0ffc2548013002a001433690a70052193c4d8821707aa0064023821902de40cc0728b4a803300042548029214e00747d782af006e190c0208899068a01f2002c013002a1b940028034802b000425486890cbe07647a0847712b6199c150401380021b9401e86e5000a00d42548029039d00163728004801f000c2618267100e1592002c001000a1a4c0088003098600740078325002615b41b087c71e3a05744138147100e03c42b24013800608c414d80130ed620847ef80788027000400183250022130c00e82310536004c40f86d5216e005406f811f01f21a7402f807900921f4200ac0010f421d643c1828900060c941ce843d0a92006413287210fd2) (q (ReplayFast.packedGroup 2 0x1cc2468149000e11dc097805d001a01ea003c00100060c9436987b7180a18bc94e84eb0cbe06cc2f5800f10421d640098007006e0b141738001000613ac3698c050c5e197c0d985eb001e20843ac83f51e22035441b8009000600546338556802b1a2409482648027000c39083610dbe261a005c0170016) (ReplayFast.packedGroup 0 0x80110016000c19286d30f6e005c32f80d5000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28661 : (runProg 6 (evenMask 217) (s28661,get4 s28661 0) p28661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h62 h64 h74 h78 h87 h91 h94 h96 h102 h103 h106 h112 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28661 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z984 4),(R Z5855 u62 62),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2883 u64 64),(R (R Z7829 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4616 u62 62),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1226 96),Z6302,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2284 106),Z7199,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z431 65),Z5337,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u94 94),(R (R Z6652 u64 64) u128 128),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2479 u64 64),Z7421,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3352⟩,⟨⟨(R u15 Z714 15),Z5574,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u4 Z1834 4),(R (R Z6862 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2707,(R (R Z7622 u64 64) u128 128),Z2707,Z2707⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),Z6002,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R (R Z7052 u64 64) u74 74) u128 128),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u57 Z2917 57),(R (R Z7851 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4692,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1302,(R (R Z6400 u64 64) u128 128),Z1302,Z1302⟩,⟨Z2347,(R (R Z7237 u64 64) u128 128),Z2347,Z2347⟩,(R Z3077 u64 64)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z5402 u112 112),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R u23 Z1571 23),(R (R Z6688 u64 64) u128 128),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2605,Z7468,Z2605,Z2605⟩,Z3424⟩,⟨⟨Z758,(R Z5731 u103 103),Z758,Z758⟩,⟨(R u53 (R u38 Z1879 38) 53),Z6908,(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u53 Z2736 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4306 u62 62),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1103,(R Z6114 u74 74),Z1103,Z1103⟩,⟨Z2221,(R (R (R Z7117 u64 64) u74 74) u128 128),Z2221,Z2221⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R Z4732 u62 62),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1364,(R (R Z6489 u64 64) u128 128),Z1364,Z1364⟩,⟨(R u15 Z2410 15),Z7285,(R u15 Z2410 15),(R u15 Z2410 15)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z589 68),(R (R Z5429 u62 62) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u1 Z1668 1),(R Z6740 u74 74),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2661,Z7501,Z2661,Z2661⟩,Z3539⟩,⟨⟨Z869,(R Z5794 u62 62),Z869,Z869⟩,⟨Z1982,Z6937,Z1982,Z1982⟩,⟨Z2753,Z7720,Z2753,Z2753⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4408,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u23 Z1146 23),Z6210,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2240,(R (R (R Z7169 u64 64) u74 74) u128 128),Z2240,Z2240⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z5176 u62 62) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1435,(R Z6562 u94 94),Z1435,Z1435⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R Z7352 u64 64) u128 128),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,Z3237⟩,⟨⟨(R u78 Z682 78),(R (R Z5501 u62 62) u91 91),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1789,Z6797,Z1789,Z1789⟩,⟨Z2684,(R (R Z7565 u64 64) u128 128),Z2684,Z2684⟩,Z3583⟩,⟨⟨Z915,Z5828,Z915,Z915⟩,⟨(R u38 Z2042 38),Z6976,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R (R Z7790 u64 64) u128 128),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z990 4),Z5863,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2125 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2897,Z7835,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z173 68),Z4648,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1239 57),Z6334,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2316,(R (R Z7214 u64 64) u128 128),Z2316,Z2316⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z464 u42 42),(R Z5369 u103 103),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1521 u14 14) u32 32),Z6662,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7434 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3359⟩,⟨⟨(R u15 Z718 15),(R Z5582 u62 62),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u68 Z1848 68),(R (R Z6877 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2714,(R Z7633 u94 94),Z2714,Z2714⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3914 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),Z6022,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2191,(R Z7074 u74 74),Z2191,Z2191⟩,(R u57 Z2922 57)⟩,⟨⟨(R u78 Z256 78),(R Z4714 u62 62),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1313,Z6418,Z1313,Z1313⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7248 u94 94),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3092⟩,⟨⟨(R u4 Z551 4),(R Z5406 u62 62),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z6710 u64 64) u128 128),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2610,Z7477,Z2610,Z2610⟩,Z3470⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z5736 u62 62) u103 103) u112 112),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6914,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2740 117),(R (R Z7686 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4328 u91 91) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1115,(R Z6134 u74 74),Z1115,Z1115⟩,⟨Z2225,(R Z7124 u74 74),Z2225,Z2225⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z340 4),(R Z5081 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1397,(R Z6494 u94 94),Z1397,Z1397⟩,⟨(R u15 Z2414 15),(R (R Z7291 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z599,(R (R (R Z5462 u62 62) u91 91) u103 103),Z599,Z599⟩,⟨(R u65 Z1700 65),Z6751,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z7516,Z2666,Z2666⟩,Z3546⟩,⟨⟨Z888,(R Z5801 u112 112),Z888,Z888⟩,⟨Z1995,Z6944,Z1995,Z1995⟩,⟨(R u53 (R u38 Z2759 38) 53),(R (R Z7731 u64 64) u128 128),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4416 u62 62),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u23 Z1155 23),Z6234,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2259,Z7179,Z2259,Z2259⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u68 Z378 68),(R Z5185 u62 62),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1444 u91 91),(R (R Z6598 u64 64) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2456,(R (R Z7382 u64 64) u128 128),Z2456,Z2456⟩,(R Z3259 u128 128)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R Z5506 u62 62) u91 91),(R (R u78 (R Z701 u74 74) 78) u94 94),(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R Z1813 u103 103),(R (R Z6817 u64 64) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2693,Z7576,Z2693,Z2693⟩,Z3591⟩,⟨⟨(R u23 Z935 23),(R Z5837 u62 62),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),Z6989,(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨(R u53 Z2820 53),Z7803,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R Z5868 u62 62),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2164 106),(R (R Z7033 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2906 u128 128),(R (R Z7839 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4660 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1270 121),Z6350,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2322,Z7220,Z2322,Z2322⟩,(R Z3050 u91 91)⟩,⟨⟨(R u15 Z499 15),(R Z5383 u112 112),(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1553,(R (R Z6670 u64 64) u128 128),Z1553,Z1553⟩,⟨Z2576,Z7442,Z2576,Z2576⟩,Z3378⟩,⟨⟨(R u15 Z722 15),(R Z5717 u103 103),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u68 Z1857 68),(R Z6884 u74 74),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2718,(R (R Z7642 u64 64) u128 128),Z2718,Z2718⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4254 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z6038,Z1076,Z1076⟩,⟨Z2210,(R Z7087 u74 74),Z2210,Z2210⟩,(R u57 Z2929 57)⟩,⟨⟨Z281,(R Z4722 u62 62),Z281,Z281⟩,⟨(R Z1336 u94 94),Z6430,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2402,Z7262,Z2402,Z2402⟩,(R Z3099 u128 128)⟩,⟨⟨(R u4 Z560 4),Z5412,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1649 96),Z6719,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2634,(R (R Z7485 u64 64) u128 128),Z2634,Z2634⟩,Z3491⟩,⟨⟨(R u65 Z840 65),(R Z5743 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u38 Z1935 38),Z6920,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u117 Z2744 117),(R Z7692 u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4362 u62 62) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,(R Z6160 u74 74),Z1125,Z1125⟩,⟨Z2232,(R (R Z7133 u74 74) u94 94),Z2232,Z2232⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z347 4),(R Z5098 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1415 u32 32),Z6524,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2418,Z7303,Z2418,Z2418⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R u78 Z631 78),(R (R Z5486 u62 62) u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u106 Z1740 106),(R (R Z6778 u64 64) u128 128),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2673,(R Z7526 u94 94),Z2673,Z2673⟩,Z3566⟩,⟨⟨Z899,(R Z5812 u62 62),Z899,Z899⟩,⟨Z2003,(R Z6949 u94 94),Z2003,Z2003⟩,⟨(R u117 Z2781 117),(R (R (R Z7753 u64 64) u94 94) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4528 u103 103) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1192 23),Z6266,(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R Z2266 u42 42),Z7186,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z389 1),(R Z5319 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1469,(R (R Z6626 u64 64) u128 128),Z1469,Z1469⟩,⟨Z2463,(R (R Z7391 u64 64) u128 128),Z2463,Z2463⟩,Z3317⟩,⟨⟨(R u15 Z706 15),(R Z5538 u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R Z1817 u103 103),(R (R Z6828 u64 64) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2698,Z7586,Z2698,Z2698⟩,Z3596⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R Z5843 u112 112),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6998 u94 94),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u117 Z2834 117),(R (R Z7814 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),Z5954,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2179 106),(R Z7038 u74 74),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2910 u128 128),(R (R Z7845 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4672 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1282 u91 91),Z6374,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2342,Z7232,Z2342,Z2342⟩,(R Z3073 u64 64)⟩,⟨⟨Z523,Z5394,Z523,Z523⟩,⟨(R u23 (R u15 Z1567 15) 23),Z6678,(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2598,Z7458,Z2598,Z2598⟩,Z3417⟩,⟨⟨(R u15 Z728 15),(R Z5724 u103 103),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u68 Z1863 68),(R (R (R Z6900 u64 64) u74 74) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4291,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1090,Z6078,Z1090,Z1090⟩,⟨Z2216,(R Z7104 u74 74),Z2216,Z2216⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4728,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1346,(R (R Z6448 u64 64) u128 128),Z1346,Z1346⟩,⟨Z2406,(R (R Z7277 u64 64) u128 128),Z2406,Z2406⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z566 4),(R Z5417 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R Z6730 u64 64) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2646,(R Z7491 u94 94),Z2646,Z2646⟩,Z3530⟩,⟨⟨(R u65 Z851 65),(R (R Z5750 u62 62) u103 103),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1945 38),Z6929,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u117 Z2749 117),(R (R Z7711 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4388,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u23 Z1130 23),Z6170,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2236,(R (R (R Z7151 u64 64) u74 74) u128 128),Z2236,Z2236⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z5146 u62 62) u103 103),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1420 u32 32),(R Z6546 u94 94),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2439,(R (R Z7319 u64 64) u128 128),Z2439,Z2439⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z635 78),(R (R Z5493 u91 91) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1761 u102 102),Z6787,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2679,(R (R Z7538 u64 64) u128 128),Z2679,Z2679⟩,Z3575⟩,⟨⟨Z908,(R (R Z5821 u62 62) u112 112),Z908,Z908⟩,⟨(R u38 Z2034 38),Z6964,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u117 Z2788 117),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4543 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1221,Z6286,Z1221,Z1221⟩,⟨(R u106 Z2272 106),Z7194,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z5325 u62 62) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,Z6642,Z1485,Z1485⟩,⟨Z2472,(R (R Z7410 u64 64) u128 128),Z2472,Z2472⟩,Z3333⟩,⟨⟨(R u15 Z710 15),(R Z5564 u62 62),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u4 Z1827 4),(R Z6845 u94 94),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2703,Z7599,Z2703,Z2703⟩,Z3603⟩,⟨⟨(R u4 Z976 4),(R (R Z5850 u62 62) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2099 57),(R (R Z7008 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2878,(R (R Z7822 u64 64) u128 128),Z2878,Z2878⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3839,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z986 4),(R Z5858 u62 62),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7022,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2891,(R (R Z7831 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z170 68),Z4636,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 Z1228 96),Z6322,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2293 u112 112),Z7200,(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R u57 Z3015 57)⟩,⟨⟨(R Z436 u74 74),(R Z5338 u62 62),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1498 u94 94),Z6654,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7422 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3353⟩,⟨⟨(R u15 Z715 15),(R Z5575 u62 62),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R u4 Z1836 4),(R (R Z6868 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2709,(R (R Z7626 u64 64) u128 128),Z2709,Z2709⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z6006,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R (R Z7067 u64 64) u74 74) u128 128),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u57 Z2918 57),(R (R Z7852 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z225,Z4696,Z225,Z225⟩,⟨Z1305,Z6402,Z1305,Z1305⟩,⟨Z2348,(R Z7238 u94 94),Z2348,Z2348⟩,Z3086⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z5403,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u15 Z1572 15),(R (R Z6700 u64 64) u128 128),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2607,(R (R Z7473 u64 64) u128 128),Z2607,Z2607⟩,Z3462⟩,⟨⟨(R u15 Z765 15),(R (R Z5732 u103 103) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u53 Z1885 53),Z6910,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z7680,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4307 u62 62),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1105,(R Z6118 u74 74),Z1105,Z1105⟩,⟨Z2222,(R (R Z7118 u74 74) u94 94),Z2222,Z2222⟩,(R u121 Z2938 121)⟩,⟨⟨Z334,(R Z5073 u91 91),Z334,Z334⟩,⟨Z1367,(R (R Z6490 u64 64) u128 128),Z1367,Z1367⟩,⟨(R u15 Z2411 15),(R (R Z7286 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z590 68),(R Z5430 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1689 65),(R Z6742 u74 74),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,Z7509,Z2662,Z2662⟩,Z3540⟩,⟨⟨Z882,Z5795,Z882,Z882⟩,⟨Z1984,Z6940,Z1984,Z1984⟩,⟨(R u53 Z2754 53),(R (R Z7722 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4412,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u23 Z1151 23),Z6214,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2241,(R (R (R Z7171 u64 64) u74 74) u128 128),Z2241,Z2241⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z372 68),(R Z5177 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1436,(R (R (R Z6566 u64 64) u94 94) u128 128),Z1436,Z1436⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z7361 u64 64) u94 94) u128 128),(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,Z3256⟩,⟨⟨(R u78 Z687 78),(R Z5503 u91 91),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1793,Z6803,Z1793,Z1793⟩,⟨Z2689,(R (R Z7566 u64 64) u128 128),Z2689,Z2689⟩,Z3585⟩,⟨⟨Z916,(R Z5830 u62 62),Z916,Z916⟩,⟨(R u38 Z2044 38),(R (R Z6981 u64 64) u128 128),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u53 Z2817 53),(R (R Z7793 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z999 68),(R Z5864 u62 62),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2126 121),Z7028,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2898,(R (R Z7836 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z174 68),(R Z4652 u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1242 57),Z6342,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2318,Z7215,Z2318,Z2318⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z5370 u103 103),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R (R (R Z1523 u14 14) u32 32) u62 62),Z6664,(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z1523 u14 14) u32 32) u62 62)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7436,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3373⟩,⟨⟨(R u15 Z719 15),Z5583,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u68 Z1851 68),(R (R Z6880 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,Z7638,Z2715,Z2715⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4148 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2193,(R Z7076 u74 74),Z2193,Z2193⟩,(R u57 Z2926 57)⟩,⟨⟨(R u78 Z262 78),(R Z4716 u62 62),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1316,Z6422,Z1316,Z1316⟩,⟨(R u78 Z2384 78),(R Z7251 u94 94),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3093⟩,⟨⟨(R u4 Z554 4),Z5408,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 Z1637 96),(R (R Z6712 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2611,(R (R Z7478 u64 64) u128 128),Z2611,Z2611⟩,Z3471⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5737 u103 103) u112 112),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u38 Z1925 38),Z6915,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u117 Z2741 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4344 u91 91) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1118,(R Z6142 u74 74),Z1118,Z1118⟩,⟨Z2226,(R (R (R Z7127 u64 64) u74 74) u128 128),Z2226,Z2226⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z341 4),Z5085,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1398,Z6506,Z1398,Z1398⟩,⟨Z2415,(R (R Z7292 u64 64) u128 128),Z2415,Z2415⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u15 Z612 15),(R Z5477 u91 91),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1706,Z6758,Z1706,Z1706⟩,⟨Z2667,Z7518,Z2667,Z2667⟩,Z3550⟩,⟨⟨Z890,Z5803,Z890,Z890⟩,⟨Z1998,(R (R Z6945 u64 64) u128 128),Z1998,Z1998⟩,⟨(R u53 Z2760 53),(R (R Z7732 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4420,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1182,Z6250,Z1182,Z1182⟩,⟨(R Z2263 u42 42),Z7182,(R Z2263 u42 42),(R Z2263 u42 42)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z379 68),(R Z5190 u62 62),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1447,(R (R Z6600 u64 64) u128 128),Z1447,Z1447⟩,⟨Z2458,Z7383,Z2458,Z2458⟩,(R Z3260 u128 128)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5508 u62 62) u91 91),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1814 u103 103),Z6818,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2694,(R (R Z7577 u64 64) u128 128),Z2694,Z2694⟩,Z3593⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z5838 u112 112),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R Z6991 u64 64) u128 128),(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7806,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R Z5869 u62 62),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u106 Z2167 106),Z7034,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2907 u128 128),(R (R Z7841 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4665 u62 62) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1271 121),Z6358,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2325,Z7221,Z2325,Z2325⟩,Z3052⟩,⟨⟨(R u15 Z505 15),Z5386,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u23 Z1564 23),(R (R Z6672 u64 64) u128 128),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2581,(R (R Z7443 u64 64) u128 128),Z2581,Z2581⟩,Z3412⟩,⟨⟨(R u15 Z723 15),(R (R Z5718 u103 103) u112 112),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u68 Z1859 68),(R Z6892 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2722 53),(R Z7643 u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4270 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1081,Z6042,Z1081,Z1081⟩,⟨Z2212,(R Z7089 u74 74),Z2212,Z2212⟩,(R u121 Z2930 121)⟩,⟨⟨(R u23 (R u15 Z289 15) 23),(R Z4723 u62 62),(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨(R (R Z1337 u74 74) u94 94),Z6440,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2403,(R (R Z7264 u64 64) u128 128),Z2403,Z2403⟩,(R Z3100 u128 128)⟩,⟨⟨(R u4 Z561 4),(R Z5413 u62 62),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6720,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2635,Z7486,Z2635,Z2635⟩,Z3493⟩,⟨⟨(R u65 Z843 65),(R (R Z5745 u62 62) u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1937 38),Z6923,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u117 Z2745 117),(R Z7693 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4363 u62 62) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1126 u94 94),(R Z6162 u74 74),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2233,(R (R (R (R Z7136 u64 64) u74 74) u94 94) u128 128),Z2233,Z2233⟩,Z2946⟩,⟨⟨(R u4 Z351 4),(R (R Z5100 u62 62) u91 91),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1417 u32 32),Z6526,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u15 Z2419 15),Z7304,(R u15 Z2419 15),(R u15 Z2419 15)⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R u78 Z632 78),(R (R Z5489 u91 91) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1741,Z6780,Z1741,Z1741⟩,⟨Z2674,(R Z7527 u94 94),Z2674,Z2674⟩,Z3568⟩,⟨⟨Z901,(R Z5814 u62 62),Z901,Z901⟩,⟨Z2030,Z6953,Z2030,Z2030⟩,⟨(R u117 Z2783 117),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4536 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1198,Z6270,Z1198,Z1198⟩,⟨(R Z2268 u42 42),(R (R Z7187 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z5320 u91 91) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1470,(R (R Z6628 u64 64) u128 128),Z1470,Z1470⟩,⟨Z2465,Z7395,Z2465,Z2465⟩,Z3321⟩,⟨⟨(R u15 Z707 15),(R Z5539 u103 103),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1818,(R Z6829 u94 94),Z1818,Z1818⟩,⟨Z2699,(R (R Z7587 u64 64) u128 128),Z2699,Z2699⟩,Z3599⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5845 u62 62) u112 112),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R (R Z7000 u64 64) u94 94) u128 128),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R u117 Z2843 117),(R (R Z7816 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R Z5958 u74 74),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u106 Z2183 106),(R Z7044 u74 74),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R Z2911 u128 128),(R (R Z7847 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z4676,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1288,Z6382,Z1288,Z1288⟩,⟨Z2344,Z7233,Z2344,Z2344⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z5395 u62 62),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨(R u23 Z1568 23),Z6680,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2599,(R (R Z7460 u64 64) u128 128),Z2599,Z2599⟩,Z3418⟩,⟨⟨(R u15 Z729 15),(R (R Z5725 u103 103) u112 112),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u68 Z1864 68),Z6901,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4302,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R (R Z6098 u64 64) u128 128),Z1093,Z1093⟩,⟨Z2217,(R (R (R Z7106 u64 64) u74 74) u128 128),Z2217,Z2217⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R Z4729 u62 62),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1349,(R Z6456 u94 94),Z1349,Z1349⟩,⟨Z2407,Z7278,Z2407,Z2407⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z577 68),(R Z5423 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z6733 u74 74),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2649,Z7494,Z2649,Z2649⟩,Z3531⟩,⟨⟨(R u65 Z854 65),(R (R Z5752 u62 62) u103 103),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1946 38),(R (R Z6931 u64 64) u128 128),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u117 Z2750 117),Z7712,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4392,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u23 Z1134 23),Z6174,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2237,(R (R (R Z7157 u64 64) u74 74) u128 128),Z2237,Z2237⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z365 68),(R Z5163 u62 62),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1431 96),(R Z6550 u94 94),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2448 u103 103) u112 112),(R (R Z7331 u64 64) u128 128),(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,(R Z3233 u64 64)⟩,⟨⟨Z644,(R Z5495 u91 91),Z644,Z644⟩,⟨Z1765,(R (R Z6792 u64 64) u128 128),Z1765,Z1765⟩,⟨Z2680,(R (R Z7556 u64 64) u128 128),Z2680,Z2680⟩,Z3577⟩,⟨⟨Z911,(R Z5822 u112 112),Z911,Z911⟩,⟨Z2035,Z6965,Z2035,Z2035⟩,⟨Z2806,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2806,Z2806⟩,Z3792⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4546 u62 62) u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1222 96),(R (R Z6290 u64 64) u128 128),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2276,Z7196,Z2276,Z2276⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z427 65),(R Z5329 u103 103),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,Z6646,Z1487,Z1487⟩,⟨(R Z2475 u64 64),Z7412,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3337⟩,⟨⟨(R u15 Z711 15),(R Z5568 u112 112),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u4 Z1828 4),(R (R (R Z6847 u64 64) u94 94) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2704,(R (R Z7604 u64 64) u128 128),Z2704,Z2704⟩,Z3613⟩,⟨⟨(R u4 Z978 4),(R (R Z5852 u62 62) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u57 Z2100 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2880 u64 64),Z7824,(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3840,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z987 4),(R Z5860 u62 62),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u121 Z2121 121),Z7023,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2892,(R (R Z7832 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z171 68),(R Z4642 u62 62),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1231 u87 87),Z6326,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2295,(R (R Z7201 u64 64) u128 128),Z2295,Z2295⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z461 u14 14),Z5339,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1499,Z6658,Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7428,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3355⟩,⟨⟨(R u15 Z716 15),Z5577,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u4 Z1837 4),Z6872,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2710,(R (R Z7631 u64 64) u128 128),Z2710,Z2710⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),Z6010,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z7069 u74 74),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,(R u57 Z2920 57)⟩,⟨⟨Z228,(R Z4702 u62 62),Z228,Z228⟩,⟨Z1310,Z6406,Z1310,Z1310⟩,⟨(R u38 Z2350 38),Z7242,(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3087⟩,⟨⟨Z546,Z5404,Z546,Z546⟩,⟨(R u23 (R u15 Z1573 15) 23),(R (R Z6706 u64 64) u128 128),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2608,Z7474,Z2608,Z2608⟩,Z3465⟩,⟨⟨(R u15 Z767 15),(R (R Z5733 u103 103) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u117 Z1914 117),Z6911,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4308 u62 62),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1108,(R Z6126 u74 74),Z1108,Z1108⟩,⟨Z2223,(R Z7122 u74 74),Z2223,Z2223⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z335 4),Z5074,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1394,(R (R Z6492 u64 64) u128 128),Z1394,Z1394⟩,⟨Z2412,(R (R Z7289 u64 64) u128 128),Z2412,Z2412⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z592 68),(R (R Z5458 u91 91) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1692 65),(R (R (R Z6747 u64 64) u74 74) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,(R (R Z7511 u64 64) u128 128),Z2663,Z2663⟩,Z3542⟩,⟨⟨Z885,(R Z5798 u112 112),Z885,Z885⟩,⟨Z1986,Z6942,Z1986,Z1986⟩,⟨(R u53 (R u38 Z2756 38) 53),(R (R Z7726 u64 64) u128 128),(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4414 u62 62),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u23 Z1153 23),Z6226,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2242,(R (R (R Z7172 u64 64) u74 74) u128 128),Z2242,Z2242⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u68 Z373 68),(R Z5181 u62 62),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1438 96),(R (R (R Z6568 u64 64) u94 94) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7367,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3257⟩,⟨⟨(R u78 Z693 78),(R (R Z5504 u62 62) u91 91),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1799,(R (R Z6805 u64 64) u128 128),Z1799,Z1799⟩,⟨Z2690,Z7567,Z2690,Z2690⟩,Z3586⟩,⟨⟨Z917,(R Z5833 u62 62),Z917,Z917⟩,⟨(R u38 Z2046 38),(R Z6982 u94 94),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u53 Z2818 53),(R (R Z7795 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1002 68),Z5865,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2128 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2901,Z7837,Z2901,Z2901⟩⟩,⟨⟨(R u1 Z176 1),(R Z4656 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R (R Z6346 u64 64) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2319,(R Z7217 u94 94),Z2319,Z2319⟩,(R u121 Z3037 121)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5371 u62 62) u103 103),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z6666,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7438,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3375⟩,⟨⟨(R u15 Z720 15),(R Z5584 u62 62),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u68 Z1853 68),(R (R Z6882 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2716,Z7640,Z2716,Z2716⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4182 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R (R Z6028 u64 64) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2196,(R Z7077 u74 74),Z2196,Z2196⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z268 78),Z4720,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1329,Z6423,Z1329,Z1329⟩,⟨(R u106 (R u78 Z2393 78) 106),(R (R (R Z7256 u64 64) u94 94) u128 128),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3094⟩,⟨⟨(R u4 Z555 4),Z5409,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1638 96),Z6716,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2613,Z7481,Z2613,Z2613⟩,Z3472⟩,⟨⟨Z811,(R Z5739 u103 103),Z811,Z811⟩,⟨(R u38 Z1929 38),(R (R Z6916 u64 64) u128 128),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u117 Z2742 117),(R Z7689 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4354 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1123 u94 94),(R Z6146 u74 74),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2228,(R (R Z7131 u74 74) u94 94),Z2228,Z2228⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z345 4),(R Z5086 u62 62),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1403,Z6510,Z1403,Z1403⟩,⟨(R u15 Z2416 15),Z7298,(R u15 Z2416 15),(R u15 Z2416 15)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u15 Z614 15),(R (R Z5479 u62 62) u91 91),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1712,(R (R Z6763 u64 64) u128 128),Z1712,Z1712⟩,⟨Z2668,(R (R Z7521 u64 64) u128 128),Z2668,Z2668⟩,Z3563⟩,⟨⟨Z895,Z5807,Z895,Z895⟩,⟨Z2001,Z6946,Z2001,Z2001⟩,⟨(R u53 (R u38 Z2763 38) 53),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4520 u103 103),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u23 Z1186 23),(R Z6256 u94 94),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R Z2264 u42 42),Z7184,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z384,(R Z5192 u62 62),Z384,Z384⟩,⟨Z1450,Z6606,Z1450,Z1450⟩,⟨Z2459,Z7385,Z2459,Z2459⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R Z5535 u103 103) u112 112),(R (R u78 (R Z703 u74 74) 78) u94 94),(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨Z1815,(R Z6819 u94 94),Z1815,Z1815⟩,⟨Z2695,(R Z7578 u94 94),Z2695,Z2695⟩,Z3594⟩,⟨⟨(R Z966 u87 87),(R Z5839 u112 112),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6992 u94 94),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u53 (R u23 Z2822 23) 53),(R (R Z7807 u64 64) u128 128),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R Z5871 u62 62),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z2173 106),(R (R Z7035 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2908,(R (R Z7842 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4666 u62 62) u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),(R Z6362 u94 94),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2334,Z7222,Z2334,Z2334⟩,Z3068⟩,⟨⟨(R u15 Z512 15),Z5387,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u15 Z1565 15),Z6674,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2582,(R Z7444 u94 94),Z2582,Z2582⟩,Z3413⟩,⟨⟨(R u15 Z724 15),(R Z5721 u103 103),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u68 Z1860 68),(R Z6895 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),(R Z7649 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3682⟩⟩,⟨⟨⟨Z35,(R Z4272 u103 103),Z35,Z35⟩,⟨Z1087,Z6075,Z1087,Z1087⟩,⟨Z2214,(R Z7091 u74 74),Z2214,Z2214⟩,(R u121 Z2931 121)⟩,⟨⟨(R u15 Z290 15),(R Z4724 u62 62),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R (R Z1339 u74 74) u94 94),Z6442,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2404,(R (R Z7271 u64 64) u128 128),Z2404,Z2404⟩,(R Z3101 u128 128)⟩,⟨⟨(R u4 Z563 4),(R Z5415 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z6721 u94 94),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2639,(R (R Z7487 u64 64) u128 128),Z2639,Z2639⟩,Z3495⟩,⟨⟨(R u65 Z845 65),(R (R Z5748 u62 62) u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1939 38),Z6926,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u117 Z2747 117),(R (R (R Z7696 u64 64) u94 94) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4364 u62 62) u91 91),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z1127 u94 94),(R (R (R Z6166 u64 64) u74 74) u128 128),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2234,(R Z7139 u74 74),Z2234,Z2234⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z352 4),(R Z5113 u62 62),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1418,(R (R Z6532 u64 64) u128 128),Z1418,Z1418⟩,⟨(R u15 Z2420 15),Z7305,(R u15 Z2420 15),(R u15 Z2420 15)⟩,(R Z3209 u94 94)⟩,⟨⟨(R u78 Z633 78),(R (R Z5490 u91 91) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u106 Z1746 106),Z6781,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2677,(R Z7528 u94 94),Z2677,Z2677⟩,Z3572⟩,⟨⟨Z903,(R Z5816 u62 62),Z903,Z903⟩,⟨(R u38 Z2032 38),(R (R Z6958 u64 64) u128 128),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u117 Z2784 117),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4538 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1208 u32 32),Z6274,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2270 106),Z7191,(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u1 Z396 1),(R Z5322 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1471,Z6630,Z1471,Z1471⟩,⟨Z2467,(R (R Z7396 u64 64) u128 128),Z2467,Z2467⟩,Z3323⟩,⟨⟨(R u15 Z708 15),(R (R Z5540 u62 62) u103 103),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u4 Z1822 4),Z6833,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,(R Z7594 u94 94),Z2700,Z2700⟩,Z3601⟩,⟨⟨Z970,(R (R Z5848 u62 62) u112 112),Z970,Z970⟩,⟨Z2083,Z7003,Z2083,Z2083⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z7817 u64 64) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),Z5978,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u106 (R Z2184 u74 74) 106),(R Z7048 u74 74),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u57 Z2914 57),(R (R Z7848 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4686 u62 62),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1299,Z6394,Z1299,Z1299⟩,⟨Z2345,Z7235,Z2345,Z2345⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z541 u79 79),(R Z5399 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u15 Z1569 15),Z6682,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2601,Z7462,Z2601,Z2601⟩,Z3420⟩,⟨⟨(R u15 Z730 15),(R Z5728 u103 103),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1871,Z6902,Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3688⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4303,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R (R Z6100 u64 64) u128 128),Z1098,Z1098⟩,⟨Z2219,(R Z7112 u74 74),Z2219,Z2219⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4730 u62 62),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1358,Z6470,Z1358,Z1358⟩,⟨(R u15 Z2408 15),Z7280,(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3105⟩,⟨⟨(R u68 Z580 68),(R (R Z5424 u91 91) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z6734 u74 74),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨Z2659,Z7498,Z2659,Z2659⟩,Z3536⟩,⟨⟨Z859,(R Z5789 u112 112),Z859,Z859⟩,⟨(R u38 Z1948 38),Z6933,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u117 Z2751 117),Z7714,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4396 u112 112),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u23 Z1135 23),Z6190,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2238,(R (R (R Z7162 u64 64) u74 74) u128 128),Z2238,Z2238⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z366 68),(R Z5165 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1432 96),(R Z6556 u94 94),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z7337,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z651 u79 79),(R (R Z5497 u62 62) u91 91),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1782,Z6795,Z1782,Z1782⟩,⟨Z2681,(R (R Z7560 u64 64) u128 128),Z2681,Z2681⟩,Z3579⟩,⟨⟨Z913,Z5824,Z913,Z913⟩,⟨Z2038,(R (R Z6970 u64 64) u128 128),Z2038,Z2038⟩,⟨(R u53 Z2808 53),(R (R Z7781 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4548 u62 62) u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1223 96),(R (R Z6292 u64 64) u128 128),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2278,Z7197,Z2278,Z2278⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z428 65),Z5332,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u94 94),Z6647,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2477 u64 64),Z7415,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3339⟩,⟨⟨(R u15 Z712 15),(R (R Z5570 u62 62) u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u4 Z1831 4),Z6850,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2705,(R (R Z7617 u64 64) u128 128),Z2705,Z2705⟩,Z3620⟩,⟨⟨(R u4 Z980 4),Z5853,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7016,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2881 u64 64),(R (R Z7826 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z989 4),(R Z5862 u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2123 121),Z7024,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2895,Z7834,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z172 68),(R Z4644 u62 62),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1235,Z6330,Z1235,Z1235⟩,⟨Z2313,(R Z7205 u94 94),Z2313,Z2313⟩,(R u121 Z3027 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5366 u103 103) u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1505,Z6661,Z1505,Z1505⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7433 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3357⟩,⟨⟨(R u15 Z717 15),(R Z5579 u62 62),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u4 Z1838 4),(R (R Z6873 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2713,(R (R Z7632 u64 64) u128 128),Z2713,Z2713⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),Z6020,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2189,(R Z7071 u74 74),Z2189,Z2189⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z249 u14 14),(R Z4704 u62 62),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1312,Z6416,Z1312,Z1312⟩,⟨(R u106 Z2380 106),(R (R Z7247 u64 64) u128 128),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3088⟩,⟨⟨(R u4 Z548 4),Z5405,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1583 96),(R (R Z6708 u64 64) u128 128),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2609,Z7476,Z2609,Z2609⟩,Z3467⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5734 u103 103) u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u117 Z1917 117),Z6913,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),(R (R Z7684 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4316 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1114,(R (R Z6130 u74 74) u94 94),Z1114,Z1114⟩,⟨Z2224,(R Z7123 u74 74),Z2224,Z2224⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z339 4),Z5080,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1396,(R Z6493 u94 94),Z1396,Z1396⟩,⟨Z2413,Z7290,Z2413,Z2413⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z595 u74 74),(R (R Z5460 u91 91) u103 103),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u65 Z1698 65),Z6750,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z7512 u94 94),Z2665,Z2665⟩,Z3543⟩,⟨⟨Z887,(R (R Z5800 u62 62) u112 112),Z887,Z887⟩,⟨Z1990,Z6943,Z1990,Z1990⟩,⟨(R u53 Z2757 53),(R (R Z7729 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4415 u62 62),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u23 Z1154 23),(R (R Z6232 u64 64) u128 128),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2248,Z7173,Z2248,Z2248⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z377 68),Z5183,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1439 96),Z6578,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2455,(R (R Z7369 u64 64) u128 128),Z2455,Z2455⟩,(R Z3258 u128 128)⟩,⟨⟨(R (R u78 (R Z699 u74 74) 78) u94 94),(R Z5505 u91 91),(R (R u78 (R Z699 u74 74) 78) u94 94),(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨Z1805,(R Z6808 u94 94),Z1805,Z1805⟩,⟨Z2691,Z7575,Z2691,Z2691⟩,Z3589⟩,⟨⟨(R u23 Z928 23),(R Z5835 u62 62),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z2047,Z6986,Z2047,Z2047⟩,⟨(R u53 (R u23 Z2819 23) 53),(R (R Z7796 u64 64) u128 128),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1004 68),(R Z5866 u62 62),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z2163 106),Z7031,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2904,Z7838,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z180 1),(R Z4658 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),(R (R Z6348 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2321,Z7219,Z2321,Z2321⟩,(R u121 Z3039 121)⟩,⟨⟨Z493,(R Z5372 u103 103),Z493,Z493⟩,⟨(R (R Z1525 u14 14) u62 62),(R (R Z6669 u64 64) u128 128),(R (R Z1525 u14 14) u62 62),(R (R Z1525 u14 14) u62 62)⟩,⟨Z2560,Z7439,Z2560,Z2560⟩,Z3376⟩,⟨⟨(R u15 Z721 15),(R Z5586 u62 62),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u68 Z1854 68),(R (R Z6883 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2717,Z7641,Z2717,Z2717⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4184 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u87 87),Z6034,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2198,(R (R (R Z7081 u64 64) u74 74) u128 128),Z2198,Z2198⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z277 u102 102),(R Z4721 u62 62),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R (R Z1335 u74 74) u94 94),Z6426,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2401,Z7259,Z2401,Z2401⟩,Z3098⟩,⟨⟨(R u4 Z557 4),(R Z5410 u62 62),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1640 96),Z6717,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2623,(R (R Z7482 u64 64) u128 128),Z2623,Z2623⟩,Z3489⟩,⟨⟨(R u1 Z814 1),(R (R Z5741 u62 62) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1931 38),Z6917,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u117 Z2743 117),(R Z7691 u94 94),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4356 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1124 u94 94),(R Z6150 u74 74),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2230,(R (R Z7132 u74 74) u94 94),Z2230,Z2230⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z346 4),Z5087,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1404,Z6514,Z1404,Z1404⟩,⟨(R u15 Z2417 15),Z7301,(R u15 Z2417 15),(R u15 Z2417 15)⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R u15 Z615 15),(R Z5484 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R Z1736 u42 42),Z6773,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2671,(R Z7525 u94 94),Z2671,Z2671⟩,Z3564⟩,⟨⟨Z897,(R Z5809 u62 62),Z897,Z897⟩,⟨Z2002,Z6947,Z2002,Z2002⟩,⟨(R u117 Z2780 117),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4524 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1189 23),Z6258,(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨(R Z2265 u42 42),Z7185,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z2999⟩,⟨⟨Z387,(R Z5313 u91 91),Z387,Z387⟩,⟨Z1453,Z6622,Z1453,Z1453⟩,⟨Z2461,(R (R Z7387 u64 64) u128 128),Z2461,Z2461⟩,Z3263⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R Z5536 u103 103),(R (R u78 (R Z704 u74 74) 78) u94 94),(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R Z1816 u103 103),Z6826,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2697,Z7585,Z2697,Z2697⟩,Z3595⟩,⟨⟨(R Z967 u91 91),(R (R Z5841 u62 62) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),(R Z6995 u94 94),(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R u117 Z2833 117),Z7810,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R Z5872 u62 62),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2176 106),(R (R Z7036 u64 64) u128 128),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2909 u128 128),Z7844,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4668 u62 62) u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),(R Z6364 u94 94),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2336,(R (R Z7226 u64 64) u128 128),Z2336,Z2336⟩,Z3072⟩,⟨⟨Z517,(R Z5388 u62 62),Z517,Z517⟩,⟨Z1566,Z6677,Z1566,Z1566⟩,⟨Z2585,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2585,Z2585⟩,Z3415⟩,⟨⟨(R u15 Z725 15),(R (R Z5723 u62 62) u103 103),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u68 Z1862 68),(R Z6898 u74 74),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),(R (R (R Z7651 u64 64) u94 94) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4288 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,Z6077,Z1088,Z1088⟩,⟨Z2215,(R (R (R Z7094 u64 64) u74 74) u128 128),Z2215,Z2215⟩,(R u121 Z2932 121)⟩,⟨⟨(R u23 (R u15 Z301 15) 23),Z4727,(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z6446 u64 64) u128 128),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R u15 Z2405 15),Z7275,(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3102⟩,⟨⟨(R u4 Z564 4),Z5416,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z6725,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2645,(R (R Z7488 u64 64) u128 128),Z2645,Z2645⟩,Z3527⟩,⟨⟨(R u65 Z849 65),(R Z5749 u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1942 38),Z6928,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u117 Z2748 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4380 u103 103),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z1128 u94 94),(R (R (R Z6168 u64 64) u74 74) u128 128),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2235,(R (R (R Z7144 u64 64) u74 74) u128 128),Z2235,Z2235⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z5141 u103 103) u112 112),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1419 u32 32),(R Z6542 u94 94),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u15 Z2421 15),(R (R Z7306 u64 64) u128 128),(R u15 Z2421 15),(R u15 Z2421 15)⟩,Z3211⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5492 u62 62) u91 91) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u106 Z1752 106),Z6782,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2678,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2678,Z2678⟩,Z3574⟩,⟨⟨Z905,(R Z5819 u112 112),Z905,Z905⟩,⟨(R u38 Z2033 38),Z6962,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u117 Z2786 117),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4540 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u96 Z1219 96),Z6284,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u106 Z2271 106),Z7193,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u1 Z398 1),(R Z5323 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1473,Z6634,Z1473,Z1473⟩,⟨Z2469,(R (R Z7397 u64 64) u128 128),Z2469,Z2469⟩,Z3331⟩,⟨⟨(R u15 Z709 15),(R Z5557 u62 62),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u4 Z1825 4),(R (R Z6838 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,(R (R (R Z7596 u64 64) u94 94) u128 128),Z2701,Z2701⟩,Z3602⟩,⟨⟨(R u4 Z973 4),(R Z5849 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2095 57),Z7006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2859,Z7820,Z2859,Z2859⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z5986,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z7050 u74 74),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u57 Z2916 57),(R (R Z7850 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4688 u62 62),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1300,(R (R Z6398 u64 64) u128 128),Z1300,Z1300⟩,⟨Z2346,Z7236,Z2346,Z2346⟩,Z3076⟩,⟨⟨(R Z543 u91 91),(R (R Z5401 u62 62) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R (R Z6686 u64 64) u128 128),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2602,Z7466,Z2602,Z2602⟩,Z3422⟩,⟨⟨(R u15 Z731 15),(R (R Z5730 u62 62) u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u53 (R u38 Z1874 38) 53),Z6904,(R u53 (R u38 Z1874 38) 53),(R u53 (R u38 Z1874 38) 53)⟩,⟨(R u53 Z2735 53),Z7675,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4305 u62 62),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,(R Z6110 u74 74),Z1101,Z1101⟩,⟨Z2220,(R Z7115 u74 74),Z2220,Z2220⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R Z4731 u62 62),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1363,Z6486,Z1363,Z1363⟩,⟨Z2409,(R (R Z7282 u64 64) u128 128),Z2409,Z2409⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z581 68),(R Z5427 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1663 1),(R Z6736 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,(R (R Z7500 u64 64) u128 128),Z2660,Z2660⟩,Z3538⟩,⟨⟨Z864,Z5792,Z864,Z864⟩,⟨(R u38 Z1950 38),Z6934,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u117 Z2752 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4400,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u23 Z1137 23),(R Z6196 u94 94),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2239,(R (R (R Z7166 u64 64) u74 74) u128 128),Z2239,Z2239⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u68 Z367 68),(R Z5170 u62 62),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1433 96),(R Z6560 u94 94),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2450 u79 79) u112 112),(R (R Z7342 u64 64) u128 128),(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z680 78),(R Z5499 u91 91),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1787,(R Z6796 u94 94),Z1787,Z1787⟩,⟨Z2683,(R (R Z7563 u64 64) u128 128),Z2683,Z2683⟩,Z3582⟩,⟨⟨Z914,(R Z5826 u62 62),Z914,Z914⟩,⟨Z2039,(R Z6972 u94 94),Z2039,Z2039⟩,⟨(R u53 Z2809 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4552 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1224,Z6298,Z1224,Z1224⟩,⟨(R u106 Z2282 106),Z7198,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z430 65),(R Z5333 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u94 94),(R (R Z6650 u64 64) u128 128),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2478 u64 64),Z7417,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3341⟩,⟨⟨(R u15 Z713 15),Z5573,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u4 Z1833 4),(R (R Z6855 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2706,Z7620,Z2706,Z2706⟩,Z3633⟩,⟨⟨(R u4 Z982 4),Z5854,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7019,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z2882,Z7827,Z2882,Z2882⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28661 ok28661)
